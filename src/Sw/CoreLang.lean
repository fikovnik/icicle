import Isa
import IsaPorts

/-! # The core language

The source language of the compiler and its semantics. The compiler proof targets this language.
The surface language (`Sw/Lang.lean`) adds names and operators, and it lowers each program to this
core language.

* One type: the 16-bit word. A condition is true when it is nonzero.
* A variable is a RAM address below `0x400`. `load i` reads RAM at `i` modulo 1024.
* Ports are write-only. The state records each port write, newest first.
* `rep n s` evaluates `n` once and runs `s` exactly `n` times, so every statement terminates.
* A procedure has no parameters and no result. Procedure `f` sees only earlier procedures.
* A program runs `setup`, then an infinite loop: the input word goes to `key`, and then `loop` runs.
-/

namespace CoreLang
open Isa

/-- A variable: a RAM address below `0x400`. -/
abbrev Addr := BitVec 10

/-- The output ports of the display: the control word, the data bit, and the clock. -/
inductive Port | ctl | mosi | sck
deriving Repr, DecidableEq

/-- The data address of each port, as the immediate field of `swa`. The values come from
`Isa.Ports`. -/
def Port.addr : Port → BitVec 12
  | .ctl => Ports.ctlAddr.setWidth 12
  | .mosi => Ports.mosiAddr.setWidth 12
  | .sck => Ports.sckAddr.setWidth 12

/-- Return the port at data address `a`, if one exists (the inverse of `Port.addr`). The language
semantics does not use it. The compiler theorem and the test harness use it to identify machine
port writes. -/
def portAt (a : DAddr) : Option Port := [Port.ctl, .mosi, .sck].find? (·.addr.setWidth 16 = a)

/-- An expression evaluates to a word. It reads memory and has no side effects. -/
inductive Expr where
  /-- The 15-bit constant `k`. Like the immediate field of `push`, its value is below `0x8000`. -/
  | lit (k : BitVec 15)
  | var (a : Addr)
  /-- Read the word at address `i` modulo 1024 (bits 9 to 0 of `i`). -/
  | load (i : Expr)
  /-- `o.eval a b`, for example `a - b` for `.sub`. A unary `o` (`not`, `shr`) uses only `b`, and
  its code does not evaluate `a`. -/
  | op (o : AluOp) (a b : Expr)
  /-- `e + e`: the ALU has no left shift. -/
  | shl (e : Expr)
deriving Repr, DecidableEq

/-- A statement. It can change the memory, and it can add port writes to the state. -/
inductive Stmt where
  | skip
  /-- Write the value of `e` to address `a`. -/
  | set (a : Addr) (e : Expr)
  /-- Write the value of `e` to address `i` modulo 1024. `load i` reads the same address. -/
  | store (i e : Expr)
  /-- Write the value of `e` to port `p`. This prepends the write to the port-write list and leaves
  memory unchanged. No expression can read a port. -/
  | out (p : Port) (e : Expr)
  | seq (s t : Stmt)
  /-- Run `s` if the value of `c` is not 0, else run `t`. -/
  | ite (c : Expr) (s t : Stmt)
  /-- Run `s` `n` times (0 to 65535). `rep` evaluates `n` once before the first iteration, so a
  write inside `s` does not change the iteration count. -/
  | rep (n : Expr) (s : Stmt)
  /-- Run procedure `f` (`procs[f]`). Procedure `k` sees only earlier procedures: a call to
  procedure `k` or any later procedure inside its body does nothing. A call to a nonexistent
  procedure also does nothing. -/
  | call (f : Nat)
deriving Repr, DecidableEq

/-- A program. Execution runs `setup` once and then an infinite sequence of frames. Each frame
writes the input word to `key` and runs `loop`. -/
structure Program where
  /-- The procedures. `call f` runs `procs[f]`. A procedure has no parameters and no result. -/
  procs : List Stmt
  /-- The statement that runs before the first frame. It starts with all memory words at 0 and no
  port writes. -/
  setup : Stmt
  /-- The address that receives the input word at the start of each frame. -/
  key : Addr
  /-- The statement that runs on each frame after writing the input word to `key`. -/
  loop : Stmt
deriving Repr, DecidableEq

/-- Execution state: memory and the list of port writes, newest first. -/
structure St where
  mem : Addr → Word
  out : List (Port × Word)

/-- The value of an expression. `lit` has 15 bits, and `setWidth` zero-extends it to 16 bits. -/
def Expr.eval (m : Addr → Word) : Expr → Word
  | .lit k => k.setWidth 16
  | .var a => m a
  | .load i => m ((i.eval m).setWidth 10)
  | .op o a b => o.eval (a.eval m) (b.eval m)
  | .shl e => e.eval m + e.eval m

/-- Return memory `m` updated with word `v` at address `a`. -/
def upd (m : Addr → Word) (a : Addr) (v : Word) : Addr → Word :=
  fun b => if b = a then v else m b

/-- Execute a statement. `env` gives the semantics of each procedure. Calling a procedure outside
`env` does nothing. -/
def Stmt.exec (env : List (St → St)) : Stmt → St → St
  | .skip, s => s
  | .set a e, s => { s with mem := upd s.mem a (e.eval s.mem) }
  | .store i e, s => { s with mem := upd s.mem ((i.eval s.mem).setWidth 10) (e.eval s.mem) }
  | .out p e, s => { s with out := (p, e.eval s.mem) :: s.out }
  | .seq a b, s => b.exec env (a.exec env s)
  | .ite c a b, s => if c.eval s.mem ≠ 0 then a.exec env s else b.exec env s
  | .rep n b, s => Nat.repeat (b.exec env) (n.eval s.mem).toNat s
  | .call f, s => env.getD f id s

/-- The semantics of each procedure. Procedure `k` sees only earlier procedures. -/
def Program.env (P : Program) : List (St → St) :=
  P.procs.foldl (fun env p => env ++ [p.exec env]) []

/-- The state at the start of frame `k`. Frame `k` reads the input word `keys k`. -/
def Program.state (P : Program) (keys : Nat → Word) : Nat → St
  | 0 => P.setup.exec P.env ⟨fun _ => 0, []⟩
  | k + 1 =>
    let s := P.state keys k
    P.loop.exec P.env { s with mem := upd s.mem P.key (keys k) }

end CoreLang
