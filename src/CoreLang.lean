import Isa

/-! # The core language

The source language of the compiler, and its semantics. The compiler proof is about this language.
The language (`Lang.lean`) adds names and operators, and it lowers each program to this language.

* One type: the 16-bit word. A condition is true if it is not 0.
* A variable is a RAM address below `0x400`. `load i` reads the RAM at `i` modulo 1024.
* Ports are write-only. The state records each port write, the newest first.
* `rep n s` runs `s` exactly `n` times, and it evaluates `n` once. Thus each statement terminates.
* A procedure has no parameters and no result. Procedure `f` sees only the procedures before it.
* A program is `setup`, then an infinite loop: the input word goes to `key`, then `loop` runs.
-/

namespace CoreLang
open Isa

/-- A variable: a RAM address below `0x400`. -/
abbrev Addr := BitVec 10

/-- The output ports of the display: the control word, the data bit, and the clock. -/
inductive Port | ctl | mosi | sck
deriving Repr, DecidableEq

/-- The data address of each port. -/
def Port.addr : Port → BitVec 12
  | .ctl => 0x400 | .mosi => 0x401 | .sck => 0x402

inductive Expr where
  | lit (k : BitVec 15)
  | var (a : Addr)
  | load (i : Expr)
  /-- A unary `o` (`not`, `shr`) ignores `a`, and its code does not evaluate `a`. -/
  | op (o : AluOp) (a b : Expr)
  /-- `e + e`: the ALU has no left shift. -/
  | shl (e : Expr)
deriving Repr

inductive Stmt where
  | skip
  | set (a : Addr) (e : Expr)
  | store (i e : Expr)
  | out (p : Port) (e : Expr)
  | seq (s t : Stmt)
  | ite (c : Expr) (s t : Stmt)
  | rep (n : Expr) (s : Stmt)
  | call (f : Nat)
deriving Repr

structure Program where
  procs : List Stmt
  setup : Stmt
  key : Addr
  loop : Stmt
deriving Repr

/-- The state of a run: the memory, and the port writes, the newest first. -/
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

/-- The memory `m`, updated with the word `v` at the address `a`. -/
def upd (m : Addr → Word) (a : Addr) (v : Word) : Addr → Word :=
  fun b => if b = a then v else m b

/-- The execution of a statement. `env` gives the meaning of each procedure. A call of a procedure
that is not in `env` does nothing. -/
def Stmt.exec (env : List (St → St)) : Stmt → St → St
  | .skip, s => s
  | .set a e, s => { s with mem := upd s.mem a (e.eval s.mem) }
  | .store i e, s => { s with mem := upd s.mem ((i.eval s.mem).setWidth 10) (e.eval s.mem) }
  | .out p e, s => { s with out := (p, e.eval s.mem) :: s.out }
  | .seq a b, s => b.exec env (a.exec env s)
  | .ite c a b, s => if c.eval s.mem ≠ 0 then a.exec env s else b.exec env s
  | .rep n b, s => Nat.repeat (b.exec env) (n.eval s.mem).toNat s
  | .call f, s => env.getD f id s

/-- The meaning of each procedure. Procedure `k` sees the meanings of the procedures before it. -/
def Program.env (P : Program) : List (St → St) :=
  P.procs.foldl (fun env p => env ++ [p.exec env]) []

/-- The state at the start of frame `k`. Frame `k` reads the input word `keys k`. -/
def Program.state (P : Program) (keys : Nat → Word) : Nat → St
  | 0 => P.setup.exec P.env ⟨fun _ => 0, []⟩
  | k + 1 =>
    let s := P.state keys k
    P.loop.exec P.env { s with mem := upd s.mem P.key (keys k) }

end CoreLang
