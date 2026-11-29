import Sw.Asm
import Sw.CoreLang

/-! # The compiler

`compile` translates a core language program (`Sw/CoreLang.lean`) into a ROM program. Compiled
expression code pushes its value onto the stack. Compiled statement code leaves the stack
unchanged. Because every jump is relative, each code block is position-independent. Only `call`
uses an absolute address.

The stack holds 255 words. `Expr.depth` and `Stmt.depth` compute the maximum stack growth of a
code block. If a program can exceed 255 words, `compile` returns an error. The correctness proof
is in `Sw/CompilerCorrect.lean`, and the tests are in `test/CompilerTest.lean`.
-/

namespace Compiler
open Isa CoreLang

/-- The procedure table. Each entry holds the address of a procedure and the maximum number
of stack words that a call to it adds. -/
abbrev Table := List (Nat × Nat)

/-- Mask the top word to bits 9 to 0: the address of `load` and `store` modulo 1024. -/
def mask : List Instr := [.push 0x3FF, .alu .and]

def expr : Expr → List Instr
  | .lit k => [.push k]
  | .var a => [.push (a.setWidth 15), .lw]
  | .load i => expr i ++ mask ++ [.lw]
  | .op o a b => (if o.unary then [] else expr a) ++ expr b ++ [.alu o]
  | .shl e => expr e ++ [.dup, .alu .add]

/-- A loop keeps its counter on the stack. A procedure returns 0, and the caller drops it.
A call to a procedure that is not in the table emits no instructions. -/
def stmt (tbl : Table) : Stmt → List Instr
  | .skip => []
  | .set a e => expr e ++ [.swa (a.setWidth 12)]
  | .store i e => expr i ++ mask ++ expr e ++ [.sw, .drop]
  | .out p e => expr e ++ [.swa p.addr]
  | .seq a b => stmt tbl a ++ stmt tbl b
  | .ite c a b =>
    let ca := stmt tbl a
    let cb := stmt tbl b
    expr c ++ [.jz (.ofNat 12 (ca.length + 2))] ++ ca ++ [.jmp (.ofNat 12 (cb.length + 1))] ++ cb
  | .rep n b =>
    let cb := stmt tbl b
    expr n ++ [.dup, .jz (.ofNat 12 (cb.length + 4)), .push 1, .alu .sub] ++ cb ++
      [.jmp (-.ofNat 12 (cb.length + 4)), .drop]
  | .call f => match tbl[f]? with
    | some (a, _) => [.call (.ofNat 12 a), .drop]
    | none => []

end Compiler

/-! The two depth functions are in the `CoreLang` namespace so proofs can use dot notation
such as `e.depth` for an expression `e`. -/

namespace CoreLang

/-- Maximum stack growth (in words) of the compiled code for `e`. For a unary operation,
`max b.depth 1` records that the operation needs at least 1 word on top of the stack. -/
def Expr.depth : Expr → Nat
  | .lit _ | .var _ => 1
  | .load i => max i.depth 2
  | .op o a b => if o.unary then max b.depth 1 else max a.depth (b.depth + 1)
  | .shl e => max e.depth 2

/-- The maximum number of words that the code of `s` adds to the stack. -/
def Stmt.depth (tbl : Compiler.Table) : Stmt → Nat
  | .skip => 0
  | .set _ e | .out _ e => e.depth
  | .store i e => max (max i.depth 2) (e.depth + 1)
  | .seq a b => max (a.depth tbl) (b.depth tbl)
  | .ite c a b => max c.depth (max (a.depth tbl) (b.depth tbl))
  | .rep n b => max n.depth (max 2 (b.depth tbl + 1))
  | .call f => match tbl[f]? with
    | some (_, d) => d
    | none => 0

end CoreLang

namespace Compiler
open Isa CoreLang

/-- Compiles procedures `ps` starting at address `a`, and returns their code with the full
procedure table. `tbl` holds the procedures before `ps`. A call pushes the return address,
then pushes either the stack words of the body or the result 0 above it. -/
def procs (tbl : Table) (a : Nat) : List Stmt → List Instr × Table
  | [] => ([], tbl)
  | p :: ps =>
    let c := stmt tbl p ++ [.push 0, .ret]
    let r := procs (tbl ++ [(a, max 2 (p.depth tbl + 1))]) (a + c.length) ps
    (c ++ r.1, r.2)

/-- The code layout: a `jmp` over the procedures, the procedures, `setup`, then the frame loop. The
frame loop stores the input word to `key`, runs `loop`, and jumps back. -/
def code (P : Program) : List Instr :=
  let r := procs [] 1 P.procs
  let frame := [.push 0x403, .lw, .swa (P.key.setWidth 12)] ++ stmt r.2 P.loop
  [.jmp (.ofNat 12 (r.1.length + 1))] ++ r.1 ++ stmt r.2 P.setup ++ frame ++
    [.jmp (-.ofNat 12 frame.length)]

/-- The frame loop address: the instruction that pushes the input word address. -/
def loopAddr (P : Program) : Nat :=
  let r := procs [] 1 P.procs
  1 + r.1.length + (stmt r.2 P.setup).length

/-- Compiles `P` into a ROM program. Returns an error if the program can need more than 255
stack words, or if it does not fit in the ROM. Both `setup` and `loop` start with an empty
stack. -/
def compile (P : Program) : Except String Asm.Program :=
  let tbl := (procs [] 1 P.procs).2
  if max (P.setup.depth tbl) (P.loop.depth tbl) ≤ 255 then Asm.Program.ofCode (code P)
  else .error "the program can need more than 255 stack words"

end Compiler
