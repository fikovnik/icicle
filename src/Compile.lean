import Asm
import Isa.Ports
import Lang.Typing

/-! # The compiler

The compiler translates a core program of `Lang.lean` to a program for the ROM. Each variable is
statically allocated, thus each word of a variable has a fixed data address. The code of an
expression pushes the value of the expression. The code of a statement leaves the stack unchanged.
A code block uses only relative jumps, thus it is position-independent: it encodes to the same
words at each address. Only `call` has an absolute address: the address of the code of the
function. -/

namespace Compile
open Isa Lang
open Asm (ifNonzero pushConst load)

/-- The machine word of a value. `true` is 1, `false` is 0, and the unit value is 0. -/
def word : Val → Word
  | .u16 w => w | .bool b => if b then 1 else 0 | .unit => 0

/-- The ALU operation of an operator. `lt` compares unsigned words, thus it compiles to `ltu`. -/
def alu : Op2 → AluOp
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .eq => .eq | .lt => .ltu

/-- Pop a word. If the word is not 0, run `t`, else run `e`. -/
def cond (t e : List Instr) : List Instr :=
  ifNonzero (t ++ [.jmp (.ofNat 12 (e.length + 1))]) ++ e

/-- Run `c`, which pushes a word. While that word is not 0, run `s` and then `c` again. -/
def loop (c s : List Instr) : List Instr :=
  c ++ ifNonzero (s ++ [.jmp (0 - .ofNat 12 (c.length + s.length + 1))])

/-- The place of a variable: the data address of its first word, and its number of words. -/
abbrev Place := Nat × Nat

/-- Replace the index on the top of the stack with the data address of that word of the variable
at `p`. If the index is not less than the size, the code enters its own halt loop `jmp 0`. Thus
the code is position-independent, and no pin changes after a trap. -/
def index (p : Place) : List Instr :=
  .dup :: pushConst (.ofNat 16 p.2) ++ .alu .ltu :: cond [] [.jmp 0] ++
    pushConst (.ofNat 16 p.1) ++ [.alu .add]

/-- The code that pushes the value of `e` and has no other effect. `v` gives the place of each
variable. The only ISA shift is a right shift by one bit, thus `shl k` adds the word to itself
`k` times, and `shr k` is `k` copies of `alu shr`. `alu .not` is bitwise, thus the Boolean `not`
is a comparison with 0. -/
def expr (v : Name → Place) : Expr → List Instr
  | .lit x => pushConst (word x)
  | .var x => load (.ofNat 16 (v x).1)
  | .idx x i => expr v i ++ index (v x) ++ [.lw]
  | .op1 .not e => expr v e ++ [.push 0, .alu .eq]
  | .op1 (.shl k) e => expr v e ++ (List.replicate k [.dup, .alu .add]).flatten
  | .op1 (.shr k) e => expr v e ++ List.replicate k (.alu .shr)
  | .op2 o a b => expr v a ++ expr v b ++ [.alu (alu o)]
  | .ite c t e => expr v c ++ cond (expr v t) (expr v e)

/-- The table of the functions: the parameters and the code address of each function. -/
abbrev Fns := Name → List Name × PAddr

/-- The write of the top word to the scalar `x`. -/
def put (v : Name → Place) (x : Name) : Instr := .swa (.ofNat 12 (v x).1)

/-- The code of `s`. The stack is the same before and after it. `setIdx` checks the index before
it evaluates the value, as `Lang.step` does. `sw` leaves the address on the stack, thus a `drop`
pops it. A call writes each argument to its parameter, in the order of `Lang.step`. Then `call`
pushes the return address, the function pushes its result above it, and `ret` keeps only the
result. -/
def stmt (v : Name → Place) (fs : Fns) : Stmt → List Instr
  | .skip => []
  | .set x e => expr v e ++ [put v x]
  | .setIdx x i e => expr v i ++ index (v x) ++ expr v e ++ [.sw, .drop]
  | .seq s t => stmt v fs s ++ stmt v fs t
  | .ite c s t => expr v c ++ cond (stmt v fs s) (stmt v fs t)
  | .while c s => loop (expr v c) (stmt v fs s)
  | .call x f args =>
    ((fs f).1.zip args).flatMap (fun pe => expr v pe.2 ++ [put v pe.1]) ++
      [.call (fs f).2, put v x]
  | .input x => load Ports.inAddr ++ [put v x]

/-- The code of a function: the body, the result, and `ret`. -/
def fnCode (v : Name → Place) (fs : Fns) (fn : Fn) : List Instr :=
  stmt v fs fn.body ++ expr v fn.result ++ [.ret]

/-- The ports of `Parser.ports` are memory-mapped to the port words of `Isa/Ports.lean`. They use
no data word. -/
def ports : List (Name × Nat) := [("ctl", 0x400), ("mosi", 0x401), ("sck", 0x402)]

/-- The place of each variable of `vs`. The data words start at the address `a`, in the order of
the list. -/
def layout : List Var → Nat → List (Name × Place)
  | [], _ => []
  | x :: vs, a => match ports.lookup x.name with
    | some p => (x.name, p, 1) :: layout vs a
    | none => (x.name, a, x.size) :: layout vs (a + x.size)

/-- The maximum number of words that the code of `e` adds to the stack. The bounds check of `idx`
needs 3 words. -/
def exprDepth : Expr → Nat
  | .lit _ | .var _ => 1
  | .idx _ i => max (exprDepth i) 3
  | .op1 _ e => max (exprDepth e) 2
  | .op2 _ a b => max (exprDepth a) (exprDepth b + 1)
  | .ite c t e => max (exprDepth c) (max (exprDepth t) (exprDepth e))

/-- The maximum number of words that the code of `s` adds to the stack, without the words of the
called functions. In `setIdx`, the address is below the value. After a call, the result is one
word. -/
def stmtDepth : Stmt → Nat
  | .skip => 0
  | .set _ e => exprDepth e
  | .setIdx _ i e => max (max (exprDepth i) 3) (exprDepth e + 1)
  | .seq s t => max (stmtDepth s) (stmtDepth t)
  | .ite c s t => max (exprDepth c) (max (stmtDepth s) (stmtDepth t))
  | .while c s => max (exprDepth c) (stmtDepth s)
  | .call _ _ args => (args.map exprDepth).foldr max 1
  | .input _ => 1

/-- The place of the variable `x` of `P`. A name that `P` does not declare gets the place
`(0, 0)`. -/
def place (P : Lang.Program) (x : Name) : Place := ((layout P.vars 0).lookup x).getD (0, 0)

/-- The number of data words of the variables `vs`: the words of each variable that is not a
port. -/
def words (vs : List Var) : Nat :=
  ((vs.filter fun x => (ports.lookup x.name).isNone).map (·.size)).sum

/-- An upper bound on the stack depth. Each active call has one return address on the stack, and
a well-typed program has at most one active call for each function (`Lang.depth`). The words of
one statement or of one result come above these addresses. -/
def stackBound (P : Lang.Program) : Nat :=
  P.fns.length + (P.fns.map fun f => max (stmtDepth f.body) (exprDepth f.result)).foldr max
    (stmtDepth P.main)

/-- The address of each function of `fns`, from the address `a`, if the function `fn` has `len fn`
instructions. -/
def addrs (len : Fn → Nat) : List Fn → Nat → List (Name × Nat)
  | [], _ => []
  | fn :: fns, a => (fn.name, a) :: addrs len fns (a + len fn)

/-- The function table of `P` with the addresses `as`. The parameters come from `P`. For a
duplicate name, the table uses the first function, as `Lang.step` does. A name with no address
gets the address 0. -/
def table (P : Lang.Program) (as : List (Name × Nat)) : Fns := fun f =>
  (((P.fns.find? (·.name == f)).map (·.params)).getD [], .ofNat 12 ((as.lookup f).getD 0))

/-- The program for the ROM, or an error. The compiler runs the type checker first, thus each
program that compiles is well typed. The address 0 holds a jump to `main`. The functions follow in
the order of `P.fns`, and `main` and its halt loop come last. All functions and `main` share one
table. The code length of a function does not depend on the addresses in the table, because
`call` is one instruction for each address. Thus a first pass with the address 0 for each
function gives the lengths, and the lengths give the addresses. -/
def compile (P : Lang.Program) : Except String Asm.Program := do
  if !P.check then throw "the type checker rejects the program"
  if words P.vars > 1024 then
    throw s!"the variables need {words P.vars} data words, more than 1024"
  if stackBound P > 255 then throw s!"the stack can need {stackBound P} words, more than 255"
  -- A port has one word. `layout` allocates one word for each port, thus a port with more words
  -- is an error.
  if P.vars.any fun x => (ports.lookup x.name).isSome && x.size != 1 then
    throw "a port has one word"
  let v := place P
  let as := addrs (fun fn => (fnCode v (table P []) fn).length) P.fns 1
  let fns := (P.fns.map (fnCode v (table P as))).flatten
  Asm.Program.ofCode (.jmp (.ofNat 12 (fns.length + 1)) :: fns ++
    stmt v (table P as) P.main ++ [.jmp 0]) (as ++ [("main", fns.length + 1)])

end Compile
