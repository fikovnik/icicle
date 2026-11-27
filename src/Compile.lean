import Asm
import Isa.Ports
import Lang.Typing

/-! # The compiler

The compiler translates a core program from `Lang.lean` into a ROM program. Static
allocation gives each word of every variable a fixed data address. Expression code pushes
the expression value onto the stack, and statement code leaves the stack unchanged. Each
code block uses only relative jumps, so it is position-independent and encodes to the same
words at any address. Only `call` uses an absolute target: the start address of the target
function. -/

namespace Compile
open Isa Lang
open Asm (ifNonzero pushConst load)

/-- The machine word of a value. `true` is 1, `false` is 0, and the unit value is 0. -/
def word : Val → Word
  | .u16 w => w | .bool b => if b then 1 else 0 | .unit => 0

/-- Maps a binary operator to its ALU operation. `lt` compares unsigned words, so it
compiles to `ltu`. -/
def alu : Op2 → AluOp
  | .add => .add | .sub => .sub | .and => .and | .or => .or | .eq => .eq | .lt => .ltu

/-- Pop a word. If the word is not 0, run `t`, else run `e`. -/
def cond (t e : List Instr) : List Instr :=
  ifNonzero (t ++ [.jmp (.ofNat 12 (e.length + 1))]) ++ e

/-- Run `c`, which pushes a word. While that word is not 0, run `s` and then `c` again. -/
def loop (c s : List Instr) : List Instr :=
  c ++ ifNonzero (s ++ [.jmp (0 - .ofNat 12 (c.length + s.length + 1))])

/-- The storage place of a variable: its base data address and its word count. -/
abbrev Place := Nat × Nat

/-- Replace the top-of-stack index with the data address for that element of the variable
at `p`. If the index is out of bounds (not less than the size), the code enters a local
halt loop `jmp 0`. As a result, the code stays position-independent and no pin changes
after a trap. -/
def index (p : Place) : List Instr :=
  .dup :: pushConst (.ofNat 16 p.2) ++ .alu .ltu :: cond [] [.jmp 0] ++
    pushConst (.ofNat 16 p.1) ++ [.alu .add]

/-- Compiles expression `e` to code that pushes its value with no other effect. `v` maps
each variable to its storage place. The only ISA shift is a 1-bit right shift. As a result,
`shl k` adds the word to itself `k` times, and `shr k` emits `k` copies of `alu shr`.
Because `alu .not` is bitwise, Boolean `not` compares with 0. -/
def expr (v : Name → Place) : Expr → List Instr
  | .lit x => pushConst (word x)
  | .var x => load (.ofNat 16 (v x).1)
  | .idx x i => expr v i ++ index (v x) ++ [.lw]
  | .op1 .not e => expr v e ++ [.push 0, .alu .eq]
  | .op1 (.shl k) e => expr v e ++ (List.replicate k [.dup, .alu .add]).flatten
  | .op1 (.shr k) e => expr v e ++ List.replicate k (.alu .shr)
  | .op2 o a b => expr v a ++ expr v b ++ [.alu (alu o)]
  | .ite c t e => expr v c ++ cond (expr v t) (expr v e)

/-- The function table: maps each function name to its parameter list and code address. -/
abbrev Fns := Name → List Name × PAddr

/-- Instruction that writes the top stack word to scalar variable `x`. -/
def put (v : Name → Place) (x : Name) : Instr := .swa (.ofNat 12 (v x).1)

/-- Compiles statement `s` and leaves the stack unchanged. `setIdx` tests the index before
it evaluates the value, as `Lang.step` does. Because `sw` leaves the address on the stack,
a trailing `drop` pops it. A call writes each argument to its parameter in the order of
`Lang.step`. Then `call` pushes the return address, the function pushes its result above
it, and `ret` keeps only the result. -/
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

/-- Maps the ports from `Parser.ports` to the memory-mapped port addresses in
`Isa/Ports.lean`. Ports use no data words. -/
def ports : List (Name × Nat) := [("ctl", 0x400), ("mosi", 0x401), ("sck", 0x402)]

/-- Assigns a storage place to each variable in `vs`. Data words start at address `a` in
list order. -/
def layout : List Var → Nat → List (Name × Place)
  | [], _ => []
  | x :: vs, a => match ports.lookup x.name with
    | some p => (x.name, p, 1) :: layout vs a
    | none => (x.name, a, x.size) :: layout vs (a + x.size)

/-- The maximum number of words that the code of `e` adds to the stack. The bounds test for
`idx` needs 3 words. -/
def exprDepth : Expr → Nat
  | .lit _ | .var _ => 1
  | .idx _ i => max (exprDepth i) 3
  | .op1 _ e => max (exprDepth e) 2
  | .op2 _ a b => max (exprDepth a) (exprDepth b + 1)
  | .ite c t e => max (exprDepth c) (max (exprDepth t) (exprDepth e))

/-- The maximum number of words that the code of `s` adds to the stack outside called
functions. In `setIdx`, the address sits below the value. After a call, the result takes
one word. -/
def stmtDepth : Stmt → Nat
  | .skip => 0
  | .set _ e => exprDepth e
  | .setIdx _ i e => max (max (exprDepth i) 3) (exprDepth e + 1)
  | .seq s t => max (stmtDepth s) (stmtDepth t)
  | .ite c s t => max (exprDepth c) (max (stmtDepth s) (stmtDepth t))
  | .while c s => max (exprDepth c) (stmtDepth s)
  | .call _ _ args => (args.map exprDepth).foldr max 1
  | .input _ => 1

/-- The storage place of variable `x` in `P`. An undeclared name gets `(0, 0)`. -/
def place (P : Lang.Program) (x : Name) : Place := ((layout P.vars 0).lookup x).getD (0, 0)

/-- Total data words for the non-port variables in `vs`. -/
def words (vs : List Var) : Nat :=
  ((vs.filter fun x => (ports.lookup x.name).isNone).map (·.size)).sum

/-- An upper bound on the stack depth. Each active call keeps one return address on the
stack, and a well-typed program has at most one active call per function (`Lang.depth`).
The temporary words of one statement or one result sit above those return addresses. -/
def stackBound (P : Lang.Program) : Nat :=
  P.fns.length + (P.fns.map fun f => max (stmtDepth f.body) (exprDepth f.result)).foldr max
    (stmtDepth P.main)

/-- Computes the start address of each function in `fns` from base address `a`, where each
function `fn` has length `len fn`. -/
def addrs (len : Fn → Nat) : List Fn → Nat → List (Name × Nat)
  | [], _ => []
  | fn :: fns, a => (fn.name, a) :: addrs len fns (a + len fn)

/-- Builds the function table for `P` from the address map `as` and the parameter lists in
`P`. For a duplicate name, the table picks the first function to match `Lang.step`. Any
name without an address gets address 0. -/
def table (P : Lang.Program) (as : List (Name × Nat)) : Fns := fun f =>
  (((P.fns.find? (·.name == f)).map (·.params)).getD [], .ofNat 12 ((as.lookup f).getD 0))

/-- Compiles `P` to a ROM program or returns an error. The compiler runs the type checker
first, so every compiled program is well typed. Address 0 holds a jump to `main`, followed
by the functions in `P.fns` order, with `main` and its halt loop last. All functions and
`main` share one table. Because `call` is always one instruction regardless of target
address, function code length does not depend on table addresses. A first pass with address
0 for every function computes the lengths, and those lengths determine the real addresses.
-/
def compile (P : Lang.Program) : Except String Asm.Program := do
  if !P.check then throw "the type checker rejects the program"
  if words P.vars > 1024 then
    throw s!"the variables need {words P.vars} data words, more than 1024"
  if stackBound P > 255 then throw s!"the stack can need {stackBound P} words, more than 255"
  -- A port is one word wide, and `layout` allocates one word per port. A multi-word port is
  -- an error.
  if P.vars.any fun x => (ports.lookup x.name).isSome && x.size != 1 then
    throw "a port has one word"
  let v := place P
  let as := addrs (fun fn => (fnCode v (table P []) fn).length) P.fns 1
  let fns := (P.fns.map (fnCode v (table P as))).flatten
  Asm.Program.ofCode (.jmp (.ofNat 12 (fns.length + 1)) :: fns ++
    stmt v (table P as) P.main ++ [.jmp 0]) (as ++ [("main", fns.length + 1)])

end Compile
