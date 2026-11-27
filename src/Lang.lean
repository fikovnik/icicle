import Isa

/-! The core of the source language: the syntax and the semantics.

A variable has a name, a type, and a size in words. A variable with one word is a scalar. A variable
with more words is an array. Each variable is statically allocated: it lives for the whole run, and
the program has exactly one instance of it. Thus the parameters and the local variables of a
function are also program variables, and the parser gives each of them a unique name.

An expression does not change the store. A call is a statement.

The semantics is a single small-step function, `step`. It has three outcomes: `ok`, `trap` for an
out-of-bounds index, and `wrong` for an operation on a value of the wrong type. -/

namespace Lang
open Isa (Word)

abbrev Name := String

inductive Ty where
  | u16 | bool | unit
deriving DecidableEq, Repr

inductive Val where
  | u16 (w : Word) | bool (b : Bool) | unit
deriving DecidableEq, Repr

def Val.ty : Val → Ty
  | .u16 _ => .u16 | .bool _ => .bool | .unit => .unit

/-- The initial value of each word of a variable. Its machine encoding is the word 0. -/
def Ty.zero : Ty → Val
  | .u16 => .u16 0 | .bool => .bool false | .unit => .unit

inductive Op1 where
  | not | shl (k : Nat) | shr (k : Nat)
deriving DecidableEq, Repr

inductive Op2 where
  | add | sub | and | or | eq | lt
deriving DecidableEq, Repr

inductive Expr where
  | lit (v : Val)
  | var (x : Name)
  | idx (x : Name) (i : Expr)
  | op1 (o : Op1) (e : Expr)
  | op2 (o : Op2) (e₁ e₂ : Expr)
  | ite (c t e : Expr)
deriving Repr

inductive Stmt where
  | skip
  | set (x : Name) (e : Expr)
  | setIdx (x : Name) (i e : Expr)
  | seq (s₁ s₂ : Stmt)
  | ite (c : Expr) (t e : Stmt)
  | while (c : Expr) (s : Stmt)
  /-- `x = f(args)`. -/
  | call (x : Name) (f : Name) (args : List Expr)
  /-- `x` gets the input word. -/
  | input (x : Name)
deriving Repr

structure Var where
  name : Name
  ty : Ty
  size : Nat
deriving Repr

/-- A function writes its arguments to `params`, runs `body`, and returns the value of `result`. -/
structure Fn where
  name : Name
  params : List Name
  body : Stmt
  result : Expr
  ret : Ty
deriving Repr

structure Program where
  vars : List Var
  fns : List Fn
  main : Stmt
deriving Repr

/-- The typing context: the type and the size in words of each variable. -/
abbrev Ctx := Name → Option (Ty × Nat)

def Program.ctx (P : Program) : Ctx :=
  fun x => (P.vars.find? (·.name == x)).map fun v => (v.ty, v.size)

/-! ## The semantics -/

inductive Res (α : Type) where
  | ok (a : α)
  /-- The index is out of bounds. -/
  | trap
  /-- A type error at run time. -/
  | wrong
deriving Repr

instance : Monad Res where
  pure := .ok
  bind r f := match r with
    | .ok a => f a
    | .trap => .trap
    | .wrong => .wrong

def Op1.eval : Op1 → Val → Res Val
  | .not, .bool b => .ok (.bool !b)
  | .shl k, .u16 w => .ok (.u16 (w <<< k))
  | .shr k, .u16 w => .ok (.u16 (w >>> k))
  | _, _ => .wrong

def Op2.eval : Op2 → Val → Val → Res Val
  | .add, .u16 a, .u16 b => .ok (.u16 (a + b))
  | .sub, .u16 a, .u16 b => .ok (.u16 (a - b))
  | .and, .u16 a, .u16 b => .ok (.u16 (a &&& b))
  | .or,  .u16 a, .u16 b => .ok (.u16 (a ||| b))
  | .eq,  .u16 a, .u16 b => .ok (.bool (a == b))
  | .lt,  .u16 a, .u16 b => .ok (.bool (a < b))
  | _, _, _ => .wrong

/-- The store: the word `i` of the variable `x`. A scalar has only the word 0. -/
abbrev Store := Name → Nat → Val

def Store.set (σ : Store) (x : Name) (i : Nat) (v : Val) : Store :=
  fun y j => if y = x ∧ j = i then v else σ y j

/-- The value of an expression. Subexpressions evaluate from left to right. -/
def Expr.eval (Γ : Ctx) (σ : Store) : Expr → Res Val
  | .lit v => .ok v
  | .var x => .ok (σ x 0)
  | .idx x i => do
    let .u16 w ← i.eval Γ σ | .wrong
    let some (_, n) := Γ x | .wrong
    if w.toNat < n then .ok (σ x w.toNat) else .trap
  | .op1 o e => do o.eval (← e.eval Γ σ)
  | .op2 o e₁ e₂ => do o.eval (← e₁.eval Γ σ) (← e₂.eval Γ σ)
  | .ite c t e => do
    let .bool b ← c.eval Γ σ | .wrong
    if b then t.eval Γ σ else e.eval Γ σ

/-- One work list item: a statement, or the return of a call that writes the result to `x`. -/
inductive Item where
  | run (s : Stmt)
  | ret (x : Name) (e : Expr)
deriving Repr

/-- A configuration: the work list and the store. -/
abbrev Config := List Item × Store

/-- One step with the input word `inp`. The empty work list `[]` is the end of the program.
`setIdx` checks the index before it evaluates the value, as the machine code does. -/
def step (P : Program) (inp : Word) : Config → Res Config
  | ([], σ) => .ok ([], σ)
  | (.run .skip :: k, σ) => .ok (k, σ)
  | (.run (.set x e) :: k, σ) => do
    let v ← e.eval P.ctx σ
    .ok (k, σ.set x 0 v)
  | (.run (.setIdx x i e) :: k, σ) => do
    let .u16 w ← i.eval P.ctx σ | .wrong
    let some (_, n) := P.ctx x | .wrong
    if w.toNat < n then do
      let v ← e.eval P.ctx σ
      .ok (k, σ.set x w.toNat v)
    else .trap
  | (.run (.seq s₁ s₂) :: k, σ) => .ok (.run s₁ :: .run s₂ :: k, σ)
  | (.run (.ite c t e) :: k, σ) => do
    let .bool b ← c.eval P.ctx σ | .wrong
    .ok (.run (if b then t else e) :: k, σ)
  | (.run (.while c s) :: k, σ) => do
    let .bool b ← c.eval P.ctx σ | .wrong
    .ok (if b then .run s :: .run (.while c s) :: k else k, σ)
  | (.run (.call x f args) :: k, σ) => do
    let some fn := P.fns.find? (·.name == f) | .wrong
    if args.length = fn.params.length then
      .ok ((fn.params.zip args).map (fun pe => .run (.set pe.1 pe.2)) ++
        .run fn.body :: .ret x fn.result :: k, σ)
    else .wrong
  | (.run (.input x) :: k, σ) => .ok (k, σ.set x 0 (.u16 inp))
  | (.ret x e :: k, σ) => do
    let v ← e.eval P.ctx σ
    .ok (k, σ.set x 0 v)

/-- The initial configuration: the work list holds `main`, and each word of each variable holds the
zero of its type. -/
def Program.init (P : Program) : Config :=
  ([.run P.main], fun x _ => match P.ctx x with
    | some (τ, _) => τ.zero
    | none => .unit)

/-- `n` steps from the initial configuration. Step `i` reads the input word `inp i`. -/
def run (P : Program) (inp : Nat → Word) : Nat → Res Config
  | 0 => .ok P.init
  | n + 1 => do step P (inp n) (← run P inp n)

end Lang
