import Sw.CoreLang

/-! # The language

The language extends the core language (`Sw/CoreLang.lean`) with names, operators, `for`, and
functions with parameters and a result. It has no semantics of its own: `lower` translates a program
to the core language, and this translation defines the semantics. The parser (`Sw/LangParser.lean`)
builds a `Program` of this file from a text.

* A name denotes a constant, a variable, a port, or a function. Each variable is statically
  allocated: the parameters and the local variables of a function also have dedicated RAM addresses.
  Thus a function cannot call itself, and it sees only the functions before it.
* A call writes the arguments to the parameters in order, and then runs the function. In the body of
  `f`, the name `f` denotes the result variable. After the declaration of `f`, the value `f` is the
  result of the last call. If the body of `f` does not write `f`, the result is the value from the
  previous call. The first call gives 0, because the RAM is initially zero.
* `p = f(…)` is the call `f(…)`, and then `p = f`. Thus the index of `p` is evaluated after the
  call. If `f` changes `i`, then in `a[i] = f()` the write goes to the new `a[i]`.
* An expression without variables is a compile-time constant word. A constant, the size of an array,
  each factor of `*`, and the right operand of `<<` and `>>` must be such an expression. A constant
  is a word: `65535 + 1` wraps around to 0.
* `lower` emits no bounds check. `a[i]` is the word at the address of `a` plus `i`, modulo 1024.
  With `var a[2]` and `var b`, `a[2] = 7` writes `b`, and `a[1024]` is `a[0]`.
* No constant, variable, function, parameter, or `for` index can have the name of a port. `var ctl`
  is an error, because it would shadow the port. A parameter must not have the name of its function,
  because the result variable would shadow it. A function can have the name of an earlier function.
  It then shadows the earlier function.
* `setup()` and `loop(key)` are functions. The program runs `setup()` once, and then `loop(key)` for
  each frame with the input word as `key`.
-/

namespace Lang
open Isa (Word)
open CoreLang (Addr)

/-- The binary operators. A comparison, `&&`, and `||` give 0 or 1. -/
inductive Op | add | sub | mul | and | or | shl | shr | eq | ne | lt | gt | le | ge | land | lor
deriving Repr

inductive Expr where
  | num (w : Word)
  | var (x : String)
  | idx (a : String) (i : Expr)
  /-- `!e`: 1 if `e` is 0, else 0. -/
  | not (e : Expr)
  /-- `~e`: bitwise complement. -/
  | compl (e : Expr)
  | bin (o : Op) (a b : Expr)
deriving Repr, Inhabited

inductive Stmt where
  /-- A new local variable and its initializer. The name is in scope until the end of the block. -/
  | var (x : String) (e : Expr)
  /-- A write to the place `p`: a variable, a port, or a word of an array. -/
  | set (p e : Expr)
  | ite (c : Expr) (t e : List Stmt)
  /-- `i = 0`, then `n` times: the body and `i = i + 1`. The loop evaluates `n` once. -/
  | for (i : String) (n : Expr) (body : List Stmt)
  | call (f : String) (args : List Expr)
deriving Repr, Inhabited

inductive Decl where
  | const (x : String) (e : Expr)
  /-- A global variable of `n` words, and the initial values of its first words. -/
  | var (x : String) (n : Expr) (init : List Expr)
  | fn (f : String) (params : List String) (body : List Stmt)
deriving Repr, Inhabited

abbrev Program := List Decl

/-! ## Expressions -/

/-- The word `w`. `lit` has 15 bits, thus a word of `0x8000` or more becomes the bitwise complement
of a literal. -/
def num (w : Word) : CoreLang.Expr :=
  if w.msb then .op .not (.lit 0) (.lit ((~~~w).setWidth 15)) else .lit (w.setWidth 15)

/-- `e` is closed: it reads no variable. -/
def closed : CoreLang.Expr → Bool
  | .lit _ => true
  | .op _ a b => closed a && closed b
  | .shl e => closed e
  | _ => false

/-- The value of a closed expression. The semantics of the core language evaluates it. -/
def value (e : CoreLang.Expr) : Except String Word :=
  if closed e then pure (e.eval fun _ => 0) else throw "expected a constant"

/-- Constant folding: a closed expression becomes one literal. -/
def fold (e : CoreLang.Expr) : CoreLang.Expr := match value e with | .ok w => num w | .error _ => e

/-- 1 if `e` is not 0, else 0. A comparison gives 0 or 1 already. -/
def bool (e : CoreLang.Expr) : CoreLang.Expr :=
  match e with | .op .eq _ _ | .op .ltu _ _ => e | _ => .op .ltu (.lit 0) e

/-- 1 if `e` is 0, else 0. -/
def isZero (e : CoreLang.Expr) : CoreLang.Expr := .op .eq e (.lit 0)

/-- The core language form of `a o b`. The core language has only `==` and `<` (unsigned). `<<` and
`>>` become `k` one-bit shifts. -/
def Op.lower : Op → CoreLang.Expr → CoreLang.Expr → Except String CoreLang.Expr
  | .add, a, b => pure (.op .add a b)
  | .sub, a, b => pure (.op .sub a b)
  | .and, a, b => pure (.op .and a b)
  | .or, a, b => pure (.op .or a b)
  | .mul, a, b => return num ((← value a) * (← value b))
  | .shl, a, k => do
    let n := (← value k).toNat
    return if n < 16 then n.repeat .shl a else .lit 0
  | .shr, a, k => do
    let n := (← value k).toNat
    return if n < 16 then n.repeat (.op .shr (.lit 0)) a else .lit 0
  | .eq, a, b => pure (.op .eq a b)
  | .ne, a, b => pure (isZero (.op .eq a b))
  | .lt, a, b => pure (.op .ltu a b)
  | .gt, a, b => pure (.op .ltu b a)
  | .le, a, b => pure (isZero (.op .ltu b a))
  | .ge, a, b => pure (isZero (.op .ltu a b))
  | .land, a, b => pure (.op .and (bool a) (bool b))
  | .lor, a, b => pure (.op .or (bool a) (bool b))

/-- The binding of a name. A variable has the address of its first word. A function has its
procedure index, the addresses of its parameters, and the address of its result. -/
inductive Sym where
  | val (w : Word)
  | var (a : Addr)
  | port (p : CoreLang.Port)
  | fn (k : Nat) (params : List Addr) (r : Addr)

/-- The bindings in scope, newest first. A new name shadows an older name. -/
abbrev Scope := List (String × Sym)

def find (sc : Scope) (x : String) : Except String Sym :=
  match sc.lookup x with
  | some s => pure s
  | none => throw s!"'{x}' is not declared before this use"

/-- The address of the word `i` of the array `x`. -/
def elem (sc : Scope) (x : String) (i : CoreLang.Expr) : Except String CoreLang.Expr := do
  let .var a ← find sc x | throw s!"'{x}' is not a variable"
  return fold (.op .add (num (a.setWidth 16)) i)

def expr (sc : Scope) : Expr → Except String CoreLang.Expr
  | .num w => pure (num w)
  | .var x => do
    match ← find sc x with
    | .val w => pure (num w)
    | .var a | .fn _ _ a => pure (.var a)
    | .port _ => throw s!"'{x}' is a port, which a program cannot read"
  | .idx x i => do
    let e ← elem sc x (← expr sc i)
    return match value e with | .ok w => .var (w.setWidth 10) | .error _ => .load e
  | .not e => do return fold (isZero (← expr sc e))
  | .compl e => do return fold (.op .not (.lit 0) (← expr sc e))
  | .bin o a b => do return fold (← o.lower (← expr sc a) (← expr sc b))

/-- The write of `v` to the place `p`. A port is a place, but not a value. -/
def set (sc : Scope) (p : Expr) (v : CoreLang.Expr) : Except String CoreLang.Stmt := do
  match p with
  | .var x =>
    match ← find sc x with
    | .var a => pure (.set a v)
    | .port q => pure (.out q v)
    | _ => throw s!"'{x}' is not a variable"
  | .idx x i => do
    let e ← elem sc x (← expr sc i)
    return match value e with | .ok w => .set (w.setWidth 10) v | .error _ => .store e v
  | _ => throw "the left side of '=' is not a variable"

/-! ## Statements and declarations -/

/-- The ports: names that a program can write but not read. -/
def ports : Scope := [("ctl", .port .ctl), ("mosi", .port .mosi), ("sck", .port .sck)]

/-- A new name must not be the name of a port, because it would shadow the port. -/
def newName (x : String) : Except String Unit :=
  if ports.any (·.1 == x) then throw s!"'{x}' is the name of a port" else pure ()

/-- The lowering monad for statements: the state is the next free RAM address. -/
abbrev M := StateT Nat (Except String)

/-- Allocate `n` words of RAM, and return the address of the first. -/
def alloc (n : Nat) : M Addr := modifyGet fun a => (.ofNat 10 a, a + n)

mutual
/-- A statement, and the scope after it: `var` adds a name. -/
def stmt (sc : Scope) : Stmt → M (CoreLang.Stmt × Scope)
  | .var x e => do newName x; let a ← alloc 1; return (.set a (← expr sc e), (x, .var a) :: sc)
  | .set p e => do return (← set sc p (← expr sc e), sc)
  | .ite c t e => do return (.ite (← expr sc c) (← block sc t) (← block sc e), sc)
  | .for i n b => do
    newName i
    let n ← expr sc n
    let a ← alloc 1
    let b ← block ((i, .var a) :: sc) b
    return (.seq (.set a (.lit 0)) (.rep n (.seq b (.set a (.op .add (.var a) (.lit 1))))), sc)
  | .call f args => do
    let .fn k ps _ ← find sc f | throw s!"'{f}' is not a function before this one"
    unless ps.length == args.length do throw s!"'{f}' needs {ps.length} arguments"
    let sets ← (ps.zip args).mapM fun (p, e) => return CoreLang.Stmt.set p (← expr sc e)
    return (sets.foldr .seq (.call k), sc)
/-- A block. Its local names are not in scope after it. -/
def block (sc : Scope) : List Stmt → M CoreLang.Stmt
  | [] => pure .skip
  | s :: ss => do let (c, sc) ← stmt sc s; return .seq c (← block sc ss)
end

/-- The lowered declarations so far: the scope, the procedures, and the initializers of the global
variables. -/
structure Out where
  sc : Scope
  procs : List CoreLang.Stmt := []
  init : CoreLang.Stmt := .skip

def decl (o : Out) : Decl → M Out
  | .const x e => do newName x; return { o with sc := (x, .val (← value (← expr o.sc e))) :: o.sc }
  | .var x n init => do
    newName x
    let n := (← value (← expr o.sc n)).toNat
    unless init.length ≤ n do throw s!"'{x}' has more start values than words"
    let vals ← (init.mapM (expr o.sc) : Except String _)
    let sc := (x, .var (← alloc n)) :: o.sc
    let sets ← (vals.zipIdx.mapM fun (v, i) => set sc (.idx x (.num i)) v : Except String _)
    return { o with sc, init := sets.foldl .seq o.init }
  | .fn f ps b => do
    newName f
    let mut seen : List String := []
    for p in ps do
      newName p
      if p == f then throw s!"'{p}' is a parameter with the name of its function"
      if seen.contains p then throw s!"'{p}' is a duplicate parameter of '{f}'"
      seen := p :: seen
    let as ← ps.mapM fun _ => alloc 1
    let r ← alloc 1
    let body ← block ((f, .var r) :: ps.zip (as.map .var) ++ o.sc) b
    return { o with sc := (f, .fn o.procs.length as r) :: o.sc, procs := o.procs ++ [body] }

/-- The core language program. `setup` and `loop` are procedures, and the core language calls
them. -/
def lower (P : Program) : Except String CoreLang.Program := do
  let (o, words) ← (P.foldlM decl { sc := ports }).run 0
  if words > 1024 then throw s!"the variables need {words} words, more than the 1024 of the RAM"
  let .fn s [] _ ← find o.sc "setup" | throw "the program has no function 'setup()'"
  let .fn l [key] _ ← find o.sc "loop" | throw "the program has no function 'loop(key)'"
  return { procs := o.procs, setup := .seq o.init (.call s), key, loop := .call l }

end Lang
