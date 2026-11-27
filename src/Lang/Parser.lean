import Lang.Typing
import Lang.Library

/-! # The front end: from the text to a core `Program`

`parse` parses the text of a program into a core `Program`. It removes all syntactic sugar. The core
has no scopes, because each variable is statically allocated. Thus the parameter or the local
variable `x` of the function `f` becomes the program variable `f.x`. `load` also runs the verified
checker `Program.check`. If the checker rejects the program, `load` locates the function and the
smallest statement with the type error.

Before the text of the program, `parse` reads the library of `Lang/Library.lean`, which is source
text in the same language. Thus each program has the functions, the global variables, and the
constants of the library before its own. A redeclaration of one of these names is an error, as in a
single text. The library declares the function `*`, and `a * b` calls it.

## The grammar

The grammar is a PEG (parsing expression grammar). `a | b` is an ordered choice: it tries `a` first,
and it tries `b` only if `a` fails. `{a}` matches `a` as many times as possible, and `[a]` matches
`a` if it can. If an alternative fails, the parser backtracks to the start of the alternative. The
error message comes from the last failure at the farthest token. A note in parentheses at the end of
a line is a side condition that the parser also checks.

```
program   = {NEWLINE decl} EOF
decl      = constDecl | varDecl | funDecl
constDecl = "const" param "=" expr                  (expr is a constant)
varDecl   = "var" param ( "[" expr "]" ["=" "[" expr ";" expr "]"] | ["=" rhs] )
                                                    (the two sizes are equal constants)
funDecl   = "fun" ("*" | NAME) "(" [param {"," param}] ")" ":" type "=" (body | result)
                                                    (body if the type is unit, else result)
param     = NAME ":" type
type      = "u16" | "bool" | "unit"
body      = INDENT stmt {NEWLINE stmt} DEDENT | stmt
result    = INDENT {stmt NEWLINE} expr DEDENT | expr    (the last line is not a stmt)
stmt      = valStmt | varDecl | ifStmt | whileStmt | forStmt | call | store | assign
valStmt   = "val" param "=" rhs
ifStmt    = "if" expr ":" body [otherwise body]
whileStmt = "while" expr ":" body
forStmt   = "for" NAME "<" expr ":" body
store     = NAME "[" expr "]" "=" expr
assign    = NAME "=" rhs
rhs       = call | expr                             (NEWLINE, DEDENT, EOF or "else" follows call)
call      = NAME "(" [expr {"," expr}] ")"
otherwise = [NEWLINE] "else" ":" [NEWLINE]
expr      = conj {"||" conj}
conj      = cmp {"&&" cmp}
cmp       = bor {("==" | "!=" | "<" | "<=" | ">" | ">=") bor}
bor       = band {"|" band}
band      = shift {"&" shift}
shift     = sum {("<<" | ">>") sum}                 (the right side is a constant)
sum       = term {("+" | "-") term}
term      = unary {"*" unary}
unary     = "!" unary | atom
atom      = NUMBER | "true" | "false" | "(" ")" | "(" expr ")"
          | "if" expr ":" expr otherwise expr
          | call | NAME "[" expr "]" | NAME
NAME      = letter {letter | digit | "_"}           (not a keyword)
NUMBER    = digit {digit} | "0x" hexdigit {hexdigit}    (65535 or less)
```

The keywords are `const var val fun if else while for true false u16 bool unit`. The call
`buttons()` returns the input word. A comment starts with `//` and runs to the end of the line.

A call can occur in an expression, but the core has calls only as statements. The calls of a
statement run before the rest of the statement, from left to right, and each inner call runs before
its outer call. The parser implements this order: it hoists each call into a statement before the
current statement. The hoisted call writes its result to a temporary variable of the function, and
the expression reads that variable. If the right side of `=` is a single call, then the call writes
its result directly to the variable. The rule has three special cases:
* `a && b` is `if a: b else: false`, and `a || b` is `if a: true else: b`. The `if` expression
  evaluates only one branch. Thus the calls of a branch run only if the program selects that branch.
* The calls in the condition of `while` run again before each test of the condition.
* The calls in the bound `n` of `for i < n:` run again before each test of `i < n`.

`a * b` is a call of the function `*` with the arguments `a` and `b`. No other syntax calls `*`. If
both operands are constant expressions, then the parser folds the product into a literal. Thus
`(W + 1) * H` can be the size of an array. If an operand reads a variable, then the product is a
call.

The lexer derives the layout tokens from the indentation of each line. Blank lines and comments do
not count. A line with more indentation than the previous line starts with INDENT. Each other line
starts with one DEDENT for each block that it closes, and then NEWLINE. At the end of the text, the
lexer closes each open block with DEDENT, and then it emits EOF. -/

namespace Lang

/-- The keyword of a type. -/
def Ty.name : Ty → String
  | .u16 => "u16" | .bool => "bool" | .unit => "unit"

namespace Parser

/-! ## Tokens and the lexer -/

/-- A token. A `key` is a keyword or a symbol. -/
inductive Tok where
  | name (s : String) | key (s : String) | num (n : Nat)
  | newline | indent | dedent | eof
deriving BEq

/-- The text of a token in the message "expected ...". The parser expects only these tokens. -/
def Tok.text : Tok → String
  | .key s => s!"'{s}'" | .indent => "an indented block" | _ => "the end of the line"

/-- The reserved words: they cannot be names. -/
def keywords : List String :=
  ["const", "var", "val", "fun", "if", "else", "while", "for", "true", "false",
   "u16", "bool", "unit"]

/-- Each two-character symbol comes before its first character. Thus the lexer takes the longest
match. -/
def symbols : List String :=
  ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||",
   "(", ")", "[", "]", ":", ",", ";", "=", "<", ">", "+", "-", "*", "&", "|", "!"]

/-- The value of the digits `ds` in the base `b`. It is `none` if `ds` is empty, or if a character
is not a digit of the base. -/
def digits (b : Nat) (ds : List Char) : Option Nat :=
  if ds.isEmpty then none else ds.foldlM (init := 0) fun v c =>
    ("0123456789abcdef".toList.idxOf? c.toLower).filter (· < b) |>.map (v * b + ·)

/-- The token of an alphanumeric lexeme: a number, a keyword, or a name. -/
def word (w : List Char) : Except String Tok :=
  let s := String.ofList w
  if !(w.head?.any Char.isDigit) then pure (if keywords.contains s then .key s else .name s) else
  match (match w with | '0' :: 'x' :: ds => digits 16 ds | _ => digits 10 w) with
  | some v => if v ≤ 65535 then pure (.num v) else throw s!"the number {s} is larger than 65535"
  | none => throw s!"'{s}' is not a number"

/-- The tokens of one line, without the layout tokens. The lexer ignores the text after `//`. -/
partial def lexLine : List Char → Except String (List Tok)
  | [] | '/' :: '/' :: _ => pure []
  | c :: cs =>
    if c.isWhitespace then lexLine cs
    else if c.isAlphanum then
      let (w, rest) := (c :: cs).span fun c => c.isAlphanum || c == '_'
      return (← word w) :: (← lexLine rest)
    else match symbols.find? (·.toList.isPrefixOf (c :: cs)) with
      | some s => return .key s :: (← lexLine ((c :: cs).drop s.length))
      | none => throw s!"the character '{c}' is not permitted"

/-- The layout tokens before a line with the indentation `col`, and the new indentation stack. The
stack holds the indentation of each open block, innermost first. The result is `none` if `col`
closes a block but does not match the indentation of an outer block. -/
def layout (col : Nat) (st : List Nat) : Option (List Tok × List Nat) :=
  if col > st.headD 0 then some ([.indent], col :: st) else
  let (closed, rest) := st.span (col < ·)
  if rest.head? == some col then some (closed.map (fun _ => .dedent) ++ [.newline], rest) else none

/-- The tokens of the text, each with its line number. A layout token gets the previous line number,
because an error at a layout token is an error at the end of that line. -/
def lex (src : String) : Except String (List (Nat × Tok)) := do
  let lines ← (src.splitOn "\n").zipIdx 1 |>.mapM fun (l, n) => do
    let ts ← (lexLine l.toList).mapError (s!"line {n}: " ++ ·)
    return (n, (l.toList.takeWhile Char.isWhitespace).length, ts)
  go [0] 1 (lines.filter (!·.2.2.isEmpty))
where
  go (st : List Nat) (last : Nat) :
      List (Nat × Nat × List Tok) → Except String (List (Nat × Tok))
    | [] => pure (st.dropLast.map (fun _ => (last, .dedent)) ++ [(last, .eof)])
    | (n, col, ts) :: ls => do
      let some (lay, st) := layout col st
        | throw s!"line {n}: the indentation does not agree with an outer block"
      return lay.map (last, ·) ++ ts.map (n, ·) ++ (← go st n ls)

/-! ## The parser combinators -/

/-- The binding of a name in scope: the expression that reads it, and the kind of the name if it is
read-only. The kind is empty for a writable variable. -/
abbrev Sym := Expr × String

/-- The state of the parser. -/
structure St where
  /-- The tokens that the parser did not consume, each with its line number. -/
  toks : List (Nat × Tok)
  /-- The number of tokens that the parser consumed. -/
  pos : Nat := 0
  /-- The position and the message of the farthest failure. -/
  far : Nat × String := (0, "")
  /-- The prefix of a local name: empty at the top level, `f.` in the function `f`. -/
  fn : String := ""
  /-- The calls that the parser hoisted out of the expressions of the current statement. -/
  pre : List Stmt := []
  /-- The number of temporary variables of the current statement. -/
  tmp : Nat := 0
  /-- The names of the current scope: the global names at the top level, or the local names of
  the function. -/
  scope : List (String × Sym)
  /-- The global names, while the parser is in a function. -/
  outer : List (String × Sym) := []
  /-- The program variables: the ports, the global variables, and the local variables. -/
  vars : List Var
  /-- The functions, in source order. -/
  fns : List Fn := []

/-- A parser. A failure keeps the state, and `p <|> q` runs `q` from the state before `p`. -/
abbrev P := EStateM Unit St

/-- A backtrack restores the whole state, except the farthest failure. -/
instance : EStateM.Backtrackable St St := ⟨id, fun s d => { d with far := s.far }⟩

/-- Fail with the message `msg`. The state keeps the message if no earlier failure is farther. At
the same position, the new message replaces the old message. -/
def fail {α : Type} (msg : String) : P α := do
  let s ← get
  let line := (s.toks.headD (0, .eof)).1
  if s.pos ≥ s.far.1 then set { s with far := (s.pos, s!"line {line}: {msg}") }
  throw ()

/-- The next token. The parser does not consume it. -/
def peek : P Tok := return ((← get).toks.headD (0, .eof)).2

/-- Consume the next token if `f` accepts it. Otherwise fail with "expected `what`". -/
def take {α : Type} (what : String) (f : Tok → Option α) : P α := do
  let s ← get
  if let (_, t) :: ts := s.toks then
    if let some a := f t then
      set { s with toks := ts, pos := s.pos + 1 }
      return a
  fail s!"expected {what}"

/-- Consume the token `t`. `what` describes `t` in the error message. -/
def tok (t : Tok) (what := t.text) : P Unit := take what fun u => if u == t then some () else none
/-- Consume the keyword or the symbol `k`. -/
def key (k : String) : P Unit := tok (.key k)
/-- Consume a name, and return its text. -/
def name : P String := take "a name" fun | .name s => some s | _ => none
/-- Consume a number, and return its value. -/
def number : P Nat := take "a number" fun | .num n => some n | _ => none

/-- Run `p`. If `p` fails at its first token, the message is "expected `what`". -/
def label {α : Type} (p : P α) (what : String) : P α :=
  p <|> do let s ← get; if s.far.1 == s.pos then fail s!"expected {what}" else throw ()

/-- `{p}`. The parser `p` must consume a token when it succeeds. -/
partial def many {α : Type} (p : P α) : P (List α) :=
  (do let a ← p; return a :: (← many p)) <|> pure []

/-- `[p]`. -/
def opt {α : Type} (p : P α) : P (Option α) := (some <$> p) <|> pure none

/-- `p {sep p}`. -/
def sepBy1 {α : Type} (p : P α) (sep : P Unit) : P (List α) := do
  let a ← p; return a :: (← many (sep *> p))

/-- `[p {sep p}]`. -/
def sepBy {α : Type} (p : P α) (sep : P Unit) : P (List α) := sepBy1 p sep <|> pure []

/-- Consume one of the keys of `kvs`, and return its value. -/
def keys {α : Type} (kvs : List (String × α)) : P α :=
  kvs.foldr (fun (k, a) p => (key k *> pure a) <|> p) (throw ())

/-- `p {op p}`, left-associative. `ops` maps each operator to its core form. -/
def chainl (p : P Expr) (ops : List (String × (Expr → Expr → Expr))) : P Expr := do
  let a ← p
  let rest ← many do let f ← keys ops; return (f, ← p)
  return rest.foldl (fun a (f, b) => f a b) a

/-! ## Names and scopes -/

/-- Run `p`. The local names that `p` declares are not in scope after `p`. -/
def inBlock {α : Type} (p : P α) : P α := do
  let l := (← get).scope
  let a ← p
  modify ({ · with scope := l })
  return a

/-- The binding of the name `n`. If a local name and a global name are equal, the local name shadows
the global name. -/
def lookup (n : String) : P Sym := do
  let s ← get
  let some sym := s.scope.lookup n <|> s.outer.lookup n | fail s!"'{n}' is not declared"
  return sym

/-- The program variable that a write to the name `n` changes. -/
def target (n : String) : P Name := do
  match ← lookup n with
  | (.var x, "") => return x
  | (_, what) => fail s!"write to {what} '{n}'"

/-- The program variable of the array `n`. A constant is not an array. -/
def array (n : String) : P Name := do
  let (.var x, _) ← lookup n | fail s!"'{n}' is a constant, not an array"
  return x

/-- Bind the name `n` in the current scope. A scope can declare a name only once. -/
def bind (n : String) (sym : Sym) : P Unit := do
  let s ← get
  if (s.scope.lookup n).isSome then fail s!"'{n}' is already declared"
  set { s with scope := (n, sym) :: s.scope }

/-- Add the program variable `x`. Two disjoint blocks can declare the same local name. Then they
share the variable, and it must have the same type and size. -/
def newVar (x : Name) (τ : Ty) (k : Nat) : P Unit := do
  let s ← get
  match s.vars.find? (·.name == x) with
  | none => set { s with vars := s.vars ++ [Var.mk x τ k] }
  | some v =>
    unless v.ty == τ && v.size == k do fail s!"'{x}' has a different type in an earlier block"

/-- Declare the name `n` with `k` words of the type `τ`, and return its program variable. `what` is
empty if the variable is writable. -/
def declare (n : String) (τ : Ty) (k : Nat) (what : String) : P Name := do
  let x := (← get).fn ++ n
  bind n (.var x, what); newVar x τ k; return x

/-- A hidden variable that only the parser creates. Its name, after the prefix of a local name,
starts with `_`, and a name in the source text cannot start with `_`. -/
def hidden (x : Name) (τ : Ty) : P Name := do newVar x τ 1; return x

/-! ## Sugar -/

/-- The word `k` as a literal. -/
def u (k : Nat) : Expr := .lit (.u16 (BitVec.ofNat 16 k))

/-- The sequential composition of the statements, without `skip`. -/
def seqs : List Stmt → Stmt
  | [] => .skip
  | .skip :: ss => seqs ss
  | s :: ss => match seqs ss with | .skip => s | t => .seq s t

/-- `for x < n: s`. The loop evaluates `n` again before each iteration. -/
def loop (x : Name) (n : Expr) (s : Stmt) : Stmt :=
  .seq (.set x (u 0)) (.while (.op2 .lt (.var x) n) (.seq s (.set x (.op2 .add (.var x) (u 1)))))

/-- The statement writes the zero of `τ`. A global variable does not need this initializer, because
each word is initially zero. -/
def zeroes (τ : Ty) : Stmt → Bool
  | .set _ (.lit v) | .setIdx _ _ (.lit v) => v == τ.zero
  | _ => false

/-- The value of `e`, if `e` is a constant expression of the type `τ`. The checker with an empty
context accepts only an expression of literals and constants with the type `τ`. -/
def constValue (τ : Ty) (e : Expr) : Option Val :=
  match e.check (fun _ => none) τ, e.eval (fun _ => none) (fun _ _ => .unit) with
  | true, .ok v => some v
  | _, _ => none

/-- The value of the constant expression that `p` parses. -/
def constant (τ : Ty) (p : P Expr) : P Val := do
  let some v := constValue τ (← p) | fail s!"expected a constant of the type {τ.name}"
  return v

/-- The number that the constant expression of `p` gives: an array size or a shift count. -/
def count (p : P Expr) : P Nat := do
  let .u16 w ← constant .u16 p | throw ()
  return w.toNat

/-- The ':' after the condition of the keyword `k`. -/
def colon (k : String) : P Unit := tok (.key ":") s!"':' after the condition of '{k}'"

/-- Succeed if the next token ends a statement. The parser does not consume the token. The failure
has no message, because the parser then parses the call as part of an expression. -/
def callEnd : P Unit := do
  unless [.newline, .dedent, .eof, .key "else"].contains (← peek) do throw ()

/-! ## Calls in expressions

The core has calls only as statements. Thus the parser hoists each call out of its expression into
the list `pre`. There, the call writes its result to a temporary variable, and the expression reads
that variable. The statements of `pre` run before the current statement. -/

/-- Run `p`, and return the calls that `p` hoists. The calls that the parser hoisted before `p` stay
in `pre`. -/
def moved {α : Type} (p : P α) : P (List Stmt × α) := do
  let l := (← get).pre
  modify ({ · with pre := [] })
  let a ← p
  let s ← get; set { s with pre := l }; return (s.pre, a)

/-- Hoist the call `s` into `pre`, and return the expression that reads its result. The temporary
variable is local to the function. Thus a call cannot overwrite a temporary variable of its caller.
The name contains the type, because two statements can give the same number to two types. -/
def move (τ : Ty) (s : Name → Stmt) : P Expr := do
  let st ← get
  let r ← hidden s!"{st.fn}_{st.tmp}{τ.name}" τ
  modify fun st => { st with pre := st.pre ++ [s r], tmp := st.tmp + 1 }
  return .var r

/-- The statement of `p`, after the calls that `p` hoists. Each statement numbers its temporary
variables from 0. Thus the statements share them. This is correct, because a temporary variable is
dead after its statement, and the body of `if` or of a loop runs after the test. -/
def flush (p : P Stmt) : P Stmt := do
  modify ({ · with tmp := 0 })
  let (pre, s) ← moved p; return seqs (pre ++ [s])

/-- `if c: t else: e`, where each branch comes with the calls that it hoisted. The core evaluates
only one branch. Thus the calls of a branch must run only if the program selects that branch. If a
branch has calls, then a hoisted `if` statement runs the calls and writes the value of the branch to
a temporary variable. `Expr.check` determines the type of that variable. `k` names the operator. -/
def cond (k : String) (c : Expr) : List Stmt × Expr → List Stmt × Expr → P Expr
  | ([], t), ([], e) => return .ite c t e
  | (pt, t), (pe, e) => do
    let Γ := (⟨(← get).vars, [], .skip⟩ : Program).ctx
    let some τ := [Ty.u16, .bool, .unit].find? (fun τ => t.check Γ τ && e.check Γ τ)
      | fail s!"the two branches of '{k}' have different types"
    move τ fun r => .ite c (seqs (pt ++ [.set r t])) (seqs (pe ++ [.set r e]))

/-- `a * b` is a call of the function `*` of the library. The product of two constant expressions
folds into a literal. Thus a product of two constants is a constant. -/
def times (a b : Expr) : P Expr :=
  match constValue .u16 a, constValue .u16 b with
  | some (.u16 x), some (.u16 y) => return .lit (.u16 (x * y))
  | _, _ => move .u16 (.call · "*" [a, b])

/-! ## The grammar rules -/

/-- A line break can come before and after `else:`. -/
def otherwise : P Unit := do
  _ ← opt (tok .newline); key "else"; key ":"; _ ← opt (tok .newline)

/-- The type of a scalar, or of a word of an array. -/
def type : P Ty := label (keys ([Ty.u16, .bool, .unit].map fun τ => (τ.name, τ))) "a type"

/-- A name and its type. -/
def param : P (String × Ty) := do let n ← name; key ":"; return (n, ← type)

mutual
/-- An expression. The rules from `expr` to `unary` give the precedence levels, from `||` to `!`.
`a || b` is `if a: true else: b`. Thus `||` short-circuits: the program evaluates `b` only if `a` is
false. -/
partial def expr : P Expr := do
  let a ← conj; (← many (key "||" *> moved conj)).foldlM (cond "||" · ([], .lit (.bool true)) ·) a
/-- `a && b` is `if a: b else: false`. Thus `&&` short-circuits: the program evaluates `b` only if
`a` is true. -/
partial def conj : P Expr := do
  let a ← cmp; (← many (key "&&" *> moved cmp)).foldlM (cond "&&" · · ([], .lit (.bool false))) a
/-- The core has only `==` and `<`. The other comparisons use `!`, or swap the operands. -/
partial def cmp : P Expr := chainl bor
  [("==", .op2 .eq), ("!=", fun a b => .op1 .not (.op2 .eq a b)), ("<", .op2 .lt),
   ("<=", fun a b => .op1 .not (.op2 .lt b a)), (">", fun a b => .op2 .lt b a),
   (">=", fun a b => .op1 .not (.op2 .lt a b))]
/-- `a | b`: the bitwise OR of two words. -/
partial def bor : P Expr := chainl band [("|", .op2 .or)]
/-- `a & b`: the bitwise AND of two words. -/
partial def band : P Expr := chainl shift [("&", .op2 .and)]
/-- `a << k` and `a >> k` shift `a` left and right by `k` bits. `>>` is a logical shift: it fills
the top `k` bits with 0. The core operation contains `k`, thus `k` must be a constant. -/
partial def shift : P Expr := do
  let a ← sum
  let os ← many (keys [("<<", Op1.shl), (">>", .shr)] <*> count sum)
  return os.foldl (fun a o => .op1 o a) a
/-- `a + b` and `a - b` on words, modulo 2^16. -/
partial def sum : P Expr := chainl term [("+", .op2 .add), ("-", .op2 .sub)]
/-- `a * b` on words, modulo 2^16. -/
partial def term : P Expr := do let a ← unary; (← many (key "*" *> unary)).foldlM times a
/-- `!a`: Boolean negation. -/
partial def unary : P Expr := (key "!" *> (.op1 .not <$> unary)) <|> atom
/-- A literal, a constant, a variable, a word of an array, a call, an `if` expression, or an
expression in parentheses. The parser hoists a call into `pre`, and the atom reads its result. -/
partial def atom : P Expr := label (
  (u <$> number) <|> ((.lit ∘ .bool) <$> keys [("true", true), ("false", false)]) <|>
  (key "(" *> key ")" *> pure (.lit .unit)) <|> (key "(" *> expr <* key ")") <|>
  (do key "if"; let c ← expr; colon "if"; let t ← moved expr; otherwise
      cond "if" c t (← moved expr)) <|>
  (do let (τ, s) ← call; move τ s) <|>
  (do let a ← name; key "["; let i ← expr; key "]"; return .idx (← array a) i) <|>
  ((·.1) <$> (name >>= lookup)))
  "an expression"

/-- The body of `if`, `while`, `for`, or of a function with the type unit. The local names of a
body are not in scope after it. -/
partial def body : P Stmt := inBlock <| label
  ((seqs <$> (tok .indent *> sepBy1 stmt (tok .newline) <* tok .dedent)) <|> stmt)
  "a statement or an indented block"
/-- The body of a function with a result: statements, and then the result expression on the last
line. A statement on the last line is an error with its own message. -/
partial def result : P (Stmt × Expr) :=
  (do tok .indent; let ss ← many (stmt <* tok .newline)
      let e ← (stmt *> fail "the last line of the function must give its result") <|> expr
      tok .dedent; return (seqs ss, e))
  <|> ((.skip, ·) <$> expr)
/-- A statement, after the calls that it hoists. A call without a target variable writes its result
to a hidden variable, one for each type. -/
partial def stmt : P Stmt := label (flush (valStmt <|> varDecl <|> ifStmt <|> whileStmt <|>
  forStmt <|> (do let (τ, s) ← call; return s (← hidden ("_" ++ τ.name) τ)) <|> store <|> assign))
  "a statement"
/-- An immutable local variable: the program cannot write it after its initializer. -/
partial def valStmt : P Stmt := do
  key "val"; let (n, τ) ← param; key "="; let r ← rhs
  return r (← declare n τ 1 "immutable variable")
/-- A global or a local variable, and the statement that writes its initial value. A loop
initializes an array. A global variable does not need an initializer that writes zero. A local
variable needs it, because the variable keeps its value from the previous call. -/
partial def varDecl : P Stmt := do
  key "var"; let (n, τ) ← param
  let (k, init) : Option Nat × Option (Name → Stmt) ← (do
      key "["; let k ← count expr; key "]"
      let e ← opt do
        key "="; key "["; let e ← expr; key ";"
        unless (← count expr) == k do fail s!"the start value must have {k} words"
        key "]"; return e
      return (some k, e.map fun e a => .setIdx a (.var "_") e))
    <|> do return (none, ← opt (key "=" *> rhs))
  let x ← declare n τ (k.getD 1) ""
  let some s := init.map (· x) | return .skip
  if (← get).fn == "" && zeroes τ s then return .skip
  let some k := k | return s
  return loop (← hidden "_" .u16) (u k) s
/-- Without `else`, the second branch is `skip`. -/
partial def ifStmt : P Stmt := do
  key "if"; let c ← expr; colon "if"; let t ← body
  return .ite c t ((← opt (otherwise *> body)).getD .skip)
/-- The loop tests the condition before each iteration. Thus the calls `pre` of the condition run
before the loop and at the end of each iteration: `pre; while c: (s; pre)`. -/
partial def whileStmt : P Stmt := do
  key "while"; let (pre, c) ← moved expr; colon "while"
  return seqs (pre ++ [.while c (seqs ((← body) :: pre))])
/-- `for i < n: s` desugars to `i = 0`, and then `while i < n:` with `s` and `i = i + 1`. The calls
`pre` of `n` run as in `while`. They cannot read `i`, thus they can run before `i = 0` and
`i = i + 1`. The body cannot write `i`, and `i` is not in scope after the loop. -/
partial def forStmt : P Stmt := inBlock do
  key "for"; let i ← name; key "<"; let (pre, n) ← moved expr; colon "for"
  let x ← declare i .u16 1 "loop variable"
  return seqs (pre ++ [loop x n (seqs ((← body) :: pre))])
/-- A write to a word of an array. -/
partial def store : P Stmt := do
  let a ← name; key "["; let i ← expr; key "]"; key "="; let x ← target a
  return .setIdx x i (← expr)
/-- A write to a scalar. -/
partial def assign : P Stmt := do
  let x ← name; key "="; let x ← target x; return (← rhs) x
/-- The statement that writes the right side to a variable. The caller supplies the variable later,
because a new `val` or `var` comes into scope after its initializer. If the right side is a single
call, then the call writes its result directly to the variable. -/
partial def rhs : P (Name → Stmt) :=
  ((·.2) <$> (call <* callEnd)) <|> ((fun e x => .set x e) <$> expr)
/-- The result type, and the statement that writes the result to a variable. `buttons()` returns the
input word. -/
partial def call : P (Ty × (Name → Stmt)) := do
  let f ← name; key "("; let args ← sepBy expr (key ","); key ")"
  if f == "buttons" && args.isEmpty then return (.u16, .input)
  let some fn := (← get).fns.find? (·.name == f)
    | fail s!"'{f}' is not a function above this line"
  return (fn.ret, fun x => .call x f args)
end

/-- A constant. The expression can use only literals and other constants. -/
def constDecl : P Stmt := do
  key "const"; let (n, τ) ← param; key "="; let v ← constant τ expr
  bind n (.lit v, "constant"); return .skip

/-- A function. The parameters and the local names are not in scope after the function. A function
cannot call itself, because its name comes into scope after its body. The hoisted calls of the
result run at the end of the body. -/
def funDecl : P Stmt := do
  key "fun"; let f ← (key "*" *> pure "*") <|> name
  let s ← get
  if s.fns.any (·.name == f) then fail s!"the function '{f}' is already declared"
  set { s with fn := f ++ ".", scope := [], outer := s.scope }
  key "("; let ps ← sepBy param (key ","); key ")"; key ":"; let τ ← type; key "="
  let xs ← ps.mapM fun (n, σ) => declare n σ 1 "parameter"
  if f == "main" && (ps.length, τ) != (0, .unit) then
    fail "'main' must have no parameters and the type unit"
  let (pre, b, r) ← moved (if τ == .unit then (·, .lit .unit) <$> body else result)
  modify fun s => { s with fn := "", scope := s.outer, outer := [],
                           fns := s.fns ++ [⟨f, xs, seqs (b :: pre), r, τ⟩] }
  return .skip

/-- A declaration. It returns the statement that initializes a global variable, or `skip`. -/
def decl : P Stmt := label (flush (constDecl <|> varDecl <|> funDecl)) "a declaration"

/-- The initializers of the global variables run first in `main`, in declaration order. The body of
`main` is `Program.main`, and `main` is not in `Program.fns`. -/
def program : P Program := do
  let inits ← many (tok .newline *> decl)
  let some m := (← get).fns.find? (·.name == "main") | fail "the program has no function 'main'"
  tok .eof
  let s ← get
  return ⟨s.vars, s.fns.filter (·.name != "main"), seqs (inits ++ [m.body])⟩

/-- The port variables. Each program has them, as the first variables. -/
def ports : List Name := ["ctl", "mosi", "sck"]

end Parser

open Parser in
/-- The core program of the text `src`, or the first error with its line number. The parser reads
the library `lib` first. The tokens keep their line numbers, thus an error in `src` has its line
number in `src`. The tokens of the library have no EOF token. -/
def parse (src : String) (lib : String := library 320 240 boardTurns) : Except String Program := do
  let toks := (← lex lib).dropLast ++ (← lex src)
  match program.run { toks, scope := ports.map (fun x => (x, (.var x, ""))),
                      vars := ports.map (⟨·, .u16, 1⟩) } with
  | .ok p _ => pure p
  | .error _ s => throw s.far.2

/-! ## The location of a type error -/

/-- The source symbol of the operator. -/
def Op2.text : Op2 → String
  | .add => "+" | .sub => "-" | .and => "&" | .or => "|" | .eq => "==" | .lt => "<"

/-- A short text of `e` in the source syntax. -/
def Expr.text : Expr → String
  | .lit (.u16 w) => toString w.toNat
  | .lit (.bool b) => toString b
  | .lit .unit => "()"
  | .var x => x
  | .idx x i => s!"{x}[{i.text}]"
  | .op1 .not e => s!"!{e.text}"
  | .op1 (.shl k) e => s!"({e.text} << {k})"
  | .op1 (.shr k) e => s!"({e.text} >> {k})"
  | .op2 o a b => s!"({a.text} {o.text} {b.text})"
  | .ite c t e => s!"(if {c.text}: {t.text} else: {e.text})"

/-- A short text of `s`. The text of an `if` or a `while` omits the body. -/
def Stmt.text : Stmt → String
  | .set x e => s!"{x} = {e.text}"
  | .setIdx x i e => s!"{x}[{i.text}] = {e.text}"
  | .ite c _ _ => s!"if {c.text}: ..."
  | .while c _ => s!"while {c.text}: ..."
  | .call x f args => s!"{x} = {f}({", ".intercalate (args.map Expr.text)})"
  | .input x => s!"{x} = buttons()"
  | _ => "..."

/-- The smallest substatement of `s` that `Stmt.check` rejects. An `if` or a `while` is the smallest
substatement if its body is well typed but its condition is not. -/
def blame (Γ : Ctx) (F : List Fn) (s : Stmt) : Option Stmt :=
  if s.check Γ F then none else match s with
  | .seq a b => blame Γ F a <|> blame Γ F b
  | .ite _ a b => blame Γ F a <|> blame Γ F b <|> some s
  | .while _ a => blame Γ F a <|> some s
  | _ => some s

/-- The function and the statement of the first type error. The checker lets each function call the
functions before it, and `main` call all functions. -/
def typeError (P : Program) : String :=
  let inFn := P.fns.zipIdx.findSome? fun (fn, i) =>
    ((blame P.ctx (P.fns.take i) fn.body).map Stmt.text <|>
      if fn.result.check P.ctx fn.ret then none else some s!"the result {fn.result.text}")
    |>.map (fn.name, ·)
  match inFn <|> (blame P.ctx P.fns P.main).map (("main", ·.text)) with
  | some (f, s) => s!"type error in '{f}': {s}"
  | none => "type error"

/-- `parse`, and then the verified checker `Program.check`. -/
def load (src : String) (lib : String := library 320 240 boardTurns) : Except String Program := do
  let P ← parse src lib
  if P.check then return P else throw (typeError P)

end Lang
