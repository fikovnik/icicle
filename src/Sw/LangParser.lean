import Sw.Lang

/-! # The parser of the language

`Lang.parse` parses the text of a program into a `Lang.Program`. The parser handles only the syntax:
`Lang.lower` resolves the names. Before the program, `parse` reads the text of the library. Thus
each program has the names of the library before its own.

## The grammar

The grammar is a PEG (parsing expression grammar). `a | b` is an ordered choice: it tries `a` first,
and it tries `b` only if `a` fails. `{a}` matches `a` as many times as possible, and `[a]` matches
`a` if it can. If an alternative fails, the parser backtracks to the start of the alternative. The
error message comes from the last failure at the farthest token.

```
program  = {NEWLINE decl} EOF
decl     = "const" NAME "=" expr
         | "var" NAME ["[" expr "]"] ["=" ("[" expr {"," expr} "]" | expr)]
         | "fun" NAME "(" [NAME {"," NAME}] ")" ":" INDENT {stmt sep} (stmt | "return" expr) DEDENT
block    = INDENT stmt {sep stmt} DEDENT | stmt
sep      = NEWLINE | ";"
stmt     = "var" NAME "=" rhs | "if" expr ":" block [[NEWLINE] "else" ":" block]
         | "for" NAME "<" expr ":" block | "skip" | call | place "=" rhs
rhs      = call | expr
call     = NAME "(" [expr {"," expr}] ")"
place    = NAME ["[" expr "]"]
expr     = and {"||" and}
and      = cmp {"&&" cmp}
cmp      = or {("==" | "!=" | "<" | "<=" | ">" | ">=") or}
or       = band {"|" band}
band     = shift {"&" shift}
shift    = sum {("<<" | ">>") sum}
sum      = term {("+" | "-") term}
term     = unary {"*" unary}
unary    = "!" unary | "~" unary | NUMBER | "(" expr ")" | place
NAME     = letter {letter | digit | "_"}                (not a keyword)
NUMBER   = digit {digit} | "0x" hexdigit {hexdigit}     (65535 or less)
```

A call is a statement, not an expression. `x = f(a)` is the call `f(a)`, and then `x = f`: after the
declaration of `f`, the value `f` is the result of its last call. `return e` in `f` is `f = e`. The
keywords are `const var fun return if else for skip`. A comment starts with `//` and runs to the end
of the line.

The lexer derives the layout tokens from the indentation of each line. Blank lines and comments do
not count. A line with more indentation than the previous line starts with INDENT. Each other line
starts with one DEDENT for each block that it closes, and then NEWLINE. At the end of the text, the
lexer closes each open block with DEDENT, and then it emits EOF. -/

namespace Lang.Parser

/-! ## Tokens and the lexer -/

/-- A token. A `key` is a keyword or a symbol. -/
inductive Tok where
  | name (s : String) | key (s : String) | num (n : Nat)
  | newline | indent | dedent | eof
deriving BEq

/-- The text of a token in the message "expected ...". The parser expects only these tokens. -/
def Tok.text : Tok → String
  | .key s => s!"'{s}'" | .indent => "an indented block" | _ => "the end of the line"

def keywords : List String := ["const", "var", "fun", "return", "if", "else", "for", "skip"]

/-- Each two-character symbol comes before its first character. Thus the lexer takes the longest
match. -/
def symbols : List String :=
  ["<<", ">>", "<=", ">=", "==", "!=", "&&", "||",
   "(", ")", "[", "]", ":", ",", ";", "=", "<", ">", "+", "-", "*", "&", "|", "!", "~"]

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

/-- The parser state: the tokens that it did not consume, each with its line number, the number of
tokens that it consumed, and the position and the message of the farthest failure. -/
structure St where
  toks : List (Nat × Tok)
  pos : Nat := 0
  far : Nat × String := (0, "")

/-- A parser. A failure keeps the state, and `p <|> q` runs `q` from the state before `p`. -/
abbrev P := EStateM Unit St

/-- A backtrack restores the whole state, except the farthest failure. The priority is high, because
otherwise instance synthesis can select the fallback instance of Lean core, which does not restore
the state. -/
instance (priority := high) : EStateM.Backtrackable St St :=
  ⟨id, fun s d => { d with far := s.far }⟩

/-- Fail with the message `msg`. The state keeps the message if no earlier failure is farther. At
the same position, the new message replaces the old message. -/
def fail {α : Type} (msg : String) : P α := do
  let s ← get
  let line := (s.toks.headD (0, .eof)).1
  if s.pos ≥ s.far.1 then MonadState.set { s with far := (s.pos, s!"line {line}: {msg}") }
  throw ()

/-- Consume the next token if `f` accepts it. Otherwise fail with "expected `what`". -/
def take {α : Type} (what : String) (f : Tok → Option α) : P α := do
  let s ← get
  if let (_, t) :: ts := s.toks then
    if let some a := f t then
      MonadState.set { s with toks := ts, pos := s.pos + 1 }
      return a
  fail s!"expected {what}"

/-- Consume the token `t`. -/
def tok (t : Tok) : P Unit := take t.text fun u => if u == t then some () else none
/-- Consume the keyword or the symbol `k`. -/
def key (k : String) : P Unit := tok (.key k)
def name : P String := take "a name" fun | .name s => some s | _ => none
def number : P Nat := take "a number" fun | .num n => some n | _ => none

/-- Run `p`. If `p` fails at its first token, the message is "expected `what`". -/
def label {α : Type} (p : P α) (what : String) : P α :=
  p <|> do let s ← get; if s.far.1 == s.pos then fail s!"expected {what}" else throw ()

/-- `{p}`. The parser `p` must consume a token when it succeeds. -/
partial def many {α : Type} (p : P α) : P (List α) :=
  (do let a ← p; return a :: (← many p)) <|> pure []

def opt {α : Type} (p : P α) : P (Option α) := (some <$> p) <|> pure none

/-- `p {sep p}`. -/
def sepBy1 {α : Type} (p : P α) (sep : P Unit) : P (List α) := do
  let a ← p; return a :: (← many (sep *> p))

/-- `[p {"," p}]` in parentheses. -/
def args {α : Type} (p : P α) : P (List α) :=
  key "(" *> (sepBy1 p (key ",") <|> pure []) <* key ")"

/-- Consume one of the keys of `kvs`, and return its value. -/
def keys {α : Type} (kvs : List (String × α)) : P α :=
  kvs.foldr (fun (k, a) p => (key k *> pure a) <|> p) (throw ())

/-- `p {op p}`, left-associative. -/
def chainl (p : P Expr) (ops : List (String × Op)) : P Expr := do
  let a ← p
  let rest ← many do let o ← keys ops; return (o, ← p)
  return rest.foldl (fun a (o, b) => .bin o a b) a

/-! ## The grammar rules -/

/-- The binary operators, from the lowest precedence to the highest. -/
def levels : List (List (String × Op)) :=
  [[("||", .lor)], [("&&", .land)],
   [("==", .eq), ("!=", .ne), ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge)],
   [("|", .or)], [("&", .and)], [("<<", .shl), (">>", .shr)], [("+", .add), ("-", .sub)],
   [("*", .mul)]]

/-- A statement separator. -/
def sep : P Unit := tok .newline <|> key ";"

mutual
/-- An expression: one `chainl` for each precedence level of `levels`, around `unary`. -/
partial def expr : P Expr := levels.foldr (fun ops p => chainl p ops) unary
partial def unary : P Expr := label (
  (key "!" *> .not <$> unary) <|> (key "~" *> .compl <$> unary) <|>
  ((.num ∘ .ofNat 16) <$> number) <|> (key "(" *> expr <* key ")") <|> place) "an expression"
/-- A variable, or a word of an array. -/
partial def place : P Expr := do
  let x ← name
  return (← opt (key "[" *> expr <* key "]")).elim (.var x) (.idx x)
end

/-- A call, without the read of its result. -/
def call : P (String × List Expr) := do let f ← name; return (f, ← args expr)

/-- The statements that write the right side of `=` with `put`. A call comes before the write of
its result. -/
def rhs (put : Expr → Stmt) : P (List Stmt) :=
  (do let (f, as) ← call; return [.call f as, put (.var f)]) <|> (do return [put (← expr)])

mutual
/-- A statement. A call with a result becomes two statements. -/
partial def stmt : P (List Stmt) := label (
  (do key "var"; let x ← name; key "="; rhs (.var x)) <|>
  (do key "if"; let c ← expr; key ":"; let t ← block
      let e ← opt (opt (tok .newline) *> key "else" *> key ":" *> block)
      return [.ite c t (e.getD [])]) <|>
  (do key "for"; let i ← name; key "<"; let n ← expr; key ":"
      return [.for i n (← block)]) <|>
  (key "skip" *> pure []) <|>
  (do let (f, as) ← call; return [.call f as]) <|>
  (do let p ← place; key "="; rhs (.set p)))
  "a statement"
/-- An indented block, or one statement on the line of its `:`. -/
partial def block : P (List Stmt) := label
  ((List.flatten <$> (tok .indent *> sepBy1 stmt sep <* tok .dedent)) <|> stmt)
  "a statement or an indented block"
end

/-- A function. Its body is an indented block. The last line can be `return e`. -/
def fn : P Decl := do
  key "fun"; let f ← name; let ps ← args name; key ":"; tok .indent
  let ss ← many (stmt <* sep)
  let s ← (do key "return"; return [.set (.var f) (← expr)]) <|> stmt
  tok .dedent; return .fn f ps (ss.flatten ++ s)

def decl : P Decl := label (
  (do key "const"; let x ← name; key "="; return .const x (← expr)) <|>
  (do key "var"; let x ← name; let n ← opt (key "[" *> expr <* key "]")
      let init ← opt (key "=" *>
        ((key "[" *> sepBy1 expr (key ",") <* key "]") <|> ((fun e => [e]) <$> expr)))
      return .var x (n.getD (.num 1)) (init.getD [])) <|>
  fn) "a declaration"

end Lang.Parser

open Lang.Parser in
/-- The program of the text `src`, or the first syntax error with its line number. The parser
reads the library `lib` first. The tokens of the library have no EOF token. -/
def Lang.parse (lib src : String) : Except String Lang.Program := do
  let toks := (← lex lib).dropLast ++ (← lex src)
  match (many (tok .newline *> Parser.decl) <* tok .eof).run { toks } with
  | .ok p _ => pure p
  | .error _ s => throw s.far.2
