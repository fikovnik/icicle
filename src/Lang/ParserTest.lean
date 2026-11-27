import Lang.Parser

/-! Tests of the front end. Each `#guard` and each `#guard_msgs` fails the build if it is false. -/

namespace Lang.ParserTest
open Isa (Word)

/-- The store when the work list is empty. It is `none` for a trap, a type error, or no termination
within `fuel` steps. Each step reads the input word `inp`. -/
def toEnd (P : Program) (inp : Word) : Nat → Config → Option Store
  | 0, _ => none
  | _, ([], σ) => some σ
  | n + 1, c => match step P inp c with | .ok c => toEnd P inp n c | _ => none

/-- `load`, and then a run until the work list is empty. It is `none` if `load` fails. -/
def finish (src : String) (inp : Word) : Option Store :=
  match load src with | .ok P => toEnd P inp 100000 P.init | .error _ => none

/-- The error message of `load`, or "ok". -/
def err (src : String) : String := match load src with | .ok _ => "ok" | .error e => e

/-! ## 1. The snake

The snake starts at the cell 290 and goes to the right. It moves 9 times, through 291 to 299. Then
`next` returns 300, which is not less than `CELLS`, and the loop stops. -/

def snake : String := "const CELLS : u16 = 300

var head : u16                  // the place of the head in the ring
var body : u16[256]             // the ring of the cells of the snake
var used : bool[CELLS] = [false; CELLS]
var dir  : u16 = 1
var over : bool

fun next (c: u16, d: u16) : u16 =
  if d == 0: c - 20 else:
  if d == 1: c + 1  else:
  if d == 2: c + 20 else: c - 1

fun main() : unit =
  body[0] = 290
  used[290] = true
  while !over:
    val c: u16 = next(body[head], dir)
    if c < CELLS:
      if used[c]: over = true
      else:
        head = (head + 1) & 255
        body[head] = c
        used[c] = true
    else:
      over = true
"

#guard err snake == "ok"
#guard match finish snake 0 with
  | some σ => σ "head" 0 == .u16 9 && σ "over" 0 == .bool true && σ "used" 299 == .bool true &&
      σ "main.c" 0 == .u16 300
  | none => false

/-! ## 2. The other features

The final values, calculated by hand, with the input word 0x25:
* The initial values: `sent` is `[0x5A, 0x5A, 0x5A, 0x5A]` and `count` is 7.
* `btn` is the input word 0x25 = 37.
* `MASK` is 0xFF - 0x0F = 0xF0. Thus the first loop sends `0x5A & 0xF0` = 0x50 four times.
* Each `put` writes 1 and then 0 to `sck`, thus `sck` is 0 at the end.
* In the last `put`, the last write to `mosi` is 0x50 << 7 = 0x2800, and `put.x` is
  0x50 << 8 = 0x5000. `put.i` is 8.
* The second loop of `main` reuses the variable `main.i`. It writes `pick(i, 3 - i)`:
  `pick(0, 3)` = 3, `pick(1, 2)` = 2, `pick(2, 1)` = 2, `pick(3, 0)` = 3. `main.i` is 4, and
  `main.p` is 3.
* `count >= 7 || count <= 0` is true, and 37 > 0x10, thus `flags` is 1 | 2 = 3. -/

def features : String := "const N : u16 = 4
const MASK : u16 = 0xFF - 0x0F
const LAST : u16 = N - 1

var sent : u16[N] = [0x5A; N]
var count : u16 = 7
var flags : u16
var btn : u16

fun put(b: u16) : unit =
  var x : u16 = b
  for i < 8:
    mosi = x
    sck = 1
    sck = 0
    x = x << 1

fun pick(a: u16, b: u16) : u16 = if a > b && a != 0: a else: b

fun main() : unit =
  btn = buttons()
  for i < N:
    put(sent[i] & MASK)
  for i < N:
    val p : u16 = pick(i, LAST - i)
    sent[i] = p
  if count >= 7 || count <= 0: flags = flags | 1
  if btn > 0x10: flags = flags | 2
"

#guard err features == "ok"
#guard match finish features 0x25 with
  | some σ => σ "btn" 0 == .u16 37 && σ "sck" 0 == .u16 0 &&
      σ "mosi" 0 == .u16 0x2800 && σ "put.x" 0 == .u16 0x5000 && σ "put.i" 0 == .u16 8 &&
      [0, 1, 2, 3].map (σ "sent") == [.u16 3, .u16 2, .u16 2, .u16 3] &&
      σ "main.i" 0 == .u16 4 && σ "main.p" 0 == .u16 3 && σ "count" 0 == .u16 7 &&
      σ "flags" 0 == .u16 3
  | none => false

/-! ### Calls in expressions

`f` writes its argument to the next word of `log`. Thus `log` records the order of the calls:
* `a[1] = f(10)`: `log[0]` is 10, and `a[1]` is 11.
* `r = f(f(20))`: the inner call runs first. `log[1]` is 20, `log[2]` is 21, and `r` is 22.
* `s = g(f(30), f(1)) + f(2)`: the calls run from left to right, and `g` runs after its
  arguments. `log[3..5]` is 30, 1, 2, and `s` is (31 - 2) + 3 = 32.
* `put(f(f(40)))`: `log[6..7]` is 40, 41, and `mosi` is 42.
* `a[f(1)] = 7`: `log[8]` is 1, and `a[2]` is 7. `n` is 9. -/

def calls : String := "var a : u16[4]
var log : u16[9]
var n : u16
var r : u16
var s : u16

fun f(x: u16) : u16 =
  log[n] = x
  n = n + 1
  x + 1

fun g(x: u16, y: u16) : u16 = x - y
fun put(x: u16) : unit = mosi = x

fun main() : unit =
  a[1] = f(10)
  r = f(f(20))
  s = g(f(30), f(1)) + f(2)
  put(f(f(40)))
  a[f(1)] = 7
"

#guard match finish calls 0 with
  | some σ => [0, 1, 2, 3].map (σ "a") == [.u16 0, .u16 11, .u16 7, .u16 0] &&
      (List.range 9).map (σ "log") == [10, 20, 21, 30, 1, 2, 40, 41, 1].map (.u16 ·) &&
      σ "n" 0 == .u16 9 && σ "r" 0 == .u16 22 && σ "s" 0 == .u16 32 && σ "mosi" 0 == .u16 42
  | none => false

-- The result of a function: `h(5)` is `f(5) + 1` = 7. In `k(5)`, `y` is 6, and the result is
-- `f(6) + h(6)` = 7 + 8 = 15.
#guard match finish "fun f(x: u16) : u16 = x + 1
fun h(x: u16) : u16 = f(x) + 1
fun k(x: u16) : u16 =
  val y : u16 = f(x)
  f(y) + h(y)
var r : u16
var s : u16
fun main() : unit =
  r = h(5)
  s = k(5)" 0 with
  | some σ => σ "r" 0 == .u16 7 && σ "s" 0 == .u16 15
  | none => false

-- The initial values of global variables: `a` is `f(1) + 1` = 3, and `b` is `f(3)` = 4.
#guard match finish "fun f(x: u16) : u16 = x + 1
var a : u16 = f(1) + 1
var b : u16 = f(a)
fun main() : unit = sck = a + b" 0 with
  | some σ => σ "a" 0 == .u16 3 && σ "b" 0 == .u16 4 && σ "sck" 0 == .u16 7
  | none => false

-- The condition of `if`. The first `if` calls `f(1)` once, and then `f(5)` in its body:
-- `r` is 6. The second `if` calls `f(0)`, and then `f(7)` and `f(8)` in `else`: `s` is 15.
-- Thus `n` is 5.
#guard match finish "var n : u16
var r : u16
var s : u16
fun f(x: u16) : u16 =
  n = n + 1
  x
fun main() : unit =
  if f(1) > 0: r = f(5) + 1 else: r = 0
  if f(0) > 0: s = 1
  else:
    s = f(7) + f(8)" 0 with
  | some σ => σ "n" 0 == .u16 5 && σ "r" 0 == .u16 6 && σ "s" 0 == .u16 15
  | none => false

-- Loops. `while` calls `f(i)` before each test: with `i` = 0, 1, 2, 3, thus 4 times. `for` calls
-- `f(2)` before each test of `j < 2`: with `j` = 0, 1, 2, thus 3 times. `n` is 7, and `k` is 2.
#guard match finish "var n : u16
var k : u16
fun f(x: u16) : u16 =
  n = n + 1
  x
fun main() : unit =
  var i : u16 = 0
  while f(i) < 3: i = i + 1
  for j < f(2): k = k + 1" 0 with
  | some σ => σ "n" 0 == .u16 7 && σ "main.i" 0 == .u16 3 && σ "k" 0 == .u16 2
  | none => false

-- A call in a branch runs only if the program selects the branch. `ctl` is 0. Thus `t` runs for
-- `b` and `d` only, and `f` runs for `s` only: `nt` is 2, and `nf` is 1.
#guard match finish "var nt : u16
var nf : u16
var a : bool
var b : bool
var c : bool
var d : bool
var r : u16
var s : u16
fun t(x: u16) : bool =
  nt = nt + 1
  x > 0
fun f(x: u16) : u16 =
  nf = nf + 1
  x
fun main() : unit =
  a = ctl == 1 && t(1)
  b = ctl == 0 && t(1)
  c = ctl == 0 || t(1)
  d = ctl == 1 || t(0)
  r = if ctl == 0: 5 else: f(9)
  s = if ctl == 1: 5 else: f(9)" 0 with
  | some σ => σ "nt" 0 == .u16 2 && σ "nf" 0 == .u16 1 && σ "a" 0 == .bool false &&
      σ "b" 0 == .bool true && σ "c" 0 == .bool true && σ "d" 0 == .bool false &&
      σ "r" 0 == .u16 5 && σ "s" 0 == .u16 9
  | none => false

/-! ### Multiplication

The operands of `*` in `m` are variables, thus each product is a call of `*`. The products modulo
2^16: 255 * 255 = 65025, 256 * 256 = 65536 = 0, 0xFFFF * 0xFFFF = 0xFFFE0001 = 1, and
300 * 200 = 60000. `*` binds tighter than `+`: `q` is 2 * 3 + 4 * 5 = 26, `r` is 2 * 3 * 4 = 24,
and `s` is 2 + 3 * 4 = 14. -/

def products : String := "fun m(x: u16, y: u16) : u16 = x * y
var p : u16[7]
var a : u16 = 2
var b : u16 = 3
var c : u16 = 4
var d : u16 = 5
var q : u16
var r : u16
var s : u16
fun main() : unit =
  p[0] = m(0, 7)
  p[1] = m(1, 7)
  p[2] = m(20, 15)
  p[3] = m(255, 255)
  p[4] = m(256, 256)
  p[5] = m(0xFFFF, 0xFFFF)
  p[6] = m(300, 200)
  q = a * b + c * d
  r = a * b * c
  s = a + b * c
"

#guard match finish products 0 with
  | some σ => (List.range 7).map (σ "p") == [0, 7, 300, 65025, 0, 1, 60000].map (.u16 ·) &&
      σ "q" 0 == .u16 26 && σ "r" 0 == .u16 24 && σ "s" 0 == .u16 14
  | none => false

-- A product of constants is a constant: `CELLS` is 300, and `used` has 300 words.
#guard match finish "const W : u16 = 20
const H : u16 = 15
const CELLS : u16 = W * H
var used : bool[W * H] = [true; CELLS]
fun main() : unit = sck = CELLS" 0 with
  | some σ => σ "sck" 0 == .u16 300 && σ "used" 299 == .bool true
  | none => false

-- A product of constant expressions is a constant: `A` is (4 + 1) * 3 = 15, and `a` has 15
-- words.
#guard match finish "const W : u16 = 4
const H : u16 = 3
const A : u16 = (W + 1) * H
var a : bool[(W + 1) * H] = [true; A]
fun main() : unit = sck = A" 0 with
  | some σ => σ "sck" 0 == .u16 15 && σ "a" 14 == .bool true
  | none => false

-- `mul` is not a reserved name. Here it adds: `mul(6, 7)` is 13, and `6 * 7` is still 42.
#guard match finish "fun mul(a: u16, b: u16) : u16 = a + b
var x : u16 = 6
fun main() : unit =
  sck = mul(x, 7)
  mosi = x * 7" 0 with
  | some σ => σ "sck" 0 == .u16 13 && σ "mosi" 0 == .u16 42
  | none => false

/-! ### Shifts

`x` is 0xABCD. `>>` is a logical shift, which fills the top bits with 0:
* `p[0]` is `x >> 8` = 0xAB, `p[1]` is `x >> 16` = 0, and `p[2]` is `1 >> 1` = 0.
* `p[3]` is `(x << 4) >> 4` = 0xBCD0 >> 4 = 0x0BCD. Thus it clears the top four bits of `x`.

The other words test the precedence. With a different precedence, each word gets the value in
parentheses:
* `<<` and `>>` have the same precedence, and they are left-associative. `p[4]` is
  `x << 4 >> 4` = 0x0BCD (`x << (4 >> 4)` = 0xABCD), and `p[5]` is `x >> 4 << 4` = 0xABC0
  (`x >> (4 << 4)` = 0).
* `+` binds tighter than `>>`: `p[6]` is `x >> 4 + 4` = `x >> 8` = 0xAB (`(x >> 4) + 4` = 0xAC0).
* `>>` binds tighter than `&`: `p[7]` is `x >> 8 & 0xF0` = 0xA0 (`x >> (8 & 0xF0)` = 0xABCD). -/

def shifts : String := "var x : u16 = 0xABCD
var p : u16[8]
fun main() : unit =
  p[0] = x >> 8
  p[1] = x>>16
  p[2] = 1 >> 1
  p[3] = (x << 4) >> 4
  p[4] = x << 4 >> 4
  p[5] = x >> 4 << 4
  p[6] = x >> 4 + 4
  p[7] = x >> 8 & 0xF0
"

#guard match finish shifts 0 with
  | some σ => (List.range 8).map (σ "p") ==
      [0xAB, 0, 0, 0x0BCD, 0x0BCD, 0xABC0, 0xAB, 0xA0].map (.u16 ·)
  | none => false

/-! ## 3. The exact core program of the parser -/

deriving instance BEq for Expr, Stmt, Var, Fn, Program

/-- The names of the variables and of the functions that only the library declares. The ports are
not library names. -/
def libNames : List Name :=
  match parse "fun main() : unit = sck = 0" with
  | .ok L => (L.vars.map (·.name)).removeAll Parser.ports ++ L.fns.map (·.name)
  | .error _ => []

/-- The parser returns exactly `P` for the text `src`, without the variables and the functions of
the library. -/
def gives (src : String) (P : Program) : Bool :=
  match parse src with
  | .ok Q => { Q with vars := Q.vars.filter (!libNames.contains ·.name),
                      fns := Q.fns.filter (!libNames.contains ·.name) } == P
  | .error _ => false

def ports : List Var := [⟨"ctl", .u16, 1⟩, ⟨"mosi", .u16, 1⟩, ⟨"sck", .u16, 1⟩]
def w (k : Nat) : Expr := .lit (.u16 (BitVec.ofNat 16 k))

-- `for`: the loop variable is the local variable `main.i`.
#guard gives "fun main() : unit =\n  for i < 3: sck = i"
  { vars := ports ++ [⟨"main.i", .u16, 1⟩], fns := []
    main := .seq (.set "main.i" (w 0))
      (.while (.op2 .lt (.var "main.i") (w 3))
        (.seq (.set "sck" (.var "main.i")) (.set "main.i" (.op2 .add (.var "main.i") (w 1))))) }

-- `a >= 2 && b < 1` is `if !(a < 2): b < 1 else: false`.
#guard gives "var a : bool\nfun main() : unit = a = ctl >= 2 && sck < 1"
  { vars := ports ++ [⟨"a", .bool, 1⟩], fns := []
    main := .set "a" (.ite (.op1 .not (.op2 .lt (.var "ctl") (w 2)))
      (.op2 .lt (.var "sck") (w 1)) (.lit (.bool false))) }

-- A `val` with a call. The parameter `x` of `inc` is the program variable `inc.x`.
#guard gives ("fun inc(x: u16) : u16 = x + 1\n" ++
    "fun main() : unit =\n  val y : u16 = inc(ctl)\n  sck = y")
  { vars := ports ++ [⟨"inc.x", .u16, 1⟩, ⟨"main.y", .u16, 1⟩]
    fns := [⟨"inc", ["inc.x"], .skip, .op2 .add (.var "inc.x") (w 1), .u16⟩]
    main := .seq (.call "main.y" "inc" [.var "ctl"]) (.set "sck" (.var "main.y")) }

-- Initializers. `false` is the zero of `bool`, thus `b` needs no initializer. A loop with the
-- variable `_` writes each word of `c`.
#guard gives ("var a : u16 = 5\nvar b : bool = false\nvar c : u16[2] = [7; 2]\n" ++
    "fun main() : unit = sck = a")
  { vars := ports ++ [⟨"a", .u16, 1⟩, ⟨"b", .bool, 1⟩, ⟨"c", .u16, 2⟩, ⟨"_", .u16, 1⟩]
    fns := []
    main := .seq (.set "a" (w 5))
      (.seq (.seq (.set "_" (w 0)) (.while (.op2 .lt (.var "_") (w 2))
                (.seq (.setIdx "c" (.var "_") (w 7)) (.set "_" (.op2 .add (.var "_") (w 1))))))
        (.set "sck" (.var "a"))) }

-- The call in `sck = f(ctl) + 1` runs first, and writes its result to `main._0u16`.
#guard gives "fun f(x: u16) : u16 = x\nfun main() : unit = sck = f(ctl) + 1"
  { vars := ports ++ [⟨"f.x", .u16, 1⟩, ⟨"main._0u16", .u16, 1⟩]
    fns := [⟨"f", ["f.x"], .skip, .var "f.x", .u16⟩]
    main := .seq (.call "main._0u16" "f" [.var "ctl"])
      (.set "sck" (.op2 .add (.var "main._0u16") (w 1))) }

-- `while f(sck) < 3: s` is `t = f(sck)`, and then `while t < 3:` with `s` and `t = f(sck)`.
#guard gives "fun f(x: u16) : u16 = x\nfun main() : unit =\n  while f(sck) < 3: sck = sck + 1"
  { vars := ports ++ [⟨"f.x", .u16, 1⟩, ⟨"main._0u16", .u16, 1⟩]
    fns := [⟨"f", ["f.x"], .skip, .var "f.x", .u16⟩]
    main := .seq (.call "main._0u16" "f" [.var "sck"])
      (.while (.op2 .lt (.var "main._0u16") (w 3))
        (.seq (.set "sck" (.op2 .add (.var "sck") (w 1))) (.call "main._0u16" "f" [.var "sck"]))) }

-- `(W + 1) * 3` is the literal 15. `(W + 1) * sck` reads a variable, thus it is a call of `*`.
#guard gives "const W : u16 = 4\nfun main() : unit =\n  sck = (W + 1) * 3\n  mosi = (W + 1) * sck"
  { vars := ports ++ [⟨"main._0u16", .u16, 1⟩], fns := []
    main := .seq (.set "sck" (w 15))
      (.seq (.call "main._0u16" "*" [.op2 .add (w 4) (w 1), .var "sck"])
        (.set "mosi" (.var "main._0u16"))) }

-- `ctl << 4 >> 4` is `(ctl << 4) >> 4`. The shift count is a part of the operation.
#guard gives "fun main() : unit = sck = ctl << 4 >> 4"
  { vars := ports, fns := [], main := .set "sck" (.op1 (.shr 4) (.op1 (.shl 4) (.var "ctl"))) }

-- Each statement counts its temporary variables from 0. Thus two statements share `main._0u16`.
#guard match parse
    "fun f(x: u16) : u16 = x\nfun main() : unit =\n  sck = f(1) + 1\n  mosi = f(2) + 1" with
  | .ok P => (P.vars.filter (·.name.startsWith "main.")).map (·.name) == ["main._0u16"]
  | .error _ => false

/-! ## 4. Errors -/

/-- info: "line 3: the indentation does not agree with an outer block" -/
#guard_msgs in #eval err "fun main() : unit =\n    sck = 1\n  mosi = 2"

/-- info: "line 2: expected ':' after the condition of 'if'" -/
#guard_msgs in #eval err "fun main() : unit =\n  if ctl == 1 sck = 2"

/-- info: "line 2: 'y' is not declared" -/
#guard_msgs in #eval err "fun main() : unit =\n  sck = y + 1"

/-- info: "line 3: write to immutable variable 'c'" -/
#guard_msgs in #eval err "fun main() : unit =\n  val c : u16 = 1\n  c = 2"

/-- info: "line 2: write to loop variable 'i'" -/
#guard_msgs in #eval err "fun main() : unit =\n  for i < 3: i = 2"

/-- info: "line 2: write to constant 'C'" -/
#guard_msgs in #eval err "const C : u16 = 1\nfun main() : unit = C = 2"

/-- info: "line 1: write to parameter 'x'" -/
#guard_msgs in #eval err "fun f(x: u16) : unit = x = 1\nfun main() : unit = f(2)"

/-- info: "line 1: the number 70000 is larger than 65535" -/
#guard_msgs in #eval err "fun main() : unit = sck = 70000"

/-- info: "line 1: the program has no function 'main'" -/
#guard_msgs in #eval err "var x : u16"

/-- info: "line 2: expected a constant of the type u16" -/
#guard_msgs in #eval err "fun f() : u16 = 1\nconst C : u16 = f()\nfun main() : unit = sck = C"

-- The right side of `>>` and of `<<` must be a constant.
/-- info: "line 1: expected a constant of the type u16" -/
#guard_msgs in #eval err "fun main() : unit = sck = ctl >> sck"
#guard err "fun main() : unit = sck = ctl >> sck" == err "fun main() : unit = sck = ctl << sck"

/-- info: "line 3: expected the end of the line" -/
#guard_msgs in #eval err "fun f(x: u16) : u16 = x\nfun main() : unit =\n  f(1) + 2"

/-- info: "line 3: expected the end of the line" -/
#guard_msgs in #eval err "fun main() : unit =\n  sck = 1\n  sck = 2 3"

/-- info: "line 2: expected ')'" -/
#guard_msgs in #eval err "fun main() : unit =\n  sck = (1 + 2"

/-- info: "line 1: the function '*' is already declared" -/
#guard_msgs in #eval err "fun *(a: u16, b: u16) : u16 = a\nfun main() : unit = sck = 1"

-- `send8` is a function of the library. The line number is the line in the text of the program.
/-- info: "line 2: the function 'send8' is already declared" -/
#guard_msgs in #eval err "var x : u16\nfun send8(w: u16) : unit = x = w\nfun main() : unit = sck = 1"

/-- info: "line 2: the last line of the function must give its result" -/
#guard_msgs in #eval err "fun f() : u16 =\n  sck = 1\nfun main() : unit = sck = 1"

/-- info: "type error in 'main': if head: ..." -/
#guard_msgs in #eval err "var head : u16\nfun main() : unit =\n  if head: sck = 1"

/-- info: "type error in 'main': sck = (b >> 1)" -/
#guard_msgs in #eval err "var b : bool\nfun main() : unit = sck = b >> 1"

/-- info: "line 1: 'later' is not a function above this line" -/
#guard_msgs in #eval err "fun main() : unit = sck = later(1)\nfun later(x: u16) : u16 = x"

end Lang.ParserTest
