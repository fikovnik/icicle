import Sw.LangParser
import Sw.CoreLangLemmas
import Library
import Harness
import Sw.CoreLangPrint

/-! # The tests of the language

Most tests run a program in the harness: the source-level run and the machine run must agree at the
start of each frame. The error tests and the printer test do not run a program. -/

namespace Lang.Test
open Harness
open Isa (Word)

/-- The program of the core language, or the first error of `parse` or `lower`. -/
def core (p : Except String Lang.Program) : Except String CoreLang.Program := p >>= lower

/-- The error message, or "ok". -/
def msg {α : Type} : Except String α → String | .ok _ => "ok" | .error e => e

/-- `check` with the pictures only, or the error. -/
def pictures (p : Except String Lang.Program) (keys : Nat → Word) (n : Nat) (shots : List Nat)
    (pic : Display → String) : Except String (List (Nat × String)) := do
  return (← check (← core p) keys n shots pic).pictures

/-! ## 1. The operators

The program writes one word of `r` for each operator. A word of `0x8000` or more becomes the bitwise
complement of a literal, and a constant expression folds into one literal. -/

def opsText : String := "var r[16]

fun f(a, b):
  return a - b

fun setup():
  var x = 5
  r[0] = x < 7
  r[1] = x > 7
  r[2] = x <= 5
  r[3] = x >= 6
  r[4] = x == 5 && x != 4
  r[5] = x == 4 || 0
  r[6] = !x
  r[7] = ~x
  r[8] = x << 3
  r[9] = 0xF000 >> 4
  r[10] = 0xABCD
  r[11] = f(x, 7)
  r[12] = 3 * 4 + 1
  r[13] = x & 4 | 2
  r[14] = x >> 1
  r[15] = x && 2

fun loop(key):
  skip"

-- `r` is at the address 0. The machine agrees with the source run.
#guard match core (parse "" opsText) with
  | .ok P => (check P (fun _ => 0) 0 [] fun _ => "").toBool &&
    (List.range 16).map (fun i => (start P).mem (.ofNat 10 i)) ==
      [1, 0, 1, 0, 1, 0, 0, 0xFFFA, 40, 0x0F00, 0xABCD, 0xFFFE, 13, 6, 2, 1]
  | .error _ => false

-- The errors of `parse` and of `lower`.
#guard msg (parse "" "fun setup():\n  x = (1 +\n") == "line 2: expected an expression"
#guard msg (core (parse "" "fun setup():\n  y = 1\nfun loop(key):\n  skip")) ==
  "'y' is not declared before this use"
#guard msg (core (parse "" "var a\nfun setup():\n  a = mosi\nfun loop(key):\n  skip")) ==
  "'mosi' is a port, which a program cannot read"
#guard msg (core (parse "" "var a\nfun setup():\n  a = a * 2\nfun loop(key):\n  skip")) ==
  "expected a constant"
#guard msg (core (parse "" "fun f():\n  f()\nfun setup():\n  f()\nfun loop(key):\n  skip")) ==
  "'f' is not a function before this one"
#guard msg (core (parse ""
    "fun f(f):\n  return f + 1\nfun setup():\n  skip\nfun loop(key):\n  skip")) ==
  "'f' is a parameter with the name of its function"
#guard msg (core (parse "" "var ctl\nfun setup():\n  skip\nfun loop(key):\n  skip")) ==
  "'ctl' is the name of a port"
#guard msg (core (parse ""
    "fun f(a, a):\n  return a\nfun setup():\n  skip\nfun loop(key):\n  skip")) ==
  "'a' is a duplicate parameter of 'f'"
#guard msg (core (parse "" "var a = a\nfun setup():\n  skip\nfun loop(key):\n  skip")) ==
  "'a' is not declared before this use"
-- Shifts of 16 bits or more fold directly to 0, and constant array indices fold to `var`/`set`.
#guard match core (parse ""
    "var a[2] = [10, 20]\nfun setup():\n  a[0] = (a[1] << 16) + (a[1] >> 1000)\nfun loop(key):\n  skip") with
  | .ok P => (start P).mem 0#10 == 0 && (start P).mem 1#10 == 20 &&
      P.setup.only (fun a => a.toNat < 2)
  | .error _ => false

/-! ## 2. The library on a screen of 8 x 4 pixels -/

def rectsText : String := "fun setup():
  init()
  set_color(0)
  clear_screen()
  set_color(1)
  draw_rect(2, 1, 4, 2)
  set_color(2)
  draw_rect(4, 2, 6, 3)

fun loop(key):
  skip"

/-- `.` is the color 0, `#` the color 1, and `o` the color 2. -/
def small : Display → String := picture 8 4 fun | 0 => '.' | 1 => '#' | 2 => 'o' | _ => '?'

-- Two rectangles on black. The second rectangle covers the pixel (4, 2) of the first.
#guard (pictures (parse (library 8 4 2) rectsText) (fun _ => 0) 0 [0] small).toOption ==
  some [(0, "........\n..###...\n..##ooo.\n....ooo.")]

/-! ## 3. The printer

The text shows the output of `lower`. Each name has a dedicated RAM address: `total` is `m[0]`, the
parameters of `add3` are `m[1]` to `m[3]`, its result variable is `m[4]`, `key` is `m[6]`, and `i`
is `m[8]`. A call writes the arguments to the parameters, and then the caller reads the result
variable. `for` lowers to a counter and `rep`. The core language has no `>`, thus `key > i` becomes
`i < key`. -/

def printText : String := "var total

fun add3(a, b, c):
  return a + b + c

fun setup():
  total = add3(1, 2, 3)

fun loop(key):
  for i < 4:
    if key > i: total = total + 1"

/--
info: proc 0:
  m[4] = (m[1] + m[2]) + m[3]
proc 1:
  m[1] = 1
  m[2] = 2
  m[3] = 3
  call 0
  m[0] = m[4]
proc 2:
  m[8] = 0
  rep 4:
    if m[8] < m[6]:
      m[0] = m[0] + 1
    m[8] = m[8] + 1
setup:
  call 1
key: m[6]
loop:
  call 2
-/
#guard_msgs in
#eval IO.println (match core (parse "" printText) with | .ok P => P.print | .error e => e)

end Lang.Test
