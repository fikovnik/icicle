import Lang.Parser

/-! # Display model and library tests

This model covers the subset of the ILI9341 display that the library uses. After each program
step, the display samples the port-variable pins. The tests run library programs on a small
screen and compare the resulting pixels against an expected picture. -/

namespace Lang
open Isa (Word)

/-! ## The display model -/

/-- Read the word of scalar `x`. -/
def word (σ : Store) (x : Name) : Word := match σ x 0 with | .u16 w => w | _ => 0

/-- The pins that the display samples. The model has no `cs` pin, because the library holds it
at 0. -/
structure Pins where
  (dc mosi sck : Bool)

/-- The pin levels of the port variables. They use the same bits as `Isa.Ports.pins`. -/
def pins (σ : Store) : Pins := ⟨(word σ "ctl")[0], (word σ "mosi")[7], (word σ "sck")[0]⟩

/-- Display state. It tracks the last sampled clock level, the partial byte bits, and the current
command with its data bytes (newest first). It also tracks the window, cursor, and pixels. -/
structure Display where
  sck : Bool := false
  bits : List Bool := []
  cmd : Nat := 0
  args : List Nat := []
  (x1 x2 y1 y2 x y : Nat := 0)
  px : Nat → Nat → Nat := fun _ _ => 0

/-- The display receives one byte. When `dc` is 0, the byte is a command. When `dc` is 1, it is
data: `0x2A` and `0x2B` set the window, and `0x2C` writes 2-byte pixels into the window in
row-major order. -/
def Display.read (d : Display) (dc : Bool) (b : Nat) : Display :=
  if !dc then { d with cmd := b, args := [], x := d.x1, y := d.y1 }
  else match d.cmd, d.args with
    | 0x2A, [l, m, k] => { d with x1 := 256 * k + m, x2 := 256 * l + b, args := [] }
    | 0x2B, [l, m, k] => { d with y1 := 256 * k + m, y2 := 256 * l + b, args := [] }
    | 0x2C, [k] =>
      let (x, y) := if d.x < d.x2 then (d.x + 1, d.y)
        else (d.x1, if d.y < d.y2 then d.y + 1 else d.y1)
      { d with px := fun i j => if i = d.x ∧ j = d.y then 256 * k + b else d.px i j,
               x := x, y := y, args := [] }
    | _, as => { d with args := b :: as }

/-- Sample the pins. Only a rising edge of `sck` clocks in a bit, so two identical pin states in
a row have the same effect as one. On the 8th bit of a byte, the display also samples `dc`. -/
def Display.see (d : Display) (p : Pins) : Display :=
  if p.sck && !d.sck then
    let bs := d.bits ++ [p.mosi]
    if bs.length = 8 then
      { d with sck := true, bits := [] }.read p.dc
        (bs.foldl (fun v (b : Bool) => 2 * v + b.toNat) 0)
    else { d with sck := true, bits := bs }
  else { d with sck := p.sck }

end Lang

/-! ## The tests -/

namespace Lang.LibraryTest
open Isa (Word)

/-- The words of all variables, as an association list. -/
def table (P : Program) (σ : Store) : List ((Name × Nat) × Val) :=
  P.vars.flatMap fun v => (List.range v.size).map fun i => ((v.name, i), σ v.name i)

/-- Build a `Store` backed by an association table. Without the table, each read walks the chain
of all prior writes. The caller must build the table first. Because `Store` is a function type, a
helper `Program → Store → Store` compiles to a four-argument function and rebuilds the table on
every read. -/
def ofTable (t : List ((Name × Nat) × Val)) : Store := fun x i => (t.lookup (x, i)).getD .unit

/-- Run `P` from `c` until the work list is empty and record the display after each step. The
trace is newest first, prepended to `ds`. After each step with input word `inp`, the display
samples the pins. The function returns `none` on a trap, a type error, or if the run exceeds
`fuel` steps. -/
def watch (P : Program) (inp : Word) : Nat → Config → List Display → Option (List Display)
  | 0, _, _ => none
  | _, ([], _), ds => some ds
  | n + 1, c, ds => match step P inp c with
    | .ok (k, σ) =>
      let σ := ofTable (table P σ)
      watch P inp n (k, σ) ((ds.headD {}).see (pins σ) :: ds)
    | _ => none

/-- Test library for an 8 x 4 screen with 2 inner-loop iterations per millisecond in `wait`. -/
def lib : String := library 8 4 2

/-- Return the display trace of `src` with `lib` and input word `inp`: the initial display and
one display after each step, newest first. The result is `none` if `load` fails. -/
def displays (src : String) (inp : Word) : Option (List Display) :=
  match load src lib with
  | .ok P => watch P inp 100000 P.init [{}]
  | .error _ => none

/-- Return the final display of `src`. -/
def draw (src : String) (inp : Word) : Option Display := (displays src inp).bind List.head?

/-- Render pixels 0 to `w - 1` across rows 0 to `h - 1`: `.` for 0, `#` for 1, `o` for 2. -/
def picture (w h : Nat) (d : Display) : String :=
  "\n".intercalate ((List.range h).map fun y =>
    "".intercalate ((List.range w).map fun x => [".", "#", "o"].getD (d.px x y) "?"))

-- Two rectangles on black. The second rectangle covers pixel (4, 2) of the first.
#guard (draw "fun main() : unit =
  init()
  set_color(0)
  clear_screen()
  set_color(1)
  draw_rect(2, 1, 4, 2)
  set_color(2)
  draw_rect(4, 2, 6, 3)" 0).map (picture 8 4) == some "........
..###...
..##ooo.
....ooo."

-- `key_press()` returns the input word. Pixel (0, 0) uses it as its color: 0x24 is UP (bit 2)
-- and LEFT (bit 5).
#guard (draw "fun main() : unit =
  set_color(key_press())
  draw_rect(0, 0, 0, 0)" 0x24).map (·.px 0 0) == some 0x24

/-- Return the active command and its data bytes at each change, in run order with step numbers.
The model tracks only the active command and its data bytes. As a result, each received byte adds
a new entry unless it repeats the prior command. The first entry is the initial display at
step 0. `ds` lists the newest display first. -/
def commands (ds : List Display) : List (Nat × Nat × List Nat) :=
  (ds.reverse.zipIdx.foldl (fun l (d, i) =>
    if l.head?.map (·.2) == some (d.cmd, d.args) then l else (i, d.cmd, d.args) :: l) []).reverse

/-- The step count of `src`. -/
def steps (src : String) : Option Nat := (displays src 0).map (·.length - 1)

-- `init` sends the initialization sequence in the right order. The NOP command 0x00 after it
-- marks the end of its last delay. After reset and after "sleep out", the gap before the next
-- byte takes more steps than `wait(150)`. After "display on", the gap takes more steps than
-- `wait(50)`.
#guard match (displays "fun main() : unit =\n  init()\n  cmd(0)" 0).map commands,
    steps "fun main() : unit = wait(150)", steps "fun main() : unit = wait(50)" with
  | some cs, some w150, some w50 =>
    let t (i : Nat) := (cs.getD i (0, 0, [])).1
    cs.map (·.2) == [(0, []), (0x01, []), (0x11, []), (0x36, []), (0x36, [0x28]), (0x3A, []),
      (0x3A, [0x55]), (0x29, []), (0, [])] &&
    t 2 - t 1 > w150 && t 3 - t 2 > w150 && t 8 - t 7 > w50
  | _, _, _ => false

end Lang.LibraryTest
