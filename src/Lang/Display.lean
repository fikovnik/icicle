import Lang.Parser

/-! # The display model, and the tests of the library

The model covers the part of the ILI9341 display that the library uses. The display samples the
pins of the port variables after each step of a program. The tests run programs with the library
on a small screen and compare the pixels of the model with an expected picture. -/

namespace Lang
open Isa (Word)

/-! ## The display model -/

/-- The word of the scalar `x`. -/
def word (σ : Store) (x : Name) : Word := match σ x 0 with | .u16 w => w | _ => 0

/-- The pins that the display samples. The model has no `cs` pin, because the library holds it
at 0. -/
structure Pins where
  (dc mosi sck : Bool)

/-- The pin levels of the port variables. They use the same bits as `Isa.Ports.pins`. -/
def pins (σ : Store) : Pins := ⟨(word σ "ctl")[0], (word σ "mosi")[7], (word σ "sck")[0]⟩

/-- The display state: the last sampled clock level, the bits of the current byte, the current
command with its data bytes (the newest first), the window, the cursor, and the pixels. -/
structure Display where
  sck : Bool := false
  bits : List Bool := []
  cmd : Nat := 0
  args : List Nat := []
  (x1 x2 y1 y2 x y : Nat := 0)
  px : Nat → Nat → Nat := fun _ _ => 0

/-- The display receives one byte. With `dc` 0, the byte is a command. With `dc` 1, it is data:
`0x2A` and `0x2B` set the window, and `0x2C` writes 2-byte pixels into the window in row-major
order. -/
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

/-- The display samples the pins. Only a rising edge of `sck` clocks in a bit. Thus two equal pin
states in sequence have the same effect as one. With the 8th bit of a byte, the display also
samples `dc`. -/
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

/-- The store that a table represents. Without the table, a read traverses the chain of all
earlier writes. The caller builds the table. A function `Program → Store → Store` that builds it
compiles to a function of four arguments, because `Store` is a function type. Then each read
builds the table again. -/
def ofTable (t : List ((Name × Nat) × Val)) : Store := fun x i => (t.lookup (x, i)).getD .unit

/-- The display after each step of a run of `P` from `c` until the work list is empty, the newest
first, prepended to the earlier displays `ds`. The display samples the pins after each step, and
each step gets the input word `inp`. The result is `none` on a trap, on a type error, or if the
run does not terminate within `fuel` steps. -/
def watch (P : Program) (inp : Word) : Nat → Config → List Display → Option (List Display)
  | 0, _, _ => none
  | _, ([], _), ds => some ds
  | n + 1, c, ds => match step P inp c with
    | .ok (k, σ) =>
      let σ := ofTable (table P σ)
      watch P inp n (k, σ) ((ds.headD {}).see (pins σ) :: ds)
    | _ => none

/-- The library for the tests: a screen of 8 x 4 pixels, and 2 iterations of the inner loop of
`wait` for one millisecond. -/
def lib : String := library 8 4 2

/-- The displays of the program `src` with `lib` and the input word `inp`: the initial display,
and one display after each step, the newest first. It is `none` if `load` fails. -/
def displays (src : String) (inp : Word) : Option (List Display) :=
  match load src lib with
  | .ok P => watch P inp 100000 P.init [{}]
  | .error _ => none

/-- The last display of the program `src`. -/
def draw (src : String) (inp : Word) : Option Display := (displays src inp).bind List.head?

/-- The pixels 0 to `w - 1` of the rows 0 to `h - 1`: `.` for 0, `#` for 1, `o` for 2. -/
def picture (w h : Nat) (d : Display) : String :=
  "\n".intercalate ((List.range h).map fun y =>
    "".intercalate ((List.range w).map fun x => [".", "#", "o"].getD (d.px x y) "?"))

-- Two rectangles on black. The second rectangle covers the pixel (4, 2) of the first.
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

-- `key_press()` returns the input word. The pixel (0, 0) gets it as its color: 0x24 is UP (bit 2)
-- and LEFT (bit 5).
#guard (draw "fun main() : unit =
  set_color(key_press())
  draw_rect(0, 0, 0, 0)" 0x24).map (·.px 0 0) == some 0x24

/-- The current command and its data bytes at each change, in run order, each with its step
number. The model keeps only the current command and its data bytes. Thus each received byte
gives a new entry, unless it repeats the command before it. The first entry is the initial display
at step 0. `ds` has the newest display first. -/
def commands (ds : List Display) : List (Nat × Nat × List Nat) :=
  (ds.reverse.zipIdx.foldl (fun l (d, i) =>
    if l.head?.map (·.2) == some (d.cmd, d.args) then l else (i, d.cmd, d.args) :: l) []).reverse

/-- The number of steps of the program `src`. -/
def steps (src : String) : Option Nat := (displays src 0).map (·.length - 1)

-- `init` sends the initialization sequence in the correct order. The NOP command 0x00 after it
-- marks the end of its last delay. After the reset and after "sleep out", the gap before the next
-- byte is more steps than a run of `wait(150)`. After "display on", the gap is more steps than a
-- run of `wait(50)`.
#guard match (displays "fun main() : unit =\n  init()\n  cmd(0)" 0).map commands,
    steps "fun main() : unit = wait(150)", steps "fun main() : unit = wait(50)" with
  | some cs, some w150, some w50 =>
    let t (i : Nat) := (cs.getD i (0, 0, [])).1
    cs.map (·.2) == [(0, []), (0x01, []), (0x11, []), (0x36, []), (0x36, [0x28]), (0x3A, []),
      (0x3A, [0x55]), (0x29, []), (0, [])] &&
    t 2 - t 1 > w150 && t 3 - t 2 > w150 && t 8 - t 7 > w50
  | _, _, _ => false

end Lang.LibraryTest
