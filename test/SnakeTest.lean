import Snake
import SnakeCorrect
import Harness

/-! # Snake tests

These tests run the game in the harness from `test/Harness.lean`. The source run and the
machine run must agree at each frame start. -/

namespace Snake.Test
open Harness
open Isa (Word)

/-! ## 1. Snake on `sim`

The `loop` call on each odd frame moves the snake, so the picture at the start of frame 2 shows
the first move. The frame input word encodes UP as 4, RIGHT as 8, DOWN as 16, and LEFT as 32.
The shift register steps once per frame, so the run determines the food cells and the taps
steer the snake to them. A cell is `(column, row)`.

* Frame 0: LEFT points back into the neck and has no effect.
* Frames 1 to 9: DOWN and LEFT move the head to the food at (1, 3), and the snake grows to 4
  cells. Then UP and RIGHT move the head to the food at (7, 2). At frame 20, the snake has 5
  cells in row 2.
* Frames 21 to 25: DOWN, LEFT, and UP turn the head into the body. The game restarts at
  frame 26.
* Frames 27 to 31: DOWN and LEFT move the head to the food at (2, 3). The snake forms a 4-cell
  square, and UP turns the head into the tail cell. Because the tail steps first, the head
  follows the tail.
* Frames 33 to 39: RIGHT, DOWN, LEFT, and UP move the head around the square once. Each move
  enters the tail cell, so the picture does not change.
* Frames 41 to 80: the head moves up to row 0, then loops around a 6-cell ring in rows 0 and 1.
  The food at (6, 0) stays.
* Frame 81: with no tap, the head moves up from row 0 into the wall. The game restarts at
  frame 82.
* From frame 82: with no tap, the snake moves right into the wall. The game restarts at
  frame 92. -/

def taps : List (Nat × Word) :=
  [(0, 32), (1, 16), (3, 32), (7, 4), (9, 8), (21, 16), (23, 32), (25, 4), (27, 16), (29, 32),
   (31, 4), (33, 8), (35, 16), (37, 32), (39, 4)]

/-- The ring: LEFT, DOWN, RIGHT, and UP in 12 frames. -/
def ring : Nat → Word | 0 => 32 | 4 => 16 | 6 => 8 | 10 => 4 | _ => 0

def keys (k : Nat) : Word :=
  (taps.lookup k).getD (if 45 ≤ k ∧ k < 81 then ring ((k - 45) % 12) else 0)

/-- One character for each cell of `sim`: `.` black, `o` the snake (green), and `*` the food
(red). The character has the color of the top left pixel of the cell. -/
def screen (d : Display) : String :=
  picture sim.cols sim.rows (fun | 0 => '.' | 0x07E0 => 'o' | 0xF800 => '*' | _ => '?')
    { d with px := fun x y => d.px (x <<< sim.shift) (y <<< sim.shift) }

def shots : List Nat := [0, 20, 24, 30, 32, 40, 80, 90, 92]

/-- info: frame 0:
........
........
.ooo....
.*......
frame 20:
*.......
........
...ooooo
........
frame 24:
*.......
........
.....ooo
......oo
frame 30:
......*.
........
..oo....
..oo....
frame 32:
......*.
........
..oo....
..oo....
frame 40:
......*.
........
..oo....
..oo....
frame 80:
..o...*.
ooo.....
........
........
frame 90:
........
........
*....ooo
........
frame 92:
........
........
.ooo*...
........
92 frames: the source run and the machine run agree, maximum stack 12 -/
#guard_msgs in
#eval match core sim with
  | .error e => IO.println e
  | .ok P => match check P keys 92 shots screen with
    | .error e => IO.println e
    | .ok r => do
      for (k, p) in r.pictures do IO.println s!"frame {k}:\n{p}"
      IO.println s!"92 frames: the source run and the machine run agree, maximum stack {r.depth}"

/-! ## 2. Food placement on the board grid

The `board` field has 20 x 15 cells inside a 32 x 16 word grid, so 212 of the 512 words are
walls. The test source comes after the game, so its `setup` and `loop` shadow the game
functions.

The test draws 200 food cells on the `start` grid. Before each draw, it steps the shift
register `SPEED` times to match one move, since the snake eats at most one food per move. It
counts food cells per column and counts any non-free food cells. Next, it turns every cell
except cell 300 into a wall. The 64 random draws almost always hit walls, so the fallback scan
must find cell 300. The test runs on the machine because a source run of 200 draws is slow.
Each cell has 1 pixel in the test, so `start` runs fast.

Simulating `free_cell` from all 65535 shift-register states on the `start` grid gives every
column 4.6 % to 5.1 % of the food cells. With one step per draw instead of 9, column 15 gets
21.6 % and column 0 gets 2.9 %. That bias occurs because a single step shifts the cell bits
right by only one bit. -/

def foodText : String := "
var cols[32]
var bad
var only

fun setup():
  random = 0xACE1
  start()
  for k < 200:
    for j < SPEED: step_random()
    var c = free_cell()
    cols[c & 31] = cols[c & 31] + 1
    if grid[c] != 0: bad = bad + 1
  for i < 512: grid[i] = WALL
  grid[300] = 0
  only = free_cell()

fun loop(key):
  skip"

/-- Address of variable `x` in program `p`, from the scope built by `Lang.lower`. -/
def addr (p : Lang.Program) (x : String) : Except String Nat := do
  let (o, _) ← (p.foldlM Lang.decl { sc := Lang.ports }).run 0
  let .var a ← Lang.find o.sc x | throw s!"'{x}' is not a variable"
  return a.toNat

/-- Food count per column, count of non-free food cells, and the fallback scan result. -/
def foodRun : Except String (List Nat × Nat × Nat) := do
  let p ← Lang.parse (Lang.library 1 1 0) (game { board with shift := 0 } ++ foodText)
  let P ← Lang.lower p
  let m := Mach.run (← Harness.rom P) (Compiler.loopAddr P) 0 10000000 {}
  let word (x : String) (i : Nat) : Except String Nat :=
    return (m.mem.getD ((← addr p x) + i) 0).toNat
  return (← (List.range board.cols).mapM (word "cols"), ← word "bad" 0, ← word "only" 0)

/-- info: the food cells in the columns 0 to 19:
[10, 11, 7, 8, 9, 15, 11, 8, 9, 13, 12, 14, 9, 9, 11, 13, 8, 11, 6, 6]
food cells that are not free: 0
the only free cell 300 gives 300 -/
#guard_msgs in
#eval match foodRun with
  | .ok (cols, bad, only) => IO.println s!"the food cells in the columns 0 to 19:\n{cols}\n\
      food cells that are not free: {bad}\nthe only free cell 300 gives {only}"
  | .error e => IO.println e

/-! ## 3. The game against the spec

At each frame start in the section 1 script, the source-run grid must match `Spec.run`. The
grid word for each field cell encodes the cell content in the spec game, as `Spec.Shows`
defines. The spec takes the food cells as an argument. The test reads the food cell from the
program grid on each frame. `app/SnakeCorrect.lean` states this property for `board` and for
every input stream. -/

/-- Cells of the `sim` field, row by row. -/
def cells : List Spec.Cell :=
  (List.range sim.rows).flatMap fun y => (List.range sim.cols).map (·, y)

/-- Picture of a spec game on `sim`, with one character per cell. -/
def pic (g : Spec.Game) : String :=
  "\n".intercalate <| (List.range sim.rows).map fun y => String.ofList <|
    (List.range sim.cols).map fun x => match g.at (x, y) with
      | .free => '.' | .snake => 'o' | .food => '*'

/-- Return the first frame where the program grid does not match the spec game, or a message
that all frames to `n` agree. -/
def compare (keys : Nat → Word) (n : Nat) : Except String String := do
  let p ← program sim
  let P ← Lang.lower p
  let grid ← addr p "grid"
  let states := (List.range n).scanl (fun s k => Harness.next P (keys k) s) (Harness.start P)
  let mem (k : Nat) := (states.getD k (Harness.start P)).mem
  let word (k : Nat) (q : Spec.Cell) := mem k (.ofNat 10 (grid + 32 * q.2 + q.1))
  let foods (k : Nat) : Spec.Cell := (cells.find? fun q => word k q = 6).getD (0, 0)
  for k in [0:n + 1] do
    let g := Spec.run sim keys foods k
    if cells.any fun q => Spec.content (word k q) != g.at q then
      return s!"first difference at frame {k}:\nspec\n{pic g}"
  return s!"frames 0 to {n}: the grid of the program shows the spec game"

/-- info: frames 0 to 92: the grid of the program shows the spec game -/
#guard_msgs in
#eval match compare keys 92 with
  | .ok s => IO.println s
  | .error e => IO.println e

/-! ## 4. The won game

The test text follows the game, so its `setup` shadows the game `setup`. It builds a 31-cell
snake across the `sim` field row by row. The tail starts at (0, 0), the head at (1, 3), and the
food at (0, 3), which is the last free cell. The first move eats the food and fills the field.
The screen turns green, and the taps in frames 3 to 10 do not move the snake. -/

def wonText : String := "
fun setup():
  start()
  for y < ROWS:
    for x < COLS:
      var d = RIGHT
      if y & 1 != 0: d = LEFT
      if (y & 1 == 0 && x == COLS - 1) || (y & 1 != 0 && x == 0): d = DOWN
      grid[(y << 5) + x] = d + 1
  head = (3 << 5) + 1
  grid[head] = HEAD
  grid[head - 1] = FOOD
  tail = 0
  dir = LEFT
  turn = LEFT"

/-- Cycle through UP, RIGHT, DOWN, and LEFT on frames 3 to 10. -/
def wonKeys (k : Nat) : Word := if 3 ≤ k ∧ k ≤ 10 then [4, 8, 16, 32].getD (k % 4) 0 else 0

/-- info: frame 2:
oooooooo
oooooooo
oooooooo
oooooooo
frame 12:
oooooooo
oooooooo
oooooooo
oooooooo
12 frames: the source run and the machine run agree -/
#guard_msgs in
#eval match Lang.parse (Lang.library sim.width sim.height sim.turns) (game sim ++ wonText)
    >>= Lang.lower with
  | .error e => IO.println e
  | .ok P => match check P wonKeys 12 [2, 12] screen with
    | .error e => IO.println e
    | .ok r => do
      for (k, p) in r.pictures do IO.println s!"frame {k}:\n{p}"
      IO.println s!"12 frames: the source run and the machine run agree"

end Snake.Test
