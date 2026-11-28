import Snake
import Harness

/-! # Snake tests

These tests run the game in the harness from `test/Harness.lean`. The source run and the
machine run must agree at each frame start. -/

namespace Snake.Test
open Harness
open Isa (Word)

/-! ## 1. Snake on `sim`

The `loop` call on each odd frame moves the snake, so the picture at frame 2 start shows the
first move. The frame input word uses UP 4, RIGHT 8, DOWN 16, and LEFT 32. The shift register
steps once per frame, so the run determines all food cells and the taps steer the snake to
them. A cell is `(column, row)`.

* Frame 0: LEFT points back into the neck and has no effect.
* Frames 1 to 9: DOWN and LEFT take the head to the food at (1, 3), and the snake grows to 4
  cells. Then UP and RIGHT take the head to the food at (7, 2). At frame 20, the snake spans 5
  cells in row 2.
* Frames 21 to 25: DOWN, LEFT, and UP turn the head into the body. The game restarts at
  frame 26.
* Frames 27 to 31: DOWN and LEFT take the head to the food at (2, 3). The snake forms a 4-cell
  square, and UP turns the head into the tail cell. Because the tail cell is not free, the game
  restarts at frame 32.
* Frames 33 to 72: UP turns before the food at (4, 2). The snake then loops around a 6-cell
  ring in rows 0 and 1, and the food stays in place.
* Frame 73: with no tap, the head moves up from row 0 into the wall. The game restarts at
  frame 74.
* From frame 74: with no tap, the snake moves right into the wall. The game restarts at
  frame 84. -/

def taps : List (Nat × Word) :=
  [(0, 32), (1, 16), (3, 32), (7, 4), (9, 8), (21, 16), (23, 32), (25, 4), (27, 16), (29, 32),
   (31, 4), (33, 4)]

/-- The ring: LEFT, DOWN, RIGHT, and UP in 12 frames. -/
def ring : Nat → Word | 0 => 32 | 4 => 16 | 6 => 8 | 10 => 4 | _ => 0

def keys (k : Nat) : Word :=
  (taps.lookup k).getD (if 37 ≤ k ∧ k < 73 then ring ((k - 37) % 12) else 0)

/-- One character for each cell of `sim`: `.` black, `o` the snake (green), and `*` the food
(red). The character has the color of the top left pixel of the cell. -/
def screen (d : Display) : String :=
  picture sim.cols sim.rows (fun | 0 => '.' | 0x07E0 => 'o' | 0xF800 => '*' | _ => '?')
    { d with px := fun x y => d.px (x <<< sim.shift) (y <<< sim.shift) }

def shots : List Nat := [0, 20, 24, 30, 32, 72, 82, 84]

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
........
........
.ooo*...
........
frame 72:
...o....
..oo....
....*...
........
frame 82:
....*...
........
.....ooo
........
frame 84:
.*......
........
.ooo....
........
84 frames: the source run and the machine run agree, maximum stack 12 -/
#guard_msgs in
#eval match core sim with
  | .error e => IO.println e
  | .ok P => match check P keys 84 shots screen with
    | .error e => IO.println e
    | .ok r => do
      for (k, p) in r.pictures do IO.println s!"frame {k}:\n{p}"
      IO.println s!"84 frames: the source run and the machine run agree, maximum stack {r.depth}"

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

end Snake.Test
