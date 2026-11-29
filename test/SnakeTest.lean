import Snake
import SnakeCorrect
import Harness

/-! # The tests of Snake

The tests run the game in the harness of `test/Harness.lean`. The source run and the machine run
must agree at each frame start. -/

namespace Snake.Test
open Harness
open Isa (Word)

/-! ## 1. Snake on `sim`

The `loop` call of each odd frame moves the snake, thus the picture at the start of frame 2 shows
the first move. The input word of a frame has UP 4, RIGHT 8, DOWN 16, and LEFT 32. The shift
register steps once in each frame, thus the run determines the food cells, and the taps steer the
snake to them. A cell is `(column, row)`.

* Frame 0: LEFT is the direction back into the neck, and it has no effect.
* Frames 1 to 9: DOWN and LEFT take the head to the food at (1, 3), and the snake has 4 cells.
  Then UP and RIGHT take the head to the food at (7, 2). At frame 20, the snake has 5 cells in
  row 2.
* Frames 21 to 25: DOWN, LEFT, and UP turn the head into the body. The game starts again at
  frame 26.
* Frames 27 to 31: DOWN and LEFT take the head to the food at (2, 3). The snake has 4 cells in a
  square, and UP turns the head into the cell of the tail. The tail steps first, thus the head
  follows the tail.
* Frames 33 to 39: RIGHT, DOWN, LEFT, and UP take the head round the square one time. Each move
  goes into the cell of the tail, thus the picture does not change.
* Frames 41 to 80: the head goes up to row 0, and then round a ring of 6 cells in the rows 0
  and 1. The food at (6, 0) stays.
* Frame 81: no tap, thus the head goes up from row 0 into the wall. The game starts again at
  frame 82.
* From frame 82: no tap, thus the snake goes right into the wall. The game starts again at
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

/-! ## 2. The food on the board grid

The field of `board` has 20 x 15 cells in a grid of 32 x 16 words, thus 212 of the 512 words are
walls. The test text comes after the game, thus its `setup` and `loop` shadow the functions of
the game.

The test draws 200 food cells on the grid of `start`. Before each draw, it steps the shift
register `SPEED` times, as the frames of one move do: the snake eats at most one food in each
move. It counts the food cells in each column, and the food cells that are not free. Then it makes
all cells walls except the cell 300: the 64 random cells are almost always walls, and the fallback
must find the cell 300. The machine runs the test, because a source run of 200 draws is slow. A
cell has 1 pixel in the test, thus `start` is fast.

A simulation of `free_cell` from each of the 65535 states of the shift register, on the grid of
`start`, gives each column 4.6 % to 5.1 % of the food cells. With one step per draw instead of 9,
column 15 gets 21.6 % and column 0 gets 2.9 %, because one step only shifts the bits of the cell
one place to the right. -/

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

/-- The address of the variable `x` of the program `p`, from the scope that `Lang.lower` builds. -/
def addr (p : Lang.Program) (x : String) : Except String Nat := do
  let (o, _) ← (p.foldlM Lang.decl { sc := Lang.ports }).run 0
  let .var a ← Lang.find o.sc x | throw s!"'{x}' is not a variable"
  return a.toNat

/-- The food count of each column, the count of food cells that are not free, and the result of
the fallback. -/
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

At each frame start of the script of section 1, the grid of the source run must show the game of
`Spec.run`: the grid word of each field cell encodes the content of the cell in the spec game, as
in `Spec.Shows`. The spec takes the food cells as an argument. The test reads the food cell from
the program grid at each frame. `app/SnakeCorrect.lean` states this for `board` and for each input
stream. -/

/-- The cells of the field of `sim`, row after row. -/
def cells : List Spec.Cell :=
  (List.range sim.rows).flatMap fun y => (List.range sim.cols).map (·, y)

/-- The picture of a spec game on `sim`, one character for each cell. -/
def pic (g : Spec.Game) : String :=
  "\n".intercalate <| (List.range sim.rows).map fun y => String.ofList <|
    (List.range sim.cols).map fun x => match g.at (x, y) with
      | .free => '.' | .snake => 'o' | .food => '*'

/-- The first frame where the grid of the program does not show the spec game, or a message that
all frames to `n` agree. -/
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

The test text comes after the game, thus its `setup` shadows the `setup` of the game. It makes a
snake of 31 cells on the field of `sim`, row after row: the tail at (0, 0), the head at (1, 3),
and the food at (0, 3), the last free cell. The first move eats the food, and the snake fills the
field. The screen becomes green, and the taps of the frames 3 to 10 do not move the snake. -/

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

/-- UP, RIGHT, DOWN, and LEFT, one after the other, in the frames 3 to 10. -/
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
