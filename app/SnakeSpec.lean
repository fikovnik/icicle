import Isa

/-! # The rules of Snake

The specification of the game: a function from the buttons to the picture of the field.

* The field has `cols` x `rows` cells. A cell shows the snake, the food, or nothing.
* The snake moves one cell every `speed` frames. A button turns it, but not back.
* The head into the food: the snake grows by one cell, and a new food appears. If the snake fills
  the field, the game is won, and it does not change again.
* The head into a free cell, or into the cell that the tail leaves: the snake moves.
* The head into a wall or into the body: the game starts again.
* The spec does not choose the cell of a new food. It takes the food cells as an argument. The
  theorem says that the program puts each food on a free cell.
-/

namespace Snake

/-- The parameters that differ between the board and the tests.

* `cols` and `rows`: the field size in cells. `cols` is less than 32 and `rows` less than 16,
  because a cell is `32 * row + column` in a grid of 512 words, and a step over an edge must land
  on a wall.
* `shift`: a cell has `2 ^ shift` x `2 ^ shift` pixels.
* `speed`: the number of frames from one move to the next.
* `pause`: the duration of `wait` in each frame, in milliseconds.
* `turns`: the iterations of the inner loop of `wait` for one millisecond. -/
structure Config where
  (cols rows shift speed pause turns : Nat)

end Snake

namespace Snake.Spec
open Isa (Word)

/-- A cell: the column and the row. -/
abbrev Cell := Nat × Nat

inductive Dir | up | right | down | left
deriving DecidableEq, Repr

def Dir.back : Dir → Dir
  | .up => .down | .right => .left | .down => .up | .left => .right

/-- The bit of the button of `d` in the input word. -/
def Dir.bit : Dir → Nat
  | .up => 2 | .right => 3 | .down => 4 | .left => 5

/-- A game in play. -/
structure Play where
  /-- The cells of the snake, the head first. -/
  snake : List Cell
  /-- The direction of the last move. -/
  dir : Dir
  /-- The direction of the next move. -/
  turn : Dir
  /-- The frames until the next move: `speed` after a move, then down to 1. -/
  tick : Nat
  food : Cell
deriving Repr

/-- A game in play, or a won game. -/
inductive Game | play (g : Play) | won
deriving Repr

variable (c : Config)

/-- The cell next to `p` in the direction `d`, or `none` at the edge of the field. -/
def next : Cell → Dir → Option Cell
  | (x, y), .up => if y = 0 then none else some (x, y - 1)
  | (x, y), .right => if x + 1 < c.cols then some (x + 1, y) else none
  | (x, y), .down => if y + 1 < c.rows then some (x, y + 1) else none
  | (x, y), .left => if x = 0 then none else some (x - 1, y)

/-- The start: three cells from column 1 in the middle row, the head at column 3, to the right. -/
def start (f : Cell) : Play :=
  let y := c.rows / 2
  { snake := [(3, y), (2, y), (1, y)], dir := .right, turn := .right, tick := c.speed, food := f }

/-- The direction of the next move after the buttons of `key`. A button counts if it does not turn
the snake back. If more than one button counts, the last of UP, RIGHT, DOWN, LEFT wins. -/
def steer (g : Play) (key : Word) : Dir :=
  [Dir.up, .right, .down, .left].foldl
    (fun t d => if key.getLsbD d.bit ∧ d ≠ g.dir.back then d else t) g.turn

/-- One move in the direction `turn`. `f` is the cell of a new food. -/
def move (g : Play) (f : Cell) : Game :=
  let g := { g with dir := g.turn }
  match g.snake.head?.bind (next c · g.dir) with
  | none => .play (start c f)
  | some n =>
    if n = g.food then
      if g.snake.length + 1 = c.cols * c.rows then .won
      else .play { g with snake := n :: g.snake, food := f }
    else if n ∈ g.snake.dropLast then .play (start c f)
    else .play { g with snake := n :: g.snake.dropLast }

/-- One frame with the input word `key`. `f` is the cell of a new food. -/
def frame (g : Play) (key : Word) (f : Cell) : Game :=
  let g := { g with turn := steer g key }
  if g.tick = 1 then move c { g with tick := c.speed } f else .play { g with tick := g.tick - 1 }

/-- The game at the start of frame `k`. Frame `i` reads the input word `keys i`. `foods 0` is the
first food, and `foods (i + 1)` is the cell of a new food in frame `i`. -/
def run (keys : Nat → Word) (foods : Nat → Cell) : Nat → Game
  | 0 => .play (start c (foods 0))
  | k + 1 => match run keys foods k with
    | .play g => frame c g (keys k) (foods (k + 1))
    | .won => .won

inductive Content | free | snake | food
deriving DecidableEq, Repr

/-- What the cell `p` shows. A won game shows the snake in each cell. -/
def Game.at : Game → Cell → Content
  | .won, _ => .snake
  | .play g, p => if p ∈ g.snake then .snake else if p = g.food then .food else .free

/-- The food is on a free cell of the field. -/
def Game.FoodOk : Game → Prop
  | .won => True
  | .play g => g.food.1 < c.cols ∧ g.food.2 < c.rows ∧ g.food ∉ g.snake

end Snake.Spec
