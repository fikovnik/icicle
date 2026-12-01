import Isa

/-! # The rules of Pong

The specification of the game for two players: a function from button inputs to the game state.

* The field has `cols` x `rows` cells. The left paddle is in column 0, and the right paddle is in
  column `cols - 1`. Each paddle has `pad` cells and moves at most one row per frame.
* The ball moves one cell diagonally every `speed` frames. It bounces off a wall or a paddle
  before moving.
* If a paddle misses the ball, the other player gets a point, and the ball returns to the middle.
  The first player to reach `win` points wins, and the game does not change again.
* The game is deterministic: it depends only on the button inputs.
-/

namespace Pong

/-- Parameters that differ between the board and the tests.

* `cols` and `rows`: the field size in cells. A row of cells below the field shows the points.
* `shift`: each cell has `2 ^ shift` x `2 ^ shift` pixels.
* `pad`: paddle length in cells.
* `speed`: number of frames between consecutive ball moves.
* `win`: number of points to win the game.
* `pause`: duration of `wait` in each frame, in milliseconds.
* `turns`: inner loop iterations of `wait` for one millisecond. -/
structure Config where
  (cols rows shift pad speed win pause turns : Nat)

end Pong

namespace Pong.Spec
open Isa (Word)

inductive Side | left | right
deriving DecidableEq, Repr

/-- A game in play. -/
structure Play where
  /-- The cell of the ball: the column `x` and the row `y`. -/
  x : Nat
  y : Nat
  /-- The direction of the ball: to the right or to the left, and down or up. -/
  right : Bool
  down : Bool
  /-- The top row of each paddle. -/
  leftTop : Nat
  rightTop : Nat
  /-- The points of each player. -/
  leftScore : Nat
  rightScore : Nat
  /-- The frames until the next move of the ball: `speed` after a move, then down to 1. -/
  tick : Nat
deriving Repr

/-- A game in play, or a game that a player won. -/
inductive Game | play (g : Play) | won (s : Side)
deriving Repr

variable (c : Config)

/-- Initial state: the ball starts in the middle moving right and down, and each paddle starts in
the middle. -/
def start : Play :=
  { x := c.cols / 2, y := c.rows / 2, right := true, down := true,
    leftTop := (c.rows - c.pad) / 2, rightTop := (c.rows - c.pad) / 2,
    leftScore := 0, rightScore := 0, tick := c.speed }

/-- One step of a paddle with top row `t`: up or down one row if it stays in the field. If the
player presses both buttons and the paddle can move up, it moves up. -/
def paddle (up down : Bool) (t : Nat) : Nat :=
  if up ∧ t > 0 then t - 1 else if down ∧ t + c.pad < c.rows then t + 1 else t

/-- The ball bounces off the top or the bottom wall, and moves one row. -/
def moveY (g : Play) : Play :=
  let down := if (g.down ∧ g.y + 1 = c.rows) ∨ (¬g.down ∧ g.y = 0) then !g.down else g.down
  { g with down, y := if down then g.y + 1 else g.y - 1 }

/-- The paddle with the top row `t` covers the row `y`. -/
abbrev covers (t y : Nat) : Prop := t ≤ y ∧ y < t + c.pad

/-- A point for the player `s`. The ball goes to the middle, and its direction does not change. -/
def point (g : Play) : Side → Game
  | .left => if g.leftScore + 1 = c.win then .won .left else
      .play { g with leftScore := g.leftScore + 1, x := c.cols / 2, y := c.rows / 2 }
  | .right => if g.rightScore + 1 = c.win then .won .right else
      .play { g with rightScore := g.rightScore + 1, x := c.cols / 2, y := c.rows / 2 }

/-- The ball bounces off a paddle and moves one column. The paddle test uses row `r`. Suppose the
ball is next to a paddle and moves toward it. If that paddle does not cover row `r`, the other
player gets a point. -/
def moveX (r : Nat) (g : Play) : Game :=
  if g.x = 1 ∧ ¬g.right then
    if covers c g.leftTop r then .play { g with right := true, x := g.x + 1 } else point c g .right
  else if g.x + 2 = c.cols ∧ g.right then
    if covers c g.rightTop r then .play { g with right := false, x := g.x - 1 } else point c g .left
  else .play { g with x := if g.right then g.x + 1 else g.x - 1 }

/-- One ball move: first the row, then the column. The paddle test uses the ball row before the
move, which is the row that the player sees next to the paddle. -/
def move (g : Play) : Game := moveX c g.y (moveY c g)

/-- The paddles move with the buttons of the input word `key`. The left paddle uses UP (bit 2) and
DOWN (bit 4). The right paddle uses BUT1 (bit 0) and BUT2 (bit 1). -/
def paddles (g : Play) (key : Word) : Play :=
  { g with leftTop := paddle c (key.getLsbD 2) (key.getLsbD 4) g.leftTop,
           rightTop := paddle c (key.getLsbD 0) (key.getLsbD 1) g.rightTop }

/-- One frame with the input word `key`: the paddles move, and the ball moves every `speed`
frames. -/
def frame (g : Play) (key : Word) : Game :=
  let g := paddles c g key
  if g.tick = 1 then move c { g with tick := c.speed } else .play { g with tick := g.tick - 1 }

/-- The game at the start of frame `k`. Frame `i` reads the input word `keys i`. -/
def run (keys : Nat → Word) : Nat → Game
  | 0 => .play (start c)
  | k + 1 => match run keys k with
    | .play g => frame c g (keys k)
    | .won s => .won s

end Pong.Spec
