import Sw.Compiler
import Sw.LangParser
import Library
import PongSpec
import Verilog.Board

/-! # Pong

The game is source text in the language. `Lang.parse` parses it after the library, `Lang.lower`
lowers it to the core language, and `Compiler.compile` compiles the result to the ROM program.
The text is a function of a configuration `Config`. The board uses the configuration `board`.

The procedures `paddle`, `move_y`, and `move_x` implement the functions `Spec.paddle`,
`Spec.moveY`, and `Spec.moveX` of the rules. Thus the proof has one lemma for each of them.
`move_y` erases the ball and `move_x` paints it again, thus `loop` only calls them. `loop` saves
the row of the ball before `move_y` for the paddle test of `move_x`. `fill`, `draw`, and `paddle`
write no word of the game.
-/

namespace Pong
open Isa (Word)

/-- The screen has one more row of cells below the field for the points. -/
def Config.width (c : Config) : Nat := c.cols <<< c.shift
def Config.height (c : Config) : Nat := (c.rows + 1) <<< c.shift

/-- The iterations of the inner loop of `wait` for one millisecond, as in `Snake.boardTurns`. -/
def boardTurns : Nat := Hw.Board.kHz / 20

/-- The full screen of 320 x 240 pixels: 40 x 30 cells of 8 x 8 pixels. -/
def board : Config :=
  { cols := 40, rows := 29, shift := 3, pad := 5, speed := 2, win := 5, pause := 50,
    turns := boardTurns }

/-- The text of the game for the configuration `c`. -/
def game (c : Config) : String := s!"const COLS = {c.cols}
const ROWS = {c.rows}
const SHIFT = {c.shift}
const PAD = {c.pad}
const SPEED = {c.speed}
const WIN = {c.win}
const PAUSE = {c.pause}

const BLACK = 0
const WHITE = 0xFFFF
const BLUE = 0x001F
const RED = 0xF800

// The words that the screen shows. The ball is in the cell (x, y). A paddle has PAD cells from
// its top row. won is 0 in play, 1 after a win of the left player, and 2 after a win of the
// right player.
var x
var y
var left_top
var right_top
var left_score
var right_score
var won
// right is 1 if the ball moves to the right, else 0. down is 1 if the ball moves down, else 0.
var right
var down
var tick

// fill(x1, y1, x2, y2, k) paints the cells from (x1, y1) to (x2, y2), the corners included,
// with the color k. The row ROWS below the field shows the points.
fun fill(x1, y1, x2, y2, k):
  set_color(k)
  draw_rect(x1 << SHIFT, y1 << SHIFT, ((x2 + 1) << SHIFT) - 1, ((y2 + 1) << SHIFT) - 1)

// draw() paints the start screen: the paddles and the ball on black.
fun draw():
  set_color(BLACK)
  clear_screen()
  fill(0, left_top, 0, left_top + PAD - 1, BLUE)
  fill(COLS - 1, right_top, COLS - 1, right_top + PAD - 1, RED)
  fill(x, y, x, y, WHITE)

// paddle(t, up, dn, col, k) moves the paddle with the top row t in the column col, and gives
// its new top row. It erases the cell that the paddle leaves, and paints the new cell with the
// color k. If both buttons are pressed, the paddle moves up. The test t < ROWS - PAD is the test
// t + PAD < ROWS of the rules, but ROWS - PAD is a constant: the test does not wrap for each t.
fun paddle(t, up, dn, col, k):
  if up != 0 && t > 0:
    fill(col, t + PAD - 1, col, t + PAD - 1, BLACK)
    t = t - 1
    fill(col, t, col, t, k)
  else:
    if dn != 0 && t < ROWS - PAD:
      fill(col, t, col, t, BLACK)
      fill(col, t + PAD, col, t + PAD, k)
      t = t + 1
  return t

// move_y() erases the ball, turns it at the top or the bottom wall, and moves it one row.
fun move_y():
  fill(x, y, x, y, BLACK)
  if (down != 0 && y + 1 == ROWS) || (down == 0 && y == 0): down = 1 - down
  if down != 0: y = y + 1
  else: y = y - 1

// move_x(row) turns the ball at a paddle and moves it one column, or a player gets a point. The
// paddle test uses the parameter row, not y. Then move_x paints the ball, if the game goes on. A
// point paints one more square in the row below the field: the squares of the left player from
// the left, and the squares of the right player from the right. After WIN points, the screen gets
// the color of the winner.
fun move_x(row):
  if x == 1 && right == 0:
    if left_top <= row && row < left_top + PAD:
      right = 1
      x = x + 1
    else:
      right_score = right_score + 1
      fill(COLS - right_score, ROWS, COLS - right_score, ROWS, RED)
      x = COLS >> 1
      y = ROWS >> 1
      if right_score == WIN:
        won = 2
        set_color(RED)
        clear_screen()
  else:
    if x + 2 == COLS && right != 0:
      if right_top <= row && row < right_top + PAD:
        right = 0
        x = x - 1
      else:
        left_score = left_score + 1
        fill(left_score - 1, ROWS, left_score - 1, ROWS, BLUE)
        x = COLS >> 1
        y = ROWS >> 1
        if left_score == WIN:
          won = 1
          set_color(BLUE)
          clear_screen()
    else:
      if right != 0: x = x + 1
      else: x = x - 1
  if won == 0: fill(x, y, x, y, WHITE)

// The memory starts with 0 in each word, thus the points and won start at 0.
fun setup():
  init()
  x = COLS >> 1
  y = ROWS >> 1
  left_top = (ROWS - PAD) >> 1
  right_top = (ROWS - PAD) >> 1
  right = 1
  down = 1
  tick = SPEED
  draw()

// The left paddle uses UP (bit 2 of key) and DOWN (bit 4). The right paddle uses BUT1 (bit 0)
// and BUT2 (bit 1). row keeps the row of the ball before move_y: the player sees the ball in
// this row, thus the paddle test of move_x uses it. After a win, the game does not change until a
// reset.
fun loop(key):
  if won == 0:
    left_top = paddle(left_top, key & 4, key & 16, 0, BLUE)
    right_top = paddle(right_top, key & 1, key & 2, COLS - 1, RED)
    tick = tick - 1
    if tick == 0:
      tick = SPEED
      var row = y
      move_y()
      move_x(row)
  wait(PAUSE)
"

/-- The program of the game for `c`, with the library for the screen of `c`. -/
def program (c : Config) : Except String Lang.Program :=
  Lang.parse (Lang.library c.width c.height c.turns) (game c)

/-- The program of the core language. -/
def core (c : Config) : Except String CoreLang.Program := program c >>= Lang.lower

/-- The program for the ROM. -/
def rom (c : Config) : Except String Asm.Program := core c >>= Compiler.compile

end Pong
