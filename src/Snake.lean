import Lang.Parser
import Lang.Library
import Lang.Harness

/-! # Snake

The game is source text in the language. `Lang.parse` parses it after the library, `Lang.lower`
lowers it to the core language, and `Compile.compile` compiles the result to the ROM program. The
text is a function of a configuration: the board and the tests run the same game on screens of
different sizes.

The file also gives the data of the board test bench: the bytes that the display must receive,
and the button presses. `Emit.lean` emits the test bench. The tests are in `Snake/Test.lean`.
-/

namespace Snake
open Isa (Word)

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

def Config.width (c : Config) : Nat := c.cols <<< c.shift
def Config.height (c : Config) : Nat := c.rows <<< c.shift

/-- The board executes 12.5 million instructions per second (25 MHz, 2 cycles per instruction),
thus one millisecond is 12500 instructions. One iteration of the inner loop of `wait` takes 10
instructions, and the outer loop adds 16 instructions to each millisecond (measured in
`Snake/Test.lean`). -/
def boardTurns : Nat := 1250

/-- The full screen of 320 x 240 pixels: 20 x 15 cells of 16 x 16 pixels. -/
def board : Config :=
  { cols := 20, rows := 15, shift := 4, speed := 15, pause := 10, turns := boardTurns }

/-- A screen of 16 x 8 pixels and a short `wait`, thus a test of many frames is fast. -/
def sim : Config := { cols := 8, rows := 4, shift := 1, speed := 2, pause := 1, turns := 1 }

/-- The text of the game for the configuration `c`. -/
def game (c : Config) : String := s!"const COLS = {c.cols}
const ROWS = {c.rows}
const SHIFT = {c.shift}
const CELL = 1 << SHIFT
const SPEED = {c.speed}
const PAUSE = {c.pause}
const START = (ROWS >> 1 << 5) + 1

const UP = 0
const RIGHT = 1
const DOWN = 2
const LEFT = 3

const BLACK = 0
const GREEN = 0x07E0
const RED = 0xF800

// A cell of the grid is 32 * row + column. A word of the grid is 0 for a free cell, or a mark.
// The snake leaves each body cell in the direction d of the mark d + 1.
const WALL = 5
const FOOD = 6
const HEAD = 7

var grid[512]
var head
var tail
var dir
var turn
var tick
var random

fun paint(c, k):
  var x = (c & 31) << SHIFT
  var y = (c >> 5) << SHIFT
  set_color(k)
  draw_rect(x, y, x + CELL - 1, y + CELL - 1)

// next(c, d) is the cell next to c in the direction d. A step over an edge of the field goes to
// a wall: & 511 takes a step up from row 0 to row 15.
fun next(c, d):
  var n = c + 1
  if d == UP: n = c - 32
  if d == DOWN: n = c + 32
  if d == LEFT: n = c - 1
  return n & 511

// step_random() moves the shift register random one step. The taps are 0xB400, thus the words
// go through all 65535 values that are not 0. The language has no xor: a xor b is
// (a | b) - (a & b).
fun step_random():
  var s = random >> 1
  var t = 0
  if random & 1 != 0: t = 0xB400
  random = (s | t) - (s & t)

// free_cell() gives a free cell. It draws a new random cell until the cell is free, at most 64
// times. A draw is 9 steps of the shift register, thus the 9 bits of the cell are all new. One
// step only moves the bits one place to the right: after the wall cell 500 (column 20, row 15),
// the next cell is 250 or 506. On the board, 212 of the 512 cells are walls, thus 64 draws almost
// always find a free cell. If not, the result is the first free cell after the last draw. Thus if
// a free cell exists, the result is free.
fun free_cell():
  var c = random & 511
  for i < 64:
    if grid[c] != 0:
      for j < 9: step_random()
      c = random & 511
  if grid[c] != 0:
    for i < 512:
      if grid[c] != 0: c = (c + 1) & 511
  return c

fun place_food():
  var f = free_cell()
  grid[f] = FOOD
  paint(f, RED)

fun start():
  for i < 512:
    grid[i] = 0
    if i & 31 >= COLS || i >> 5 >= ROWS: grid[i] = WALL
  set_color(BLACK)
  clear_screen()
  for i < 3:
    grid[START + i] = RIGHT + 1
    paint(START + i, GREEN)
  grid[START + 2] = HEAD
  tail = START
  head = START + 2
  turn = RIGHT
  dir = RIGHT
  tick = SPEED
  place_food()

// move() moves the head into a free cell or into the food, else the game starts again. The
// tail cell is not free: the head cannot follow the tail.
fun move():
  dir = turn
  var n = next(head, dir)
  var c = grid[n]
  if c == 0 || c == FOOD:
    grid[head] = dir + 1
    head = n
    grid[n] = HEAD
    paint(n, GREEN)
    if c == FOOD: place_food()
    else:
      var d = grid[tail] - 1
      grid[tail] = 0
      paint(tail, BLACK)
      tail = next(tail, d)
  else: start()

fun setup():
  init()
  random = 0xACE1
  start()

// A button turns the snake, but not back into its neck. UP is bit 2 of key, RIGHT bit 3, DOWN
// bit 4, and LEFT bit 5. The shift register moves in each frame, thus the food depends on the
// time of each push.
fun loop(key):
  if key & 4 != 0 && dir != DOWN: turn = UP
  if key & 8 != 0 && dir != LEFT: turn = RIGHT
  if key & 16 != 0 && dir != UP: turn = DOWN
  if key & 32 != 0 && dir != RIGHT: turn = LEFT
  step_random()
  tick = tick - 1
  if tick == 0:
    tick = SPEED
    move()
  wait(PAUSE)
"

/-- The program of the game for `c`, with the library for the screen of `c`. -/
def program (c : Config) : Except String Lang.Program :=
  Lang.parse (Lang.library c.width c.height c.turns) (game c)

/-- The program of the core language. -/
def core (c : Config) : Except String CoreLang.Program := program c >>= Lang.lower

/-- The program for the ROM. -/
def rom (c : Config) : Except String Asm.Program := core c >>= Compile.compile

/-! ## The input of the test bench of the board

`Emit.lean` emits a test bench that runs the ROM of `sim` on the Verilog module `board`, with the
taps `benchTaps`. The bench compares each byte on the SPI pins with the bytes of the machine run
`bench`. The Verilog simulator is slow, thus the bench covers only `setup` and `benchFrames`
frames, with four moves. -/

/-- The taps of the bench: DOWN at frame 2, and RIGHT at frame 5. The input word of a frame has
UP 4, RIGHT 8, DOWN 16, and LEFT 32. -/
def benchTaps : List (Nat × Word) := [(2, 16), (5, 8)]

def benchFrames : Nat := 8

/-- The button pin of a tap. -/
def pin : Word → String
  | 4 => "BTN_UP" | 8 => "BTN_RIGHT" | 16 => "BTN_DOWN" | 32 => "BTN_LEFT" | _ => ""

/-- The button presses of the bench: a pin and a duration in instructions for each segment, in the
format of `Hw.Board.bench`. `reads` holds the instruction index of the read of each frame, and the
bench stops after `stop` instructions. A tap at the frame `k` holds its button from the midpoint
between the reads `k - 1` and `k` to the midpoint between the reads `k` and `k + 1`. Thus a small
delay on the board, for example from the synchronizers, has no effect. -/
def presses (reads : List Nat) (stop : Nat) : List (String × Nat) :=
  let mid (k : Nat) := (reads.getD (k - 1) 0 + reads.getD k 0) / 2
  let (t, ps) := benchTaps.foldl (fun (t, ps) (k, w) =>
    (mid (k + 1), ps ++ [("", mid k - t), (pin w, mid (k + 1) - mid k)])) (0, [])
  ps ++ [("", stop - t)]

/-- The bytes and the button presses of the bench, from the machine run of `sim` to the start of
the frame `benchFrames`. Frame `k` starts after `starts[k]` instructions. Its first instruction
pushes the address of the input word, and the second instruction reads the word. -/
def bench : Except String (List (Bool × Nat) × List (String × Nat)) := do
  let r ← Harness.frames (← core sim) (fun k => (benchTaps.lookup k).getD 0) benchFrames
  let starts := (r.instrs.scanl (· + ·) 0).tail
  return (Harness.bytes r.writes, presses (starts.map (· + 1)) (starts.getLastD 0))

end Snake
