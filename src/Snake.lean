import Compile
import Lang.Parser

/-!
# Snake

The game is source text in the language of `Lang/Parser.lean`. `load` parses it after the library
of `Lang/Library.lean`, and `Compile.compile` compiles the result to the ROM program. The text is a
function of a configuration: the board and the tests use the same game on screens of different
sizes.

The screen has a status row at the top and the field below it. The status row shows the hearts at
the left and the score at the right. On the board, the field has 20 x 14 cells of 16 x 16 pixels,
and the status row is 16 pixels high. Thus the screen is a grid of 20 x 15 cells.

The tests are in `Snake/Test.lean`.
-/

namespace Snake

/-- The parameters that differ between the board and the tests.

* `cols` and `rows`: the field size in cells. `cols` is at most 31 and `rows` at most 16, because
  a cell is one word with the column in bits 4 to 0 and the row in bits 8 to 5. A step over an
  edge must give an out-of-range column or row.
* `shift`: a cell has `2 ^ shift` x `2 ^ shift` pixels.
* `unit`: the size in pixels of one unit of a heart and of a digit. The status row is
  `5 * unit + 1` pixels high.
* `pause`: the duration of one poll in milliseconds. A move takes 20 polls, or fewer when the
  score is high.
* `ring`: the size in words of the ring buffer of the snake, a power of two and at least 4. It is
  the maximum length of the snake, and it must be smaller than `cols * rows`. Thus a free cell for
  the food always exists.
* `turns`: the parameter of `library`, the iterations of the inner loop of `wait` for one
  millisecond. -/
structure Config where
  (cols rows shift unit pause ring turns : Nat)

/-- The board: a field of 20 x 14 cells of 16 pixels and a status row of 16 pixels, thus 320 x 240
pixels. A move takes at least 20 polls of 10 ms at the start. -/
def board : Config :=
  { cols := 20, rows := 14, shift := 4, unit := 3, pause := 10, ring := 256,
    turns := Lang.boardTurns }

/-- The tests: a field of 16 x 5 cells of 2 pixels and a status row of 6 pixels, thus 32 x 16
pixels. A small screen and a short `wait` make a test of many moves fast. The ring buffer has 8
words, thus a test can reach the maximum length. -/
def sim : Config :=
  { cols := 16, rows := 5, shift := 1, unit := 1, pause := 1, ring := 8, turns := 1 }

/-- The width and the height of the screen in pixels. -/
def Config.width (c : Config) : Nat := c.cols * 2 ^ c.shift
def Config.height (c : Config) : Nat := 5 * c.unit + 1 + c.rows * 2 ^ c.shift

/-- The text of the game for the configuration `c`. -/
def game (c : Config) : String := s!"// Snake: a status row at the top, and the field below it.
// A cell of the field is one word: the row in bits 8 to 5 and the column in bits 4 to 0. Thus
// the cell is 32 * row + column.

const COLS : u16 = {c.cols}
const ROWS : u16 = {c.rows}
const SHIFT : u16 = {c.shift}
const CELL : u16 = 1 << SHIFT
const U : u16 = {c.unit}
const U2 : u16 = 2 * U
const U3 : u16 = 3 * U
const U4 : u16 = 4 * U
const TOP : u16 = 5 * U + 1
const PAUSE : u16 = {c.pause}
const POLLS : u16 = 20
const RING : u16 = {c.ring}
const MASK : u16 = RING - 1
const START : u16 = (ROWS >> 1 << 5) + 1

const UP : u16 = 0
const RIGHT : u16 = 1
const DOWN : u16 = 2
const LEFT : u16 = 3

// Colors with 16 bits for each pixel. With the start sequence of the library, blue is 0x001F.
// Thus bits 4 to 0 are blue, bits 10 to 5 are green, and bits 15 to 11 are red.
const BLACK : u16 = 0x0000
const WHITE : u16 = 0xFFFF
const GRAY : u16 = 0x4208
const RED : u16 = 0xF800
const DARK_RED : u16 = 0x8000
const YELLOW : u16 = 0xFFE0
const CYAN : u16 = 0x07FF
const HEAD : u16 = 0x07E0
const BODY : u16 = 0x03E0

// The snake is in the ring from the tail to the head: the head is ring[head], and the tail is
// ring[(head - len + 1) & MASK]. Each index of ring is a value & MASK, thus less than RING,
// because RING is a power of two. The only other index is a loop variable below 3 in start, and
// RING is at least 4. dir is the direction of the last move, and turn is the direction of the
// next move. food is the cell of the food, and points is its value. seed is the word of the
// shift register, and it is never 0.
var ring : u16[RING]
var head : u16
var len : u16
var dir : u16
var turn : u16
var food : u16
var points : u16
var seed : u16 = 0xACE1
var hearts : u16

// The score has a decimal digit in each word, the ones in score[0]. shown has the digits on the
// screen, and 10 is a digit that is not on the screen. Each index of score and shown is a loop
// variable below 3, or 1 more than a loop variable below 2.
var score : u16[3]
var shown : u16[3]

// random() gives the next word of a shift register with feedback (taps 0xB400). The words go
// through all 65535 values that are not 0. The language has no xor: a ^ b is (a | b) - (a & b).
fun random() : u16 =
  val s : u16 = seed >> 1
  val t : u16 = if seed & 1 != 0: 0xB400 else: 0
  seed = (s | t) - (s & t)
  seed

// paint(c, k) fills the cell c of the field with the color k.
fun paint(c: u16, k: u16) : unit =
  val x : u16 = (c & 31) << SHIFT
  val y : u16 = TOP + (c >> 5 << SHIFT)
  set_color(k)
  draw_rect(x, y, x + CELL - 1, y + CELL - 1)

// next(c, d) is the cell next to c in the direction d. A step over an edge gives a cell that is
// not in the field.
fun next(c: u16, d: u16) : u16 =
  if d == UP: c - 32 else:
  if d == RIGHT: c + 1 else:
  if d == DOWN: c + 32 else: c - 1

// in_field(c) is true if the cell c is in the field. COLS is less than 32, thus a step to the
// right of the last column gives a column out of range. A step to the left of column 0 gives
// column 31. A step up from row 0 gives a row above 2000.
fun in_field(c: u16) : bool = c & 31 < COLS && c >> 5 < ROWS

// on_snake(c, k) is true if the snake fills the cell c. The test does not examine the last k
// cells at the tail.
fun on_snake(c: u16, k: u16) : bool =
  var hit : bool = false
  for i < len - k:
    if ring[(head - i) & MASK] == c: hit = true
  hit

// The color of food with the value p.
fun food_color(p: u16) : u16 = if p == 1: RED else: if p == 2: YELLOW else: CYAN

// place_food() puts food on a free cell, and draws it. The bits 8 to 0 of a random word give the
// cell, and the bits 15 to 13 give the value: 1 (red) for 0 to 4, 2 (yellow) for 5 and 6, and 5
// (cyan) for 7. The loop stops: in 65535 words, the shift register gives each value of the bits
// 8 to 0, and the snake has at most RING cells, fewer than the cells of the field.
fun place_food() : unit =
  var r : u16 = random()
  while !in_field(r & 511) || on_snake(r & 511, 0): r = random()
  food = r & 511
  val v : u16 = r >> 13
  points = if v < 5: 1 else: if v < 7: 2 else: 5
  paint(food, food_color(points))

// The segments of the digit d, one bit for each segment: bit 0 is the top segment a, then b, c,
// d, e, and f clockwise, and bit 6 is the middle segment g.
fun segments(d: u16) : u16 =
  if d == 0: 0x3F else: if d == 1: 0x06 else: if d == 2: 0x5B else: if d == 3: 0x4F else:
  if d == 4: 0x66 else: if d == 5: 0x6D else: if d == 6: 0x7D else: if d == 7: 0x07 else:
  if d == 8: 0x7F else: 0x6F

// bar(x, x1, y1, x2, y2) fills the units from (x1, y1) to (x2, y2), the corners included, of a
// digit with the left edge x. The arguments are pixels, and a unit is U x U pixels.
fun bar(x: u16, x1: u16, y1: u16, x2: u16, y2: u16) : unit =
  draw_rect(x + x1, 1 + y1, x + x2 + U - 1, 1 + y2 + U - 1)

// bars(x, m) draws the segments of the mask m in the current color. A digit has 3 x 5 units, and
// a segment is a bar of 3 units. Two segments share the unit at their corner.
fun bars(x: u16, m: u16) : unit =
  if m & 1 != 0: bar(x, 0, 0, U2, 0)
  if m & 2 != 0: bar(x, U2, 0, U2, U2)
  if m & 4 != 0: bar(x, U2, U2, U2, U4)
  if m & 8 != 0: bar(x, 0, U4, U2, U4)
  if m & 16 != 0: bar(x, 0, U2, 0, U4)
  if m & 32 != 0: bar(x, 0, 0, 0, U2)
  if m & 64 != 0: bar(x, 0, U2, U2, U2)

// digit(x, d) draws the digit d with the left edge x. It draws the segments that are off in
// black first, thus a corner that a segment that is on shares stays white.
fun digit(x: u16, d: u16) : unit =
  val m : u16 = segments(d)
  set_color(BLACK)
  bars(x, 127 - m)
  set_color(WHITE)
  bars(x, m)

// show_score() draws each digit of the score that is not on the screen. The ones are at the
// right edge.
fun show_score() : unit =
  var x : u16 = WIDTH - U4
  for i < 3:
    if score[i] != shown[i]:
      digit(x, score[i])
      shown[i] = score[i]
    x = x - U4

// add(p) adds p points to the score, for p at most 9. A digit above 9 gives a carry to the next
// digit. The score stops at 999.
fun add(p: u16) : unit =
  score[0] = score[0] + p
  for i < 2:
    if score[i] > 9:
      score[i] = score[i] - 10
      score[i + 1] = score[i + 1] + 1
  if score[2] > 9:
    for i < 3: score[i] = 9

// heart(i, k) draws the heart i (0, 1, or 2) of the status row in the color k. It has 5 x 4
// units: two parts at the top, a full row, a row of 3 units, and a point of 1 unit.
fun heart(i: u16, k: u16) : unit =
  val x : u16 = U + i * (6 * U)
  set_color(k)
  draw_rect(x + U, U, x + U2 - 1, U2 - 1)
  draw_rect(x + U3, U, x + U4 - 1, U2 - 1)
  draw_rect(x, U2, x + 5 * U - 1, U3 - 1)
  draw_rect(x + U, U3, x + U4 - 1, U4 - 1)
  draw_rect(x + U2, U4, x + U3 - 1, 5 * U - 1)

// steer(k) takes a pushed button of the input word k as the direction of the next move. UP is
// 4, RIGHT 8, DOWN 16, and LEFT 32. The direction back into the neck has no effect: a button
// for the direction opposite to the last move does nothing. If more buttons are pushed, the
// last one in this order wins.
fun steer(k: u16) : unit =
  if k & 4 != 0 && dir != DOWN: turn = UP
  if k & 8 != 0 && dir != LEFT: turn = RIGHT
  if k & 16 != 0 && dir != UP: turn = DOWN
  if k & 32 != 0 && dir != RIGHT: turn = LEFT

// move() moves the snake one cell in the direction turn, and gives false if the head hits a wall
// or the body. The tail leaves its cell in the same move, thus the head can go into it. Food
// makes the snake one cell longer, but not longer than RING: at the maximum length, the snake
// eats and gets the points, and the tail moves. The move draws only the cells that change. A hit
// paints the head red.
fun move() : bool =
  dir = turn
  val c : u16 = next(ring[head], dir)
  val ok : bool = in_field(c) && !on_snake(c, 1)
  if ok:
    if c == food && len < RING: len = len + 1
    else: paint(ring[(head - len + 1) & MASK], BLACK)
    paint(ring[head], BODY)
    head = (head + 1) & MASK
    ring[head] = c
    paint(c, HEAD)
    if c == food:
      add(points)
      show_score()
      place_food()
  else: paint(ring[head], RED)
  ok

// pace() is the number of polls that a move does not do: 1 for each 10 points of the score, at
// most 9. Thus the snake goes faster when the score grows.
fun pace() : u16 = if score[2] > 0: 9 else: score[1]

// start() clears the field, puts the snake with 3 cells in the middle row from column 1, with the
// direction to the right, and puts the food. It draws the digits of the score that are not on the
// screen.
fun start() : unit =
  set_color(BLACK)
  draw_rect(0, TOP, WIDTH - 1, HEIGHT - 1)
  len = 3
  head = 2
  for i < 3:
    ring[i] = START + i
    paint(START + i, if i == 2: HEAD else: BODY)
  dir = RIGHT
  turn = RIGHT
  place_food()
  show_score()

// life() plays from the start place until the snake hits a wall or itself. Before each move,
// it waits PAUSE ms and reads the buttons POLLS - pace() times. Thus two reads are PAUSE ms
// apart, or PAUSE ms and the work of a move. A longer push is not lost: on the board, a push
// of 33 ms is sufficient (10 ms and at most 23 ms for a move with food). The shift register also
// runs at each read, thus the food depends on the time of each push.
fun life() : unit =
  start()
  var ok : bool = true
  while ok:
    for i < POLLS - pace():
      wait(PAUSE)
      steer(key_press())
      random()
    ok = move()

// game_over() fills the field with dark red, and the score stays. Then it waits until no button
// is pushed, and then for a push.
fun game_over() : unit =
  set_color(DARK_RED)
  draw_rect(0, TOP, WIDTH - 1, HEIGHT - 1)
  while key_press() != 0: wait(PAUSE)
  while key_press() == 0:
    wait(PAUSE)
    random()

// A game has 3 hearts. A hit costs a heart: the hit stays on the screen for 100 * PAUSE ms, and
// then the snake starts again. The score stays.
fun main() : unit =
  init()
  while true:
    set_color(BLACK)
    draw_rect(0, 0, WIDTH - 1, TOP - 1)
    hearts = 3
    for i < 3:
      score[i] = 0
      shown[i] = 10
      heart(i, RED)
    while hearts > 0:
      life()
      hearts = hearts - 1
      heart(hearts, GRAY)
      wait(100 * PAUSE)
    game_over()
"

/-- The core program of the game for `c`, with the library for the screen of `c`. -/
def program (c : Config) : Except String Lang.Program :=
  Lang.load (game c) (Lang.library c.width c.height c.turns)

/-- The program for the ROM. -/
def rom (c : Config) : Except String Asm.Program := (program c).bind Compile.compile

end Snake
