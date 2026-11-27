/-! # The library

The library is the "operating system" of the computer: a source text in the language, with no
assembly routine. -/

namespace Lang

/-- The number of iterations of the inner loop of `wait` for one millisecond on the board. The
board clocks the computer at 25 MHz, and one instruction takes 2 clock cycles, thus one
millisecond is 12500 instructions. A simulation of the compiled code on `Isa.Ports.step` shows
that one iteration of the inner loop takes 11 instructions. 12500 / 11, rounded up, is 1137. The
outer loop adds 19 instructions to each millisecond, thus a millisecond of `wait` takes 12526
instructions. The delay test of `Compile/Test.lean` runs the compiled `wait` with this value.

If a new clock or a new compiler makes the delay too short, the test fails the build. -/
def boardTurns : Nat := 1137

/-- The library for a screen of `w` x `h` pixels. `turns` iterations of the inner loop of `wait`
take at least one millisecond. `parse` parses the library before the source of each program.
Thus each program contains all functions, variables, and constants of the library, also the
unused ones. The port variables `ctl`, `mosi`, and `sck` and the call `buttons()` remain
available to each program.

The board has a screen of 320 x 240 pixels and needs `boardTurns`. A test uses a small screen and
few iterations, for example `library 8 4 2`, because the interpreter is too slow to fill 76800
pixels or wait 350 ms in a test. -/
def library (w h turns : Nat) : String := s!"const WIDTH : u16 = {w}
const HEIGHT : u16 = {h}

// The color of draw_rect and clear_screen, with 16 bits for each pixel. Black is 0x0000, and
// blue is 0x001F.
var color : u16

// a * b, modulo 2^16. The ISA has no multiply instruction, thus a * b calls this function. It
// adds a << k for each bit k of b. The loop stops after the highest bit of b that is 1, or after
// bit 15, when m is 0.
fun *(a: u16, b: u16) : u16 =
  var r : u16 = 0
  var x : u16 = a
  var m : u16 = 1
  while m != 0 && m <= b:
    if b & m != 0: r = r + x
    x = x << 1
    m = m << 1
  r

// send8(b) sends bits 7 to 0 of b, bit 7 first. sck must be 0 before the call, and it is 0
// after it. The display reads mosi at each rising edge of sck. The MOSI pin is bit 7 of its port
// word, thus mosi = b gives the first bit. Then a shift of mosi moves the next bit to bit 7. The
// 8 copies of the code have no loop, because a loop adds a test and a counter to each bit.
fun send8(b: u16) : unit =
  mosi = b
  sck = 1
  sck = 0
  mosi = mosi << 1
  sck = 1
  sck = 0
  mosi = mosi << 1
  sck = 1
  sck = 0
  mosi = mosi << 1
  sck = 1
  sck = 0
  mosi = mosi << 1
  sck = 1
  sck = 0
  mosi = mosi << 1
  sck = 1
  sck = 0
  mosi = mosi << 1
  sck = 1
  sck = 0
  mosi = mosi << 1
  sck = 1
  sck = 0

// cmd(b) sends bits 7 to 0 of b as a command: ctl = 4 is dc 0, cs 0, and LED1 on.
fun cmd(b: u16) : unit =
  ctl = 4
  send8(b)

// data(b) sends bits 7 to 0 of b as data: ctl = 5 is dc 1.
fun data(b: u16) : unit =
  ctl = 5
  send8(b)

// data16(w) sends the 16 bits of w as data, the high byte first.
fun data16(w: u16) : unit =
  data(w >> 8)
  data(w)

// wait(ms) waits at least ms milliseconds. The display needs a minimum delay after some commands.
// The number of turns of the inner loop for one millisecond comes from the clock and from the
// compiled code of the loop. One loop is not sufficient, because a counter has 16 bits.
fun wait(ms: u16) : unit =
  for i < ms:
    var n : u16 = {turns}
    while n > 0: n = n - 1

// The start sequence of the ILI9341 display: reset, sleep out, the direction (landscape and the
// BGR order), the pixel format (16 bits for each pixel), and display on. The delays are the
// delays of Demo.lean, which runs on this display.
fun init() : unit =
  cmd(0x01)
  wait(150)
  cmd(0x11)
  wait(150)
  cmd(0x36)
  data(0x28)
  cmd(0x3A)
  data(0x55)
  cmd(0x29)
  wait(50)

fun set_color(c: u16) : unit =
  color = c

// draw_rect fills the rectangle with the corners (x1, y1) and (x2, y2), the corners included,
// with color. 0x2A sets the first and the last column, 0x2B the rows, and 0x2C starts the
// pixels. It needs x1 <= x2 and y1 <= y2. If x1 > x2, the size wraps: draw_rect(4, 0, 2, 0)
// sends 65535 pixels. A pixel is the high byte hi of color, then the low byte: data(color)
// sends only bits 7 to 0. The function calculates hi one time, because >> 8 is 8 instructions.
fun draw_rect(x1: u16, y1: u16, x2: u16, y2: u16) : unit =
  cmd(0x2A)
  data16(x1)
  data16(x2)
  cmd(0x2B)
  data16(y1)
  data16(y2)
  cmd(0x2C)
  val hi : u16 = color >> 8
  for j < y2 - y1 + 1:
    for i < x2 - x1 + 1:
      data(hi)
      data(color)

// clear_screen() fills the screen with color.
fun clear_screen() : unit =
  draw_rect(0, 0, WIDTH - 1, HEIGHT - 1)

// The input word. The buttons are bits 2 to 5: UP 4, RIGHT 8, DOWN 16, and LEFT 32.
fun key_press() : u16 = buttons()
"

end Lang
