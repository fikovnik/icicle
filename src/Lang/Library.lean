/-! # The library

The library is the "operating system" of the computer: a source text in the language, with no
assembly routine. -/

namespace Lang

/-- The library for a screen of `w` x `h` pixels. `parse` parses it before the source of each
program. Thus each program contains all functions, variables, and constants of the library, also
the unused ones. The port variables `ctl`, `mosi`, and `sck` and the call `buttons()` remain
available to each program.

The board has a screen of 320 x 240 pixels. A test uses a small screen, for example
`library 8 4`, because the interpreter is too slow to fill 76800 pixels in a test.

`init` has no delays yet. On the board, the display needs a delay after some commands:
`Demo.lean` waits 150 ms after the reset, 150 ms after "sleep out", and 50 ms after "display on".
A delay loop needs the instruction count of one loop iteration, and only the compiler knows that
number. -/
def library (w h : Nat) : String := s!"const WIDTH : u16 = {w}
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

// send(w, n) sends the top n bits of w, bit 15 first. The display reads mosi at each rising edge
// of sck. The MOSI pin is bit 7 of its port word, and the language has no shift to the right.
// Thus send tests bit 15 and writes 0x80 or 0.
fun send(w: u16, n: u16) : unit =
  var x : u16 = w
  for i < n:
    mosi = if x & 0x8000 != 0: 0x80 else: 0
    sck = 1
    sck = 0
    x = x << 1

// cmd(b) sends bits 7 to 0 of b as a command: ctl = 4 is dc 0, cs 0, and LED1 on.
fun cmd(b: u16) : unit =
  ctl = 4
  send(b << 8, 8)

// data(b) sends bits 7 to 0 of b as data: ctl = 5 is dc 1.
fun data(b: u16) : unit =
  ctl = 5
  send(b << 8, 8)

// data16(w) sends the 16 bits of w as data, the high byte first.
fun data16(w: u16) : unit =
  ctl = 5
  send(w, 16)

// The start sequence of the ILI9341 display: reset, sleep out, the direction (landscape and the
// BGR order), the pixel format (16 bits for each pixel), and display on. It has no delays.
fun init() : unit =
  cmd(0x01)
  cmd(0x11)
  cmd(0x36)
  data(0x28)
  cmd(0x3A)
  data(0x55)
  cmd(0x29)

fun set_color(c: u16) : unit =
  color = c

// draw_rect fills the rectangle with the corners (x1, y1) and (x2, y2), the corners included,
// with color. 0x2A sets the first and the last column, 0x2B the rows, and 0x2C starts the
// pixels. It needs x1 <= x2 and y1 <= y2. If x1 > x2, the size wraps: draw_rect(4, 0, 2, 0)
// sends 65535 pixels.
fun draw_rect(x1: u16, y1: u16, x2: u16, y2: u16) : unit =
  cmd(0x2A)
  data16(x1)
  data16(x2)
  cmd(0x2B)
  data16(y1)
  data16(y2)
  cmd(0x2C)
  for j < y2 - y1 + 1:
    for i < x2 - x1 + 1:
      data16(color)

// clear_screen() fills the screen with color.
fun clear_screen() : unit =
  draw_rect(0, 0, WIDTH - 1, HEIGHT - 1)

// The input word. The buttons are bits 2 to 5: UP 4, RIGHT 8, DOWN 16, and LEFT 32.
fun key_press() : u16 = buttons()
"

end Lang
