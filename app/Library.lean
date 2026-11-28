/-! # The library

The library is the "operating system" of the computer: a source text that `Lang.parse` parses
before each program. It initializes the display and fills rectangles. -/

namespace Lang

/-- The library for a screen of `w` x `h` pixels. `turns` iterations of the inner loop of `wait`
take at least one millisecond. -/
def library (w h turns : Nat) : String := s!"const WIDTH = {w}
const HEIGHT = {h}

// The color of draw_rect and clear_screen: 5 bits red, 6 bits green, 5 bits blue.
var color

// send8(b) sends bits 7 to 0 of b, bit 7 first. sck must be 0 before the call, and it is 0
// after it. The display reads mosi (bit 7 of its port word) at each rising edge of sck. The 8
// copies have no loop, because a loop adds a test and a counter to each bit.
fun send8(b):
  mosi = b; sck = 1; sck = 0; b = b << 1
  mosi = b; sck = 1; sck = 0; b = b << 1
  mosi = b; sck = 1; sck = 0; b = b << 1
  mosi = b; sck = 1; sck = 0; b = b << 1
  mosi = b; sck = 1; sck = 0; b = b << 1
  mosi = b; sck = 1; sck = 0; b = b << 1
  mosi = b; sck = 1; sck = 0; b = b << 1
  mosi = b; sck = 1; sck = 0; b = b << 1

// cmd(b) sends a command byte: ctl = 4 is dc 0, cs 0, and LED1 on. data(b) sends a data byte:
// ctl = 5 is dc 1.
fun cmd(b):
  ctl = 4; send8(b)

fun data(b):
  ctl = 5; send8(b)

// data16(w) sends the high byte of w, then the low byte.
fun data16(w):
  data(w >> 8); data(w)

// wait(ms) waits at least ms milliseconds. Two loops, because a counter has 16 bits.
fun wait(ms):
  for i < ms:
    for j < {turns}: skip

// The start sequence of the ILI9341 display: reset, sleep out, the direction (landscape and the
// BGR order), the pixel format (16 bits for each pixel), and display on.
fun init():
  cmd(0x01); wait(150)
  cmd(0x11); wait(150)
  cmd(0x36); data(0x28)
  cmd(0x3A); data(0x55)
  cmd(0x29); wait(50)

fun set_color(c):
  color = c

// draw_rect fills the rectangle from (x1, y1) to (x2, y2), the corners included, with color. It
// needs x1 <= x2 and y1 <= y2. 0x2A sets the columns, 0x2B the rows, and 0x2C starts the pixels.
// hi is calculated one time, because >> 8 is 8 instructions.
fun draw_rect(x1, y1, x2, y2):
  cmd(0x2A); data16(x1); data16(x2)
  cmd(0x2B); data16(y1); data16(y2)
  cmd(0x2C)
  var hi = color >> 8
  for j < y2 - y1 + 1:
    for i < x2 - x1 + 1:
      data(hi); data(color)

fun clear_screen():
  draw_rect(0, 0, WIDTH - 1, HEIGHT - 1)
"

end Lang
