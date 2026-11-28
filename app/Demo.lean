import Asm
import Isa.Ports
import Isa.Stack
import Verilog.Board

/-!
# The test program of the board

The program tests the display and the buttons:

1. It initializes the ILI9341 display: software reset, sleep out, the orientation, the pixel
   format, and display on, each with its delay.
2. It clears the screen to black and draws a blue rectangle at the center. LED1 is on from the
   first command: it shows that the program runs.
3. In each frame of an infinite loop, UP, DOWN, LEFT, and RIGHT move the rectangle by 5 pixels.
   It stops at each edge of the screen. A move fills the old rectangle with black and draws the new
   rectangle. Then the frame waits 20 ms. `BUT1`, `BUT2`, and LED2 are unused.

The computer has no serial transmitter: the program bit-bangs each bit through the port words of
`Isa/Ports.lean`. The display samples `mosi` at each rising edge of `sck`, bit 7 first. It samples
`dc` with the last bit of a byte: 0 is a command, and 1 is data. `cs` stays 0. A pixel takes 147
instructions, thus at 25 MHz the black screen takes 0.9 s, and a move takes 14 ms.

The data words 0 and 1 hold the corner `(x, y)` of the rectangle, and 2 and 3 hold its size. 4 and
5 hold the high byte and the low byte of its color. 6 and 7 hold the corner after the move of a
frame.
-/

namespace Demo
open Isa Asm
open Isa.Ports (ctlAddr mosiAddr sckAddr inAddr)

/-- The parameters that differ between the board and the test. `range` is correct only for a
screen of at most 512 pixels on each axis. -/
structure Config where
  kHz : Nat
  (width height rectW rectH : Word)

/-- The board: a screen of 320 x 240 pixels in landscape. The rectangle is not a square, thus
swapped axes are visible. The step 5 divides the initial corner (145, 110) and the ranges 0 to 290
and 0 to 220. Thus the last step puts the rectangle exactly at the edge. -/
def board : Config := { kHz := Hw.Board.kHz, width := 320, height := 240, rectW := 30, rectH := 20 }

/-- The test: a small screen and a slow clock, for a short run. The corner starts at (5, 5) in the
range 0 to 10. Thus one step goes to an edge, and two steps go to the opposite edge. -/
def sim : Config := { kHz := 10, width := 13, height := 12, rectW := 3, rectH := 2 }

/-- Busy-wait at least `ms` milliseconds: the delays of the display are minimum delays. An
iteration of the empty inner loop takes 5 instructions, or 10 cycles, thus `c.kHz / 10` iterations
take one millisecond. A counter has 16 bits, thus one loop is not sufficient: 150 ms at 25 MHz are
375000 iterations. The division removes at most 9 cycles from each millisecond, and the outer loop
adds 18 cycles. -/
def wait (c : Config) (ms : Word) : List Instr :=
  times (pushConst ms) (times (pushConst (.ofNat 16 (c.kHz / 10))) [])

/-- The routine that sends bits 7 to 0 of the word below the return address, bit 7 first. It takes
66 instructions. `sck` must be 0 before the call, and it is 0 after it. After the call, the caller
drops the result and the word.

The ISA has no swap and no shift to the left. Thus `dup2nd` puts a copy of the word on top, `dup`
and `add` shift the copy left, and `ret` keeps it as the result. The MOSI pin is bit 7 of its port
word, thus the first bit goes to the pin with no shift. The display samples `mosi` at the rising
edge of `sck`, thus each unrolled block writes MOSI first. A rolled loop is slower: the body of
`times` cannot change the word below its counter, thus one of them must be in a data word. Then a
byte takes 135 instructions in place of 70, and the black screen 1.7 s in place of 0.9 s. -/
def send : List Instr :=
  .dup2nd :: (List.replicate 8 [.dup, .swa mosiAddr.toNat, .push 1, .swa sckAddr.toNat,
    .push 0, .swa sckAddr.toNat, .dup, .alu .add]).flatten ++ [.ret]

/-- Send bits 7 to 0 of the word that the block `v` pushes, with the routine `send` at the address
`s`. The stack does not change, and the block takes 69 instructions more than `v`. -/
def byte (s : PAddr) (v : List Instr) : List Instr := v ++ [.call s, .drop, .drop]

/-- LED1: bit 2 of the control word. -/
def led1 : BitVec 15 := 4

/-- Send the command byte `b` with `dc` 0, then the bytes that the blocks `args` push, with `dc` 1.
The other bits of the control word are constant: `cs` 0, LED1 on, and LED2 off. Thus each write is
the constant `led1` plus `dc`. -/
def cmd (s : PAddr) (b : BitVec 15) (args : List (List Instr)) : List Instr :=
  [.push led1, .swa ctlAddr.toNat] ++ byte s [.push b] ++ [.push (led1 + 1), .swa ctlAddr.toNat] ++
    args.flatMap (byte s)

/-- The four data bytes of `0x2A` or `0x2B`: the first and the last coordinate of a range, each high
byte first. The blocks `v` and `n` push the first coordinate and the length. A comparison with
`ltu` gives the high byte: 1 above 255, else 0. This is correct only below 512. Eight `shr`
instructions give the high byte of each word, but the comparison is shorter. `send` sends only
bits 7 to 0, thus the coordinate is its own low byte. -/
def range (v n : List Instr) : List (List Instr) :=
  let e := v ++ n ++ [.alu .add, .push 1, .alu .sub]
  [.push 255 :: v ++ [.alu .ltu], v, .push 255 :: e ++ [.alu .ltu], e]

/-- The routine that fills the rectangle of the data words 0 to 5. The caller drops one word after
the call. The arguments are data words, because the loops read them, and no instruction reads a
stack word below the two counters. `0x2A` sets the column range, `0x2B` the row range, and `0x2C`
starts the pixel data. `ret` takes the return address from below the top word, thus `dup` makes a
dummy result. -/
def rect (s : PAddr) : List Instr :=
  cmd s 0x2A (range (load 0) (load 2)) ++ cmd s 0x2B (range (load 1) (load 3)) ++ cmd s 0x2C [] ++
    times (load 3) (times (load 2) (byte s (load 4) ++ byte s (load 5))) ++ [.dup, .ret]

/-- Move the coordinate in the data word `pos` by 5 pixels, into the data word `new`. With no move,
`axis` does not write `new`, thus `new` must hold `pos` before `axis`. The move occurs only if
exactly one of the buttons `minus` and `plus` is pressed. The result must be at most `max`. A
result below 0 wraps around to a number above `max`, thus one unsigned comparison with `ltu` stops
the rectangle at both edges. -/
def axis (minus plus : BitVec 15) (pos : DAddr) (new : BitVec 12) (max : Word) : List Instr :=
  let move (b : BitVec 15) (op : AluOp) :=
    let v := load pos ++ [.push 5, .alu op]
    load inAddr ++ [.push (minus ||| plus), .alu .and, .push b, .alu .eq] ++ v ++
      pushConst (max + 1) ++ [.alu .ltu, .alu .and] ++ ifNonzero (v ++ [.swa new])
  move minus .sub ++ move plus .add

/-- The program for the configuration `c`. The initialization sequence and its delays worked on
this display in the earlier project. `0x36 0x28` selects landscape and the BGR order, and
`0x3A 0x55` selects 16 bits per pixel. Black is `0x0000`, and blue is `0x001F`. The buttons are
bits 2 to 5 of the input word. -/
def program (c : Config) : Except String Program := assemble do
  let (up, right, down, left) := (4, 8, 16, 32)
  let s ← routine "send" send
  let r ← routine "rect" (rect s)
  -- No instruction gives the high byte of a word, thus Lean calculates the two bytes of `color`.
  let box (color : Word) := store 4 (color / 256) ++ store 5 (color % 256) ++ [.call r, .drop]
  -- `axis` moves a copy of the corner, because the black fill uses the old corner. The two
  -- differences are 0 only if no axis moved.
  let frame := load 0 ++ [.swa 6] ++ load 1 ++ [.swa 7] ++
    axis left right 0 6 (c.width - c.rectW) ++ axis up down 1 7 (c.height - c.rectH) ++
    load 6 ++ load 0 ++ [.alu .sub] ++ load 7 ++ load 1 ++ [.alu .sub, .alu .or] ++
    ifNonzero (box 0 ++ load 6 ++ [.swa 0] ++ load 7 ++ [.swa 1] ++ box 0x001F) ++ wait c 20
  routine "main" (cmd s 0x01 [] ++ wait c 150 ++ cmd s 0x11 [] ++ wait c 150 ++
    cmd s 0x36 [[.push 0x28]] ++ cmd s 0x3A [[.push 0x55]] ++ cmd s 0x29 [] ++ wait c 50 ++
    store 0 0 ++ store 1 0 ++ store 2 c.width ++ store 3 c.height ++ box 0 ++
    store 0 ((c.width - c.rectW) / 2) ++ store 1 ((c.height - c.rectH) / 2) ++ store 2 c.rectW ++
    store 3 c.rectH ++ box 0x001F ++ frame ++ [.jmp (0 - .ofNat 12 frame.length)])

end Demo
