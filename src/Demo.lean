import Asm
import Isa.Ports
import Isa.Stack
import Hw.Board

/-!
# Board test program

This program tests the display and buttons:

1. It initializes the ILI9341 display: software reset, sleep out, orientation, pixel format,
   and display on, each with its required delay.
2. It clears the screen to black and draws a blue rectangle at the center. LED1 turns on at the
   first command to show that the program is running.
3. In each frame of an infinite loop, UP, DOWN, LEFT, and RIGHT move the rectangle by 5 pixels.
   It stops at each screen edge. Each move fills the old rectangle with black and draws the new
   one, then the frame waits 20 ms. `BUT1`, `BUT2`, and LED2 are unused.

The computer has no serial transmitter, so the program bit-bangs each bit through the port
words in `Isa/Ports.lean`. The display samples `mosi` on each rising edge of `sck`, bit 7
first. It samples `dc` on the last bit of each byte (0 for command, 1 for data), and `cs` stays
0. A pixel takes 147 instructions, so at 25 MHz the black screen takes 0.9 s and a move takes
14 ms.

Data words 0 and 1 hold the rectangle corner `(x, y)`, and words 2 and 3 hold its size. Words 4
and 5 hold the high and low bytes of its color. Words 6 and 7 hold the corner after a frame
move.
-/

namespace Demo
open Isa Asm
open Isa.Ports (ctlAddr mosiAddr sckAddr inAddr)

/-- The parameters that differ between the board and the test. `range` is correct only for a
screen of at most 512 pixels on each axis. -/
structure Config where
  kHz : Nat
  (width height rectW rectH : Word)

/-- Board configuration: a 320 x 240 landscape screen. The rectangle is not square, so swapped
axes are visible. Step size 5 divides the initial corner (145, 110) as well as the ranges 0 to
290 and 0 to 220. As a result, the final step places the rectangle exactly at the edge. -/
def board : Config := { kHz := Hw.Board.kHz, width := 320, height := 240, rectW := 30, rectH := 20 }

/-- Test configuration: a small screen and a slow clock for a short run. The corner starts at
(5, 5) within the range 0 to 10. One step reaches an edge, and two steps reach the opposite
edge. -/
def sim : Config := { kHz := 10, width := 13, height := 12, rectW := 3, rectH := 2 }

/-- Busy-wait for at least `ms` milliseconds, because display delays are minimum delays. One
iteration of the empty inner loop takes 5 instructions (10 cycles), so `c.kHz / 10` iterations
take one millisecond. Because a counter is 16 bits wide, one loop is not enough: 150 ms at
25 MHz requires 375000 iterations. The integer division drops at most 9 cycles per millisecond,
and the outer loop adds 18 cycles. -/
def wait (c : Config) (ms : Word) : List Instr :=
  times (pushConst ms) (times (pushConst (.ofNat 16 (c.kHz / 10))) [])

/-- Routine that sends bits 7 to 0 of the word below the return address, bit 7 first. It takes
66 instructions. `sck` must be 0 before the call and returns to 0 afterward. After the call,
the caller drops both the result and the input word.

The ISA has no swap and no left shift. Instead, `dup2nd` copies the word to the stack top,
`dup` and `add` shift it left, and `ret` keeps it as the result. Because MOSI is bit 7 of its
port word, the first bit reaches the pin with no shift. The display samples `mosi` on the
rising edge of `sck`, so each unrolled block writes MOSI first. A rolled loop is slower because
the body of `times` cannot change the word below its counter. One of those values must then
stay in a data word. A byte then takes 135 instructions instead of 70, and the black screen
takes 1.7 s instead of 0.9 s. -/
def send : List Instr :=
  .dup2nd :: (List.replicate 8 [.dup, .swa mosiAddr.toNat, .push 1, .swa sckAddr.toNat,
    .push 0, .swa sckAddr.toNat, .dup, .alu .add]).flatten ++ [.ret]

/-- Send bits 7 to 0 of the word that the block `v` pushes, with the routine `send` at the address
`s`. The stack does not change, and the block takes 69 instructions more than `v`. -/
def byte (s : PAddr) (v : List Instr) : List Instr := v ++ [.call s, .drop, .drop]

/-- LED1: bit 2 of the control word. -/
def led1 : BitVec 15 := 4

/-- Send command byte `b` with `dc` at 0, then send the bytes pushed by `args` with `dc` at 1.
All other bits of the control word stay constant (`cs` 0, LED1 on, LED2 off), so each write
sends the constant `led1` plus `dc`. -/
def cmd (s : PAddr) (b : BitVec 15) (args : List (List Instr)) : List Instr :=
  [.push led1, .swa ctlAddr.toNat] ++ byte s [.push b] ++ [.push (led1 + 1), .swa ctlAddr.toNat] ++
    args.flatMap (byte s)

/-- The four data bytes for `0x2A` or `0x2B`: start and end coordinates of a range, high byte
first. Blocks `v` and `n` push the start coordinate and the length. An `ltu` comparison
computes the high byte (1 above 255, otherwise 0), which works only below 512. Eight `shr`
instructions give the high byte for any word, but the comparison is shorter. Because `send`
transmits only bits 7 to 0, the coordinate serves directly as its own low byte. -/
def range (v n : List Instr) : List (List Instr) :=
  let e := v ++ n ++ [.alu .add, .push 1, .alu .sub]
  [.push 255 :: v ++ [.alu .ltu], v, .push 255 :: e ++ [.alu .ltu], e]

/-- Routine that fills the rectangle specified in data words 0 to 5. The caller drops one word
after the call. Arguments live in data words because the loops read them and no instruction can
read a stack word below the two counters. `0x2A` sets the column range, `0x2B` sets the row
range, and `0x2C` starts pixel data. Because `ret` pops the return address from below the top
word, `dup` creates a dummy result. -/
def rect (s : PAddr) : List Instr :=
  cmd s 0x2A (range (load 0) (load 2)) ++ cmd s 0x2B (range (load 1) (load 3)) ++ cmd s 0x2C [] ++
    times (load 3) (times (load 2) (byte s (load 4) ++ byte s (load 5))) ++ [.dup, .ret]

/-- Move the coordinate in data word `pos` by 5 pixels and store the result in data word `new`.
With no move, `axis` does not write `new`, so `new` must hold `pos` beforehand. The move
happens only when exactly one of the buttons `minus` and `plus` is pressed. The result must be
at most `max`. A result below 0 wraps around above `max`, so one unsigned `ltu` comparison
stops the rectangle at both edges. -/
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
  -- No instruction extracts the high byte of a word, so Lean computes both bytes of `color`.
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

/-! ## The test -/

/-- The same state with data words 0 to 7 and the four port words stored in an association
list. All other data words are 0 and unused by the program. `Ports.step` wraps RAM in another
closure on each instruction, so reads traverse all of them. Without `flat`, this file takes
86 s instead of 1.6 s. -/
def flat (s : State) : State :=
  let ws := (List.range 8 ++ List.range' 0x400 4).map fun i =>
    (BitVec.ofNat 16 i, s.ram (.ofNat 16 i))
  { s with ram := fun a => (ws.lookup a).getD 0 }

/-- Instance search does not unfold `StackOk`. This instance unfolds it to two comparisons of
numbers, which `decide` evaluates. -/
instance {d rom n s} : Decidable (StackOk d rom n s) := inferInstanceAs (Decidable (_ ∧ _))

/-- Trace of `p` on `Ports.step`, with one instruction per input word in `xs`. Each entry
records the pins and whether the `Hw.run_computer` stack premise holds for the next
instruction. The ROM is a precomputed array because `Program.rom` re-encodes all the code on
every word lookup. Without the array, this file takes 20 s. -/
def trace (p : Program) (xs : List Word) : List (Ports.Pins × Bool) :=
  let a := Array.ofFn (n := 2048) fun i => p.rom (.ofNat 11 i)
  let rom := fun pc : PAddr => a.getD (pc.toNat % 2048) 0
  let ss := xs.scanl (fun s x => flat (Ports.step rom x s)) ⟨0, [], fun _ => 0⟩
  ss.map fun s => (Ports.pins s, decide (StackOk 255 rom 1028 s))

/-- The bits that the display samples from the pins `ps`: `dc` and `mosi` at each rising edge of
`sck`. The test is stricter than the display: `dc` must not change in a byte. -/
def edges (ps : List Ports.Pins) : List (Bool × Bool) :=
  (ps.zip ps.tail).filterMap fun (p, q) => if !p.sck && q.sck then some (q.dc, q.mosi) else none

/-- The bits of the bytes `bs`, bit 7 first, each with the `dc` level of its byte. -/
def bits (bs : List (Bool × Nat)) : List (Bool × Bool) :=
  bs.flatMap fun (dc, b) => (List.range 8).reverse.map fun i => (dc, b.testBit i)

/-- Each entry holds a pin, its bit in the input word, and a duration in instructions. The pin
`""` means no button. A button stays pressed for 3 or more frames after the rectangle reaches
the edge. As a result, a small timing shift (for example, from the board synchronizers) does
not change the output bytes. -/
def presses : List (String × Nat × Nat) :=
  [("", 0, 33000), ("BTN_RIGHT", 8, 6000), ("", 0, 1000), ("BTN_UP", 4, 6000), ("", 0, 1000),
    ("BTN_LEFT", 32, 9000), ("", 0, 1000), ("BTN_DOWN", 16, 9000), ("", 0, 1000)]

/-- Each command byte with `dc` 0, then its data bytes with `dc` 1. -/
def bytes (cs : List (Nat × List Nat)) : List (Bool × Nat) :=
  cs.flatMap fun (c, d) => (false, c) :: d.map ((true, ·))

/-- Display commands emitted by `rect` for corner `(x, y)`, size `w` x `h`, and `color`. Each
coordinate high byte is 0, so every coordinate must stay below 256. -/
def fill (x y w h color : Nat) : List (Nat × List Nat) :=
  [(0x2A, [0, x, 0, x + w - 1]), (0x2B, [0, y, 0, y + h - 1]),
    (0x2C, (List.replicate (w * h) [color / 256, color % 256]).flatten)]

/-- The bytes that the display must receive from `sim` with `presses`: initialization, the
black screen, and the rectangle at each corner in `cs`. RIGHT moves it once to the edge, UP
once, LEFT twice, and DOWN twice. Each move fills the old rectangle with black and draws the
new rectangle in blue. A frame at an edge sends no bytes. The board test bench also uses this
list. -/
def want : List (Bool × Nat) :=
  let cs := [(5, 5), (10, 5), (10, 0), (5, 0), (0, 0), (0, 5), (0, 10)]
  bytes ([(0x01, []), (0x11, []), (0x36, [0x28]), (0x3A, [0x55]), (0x29, [])] ++ fill 0 0 13 12 0 ++
    fill 5 5 3 2 31 ++ (cs.zip cs.tail).flatMap fun ((x, y), (x', y')) =>
      fill x y 3 2 0 ++ fill x' y' 3 2 31)

-- The test: the display reads `want`, LED1 is on at the end, and each state has the stack premise.
#guard match program sim with
  | .ok p =>
    let t := trace p (presses.flatMap fun (_, w, n) => .replicate n (.ofNat 16 w))
    edges (t.map (·.1)) == bits want && t.getLast?.map (·.1.led1) == some true && t.all (·.2)
  | .error _ => false

end Demo
