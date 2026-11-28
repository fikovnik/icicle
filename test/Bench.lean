import Demo
import Snake
import Harness

/-!
# The input of the test benches

This file holds the data that `tools/Emit.lean` embeds in the test benches. The test vectors of
the ALU and the program of the machine come first. Then come the button presses and the expected
bytes of the board with `Demo`, and the taps of the board with `Snake`. The tests in this folder use
the same data.
-/

open Hw Asm

/-- The corner values: 0, 1, the largest and the smallest signed value, and all ones. -/
def corners : List (BitVec 16) := [0, 1, 0x7FFF, 0x8000, 0xFFFF]

/-- 50 values of 16 bits from a fixed pseudo-random sequence: a linear congruential generator
with the seed 1. -/
def randoms : List (BitVec 16) :=
  ((List.range 50).scanl (fun s _ => (s * 1103515245 + 12345) % 2 ^ 31) 1).tail.map fun s =>
    .ofNat 16 (s / 2 ^ 15)

/-- The 400 test vectors `op ++ a ++ b` of the ALU: each code of `op` with the 25 pairs of corner
values and 25 pseudo-random pairs. -/
def aluVectors : List (BitVec 35) :=
  let pairs :=
    corners.flatMap (fun a => corners.map (a, ·)) ++ (randoms.take 25).zip (randoms.drop 25)
  (List.range 8).flatMap fun op => pairs.map fun (a, b) => BitVec.ofNat 3 op ++ a ++ b

/-- The test program of the machine. It has each of the 13 forms of `Instr`, and each instruction
finds its operands on the stack. The comment on each line gives the address and the stack after
the instruction, top first. `assemble` places the jump to the main code at the address 0, and
`ifNonzero` emits the `jz` at the address 16. The program tests these cases:

* The routine `double` at the address 1 computes `2 * x` for the argument `x` below its return
  address. In it, the stack has four words, and `alu add` and `ret` each read a word from the
  stack memory.
* The data address 2000 is beyond the 1024 data words. The data memory aliases it to the address
  976 (2000 modulo 1024), which holds 4. `lw` must return 0, and `sw` must not change the word
  976.
* The `nop` before the last `lw`. In the fetch cycle of an instruction, the write address of the
  data memory comes from the word of the previous instruction. After `push 976`, this address is
  also 976. After `nop`, it is 0. Thus a machine that reads the data memory at its write address
  returns a wrong word.
* The ports, from the address 21. The program writes a different word to each of the output words
  `0x400`, `0x401`, and `0x402`, and it reads back each word. The write of `0x401` uses `sw`.
* The input word `0x403`. The test bench drives a different word on the port `x` at each clock
  edge. The input register samples the word at the second edge of each instruction. Thus `lw`
  returns the word of the second edge of the previous instruction. The comment of a `lw` gives
  this edge. The write of `0x403` at the address 36 has no effect, because the world writes after
  it.
* The address `0x404` is past the ports. A write has no effect, and a read returns 0.
* The address `0xC00` has bit 11 set, thus it is not a port, and a read returns 0. Bits 1 and 0
  of `0xC00` are 0, and the word `0x400` is not 0. Thus an address decoder that ignores bit 11
  returns a wrong word. -/
def testProgram : Except String Program := assemble do
  -- 0: []  jmp 5, a jump over the routine
  let double ← routine "double" [
    .dup2nd,         --  1: [x, r, x]
    .dup,            --  2: [x, x, r, x]
    .alu .add,       --  3: [2x, r, x]
    .ret]            --  4: [2x, x]     pc := r
  routine "main" ([
    .push 5,         --  5: [5]
    .call double,    --  6: [7, 5]      after the routine: [10, 5]
    .alu .sub,       --  7: [0xFFFB]    5 - 10
    .alu .not,       --  8: [4]
    .swa 976,        --  9: []          the word 976 is 4
    .push 2000,      -- 10: [2000]
    .lw,             -- 11: [0]
    .push 2000,      -- 12: [2000, 0]
    .push 9,         -- 13: [9, 2000, 0]
    .sw,             -- 14: [2000, 0]   no write
    .drop] ++        -- 15: [0]
    ifNonzero [      -- 16: []          jz 2, pc := 18
      .push 1] ++    -- 17:             not executed
    [.push 976,      -- 18: [976]
    .nop,            -- 19: [976]
    .lw,             -- 20: [4]
    .push 0x1234,    -- 21: [0x1234, 4]
    .swa 0x400,      -- 22: [4]   the word 0x400 is 0x1234
    .push 0x401,     -- 23: [0x401, 4]
    .push 0x2345,    -- 24: [0x2345, 0x401, 4]
    .sw,             -- 25: [0x401, 4]   the word 0x401 is 0x2345
    .lw,             -- 26: [0x2345, 4]
    .push 0x3456,    -- 27: [0x3456, 0x2345, 4]
    .swa 0x402,      -- 28: [0x2345, 4]   the word 0x402 is 0x3456
    .push 0x402,     -- 29: [0x402, 0x2345, 4]
    .lw,             -- 30: [0x3456, 0x2345, 4]
    .push 0x400,     -- 31: [0x400, 0x3456, 0x2345, 4]
    .lw,             -- 32: [0x1234, 0x3456, 0x2345, 4]
    .push 0x403,     -- 33: [0x403, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 34: [0x41BE, 0x1234, 0x3456, 0x2345, 4]   the input of the edge 65
    .push 0x4567,    -- 35: [0x4567, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .swa 0x403,      -- 36: [0x41BE, 0x1234, 0x3456, 0x2345, 4]   the world writes after it
    .push 0x403,     -- 37: [0x403, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 38: [0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]   the input of the edge 73
    .push 0x5678,    -- 39: [0x5678, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .swa 0x404,      -- 40: [0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]   no write
    .push 0x404,     -- 41: [0x404, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 42: [0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .push 0xC00,     -- 43: [0xC00, 0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 44: [0, 0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .jmp 0])         -- 45: [0, 0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]   the halt loop

/-- The input stream of the test bench of the machine: the word `x i` at the clock edge `i`. Its
high byte is `i`, and its low byte is `255 - i`, for each `i` less than 256. -/
def inputs (i : Nat) : BitVec 16 := .ofNat 16 (255 * (i + 1))

namespace Demo
open Isa

/-- Each entry is a pin, its bit in the input word, and a duration in instructions. The pin `""`
means no button. A button stays pressed for 3 frames or more after the rectangle reaches the edge.
Thus a small timing shift of the entries, for example by the synchronizers of the board, does not
change the bytes. -/
def presses : List (String × Nat × Nat) :=
  [("", 0, 33000), ("BTN_RIGHT", 8, 6000), ("", 0, 1000), ("BTN_UP", 4, 6000), ("", 0, 1000),
    ("BTN_LEFT", 32, 9000), ("", 0, 1000), ("BTN_DOWN", 16, 9000), ("", 0, 1000)]

/-- Each command byte with `dc` 0, then its data bytes with `dc` 1. -/
def bytes (cs : List (Nat × List Nat)) : List (Bool × Nat) :=
  cs.flatMap fun (c, d) => (false, c) :: d.map ((true, ·))

/-- The commands of `rect` for the corner `(x, y)`, the size `w` x `h`, and `color`. Each high byte
of a coordinate is 0, thus the coordinates must be below 256. -/
def fill (x y w h color : Nat) : List (Nat × List Nat) :=
  [(0x2A, [0, x, 0, x + w - 1]), (0x2B, [0, y, 0, y + h - 1]),
    (0x2C, (List.replicate (w * h) [color / 256, color % 256]).flatten)]

/-- The bytes that the display must read from `sim` with `presses`: the initialization, the black
screen, and the rectangle at each corner of `cs`. RIGHT moves it once to the edge, UP once, LEFT
twice, and DOWN twice. A move fills the rectangle at the old corner with black and at the new
corner with blue, and a frame at an edge sends no byte. The board test bench also uses this list. -/
def want : List (Bool × Nat) :=
  let cs := [(5, 5), (10, 5), (10, 0), (5, 0), (0, 0), (0, 5), (0, 10)]
  bytes ([(0x01, []), (0x11, []), (0x36, [0x28]), (0x3A, [0x55]), (0x29, [])] ++ fill 0 0 13 12 0 ++
    fill 5 5 3 2 31 ++ (cs.zip cs.tail).flatMap fun ((x, y), (x', y')) =>
      fill x y 3 2 0 ++ fill x' y' 3 2 31)

end Demo

namespace Snake
open Isa (Word)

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
