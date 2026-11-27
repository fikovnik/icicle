import Hw
import Asm
import Demo
import Snake.Test

/-!
# Emit

This program writes the Verilog files for the ALU, demo, computer, machine, and board, along with
their test benches, to `build/`. It also writes the demo pin file plus the ROM words and listing
for the test program. `Circuit.eval` computes the expected value for each test vector.
`Computer.tick Computer.fn` computes the expected machine registers and port registers using the
input stream `inputs`.

For the board, it writes the pin file, the ROM words and listing for `Demo.board`, and the ROM
words for `Demo.sim`. The board test bench runs `Demo.sim` with `Demo.presses` and expects the
bytes in `Demo.want`. The `#guard` in `Demo.lean` compares `Demo.want` against running `Demo.sim`
on `Ports.step`.

For Snake, it writes the ROM words and listing for `Snake.board`, the ROM words for `Snake.sim`,
and a second board test bench. The machine run `Snake.Test.bench` supplies its expected bytes and
button presses. `make emit` runs this program in the root folder.
-/

open Hw Asm

/-- The corner values: 0, 1, the largest and smallest signed values, and all ones. -/
def corners : List (BitVec 16) := [0, 1, 0x7FFF, 0x8000, 0xFFFF]

/-- 50 16-bit pseudo-random values from a linear congruential generator with seed 1. -/
def randoms : List (BitVec 16) :=
  ((List.range 50).scanl (fun s _ => (s * 1103515245 + 12345) % 2 ^ 31) 1).tail.map fun s =>
    .ofNat 16 (s / 2 ^ 15)

/-- The 400 ALU test vectors `op ++ a ++ b`. Each opcode `op` appears with all 25 pairs of corner
values and 25 pseudo-random pairs. -/
def aluVectors : List (BitVec 35) :=
  let pairs :=
    corners.flatMap (fun a => corners.map (a, ·)) ++ (randoms.take 25).zip (randoms.drop 25)
  (List.range 8).flatMap fun op => pairs.map fun (a, b) => BitVec.ofNat 3 op ++ a ++ b

/-- Test program for the machine. It uses all 13 forms of `Instr`, and each instruction takes its
operands from the stack. Each line comment shows the instruction address and the resulting stack,
top first. `assemble` places the jump to the main code at address 0, and `ifNonzero` emits `jz` at
address 16. The program tests these cases:

* Routine `double` at address 1 computes `2 * x` for argument `x` below its return address. Inside
  it, the stack reaches four words, so `alu add` and `ret` both read from stack memory.
* Data address 2000 is beyond the 1024 data words. Data memory aliases it to address 976 (2000
  modulo 1024), which holds 4. `lw` must return 0, and `sw` must not overwrite word 976.
* The `nop` before the last `lw` guards against a read-address bug. During fetch, the data memory
  write address comes from the previous instruction word. After `push 976`, that address is 976.
  After `nop`, it is 0. A machine that reads data memory at its write address returns the wrong
  word.
* Port I/O starts at address 21. The program writes a distinct word to each output port (`0x400`,
  `0x401`, and `0x402`) and reads each back. The write to `0x401` uses `sw`.
* Input port `0x403` tests external input. The test bench drives a different word on port `x` at
  each clock edge. The input register samples it at the second edge of each instruction. As a
  result, `lw` returns the word from the second edge of the previous instruction. Each `lw`
  comment names that edge. The write to `0x403` at address 36 has no effect because the world
  writes after it.
* Address `0x404` is past the ports. A write has no effect, and a read returns 0.
* Address `0xC00` has bit 11 set, so it is not a port, and a read returns 0. Bits 1 and 0 of
  `0xC00` are 0, while port `0x400` is nonzero. An address decoder that ignores bit 11 returns the
  wrong word. -/
def testProgram : Except String Program := assemble do
  -- 0: []  jmp 5, jump over the routine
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
    .swa 976,        --  9: []          word at 976 is 4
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
    .swa 0x400,      -- 22: [4]   word at 0x400 is 0x1234
    .push 0x401,     -- 23: [0x401, 4]
    .push 0x2345,    -- 24: [0x2345, 0x401, 4]
    .sw,             -- 25: [0x401, 4]   word at 0x401 is 0x2345
    .lw,             -- 26: [0x2345, 4]
    .push 0x3456,    -- 27: [0x3456, 0x2345, 4]
    .swa 0x402,      -- 28: [0x2345, 4]   word at 0x402 is 0x3456
    .push 0x402,     -- 29: [0x402, 0x2345, 4]
    .lw,             -- 30: [0x3456, 0x2345, 4]
    .push 0x400,     -- 31: [0x400, 0x3456, 0x2345, 4]
    .lw,             -- 32: [0x1234, 0x3456, 0x2345, 4]
    .push 0x403,     -- 33: [0x403, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 34: [0x41BE, 0x1234, 0x3456, 0x2345, 4]   input at edge 65
    .push 0x4567,    -- 35: [0x4567, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .swa 0x403,      -- 36: [0x41BE, 0x1234, 0x3456, 0x2345, 4]   the world writes after it
    .push 0x403,     -- 37: [0x403, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 38: [0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]   input at edge 73
    .push 0x5678,    -- 39: [0x5678, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .swa 0x404,      -- 40: [0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]   no write
    .push 0x404,     -- 41: [0x404, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 42: [0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .push 0xC00,     -- 43: [0xC00, 0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .lw,             -- 44: [0, 0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]
    .jmp 0])         -- 45: [0, 0, 0x49B6, 0x41BE, 0x1234, 0x3456, 0x2345, 4]   halt loop

/-- Input stream for the machine test bench: word `x i` at clock edge `i`. For each `i` less than
256, the high byte is `i` and the low byte is `255 - i`. -/
def inputs (i : Nat) : BitVec 16 := .ofNat 16 (255 * (i + 1))

/-- Entry point that writes the output files. BUT1 is pin 41, BUT2 is pin 42, LED1 is pin 40, and
LED2 is pin 51. The machine test bench runs two clock edges per instruction of the test program,
plus 4 extra edges in the halt loop. The board test bench runs all instructions in
`Demo.presses`. -/
def main : IO Unit := do
  let p ← IO.ofExcept testProgram
  let b ← IO.ofExcept (Demo.program Demo.board)
  let s ← IO.ofExcept (Demo.program Demo.sim)
  let snake ← IO.ofExcept (Snake.rom Snake.board)
  let snakeSim ← IO.ofExcept (Snake.rom Snake.sim)
  let (want, presses) ← IO.ofExcept Snake.Test.bench
  let ps := Demo.presses.map fun (pin, _, n) => (pin, n)
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/alu.v" (verilog "alu" aluFlat)
  IO.FS.writeFile "build/alu_tb.v" (testbench "alu" aluFlat aluVectors)
  IO.FS.writeFile "build/demo.v" (verilog "demo" demo)
  IO.FS.writeFile "build/demo_tb.v" (testbench "demo" demo [0, 1, 2, 3])
  IO.FS.writeFile "build/demo.pcf" (pcf [41, 42] [40, 51])
  IO.FS.writeFile "build/computer.v" (verilog "computer" computerFlat)
  IO.FS.writeFile "build/machine.v" machine
  IO.FS.writeFile "build/machine_tb.v"
    (machineBench p.rom inputs "build/prog.hex" (2 * p.code.length + 4))
  IO.FS.writeFile "build/prog.hex" (romHex p.rom)
  IO.FS.writeFile "build/prog.lst" p.listing
  IO.FS.writeFile "build/board.v" Board.top
  IO.FS.writeFile "build/board.pcf" Board.pcf
  IO.FS.writeFile "build/board.hex" (romHex b.rom)
  IO.FS.writeFile "build/board.lst" b.listing
  IO.FS.writeFile "build/board_sim.hex" (romHex s.rom)
  IO.FS.writeFile "build/board_tb.v" (Board.bench "build/board_sim.hex" Demo.want ps)
  IO.FS.writeFile "build/snake.hex" (romHex snake.rom)
  IO.FS.writeFile "build/snake.lst" snake.listing
  IO.FS.writeFile "build/snake_sim.hex" (romHex snakeSim.rom)
  IO.FS.writeFile "build/snake_tb.v" (Board.bench "build/snake_sim.hex" want presses)
