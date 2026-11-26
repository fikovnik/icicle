import Hw
import Asm

/-!
# Emit

This program writes the Verilog files to `build/`: the ALU, the demo, the computer, and the
machine, with their test benches. It also writes the pin file of the demo, and the ROM words and
the listing of the test program. The expected value of each test vector comes from `Circuit.eval`.
The expected registers of the machine come from `Computer.tick Computer.fn`. `make emit` runs this
program in the root folder.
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
    .jmp 0])         -- 21: [4]         the halt loop

/-- The program writes the files. BUT1 is pin 41, BUT2 is pin 42, LED1 is pin 40, and LED2 is
pin 51. The test bench of the machine runs two clock edges for each instruction of the test
program, and 4 more edges in the halt loop. -/
def main : IO Unit := do
  let p ← IO.ofExcept testProgram
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/alu.v" (verilog "alu" aluFlat)
  IO.FS.writeFile "build/alu_tb.v" (testbench "alu" aluFlat aluVectors)
  IO.FS.writeFile "build/demo.v" (verilog "demo" demo)
  IO.FS.writeFile "build/demo_tb.v" (testbench "demo" demo [0, 1, 2, 3])
  IO.FS.writeFile "build/demo.pcf" (pcf [41, 42] [40, 51])
  IO.FS.writeFile "build/computer.v" (verilog "computer" computerFlat)
  IO.FS.writeFile "build/machine.v" machine
  IO.FS.writeFile "build/machine_tb.v"
    (machineBench p.rom "build/prog.hex" (2 * p.code.length + 4))
  IO.FS.writeFile "build/prog.hex" (romHex p.rom)
  IO.FS.writeFile "build/prog.lst" p.listing
