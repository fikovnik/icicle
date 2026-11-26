import Hw
import Asm

/-!
# Emit

This program writes the Verilog files for the ALU, demo, computer, and machine, along with their
test benches, to `build/`. It also writes the demo pin file plus the ROM words and listing for the
test program. `Circuit.eval` computes the expected value for each test vector.
`Computer.tick Computer.fn` computes the expected machine registers. `make emit` runs this program
in the root folder.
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
  word. -/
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
    .jmp 0])         -- 21: [4]         halt loop

/-- Entry point that writes the output files. BUT1 is pin 41, BUT2 is pin 42, LED1 is pin 40, and
LED2 is pin 51. The machine test bench runs two clock edges per instruction of the test program,
plus 4 extra edges in the halt loop. -/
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
