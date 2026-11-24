import Hw

/-!
# Emit

This program writes the ALU, the demo, their test benches, and the pin file of the demo to
`build/`. The expected value of each test vector comes from `Circuit.eval`. `make emit` runs this
program in the root folder.
-/

open Hw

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

/-- The program writes the files. BUT1 is pin 41, BUT2 is pin 42, LED1 is pin 40, and LED2 is
pin 51. -/
def main : IO Unit := do
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/alu.v" (verilog "alu" aluFlat)
  IO.FS.writeFile "build/alu_tb.v" (testbench "alu" aluFlat aluVectors)
  IO.FS.writeFile "build/demo.v" (verilog "demo" demo)
  IO.FS.writeFile "build/demo_tb.v" (testbench "demo" demo [0, 1, 2, 3])
  IO.FS.writeFile "build/demo.pcf" (pcf [41, 42] [40, 51])
