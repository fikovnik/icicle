import Hw.Computer
import Sw.Asm
import Demo
import Snake
import Bench
import Verilog.Printer
import Verilog.Modules
import Verilog.Machine
import Verilog.Board

/-!
# Emit

This program writes the Verilog files for the ALU, demo, computer, machine, and board, along with
their test benches, to `build/`. It also writes the demo pin file plus the ROM words and listing
for the test program. `Circuit.eval` computes the expected value for each test vector.
`Computer.tick Computer.fn` computes the expected machine registers and port registers using the
input stream `inputs`.

For the board, it writes the pin file, the ROM words and listing for `Demo.board`, and the ROM
words for `Demo.sim`. The board test bench runs `Demo.sim` with `Demo.presses` and expects the
bytes in `Demo.want`. The `#guard` in `test/DemoTest.lean` compares `Demo.want` against running
`Demo.sim` on `Harness.Mach.step`.

For Snake, it writes the ROM words and listing for `Snake.board`, the ROM words for `Snake.sim`,
and a second board test bench. The machine run `Snake.bench` supplies its expected bytes and button
presses. `make emit` runs this program in the root folder.
-/

open Hw Asm

/-- Pin number for board port `n` from `Board.pins`. -/
def pin (n : String) : Nat := ((Board.pins.lookup n).map (·.1)).getD 0

/-- Entry point that writes the output files. The demo pin file takes the pins for BUT1, BUT2,
LED1, and LED2 from `Board.pins`. The machine test bench runs two clock edges per instruction of
the test program, plus 4 extra edges in the halt loop. The board test bench runs all instructions
in `Demo.presses`. -/
def main : IO Unit := do
  let p ← IO.ofExcept testProgram
  let b ← IO.ofExcept (Demo.program Demo.board)
  let s ← IO.ofExcept (Demo.program Demo.sim)
  let snake ← IO.ofExcept (Snake.rom Snake.board)
  let snakeSim ← IO.ofExcept (Snake.rom Snake.sim)
  let (want, presses) ← IO.ofExcept Snake.bench
  let ps := Demo.presses.map fun (pin, _, n) => (pin, n)
  IO.FS.createDirAll "build"
  IO.FS.writeFile "build/alu.v" (verilog "alu" aluFlat)
  IO.FS.writeFile "build/alu_tb.v" (testbench "alu" aluFlat aluVectors)
  IO.FS.writeFile "build/demo.v" (verilog "demo" demo)
  IO.FS.writeFile "build/demo_tb.v" (testbench "demo" demo [0, 1, 2, 3])
  IO.FS.writeFile "build/demo.pcf" (pcf (.map pin ["BUT1", "BUT2"]) (.map pin ["LED1", "LED2"]))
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
