import Hw.Computer
import Sw.Asm
import Demo
import Snake
import Pong
import Bench
import Verilog.Printer
import Verilog.Modules
import Verilog.Machine
import Verilog.Board

/-!
# Emit

This program writes the Verilog files to `build/`: the ALU, the demo, the computer, the machine,
and the board, with their test benches. It also writes the pin file of the demo, and the ROM words
and the listing of the test program. The expected value of each test vector comes from
`Circuit.eval`. The expected registers and port registers of the machine come from
`Computer.tick Computer.fn`, with the input stream `inputs`. For the board, it writes the pin file,
the ROM words and the listing of the program `Demo.board`, and the ROM words of the program
`Demo.sim`. The test bench of the board runs `Demo.sim` with `Demo.presses`, and its expected bytes
are the list `Demo.want`. The `#guard` of `test/DemoTest.lean` compares `Demo.want` with the run
of `Demo.sim` on `Harness.Mach.step`. For Snake, it writes the ROM words and the listing of
`Snake.board`, the ROM words of `Snake.sim`, and a second test bench of the board. Its expected
bytes and its button presses come from the machine run `Snake.bench`.

It also writes the games to `build/games/`. For each game `<name>` of the list `games`, it writes
`<name>.hex` (the ROM words of the program for the board) and `<name>.lst` (the listing). For each
game in the language, it writes `<name>.src` (the source text). It writes `library.src`, the source
text of the library for the screen of 320 x 240 pixels. `make game` patches a `.hex` file into the
built computer. `make emit` runs this program in the root folder.
-/

open Hw Asm

/-- The pin of the port `n` of the board, from `Board.pins`. -/
def pin (n : String) : Nat := ((Board.pins.lookup n).map (·.1)).getD 0

/-- The games of the board: the name, the ROM program, and the source text of the game. The demo
is an assembly program, thus it has no source text. -/
def games : List (String × Except String Asm.Program × Option String) :=
  [("demo", Demo.program Demo.board, none),
   ("snake", Snake.rom Snake.board, some (Snake.game Snake.board)),
   ("pong", Pong.rom Pong.board, some (Pong.game Pong.board))]

/-- The program writes the files. The pin file of the demo takes the pins of BUT1, BUT2, LED1, and
LED2 from `Board.pins`. The test bench of the machine runs two clock edges for each instruction of
the test program, and 4 more edges in the halt loop. The test bench of the board runs all the
instructions of `Demo.presses`. -/
def main : IO Unit := do
  let p ← IO.ofExcept testProgram
  let b ← IO.ofExcept (Demo.program Demo.board)
  let s ← IO.ofExcept (Demo.program Demo.sim)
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
  IO.FS.writeFile "build/snake_sim.hex" (romHex snakeSim.rom)
  IO.FS.writeFile "build/snake_tb.v" (Board.bench "build/snake_sim.hex" want presses)
  IO.FS.createDirAll "build/games"
  for (name, prog, src) in games do
    let r ← IO.ofExcept prog
    IO.FS.writeFile s!"build/games/{name}.hex" (romHex r.rom)
    IO.FS.writeFile s!"build/games/{name}.lst" r.listing
    if let some t := src then IO.FS.writeFile s!"build/games/{name}.src" t
  -- Snake and Pong use the same screen.
  IO.FS.writeFile "build/games/library.src"
    (Lang.library Snake.board.width Snake.board.height Snake.board.turns)
