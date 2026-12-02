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
For the diagrams of `make viz`, it also writes three modules: the full adder, the adder, and the
four decoders of the CPU.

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

/-- The full adder as one circuit from 3 wires: `a` is bit 0, `b` is bit 1, and the carry-in is
bit 2. Bit 0 of the output is the sum, and bit 1 is the carry-out, the same as in `demo`. The
module `fulladder` is only for the diagrams of `make viz`. It does not go to the board, and it has
no theorem and no test bench. -/
def fullAdderFlat {V : Type} (i : Bus V 3) : Circuit V (Bus V 2) := do
  let (c, s) ← fullAdder i[0] i[1] i[2]
  pure (.cons s (.cons c .nil))

/-- The 16-bit adder as one circuit from 33 wires: `a` is bits 0 to 15, `b` is bits 16 to 31, and
the carry-in is bit 32. The output is the sum in bits 0 to 15 and the carry-out in bit 16. The
module `adder` is only for the diagrams of `make viz`. It does not go to the board, and it has no
theorem and no test bench. -/
def adderFlat {V : Type} (i : Bus V 33) : Circuit V (Bus V 17) := do
  let (c, s) ← adder (i.take 16) ((i.take 32).drop 16) i[32]
  pure (.append (.cons c .nil) s)

/-- The four decoders of `cpu` on the same instruction word `ir`, as one circuit. The output is
the column `Sel.t` in bits 0 to 2, `Sel.pc` in bits 3 to 5, `Sel.stk` in bits 6 and 7, and
`Sel.dw` in bits 8 and 9. The module `decoder` is only for the diagrams of `make viz`. It does not
go to the board, and it has no theorem and no test bench. -/
def decoderFlat {V : Type} (ir : Bus V 16) : Circuit V (Bus V 10) := do
  pure (.append (← decoder Sel.dw ir) (.append (← decoder Sel.stk ir)
    (.append (← decoder Sel.pc ir) (← decoder Sel.t ir))))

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
  IO.FS.writeFile "build/fulladder.v" (verilog "fulladder" fullAdderFlat)
  IO.FS.writeFile "build/adder.v" (verilog "adder" adderFlat)
  IO.FS.writeFile "build/decoder.v" (verilog "decoder" decoderFlat)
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
