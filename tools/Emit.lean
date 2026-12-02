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
presses. For `make viz` diagrams, it also writes three modules: the full adder, the adder, and the
four CPU decoders.

It also writes game outputs to `build/games/`. For each `<name>` in `games`, it writes `<name>.hex`
(board ROM words) and `<name>.lst` (listing). For each game in the language, it writes `<name>.src`
(source text). It also writes `library.src`, the source text of the 320 x 240 screen library.
`make game` patches a `.hex` file into the built computer. `make emit` runs this program in the
root folder.
-/

open Hw Asm

/-- Pin number for board port `n` from `Board.pins`. -/
def pin (n : String) : Nat := ((Board.pins.lookup n).map (·.1)).getD 0

/-- Board games: each entry gives the name, the ROM program, and the optional source text. The
demo is an assembly program, so it has no source text. -/
def games : List (String × Except String Asm.Program × Option String) :=
  [("demo", Demo.program Demo.board, none),
   ("snake", Snake.rom Snake.board, some (Snake.game Snake.board)),
   ("pong", Pong.rom Pong.board, some (Pong.game Pong.board))]

/-- The full adder wrapped as a single 3-wire input circuit. Input bit 0 is `a`, bit 1 is `b`, and
bit 2 is the carry-in. Output bit 0 is the sum, and bit 1 is the carry-out, as in `demo`. The
`fulladder` module exists only for `make viz` diagrams. It does not go to the board, and it has no
theorem and no test bench. -/
def fullAdderFlat {V : Type} (i : Bus V 3) : Circuit V (Bus V 2) := do
  let (c, s) ← fullAdder i[0] i[1] i[2]
  pure (.cons s (.cons c .nil))

/-- The 16-bit adder wrapped as a single 33-wire input circuit. Input bits 0 to 15 are `a`, bits
16 to 31 are `b`, and bit 32 is the carry-in. The output places the sum in bits 0 to 15 and the
carry-out in bit 16. The `adder` module exists only for `make viz` diagrams. It does not go to the
board, and it has no theorem and no test bench. -/
def adderFlat {V : Type} (i : Bus V 33) : Circuit V (Bus V 17) := do
  let (c, s) ← adder (i.take 16) ((i.take 32).drop 16) i[32]
  pure (.append (.cons c .nil) s)

/-- The four `cpu` decoders driven by the same instruction word `ir`, combined into one circuit.
Output bits 0 to 2 hold `Sel.t`, and bits 3 to 5 hold `Sel.pc`. Bits 6 and 7 hold `Sel.stk`, and
bits 8 and 9 hold `Sel.dw`. The `decoder` module exists only for `make viz` diagrams. It does not
go to the board, and it has no theorem and no test bench. -/
def decoderFlat {V : Type} (ir : Bus V 16) : Circuit V (Bus V 10) := do
  pure (.append (← decoder Sel.dw ir) (.append (← decoder Sel.stk ir)
    (.append (← decoder Sel.pc ir) (← decoder Sel.t ir))))

/-- Entry point that writes the output files. The demo pin file takes the pins for BUT1, BUT2,
LED1, and LED2 from `Board.pins`. The machine test bench runs two clock edges per instruction of
the test program, plus 4 extra edges in the halt loop. The board test bench runs all instructions
in `Demo.presses`. -/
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
