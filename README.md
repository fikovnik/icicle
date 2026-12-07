# icicle

This repository has a 16-bit stack CPU that is built from NAND gates in Lean 4. A proof ties the CPU to the ISA in `src/Isa.lean`.
It also has a compiler for a small language. A proof ties the compiler to the semantics of the core language.
The result is the games Snake and Pong on the Olimex iCE40HX1K-EVB board with an ILI9341 display.

## Tools

`make` takes these tools from `PATH`: `lake`, `iverilog`, `vvp`, `yosys`, `yosys-config`, `nextpnr-ice40`, `icepack`, and `icebram`.
If `icebram` is missing after a change of `mise.toml`, run `mise install --force 'github:YosysHQ/oss-cad-suite-build@2026-10-14'`.
The Lean version is in `lean-toolchain`. The project uses only the core of Lean, with no Mathlib.
Run each command in the root folder of the repository.

## Layout

| Path | Contents |
| --- | --- |
| `src/Isa.lean` | The ISA: the state and `Isa.step`. |
| `src/IsaPorts.lean` | The port words at the data addresses `0x400` to `0x403`. |
| `src/Hw/` | The circuits, the computer, and their proofs. |
| `src/Sw/` | The assembler, the languages, the compiler, and its proof. |
| `src/Main.lean` | The end-to-end theorem `Compiler.end_to_end`. |
| `app/` | The programs and game proofs: `Demo.lean`, `Library.lean`, `Snake.lean`, `SnakeSpec.lean`, `SnakeCorrect.lean`, `Pong.lean`, `PongSpec.lean`, `PongCorrect.lean`. |
| `tools/` | The programs that write Verilog and pin files: `Emit.lean` and `Verilog/`. |
| `test/` | The tests, the test harness, and the measurements. |
| `external/iCE40HX1K-EVB/` | The Olimex repository of the board, as a submodule. It has the programmer `iceprogduino`. |

A file in `src/Hw/` imports only `Isa`, `IsaPorts`, and `Hw.*`.
A file in `src/Sw/` imports only `Isa`, `IsaPorts`, and `Sw.*`.
Only `src/Main.lean` imports both.

## Make targets

Lean:

- `make build` runs `lake build`. It checks all the proofs.
- `make test` runs `lake test`. Each `#guard` runs in the build.

Verilog:

- `make emit` writes the Verilog files, the pin files, the ROM files, and the test benches to `build/`.
- `make sim` runs `emit`. Then it runs the test benches with `iverilog` and `vvp`: ALU, demo, machine, board, and Snake. A failed vector stops make.

Board:

- `make bitstream` makes `build/demo.bin` with `yosys`, `nextpnr-ice40`, and `icepack`. This demo is a circuit with no CPU. The two LEDs show the number of pushed buttons `BUT1` and `BUT2` in binary.
- `make flash` writes `build/demo.bin` to the board.
- `make board` makes `build/board.bin`: the computer with the test program `Demo`. It prints the logic cells and the maximum clock frequency.
- `make flash-board` writes `build/board.bin` to the board.
- `make computer` makes the computer with random ROM words. It writes `build/games/random.hex` and `build/games/board.asc`, and it prints the same two lines. Run it one time, and again after a change of the hardware.
- `make game GAME=<name>` puts the ROM words of the game `<name>` into the computer, and it makes `build/games/<name>.bin`. The games are `demo`, `snake`, and `pong`.
- `make flash-game GAME=<name>` writes `build/games/<name>.bin` to the board.

`make emit` writes these files of each game to `build/games/`: `<name>.hex` (the ROM words), `<name>.lst` (the listing), and `<name>.src` (the text of the game, for `snake` and `pong`). It also writes `library.src`, the text of the library.

Other:

- `make viz` writes SVG drawings to `build/viz/`: the gates and the layout of the modules `fulladder`, `adder`, `decoder`, and `alu`. Other drawings show the module `machine` and the layout of the computer in `build/games/board.json` of `make computer`.
- `make clean` removes `build/` and runs `lake clean`.

## The proofs

The theorem `Compiler.end_to_end` is in `src/Main.lean`. Its only premise is `compile P = .ok p`: the core program `P` compiles to the ROM program `p`.
The computer circuit has 3,971 NAND gates, and it starts from `Hw.Computer.start`. The power-on values of the block RAM read latches `ir`, `c`, and `m` are arbitrary.
For each stream of input words `x : Nat → Word`, these properties hold:

- At each clock edge `e`, each output port register (`ctl`, `mosi`, `sck`) holds the last value that the program wrote to it (`portVal` of the port-write log). This is true at the execute edges and at the fetch edges. Thus the pins do not glitch at a fetch edge.
- Each instruction satisfies `StackOk 255`: the stack does not underflow, and its depth is at most 255.
- There is a strictly increasing sequence of frame times `t : Nat → Nat`. `pc` is at `loopAddr P` at the steps `t k`, and only at these steps.
- At each frame start `t k`, all 1,024 RAM words and the port-write log agree with `P.state`. `P.state` gets the input word `x (2 * t i + 1)` for each frame `i`.

`app/SnakeCorrect.lean` has the theorem `Snake.Correct.snake_computer`, and `app/PongCorrect.lean` has `Pong.Correct.pong_computer`.
Each file proves `compile_prog` with kernel evaluation (`decide +kernel`). Then it combines `end_to_end` with the proof of the game rules (`follows`).
The result is a theorem about the NAND computer circuit with no premise.

`src/Main.lean`, `app/SnakeCorrect.lean`, and `app/PongCorrect.lean` each have a `#guard_msgs in #print axioms` check.
Thus `make build` stops with an error if the axioms of the theorem are not `propext`, `Classical.choice`, and `Quot.sound`.

## Prepare the programmer

The OLIMEXINO-32U4 board is the programmer. It writes the bitstream to the SPI flash of the FPGA board.
Do these steps one time:

1. Get the submodule: `git submodule update --init`.
2. Build the host program: `make -C external/iCE40HX1K-EVB/programmer/iceprogduino`.
3. Build the firmware in `external/iCE40HX1K-EVB/programmer/olimexino-32u4 firmware` with PlatformIO for the board `leonardo`. Upload it to the OLIMEXINO.
4. Push `RST` on the OLIMEXINO, but do not push `BUT`. The OLIMEXINO is then in the programmer mode.

CAUTION: Connect the boards in this sequence. A wrong voltage can cause damage to the FPGA and its flash.

1. Disconnect the power from the two boards.
2. Set the voltage switch on the OLIMEXINO to `3.3 V`.
3. Connect `UEXT` on the OLIMEXINO to `PGM1` on the FPGA board with the 10-pin cable.
4. Connect the 5 V supply to the FPGA board.
5. Connect the OLIMEXINO to the computer with the USB cable.

## Put Snake on the board

1. Run `make computer` one time, and then `make game GAME=snake`. It makes `build/games/snake.bin`.
2. Connect the programmer to the board. Follow the section "Prepare the programmer".
3. Find the port: `ls /dev/cu.usbmodem*`.
4. Run `make flash-game GAME=snake`. If more than one port exists, give the port: `make flash-game GAME=snake PORT=/dev/cu.usbmodemXXXX`.
5. The command writes the file and then compares the flash with it. The second step must end with `VERIFY OK`.

`ICEPROG` is the programmer program. Its default is `external/iCE40HX1K-EVB/programmer/iceprogduino/iceprogduino`.
To use a different program, run `make flash-game GAME=snake ICEPROG=/path/to/iceprogduino`.

## The programs

Snake shows a field of 20 by 15 cells on the screen of 320 by 240 pixels. Each cell is 16 by 16 pixels.
The snake is green, the food is red, and the background is black.
The four direction buttons UP, RIGHT, DOWN, and LEFT turn the snake. The snake cannot turn back into its neck.
If the head hits a wall or the snake, the game starts again.
If the snake fills the field, the game is won. The screen becomes green, and the snake stops until a reset.

`app/Pong.lean` is Pong for two players on a field of 40 by 29 cells. Each cell is 8 by 8 pixels. A row of cells below the field shows the points.
The left paddle moves with UP and DOWN, and the right paddle moves with BUT1 and BUT2. The first player with 5 points wins, and then the game stops.

`app/Demo.lean` is the assembly test program. It draws a blue rectangle on a black screen, and the four direction buttons move it.
