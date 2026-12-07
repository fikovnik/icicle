# icicle

This repository contains a 16-bit stack CPU built from NAND gates in Lean 4, with a proof against the ISA in `src/Isa.lean`.
It also contains a compiler for a small language, with a proof against the semantics of the core language.
The result runs Snake and Pong on the Olimex iCE40HX1K-EVB board with an ILI9341 display.

## Tools

`make` uses these tools from `PATH`: `lake`, `iverilog`, `vvp`, `yosys`, `yosys-config`, `nextpnr-ice40`, `icepack`, and `icebram`.
If `icebram` is missing after you update `mise.toml`, run `mise install --force 'github:YosysHQ/oss-cad-suite-build@2026-10-14'`.
`lean-toolchain` pins the Lean version. The project uses Lean 4 core only, with no Mathlib.
Run each command in the root folder of the repository.

## Layout

| Path | Contents |
| --- | --- |
| `src/Isa.lean` | The ISA: machine state and `Isa.step`. |
| `src/IsaPorts.lean` | The port words at data addresses `0x400` to `0x403`. |
| `src/Hw/` | The circuits, the computer, and their proofs. |
| `src/Sw/` | The assembler, the languages, the compiler, and its proof. |
| `src/Main.lean` | The end-to-end theorem `Compiler.end_to_end`. |
| `app/` | The programs and game proofs: `Demo.lean`, `Library.lean`, `Snake.lean`, `SnakeSpec.lean`, `SnakeCorrect.lean`, `Pong.lean`, `PongSpec.lean`, `PongCorrect.lean`. |
| `tools/` | The tools that emit Verilog and pin files: `Emit.lean` and `Verilog/`. |
| `test/` | The tests, the test harness, and the measurements. |
| `external/iCE40HX1K-EVB/` | The Olimex board repository as a submodule, with the programmer `iceprogduino`. |

A file in `src/Hw/` imports only `Isa`, `IsaPorts`, and `Hw.*`.
A file in `src/Sw/` imports only `Isa`, `IsaPorts`, and `Sw.*`.
Only `src/Main.lean` imports both.

## Make targets

Lean:

- `make build` runs `lake build` and compiles all definitions and proofs.
- `make test` runs `lake test` and runs every `#guard` and `#guard_msgs` test.

Verilog:

- `make emit` writes the Verilog files, pin files, ROM files, and test benches to `build/`.
- `make sim` runs `emit` and then simulates the test benches with `iverilog` and `vvp`: ALU, demo, machine, board, and Snake. A failed vector stops `make`.

Board:

- `make bitstream` builds `build/demo.bin` with `yosys`, `nextpnr-ice40`, and `icepack`. This demo is a circuit with no CPU, and the two LEDs show the count of pressed buttons `BUT1` and `BUT2` in binary.
- `make flash` writes `build/demo.bin` to the board.
- `make board` builds `build/board.bin` (the computer with the test program `Demo`) and prints logic-cell usage and maximum clock frequency.
- `make flash-board` writes `build/board.bin` to the board.
- `make computer` builds the computer with random ROM placeholder words. It writes `build/games/random.hex` and `build/games/board.asc` and prints the same summary. Run it one time, and again after any hardware change.
- `make game GAME=<name>` patches the ROM of `<name>` into the computer and builds `build/games/<name>.bin`. The games are `demo`, `snake`, and `pong`.
- `make flash-game GAME=<name>` writes `build/games/<name>.bin` to the board.

`make emit` writes three files for each game to `build/games/`: `<name>.hex` (ROM words), `<name>.lst` (listing), and `<name>.src` (game source text for `snake` and `pong`). It also writes `library.src` for the display library.

Other:

- `make viz` writes SVG diagrams to `build/viz/`: gate netlists and chip layouts for `fulladder`, `adder`, `decoder`, and `alu`. It also draws `machine` and the routed computer layout from `build/games/board.json`.
- `make clean` removes `build/` and runs `lake clean`.

## The proofs

The theorem `Compiler.end_to_end` lives in `src/Main.lean`. Its only premise is `compile P = .ok p`: the core program `P` compiles to the ROM program `p`.
The computer circuit has 3,971 NAND gates and starts from `Hw.Computer.start` with arbitrary power-on values in the block RAM read latches `ir`, `c`, and `m`.
For every stream of input words `x : Nat → Word`, four properties hold:

- At every clock edge `e` (fetch and execute), each output port register (`ctl`, `mosi`, `sck`) holds the last value that the program wrote (`portVal` of the port-write log). As a result, output pins never glitch on a fetch edge.
- Every instruction satisfies `StackOk 255`: the stack never underflows, and its depth stays at most 255.
- There is a strictly increasing sequence of frame times `t : Nat → Nat`. `pc` visits `loopAddr P` at the steps `t k`, and only at those steps.
- At every frame start `t k`, all 1,024 RAM words and the port-write log match `P.state`. `P.state` receives the input word `x (2 * t i + 1)` at each frame `i`.

`app/SnakeCorrect.lean` proves `Snake.Correct.snake_computer`, and `app/PongCorrect.lean` proves `Pong.Correct.pong_computer`.
Each file proves `compile_prog` with kernel reduction (`decide +kernel`) and combines `end_to_end` with the game-rules proof (`follows`).
The result is an unconditional theorem about the NAND computer circuit.

`src/Main.lean`, `app/SnakeCorrect.lean`, and `app/PongCorrect.lean` each run `#guard_msgs in #print axioms`.
If a theorem depends on any axiom outside `propext`, `Classical.choice`, and `Quot.sound`, `make build` stops with an error.

## Prepare the programmer

The OLIMEXINO-32U4 board is the programmer. It writes the bitstream to the SPI flash on the FPGA board.
Do these steps one time:

1. Get the submodule: `git submodule update --init`.
2. Build the host program: `make -C external/iCE40HX1K-EVB/programmer/iceprogduino`.
3. Build the firmware in `external/iCE40HX1K-EVB/programmer/olimexino-32u4 firmware` with PlatformIO for the `leonardo` board. Upload it to the OLIMEXINO.
4. Push `RST` on the OLIMEXINO without pushing `BUT`. The OLIMEXINO enters programmer mode.

CAUTION: Connect the boards in this sequence. A wrong voltage can damage the FPGA and its flash.

1. Disconnect power from both boards.
2. Set the voltage switch on the OLIMEXINO to `3.3 V`.
3. Connect `UEXT` on the OLIMEXINO to `PGM1` on the FPGA board with the 10-pin cable.
4. Connect the 5 V supply to the FPGA board.
5. Connect the OLIMEXINO to the computer with the USB cable.

## Put Snake on the board

1. Run `make computer` one time, and then run `make game GAME=snake` to build `build/games/snake.bin`.
2. Connect the programmer to the board as in the section "Prepare the programmer".
3. Find the serial port: `ls /dev/cu.usbmodem*`.
4. Run `make flash-game GAME=snake`. If more than one port exists, specify it: `make flash-game GAME=snake PORT=/dev/cu.usbmodemXXXX`.
5. The command writes the bitstream and compares the flash against the file. The second step must end with `VERIFY OK`.

`ICEPROG` sets the programmer binary (default: `external/iCE40HX1K-EVB/programmer/iceprogduino/iceprogduino`).
To use a different binary, run `make flash-game GAME=snake ICEPROG=/path/to/iceprogduino`.

## The programs

`app/Snake.lean` displays a 20 by 15 cell field on the 320 by 240 pixel screen (each cell is 16 by 16 pixels).
The snake is green, the food is red, and the background is black.
The four direction buttons UP, RIGHT, DOWN, and LEFT steer the snake, and the snake cannot reverse into its neck.

If the head hits a wall or the body, the game restarts.
If the snake fills the field, the player wins. The screen turns green, and the snake stops until reset.

`app/Pong.lean` runs two-player Pong on a 40 by 29 cell field (each cell is 8 by 8 pixels), with a bottom row for the scores.
The left paddle moves with UP and DOWN, and the right paddle moves with BUT1 and BUT2. The first player to reach 5 points wins, and the game stops.

`app/Demo.lean` is the assembly test program. It draws a blue rectangle on a black screen, and the four direction buttons move it.
