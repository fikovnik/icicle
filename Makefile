# These tools come from `PATH`: `lake`, `iverilog`, `vvp`, `yosys`, `yosys-config`,
# `nextpnr-ice40`, and `icepack`.
# `make flash` writes `build/demo.bin` with programmer `ICEPROG` over serial port `PORT`.

ICEPROG ?= external/iCE40HX1K-EVB/programmer/iceprogduino/iceprogduino
# If exactly one programmer is connected, its port is the default.
PORT ?= $(wildcard /dev/cu.usbmodem*)
# iCE40 simulation models from `yosys`. The board test bench needs `SB_GB`.
CELLS = $(shell yosys-config --datdir)/ice40/cells_sim.v

.PHONY: build test emit sim bitstream flash board flash-board snake flash-snake clean

build:
	lake build

# Build the tests. Each `#guard` runs during the build.
test:
	lake test

emit:
	lake exe emit

# If a vector fails, `$fatal` in the test bench makes `vvp` exit with an error status, and `make` stops.
sim: emit
	iverilog -g2012 -o build/alu_tb.vvp build/alu.v build/alu_tb.v
	vvp -n build/alu_tb.vvp
	iverilog -g2012 -o build/demo_tb.vvp build/demo.v build/demo_tb.v
	vvp -n build/demo_tb.vvp
	iverilog -g2012 -o build/machine_tb.vvp build/computer.v build/machine.v build/machine_tb.v
	vvp -n build/machine_tb.vvp
	iverilog -g2012 -o build/board_tb.vvp build/computer.v build/machine.v build/board.v \
		build/board_tb.v $(CELLS)
	vvp -n build/board_tb.vvp
	iverilog -g2012 -o build/snake_tb.vvp build/computer.v build/machine.v build/board.v \
		build/snake_tb.v $(CELLS)
	vvp -n build/snake_tb.vvp

bitstream: emit
	yosys -q -p 'synth_ice40 -top demo -json build/demo.json' build/demo.v
	nextpnr-ice40 -q --hx1k --package vq100 --pcf build/demo.pcf --json build/demo.json \
		--asc build/demo.asc --log build/demo.nextpnr.log
	icepack build/demo.asc build/demo.bin

flash:
	@test $(words $(PORT)) = 1 || { echo "Found $(words $(PORT)) ports /dev/cu.usbmodem*, not 1." \
		"Connect the programmer, or give its port: make flash PORT=/dev/cu.usbmodemXXXX"; exit 1; }
	@test -f build/demo.bin || { echo "build/demo.bin is missing: run make bitstream"; exit 1; }
	$(ICEPROG) -I $(PORT) build/demo.bin
	$(ICEPROG) -I $(PORT) -c build/demo.bin

# Build the board with the computer and the test program. If a clock misses its target
# frequency in `build/board.pcf`, `nextpnr-ice40` stops with an error. The last lines print
# the logic cell count and the maximum frequency of `clk` after routing.
board: emit
	yosys -q -l build/board.yosys.log -p 'synth_ice40 -top board -json build/board.json' \
		build/computer.v build/machine.v build/board.v
	nextpnr-ice40 -q --hx1k --package vq100 --pcf build/board.pcf --json build/board.json \
		--asc build/board.asc --log build/board.nextpnr.log
	icepack build/board.asc build/board.bin
	@grep -m1 'ICESTORM_LC:' build/board.nextpnr.log
	@grep "Max frequency for clock *'clk'" build/board.nextpnr.log | tail -1

# `make flash-board` writes `build/board.bin` with `ICEPROG` over serial port `PORT`.
flash-board:
	@test $(words $(PORT)) = 1 || { echo "Found $(words $(PORT)) ports /dev/cu.usbmodem*, not 1." \
		"Connect the programmer, or give its port: make flash-board PORT=/dev/cu.usbmodemXXXX"; exit 1; }
	@test -f build/board.bin || { echo "build/board.bin is missing: run make board"; exit 1; }
	$(ICEPROG) -I $(PORT) build/board.bin
	$(ICEPROG) -I $(PORT) -c build/board.bin

# Build the board with the computer and Snake. Module `board` reads ROM words from the file
# that its `ROM` parameter names, and `chparam` sets `ROM` to `build/snake.hex`. It uses the
# board pin file.
snake: emit
	yosys -q -l build/snake.yosys.log \
		-p 'chparam -set ROM "build/snake.hex" board; synth_ice40 -top board -json build/snake.json' \
		build/computer.v build/machine.v build/board.v
	nextpnr-ice40 -q --hx1k --package vq100 --pcf build/board.pcf --json build/snake.json \
		--asc build/snake.asc --log build/snake.nextpnr.log
	icepack build/snake.asc build/snake.bin
	@grep -m1 'ICESTORM_LC:' build/snake.nextpnr.log
	@grep "Max frequency for clock *'clk'" build/snake.nextpnr.log | tail -1

# `make flash-snake` writes `build/snake.bin` with `ICEPROG` over serial port `PORT`.
flash-snake:
	@test $(words $(PORT)) = 1 || { echo "Found $(words $(PORT)) ports /dev/cu.usbmodem*, not 1." \
		"Connect the programmer, or give its port: make flash-snake PORT=/dev/cu.usbmodemXXXX"; exit 1; }
	@test -f build/snake.bin || { echo "build/snake.bin is missing: run make snake"; exit 1; }
	$(ICEPROG) -I $(PORT) build/snake.bin
	$(ICEPROG) -I $(PORT) -c build/snake.bin

clean:
	rm -rf build
	lake clean
