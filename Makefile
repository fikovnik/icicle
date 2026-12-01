# The tools come from PATH: lake, iverilog, vvp, yosys, yosys-config, nextpnr-ice40, icepack, icebram.
# `make flash` writes build/demo.bin with the programmer ICEPROG through the serial port PORT.

ICEPROG ?= external/iCE40HX1K-EVB/programmer/iceprogduino/iceprogduino
# If exactly one programmer is connected, its port is the default.
PORT ?= $(wildcard /dev/cu.usbmodem*)
# The iCE40 simulation models of yosys. The test bench of the board needs SB_GB.
CELLS = $(shell yosys-config --datdir)/ice40/cells_sim.v

.PHONY: build test emit sim bitstream flash board flash-board computer game flash-game clean

build:
	lake build

# Build the tests. Each `#guard` runs in the build.
test:
	lake test

emit:
	lake exe emit

# If a vector fails, `$fatal` in the test bench makes vvp exit with an error status, and make stops.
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

# The board with the computer and the test program. nextpnr-ice40 stops with an error if a clock
# misses its target frequency in build/board.pcf. The last lines print the logic cell count and the
# maximum frequency of clk after routing.
board: emit
	yosys -q -l build/board.yosys.log -p 'synth_ice40 -top board -json build/board.json' \
		build/computer.v build/machine.v build/board.v
	nextpnr-ice40 -q --hx1k --package vq100 --pcf build/board.pcf --json build/board.json \
		--asc build/board.asc --log build/board.nextpnr.log
	icepack build/board.asc build/board.bin
	@grep -m1 'ICESTORM_LC:' build/board.nextpnr.log
	@grep "Max frequency for clock *'clk'" build/board.nextpnr.log | tail -1

# `make flash-board` writes build/board.bin with ICEPROG through the serial port PORT.
flash-board:
	@test $(words $(PORT)) = 1 || { echo "Found $(words $(PORT)) ports /dev/cu.usbmodem*, not 1." \
		"Connect the programmer, or give its port: make flash-board PORT=/dev/cu.usbmodemXXXX"; exit 1; }
	@test -f build/board.bin || { echo "build/board.bin is missing: run make board"; exit 1; }
	$(ICEPROG) -I $(PORT) build/board.bin
	$(ICEPROG) -I $(PORT) -c build/board.bin

# The computer for all the games. The ROM holds the random words of build/games/random.hex, and
# chparam sets the parameter ROM of the module board to this file. Run this target once, and again
# after each change of the hardware. Only this target writes random.hex: `make game` needs the same
# words to find the ROM in build/games/board.asc. The last lines print the logic cell count and the
# maximum frequency of clk after routing.
computer: emit
	icebram -g 16 2048 > build/games/random.hex
	yosys -q -l build/games/board.yosys.log \
		-p 'chparam -set ROM "build/games/random.hex" board; synth_ice40 -top board -json build/games/board.json' \
		build/computer.v build/machine.v build/board.v
	nextpnr-ice40 -q --hx1k --package vq100 --pcf build/board.pcf --json build/games/board.json \
		--asc build/games/board.asc --log build/games/board.nextpnr.log
	@grep -m1 'ICESTORM_LC:' build/games/board.nextpnr.log
	@grep "Max frequency for clock *'clk'" build/games/board.nextpnr.log | tail -1

# `make game GAME=<name>` patches the ROM words of build/games/<name>.hex into the built computer,
# and it makes build/games/<name>.bin. It does not run yosys and nextpnr, thus it is fast.
game: emit
	@test -n "$(GAME)" || { echo "Give the game: make game GAME=<name>"; exit 1; }
	@test -f build/games/board.asc || { echo "build/games/board.asc is missing: run make computer"; exit 1; }
	@test -f build/games/$(GAME).hex || { echo "build/games/$(GAME).hex is missing: the games are in build/games/*.hex"; exit 1; }
	icebram build/games/random.hex build/games/$(GAME).hex < build/games/board.asc \
		> build/games/$(GAME).asc
	icepack build/games/$(GAME).asc build/games/$(GAME).bin

# `make flash-game GAME=<name>` writes build/games/<name>.bin with ICEPROG through the serial port PORT.
flash-game:
	@test $(words $(PORT)) = 1 || { echo "Found $(words $(PORT)) ports /dev/cu.usbmodem*, not 1." \
		"Connect the programmer, or give its port: make flash-game GAME=<name> PORT=/dev/cu.usbmodemXXXX"; exit 1; }
	@test -f build/games/$(GAME).bin || { echo "build/games/$(GAME).bin is missing: run make game GAME=<name>"; exit 1; }
	$(ICEPROG) -I $(PORT) build/games/$(GAME).bin
	$(ICEPROG) -I $(PORT) -c build/games/$(GAME).bin

clean:
	rm -rf build
	lake clean
