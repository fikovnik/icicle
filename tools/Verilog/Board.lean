/-!
# The board

This file defines the top module `board` for the Olimex iCE40HX1K-EVB, its pin file for
`nextpnr-ice40`, and its test bench. The board has an ILI9341 display on SPI and six buttons. The
FPGA drives no reset pin and no backlight pin of the display: its pins RESET and LED are tied to
+3V3.

The top module is Verilog text in a Lean string, like the module `machine`. It is part of the
trusted base: no proof covers it. The test bench `bench` simulates it.
-/

namespace Hw.Board

/-- The clock of the computer is `CLK` (100 MHz) divided by `2 ^ divBits`: 1 gives 50 MHz, 2 gives
25 MHz, and 3 gives 12.5 MHz. A change needs no other edit: the top module, the pin file, the test
bench, and the delays of the test program come from this constant. If a path is too long for the
new clock, `nextpnr-ice40` stops with an error. -/
def divBits : Nat := 2

/-- The number of clock cycles of the computer in one millisecond. The test program calculates its
delays from this number. -/
def kHz : Nat := 100000 / 2 ^ divBits

/-- The pins of the top module: the port name, the package pin of the iCE40HX1K-VQ100, and the
direction. `CLK` is the 100 MHz oscillator. A button is active-low: it gives 0 when it is pushed.
An LED is active-high. -/
def pins : List (String × Nat × String) := [
  ("CLK", 15, "input"), ("BUT1", 41, "input"), ("BUT2", 42, "input"), ("BTN_UP", 7, "input"),
  ("BTN_RIGHT", 8, "input"), ("BTN_DOWN", 9, "input"), ("BTN_LEFT", 10, "input"),
  ("LED1", 40, "output"), ("LED2", 51, "output"), ("LCD_DC", 1, "output"),
  ("LCD_MOSI", 2, "output"), ("LCD_SCK", 3, "output"), ("LCD_CS", 4, "output")]

/-- The top module `board`. The parameter `ROM` is the file of the ROM words. The parts:

* `start`: the startup delay. The block RAMs do not return correct read data directly after
  configuration. Thus the counter holds the clock of the computer at 0 for 4096 cycles of `CLK`
  (41 us). Then it stops.
* `div` and `gb`: the clock `clk` of the computer. The critical path of the computer is longer
  than 10 ns, the period of `CLK`, and the chip in the VQ100 package has no PLL. With a clock
  enable on `CLK`, `nextpnr-ice40` checks each path against 10 ns. Thus `clk` is a divided clock.
  `div` is a logic signal, and `SB_GB` drives it onto a global network. This network delivers each
  edge to all flip-flops and block RAMs with low skew. With a large skew, a flip-flop that gets
  the edge late can read the new value of a different flip-flop.
* `s1` and `s2`: the synchronizers, two flip-flops in series for each button. The first flip-flop
  samples the inverted pin, thus 1 is pressed, and the initial value 0 is released.
* `m`: the module `machine`. The input word has the buttons in the bits 0 to 5: `BUT1`, `BUT2`, UP,
  RIGHT, DOWN, and LEFT.
* The `assign` lines repeat the bit mapping of `pins` in `test/DemoTest.lean`, and no proof
  connects the two.
  `io` has the port register `i` in the bits `16 * i` to `16 * i + 15`. Only `bench` checks the
  lines, and it does not check LED2. -/
def top : String :=
  s!"module board #(parameter ROM = \"build/board.hex\")
    ({", ".intercalate (pins.map fun (n, _, d) => s!"{d} {n}")});
  reg [12:0] start = 0;
  always @(posedge CLK) if (!start[12]) start <= start + 1;
  reg [{divBits - 1}:0] div = 0;
  always @(posedge CLK) if (start[12]) div <= div + 1;
  wire clk;
  SB_GB gb(.USER_SIGNAL_TO_GLOBAL_BUFFER(div[{divBits - 1}]), .GLOBAL_BUFFER_OUTPUT(clk));
  reg [5:0] s1 = 0, s2 = 0;
  always @(posedge clk) begin
    s1 <= ~\{BTN_LEFT, BTN_DOWN, BTN_RIGHT, BTN_UP, BUT2, BUT1};
    s2 <= s1;
  end
  wire [63:0] io;
  machine #(.ROM(ROM)) m(.clk(clk), .x(\{10'b0, s2}), .regs(), .io(io));
  assign LCD_DC = io[0];
  assign LCD_CS = io[1];
  assign LED1 = io[2];
  assign LED2 = io[3];
  assign LCD_MOSI = io[23];
  assign LCD_SCK = io[32];
endmodule
"

/-- The pin file for `nextpnr-ice40`: the package pin of each port, and the frequency in MHz of
`CLK` and of the clock `clk` of the computer. With these frequency constraints, `nextpnr-ice40`
stops with an error if a path is longer than the period of its clock. -/
def pcf : String :=
  String.join (pins.map fun (n, p, _) => s!"set_io {n} {p}\n") ++
    s!"set_frequency CLK 100\nset_frequency clk {kHz.toFloat / 1000}\n"

/-- The test bench of the module `board` with the ROM file `hex`. `want` holds the bytes that the
display must receive, each with its `dc` level. They are `Demo.want`, and the test of
`test/DemoTest.lean` compares them with the Lean model. `presses` holds a pin and a number of
instructions for each step of the test. The parts:

* `CLK` toggles every 5 ns: 100 MHz. The buttons start released, at 1.
* The recorder models the display: it samples `LCD_DC` only at the last bit of a byte, as the
  ILI9341 does. `LCD_CS` must be 0, and a byte after the last entry of `want` is an error. `!==`
  also fails on a bit with the value `x`, and `!=` does not.
* The main block applies the input of the Lean test: each entry of `presses` pushes its button, at
  0, for its number of instructions. The pin `""` means no button. An instruction is two cycles of
  `clk`, thus `t` ns. The first wait ends directly after the first rising edge of `clk`. It
  includes the startup delay of `top`, 4096 cycles of `CLK`. At the end, the display must have
  received all the bytes, and LED1 must be on.

At the first mismatch, `$fatal` stops the simulation with an error. -/
def bench (hex : String) (want : List (Bool × Nat)) (presses : List (String × Nat)) : String :=
  let t := 20 * 2 ^ divBits
  let press := fun ((b, n) : String × Nat) =>
    if b = "" then s!"    #{n * t};" else s!"    {b} = 0; #{n * t}; {b} = 1;"
  "\n".intercalate ([
    "`timescale 1ns / 1ps",
    "module board_tb;",
    "  reg CLK = 0, BUT1 = 1, BUT2 = 1, BTN_UP = 1, BTN_RIGHT = 1, BTN_DOWN = 1, BTN_LEFT = 1;",
    "  wire LED1, LED2, LCD_DC, LCD_MOSI, LCD_SCK, LCD_CS;",
    s!"  board #(.ROM(\"{hex}\")) dut(.*);",
    "  always #5 CLK = ~CLK;",
    s!"  reg [8:0] want [0:{want.length - 1}];",
    "  reg [7:0] sr = 0;",
    "  integer k = 0, i = 0;",
    "  always @(posedge LCD_SCK) begin",
    "    sr = {sr[6:0], LCD_MOSI};",
    "    k = k + 1;",
    "    if (k == 8) begin",
    s!"      if (i == {want.length} || \{LCD_CS, LCD_DC, sr} !== \{1'b0, want[i]})",
    "        $fatal(1, \"FAIL byte %0d: cs %b dc %b %h\", i, LCD_CS, LCD_DC, sr);",
    "      i = i + 1;",
    "      k = 0;",
    "    end",
    "  end",
    "  initial begin"] ++
    want.mapIdx (fun i (dc, b) => s!"    want[{i}] = \{1'b{dc.toNat}, 8'd{b}};") ++
    [s!"    #{(4096 + 2 ^ (divBits - 1)) * 10};"] ++ presses.map press ++ [
    s!"    if (i != {want.length} || LED1 !== 1) $fatal(1, \"FAIL %0d bytes, LED1 %b\", i, LED1);",
    "    $display(\"board_tb: %0d bytes, 0 failures\", i);",
    "    $finish;",
    "  end",
    "endmodule", ""])

end Hw.Board
