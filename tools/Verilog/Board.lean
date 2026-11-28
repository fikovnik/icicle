/-!
# The board

This file defines the top-level `board` module for the Olimex iCE40HX1K-EVB, its `nextpnr-ice40`
pin file, and its test bench. The board has an ILI9341 SPI display and six buttons. The FPGA does
not drive the display reset or backlight pins: RESET and LED connect directly to +3V3.

Like `machine`, the top module is Verilog text inside a Lean string. It is part of the trusted
base, with no proof covering it. The test bench `bench` simulates it.
-/

namespace Hw.Board

/-- Clock divider exponent. The computer clock is `CLK` (100 MHz) divided by `2 ^ divBits`: 1
gives 50 MHz, 2 gives 25 MHz, and 3 gives 12.5 MHz. Changing this constant requires no other
edits. The top module, pin file, test bench, and test program delays all derive from it. If a path
is too long for the new clock, `nextpnr-ice40` stops with an error. -/
def divBits : Nat := 2

/-- Number of computer clock cycles per millisecond. The test program calculates its delays from
this value. -/
def kHz : Nat := 100000 / 2 ^ divBits

/-- Pin table for the top module: port name, iCE40HX1K-VQ100 package pin, and direction. `CLK` is
the 100 MHz oscillator. Buttons are active-low (0 when pressed), and LEDs are active-high. -/
def pins : List (String × Nat × String) := [
  ("CLK", 15, "input"), ("BUT1", 41, "input"), ("BUT2", 42, "input"), ("BTN_UP", 7, "input"),
  ("BTN_RIGHT", 8, "input"), ("BTN_DOWN", 9, "input"), ("BTN_LEFT", 10, "input"),
  ("LED1", 40, "output"), ("LED2", 51, "output"), ("LCD_DC", 1, "output"),
  ("LCD_MOSI", 2, "output"), ("LCD_SCK", 3, "output"), ("LCD_CS", 4, "output")]

/-- Top-level `board` module. Parameter `ROM` is the ROM word file. Structure:

* `start`: startup delay counter. Block RAMs do not return valid read data right after FPGA
  configuration. The counter holds the computer clock at 0 for 4096 `CLK` cycles (41 us), then
  stops.
* `div` and `gb`: computer clock `clk`. The computer critical path exceeds the 10 ns period of
  `CLK`, and the VQ100 package has no PLL. With a clock enable on `CLK`, `nextpnr-ice40` times
  every path against 10 ns, so `clk` uses a divided clock instead. Because `div` is a logic
  signal, `SB_GB` buffers it onto a global clock network for low skew across all flip-flops and
  block RAMs. High skew lets a late flip-flop capture the new value of another flip-flop.
* `s1` and `s2`: two-stage flip-flop synchronizers for each button. The first stage samples the
  inverted pin, so 1 means pressed and the initial value 0 means released.
* `m`: the `machine` instance. Input word bits 0 to 5 hold `BUT1`, `BUT2`, UP, RIGHT, DOWN, and
  LEFT.
* The `assign` statements repeat the bit mapping of `pins` in `test/DemoTest.lean`, and no proof
  connects the two. `io` stores port register `i` in bits `16 * i` through `16 * i + 15`. Only
  `bench` tests these wiring lines, and it does not test LED2. -/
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

/-- Pin file for `nextpnr-ice40`. It maps each port to its package pin and sets the frequencies
(in MHz) of `CLK` and the computer clock `clk`. With these constraints, `nextpnr-ice40` stops with
an error if any path exceeds its clock period. -/
def pcf : String :=
  String.join (pins.map fun (n, p, _) => s!"set_io {n} {p}\n") ++
    s!"set_frequency CLK 100\nset_frequency clk {kHz.toFloat / 1000}\n"

/-- Test bench for the `board` module with ROM file `hex`. `want` holds the bytes that the display
must receive, each paired with its `dc` level. These come from `Demo.want`, which
`test/DemoTest.lean` compares against the Lean model. Each entry in `presses` gives a button pin
and an instruction count for one test step. Structure:

* `CLK` toggles every 5 ns (100 MHz). All buttons start released at 1.
* The recorder models the ILI9341 display: it samples `LCD_DC` only on the last bit of each byte.
  `LCD_CS` must be 0, and any byte past the end of `want` is an error. Unlike `!=`, `!==` also
  catches unknown `x` bits.
* The main block drives the Lean test inputs. Each `presses` entry holds its button low (0) for
  its instruction count, and pin `""` means no button. One instruction takes two `clk` cycles (`t`
  ns). The first wait ends directly after the first rising edge of `clk`. It includes the
  4096-cycle `CLK` startup delay in `top`. At the end, the display must receive all bytes in
  `want`, and LED1 must be on.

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
