import Hw.Computer
import Hw.Verilog

/-!
# The machine

This file builds the computer as Verilog modules for the FPGA: the `computer` circuit, register
flip-flops, and the three memories. It is part of step 10 of `docs/plan.md`.

The file has three parts:

* `computerFlat`: the `computer` circuit with one input bus and one output bus. The printer in
  `Hw/Verilog.lean` emits it as the `computer` module.
* `machine`: the Verilog text for module `machine`, with its flip-flops, memories, and `computer`
  instance. Its `always` block translates `Computer.tick` to Verilog.
* `machineBench`: a test bench that compares the module registers against
  `Computer.run Computer.fn` after each clock edge.

This file has no proofs. It is part of the trusted base: no proof shows that `machine` implements
`Computer.tick`. The test bench is a test, not a proof.
-/

namespace Hw
open Isa

variable {V : Type}

/-- Pack memory control signals into one bus in `word ++ addr ++ we ++ read` order. From low bits
to high bits, the fields are read address, write enable, write address, and write word. -/
def PortB.flat {a : Nat} (p : PortB V a) : Bus V (16 + (a + (1 + a))) :=
  .append p.word (.append p.addr (.append (.cons p.we .nil) p.read))

/-- The `computer` circuit wrapped into one input bus and one output bus, bit 0 first:

* Input `i`: registers in bits 0 to 52 (`pc` 0 to 11, `t` 12 to 27, `n` 28 to 43, `sp` 44 to 51,
  `phase` 52). Memory read data follows: `ir` (53 to 68), `c` (69 to 84), and `m` (85 to 100).
* Output `o`: next registers in bits 0 to 52 (same layout as `i`) and the ROM read address in bits
  53 to 63. Stack memory uses read address 64 to 71, write enable 72, write address 73 to 80, and
  word 81 to 96. Data memory uses read address 97 to 106, write enable 107, write address 108 to
  117, and word 118 to 133.

The offsets are hard-coded numbers. No proof covers them, so only the test bench detects a wrong
offset. -/
def computerFlat (i : Bus V 101) : Circuit V (Bus V 134) := do
  let r : RegsB V := ⟨Bus.take 12 i, Bus.take 16 (Bus.drop 12 i), Bus.take 16 (Bus.drop 28 i),
    Bus.take 8 (Bus.drop 44 i), i[52]⟩
  let o ← computer r (Bus.take 16 (Bus.drop 53 i)) (Bus.take 16 (Bus.drop 69 i)) (Bus.drop 85 i)
  let n := o.next
  let regs : Bus V 53 :=
    .append (.cons n.phase .nil) (.append n.sp (.append n.n (.append n.t n.pc)))
  pure (.append o.ram.flat (.append o.stk.flat (.append o.rom regs)))

/-- The Verilog module `machine`, which wraps the computer with its clock. Parameter `ROM` is the
ROM word file, and port `regs` exposes the CPU registers to the test bench. Structure:

* `r`: a 53-bit register holding all CPU registers. It starts at 0, so the first cycle fetches
  from address 0. The module does not decode register fields: it feeds the low 53 bits of `o` back
  to `i`.
* `ir`, `c`, and `m`: read outputs of the three memories. They have no initial value because the
  first cycle is a fetch cycle, which does not read them.
* `rom`, `stk`, and `ram`: the three memories. The `initial` block loads `rom` from `ROM` and
  clears all words in `stk` and `ram` to 0.
* `comb`: the combinational `computer` instance.
* `always` block: advances state on each clock edge, with one line per field of `Computer.tick`.
  The two `if` lines implement `Port.tick`. All nonblocking assignments (`<=`) take effect
  together on the edge, so each memory reads the word from before the edge.

`(* no_rw_check *)` tells `yosys` not to add collision logic for a read and write to the same
address on one edge. That read data has no effect. Memories write only at the edge of an execute
cycle. The next cycle is a fetch cycle, which ignores read data. -/
def machine : String :=
  "module machine #(parameter ROM = \"rom.hex\") (input clk, output [52:0] regs);
  reg [52:0] r = 0;
  reg [15:0] ir, c, m;
  (* no_rw_check *) reg [15:0] rom [0:2047];
  (* no_rw_check *) reg [15:0] stk [0:255];
  (* no_rw_check *) reg [15:0] ram [0:1023];
  integer k;
  initial begin
    $readmemh(ROM, rom);
    for (k = 0; k < 256; k = k + 1) stk[k] = 0;
    for (k = 0; k < 1024; k = k + 1) ram[k] = 0;
  end
  wire [133:0] o;
  computer comb(.i({m, c, ir, r}), .o(o));
  always @(posedge clk) begin
    r <= o[52:0];
    ir <= rom[o[63:53]];
    c <= stk[o[71:64]];
    if (o[72]) stk[o[80:73]] <= o[96:81];
    m <= ram[o[106:97]];
    if (o[107]) ram[o[117:108]] <= o[133:118];
  end
  assign regs = r;
endmodule
"

/-- Pack the registers into one 53-bit value with the layout of port `regs`. This matches the
`regs` bus in `computerFlat`. -/
def Regs.flat (r : Regs) : BitVec 53 := BitVec.ofBool r.phase ++ r.sp ++ r.n ++ r.t ++ r.pc

/-- Initial state of module `machine`: all registers and memory words start at 0. The module
leaves `ir`, `c`, and `m` uninitialized because the first cycle is a fetch cycle and does not use
them. -/
def Computer.start : Computer.State := ⟨⟨0, 0, 0, 0, false⟩, 0, 0, 0, fun _ => 0, fun _ => 0⟩

/-- ROM hex file for `$readmemh`: 2048 lines starting from address 0, each holding one word as four
hex digits. -/
def romHex (rom : BitVec 11 → Word) : String :=
  String.join ((List.range 2048).map fun a => (rom (.ofNat 11 a)).toHex ++ "\n")

/-- Test bench for module `machine` with ROM `rom` over `edges` clock edges. `hex` is the ROM word
file. After each edge, the registers must match `Computer.run Computer.fn rom Computer.start`.
`scanl` builds the state sequence by applying `Computer.tick` step by step. At the first mismatch,
`$fatal` stops the simulation with an error. -/
def machineBench (rom : BitVec 11 → Word) (hex : String) (edges : Nat) : String :=
  let states := (List.range edges).scanl (fun s _ => Computer.tick Computer.fn rom s) Computer.start
  let line (s : Computer.State) := s!"    step(53'd{s.regs.flat.toNat});"
  "\n".intercalate ([
    "module machine_tb;",
    "  reg clk = 0;",
    "  wire [52:0] regs;",
    s!"  machine #(.ROM(\"{hex}\")) dut(.clk(clk), .regs(regs));",
    "  task step(input [52:0] want); begin",
    "    #1 clk = 1; #1 clk = 0;",
    "    if (regs !== want) $fatal(1, \"FAIL regs=%h want=%h\", regs, want);",
    "  end endtask",
    "  initial begin"] ++ states.tail.map line ++ [
    s!"    $display(\"machine_tb: {edges} clock edges, 0 failures\");",
    "    $finish;",
    "  end",
    "endmodule", ""])

end Hw
