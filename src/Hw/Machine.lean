import Hw.Computer
import Hw.Verilog

/-!
# The machine

The machine is the computer as Verilog modules for the FPGA: the circuit `computer`, the
flip-flops of the registers, and the three memories. This file is part of step 10 of
`docs/plan.md`.

The file has three parts:

* `computerFlat`: the circuit `computer` with one input bus and one output bus. The printer of
  `Hw/Verilog.lean` emits it as the module `computer`.
* `machine`: the Verilog text of the module `machine`, with the flip-flops, the memories, and the
  module `computer`. Its `always` block is `Computer.tick` in Verilog.
* `machineBench`: a test bench. After each clock edge, it compares the registers of the module
  with the registers of `Computer.run Computer.fn`.

This file has no proofs. It is part of the trusted base: no proof shows that the module `machine`
implements `Computer.tick`. The test bench is a test, not a proof.
-/

namespace Hw
open Isa

variable {V : Type}

/-- The control signals of a memory as one bus: the read address in the low bits, then the write
enable, the write address, and the word. This is the order of `word ++ addr ++ we ++ read`. -/
def PortB.flat {a : Nat} (p : PortB V a) : Bus V (16 + (a + (1 + a))) :=
  .append p.word (.append p.addr (.append (.cons p.we .nil) p.read))

/-- The computer with one input bus and one output bus. The bits of the two ports, bit 0 first:

* The input `i`: the registers 0 to 52 (`pc` 0 to 11, `t` 12 to 27, `n` 28 to 43, `sp` 44 to 51,
  and `phase` 52), then the read data `ir` 53 to 68, `c` 69 to 84, and `m` 85 to 100.
* The output `o`: the next registers 0 to 52, in the layout of the input. Then the read address of
  the ROM 53 to 63. Then the stack memory: the read address 64 to 71, the write enable 72, the
  write address 73 to 80, and the word 81 to 96. Then the data memory: the read address 97 to
  106, the write enable 107, the write address 108 to 117, and the word 118 to 133.

The offsets are hard-coded numbers. No proof covers them: only the test bench detects a wrong
offset. -/
def computerFlat (i : Bus V 101) : Circuit V (Bus V 134) := do
  let r : RegsB V := ⟨Bus.take 12 i, Bus.take 16 (Bus.drop 12 i), Bus.take 16 (Bus.drop 28 i),
    Bus.take 8 (Bus.drop 44 i), i[52]⟩
  let o ← computer r (Bus.take 16 (Bus.drop 53 i)) (Bus.take 16 (Bus.drop 69 i)) (Bus.drop 85 i)
  let n := o.next
  let regs : Bus V 53 :=
    .append (.cons n.phase .nil) (.append n.sp (.append n.n (.append n.t n.pc)))
  pure (.append o.ram.flat (.append o.stk.flat (.append o.rom regs)))

/-- The Verilog module `machine`: the computer with its clock. The parameter `ROM` is the file of
the ROM words. The port `regs` exposes the registers to the test bench. The parts:

* `r`: one 53-bit register for all the registers. Its initial value is 0, thus the first cycle is
  a fetch cycle at the address 0. The module does not decode the register fields: it feeds the
  low 53 bits of `o` back to `i`.
* `ir`, `c`, and `m`: the read data of the three memories. They have no initial value. The first
  cycle is a fetch cycle, and a fetch cycle does not use them.
* `rom`, `stk`, and `ram`: the three memories. The `initial` block loads the ROM words from the
  file `ROM`, and it sets each word of the two other memories to 0.
* `comb`: the module `computer`, the combinational logic.
* The `always` block: one clock edge. Each line computes one field of the state of
  `Computer.tick`. The two lines with `if` are `Port.tick`. All nonblocking assignments `<=` take
  effect at the same edge, thus each memory reads the word from before the edge.

`(* no_rw_check *)` tells `yosys` to add no logic for a read and a write to the same address on
the same edge. The read data of such an edge has no effect. A memory writes only at the edge of
an execute cycle, and the next cycle is a fetch cycle. A fetch cycle does not use the read data. -/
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

/-- The registers as one 53-bit value, in the layout of the port `regs`: the same order as the bus
`regs` of `computerFlat`. -/
def Regs.flat (r : Regs) : BitVec 53 := BitVec.ofBool r.phase ++ r.sp ++ r.n ++ r.t ++ r.pc

/-- The initial state of the module `machine`: all registers 0, and all words 0. The module has no
initial value for `ir`, `c`, and `m`, but the first cycle is a fetch cycle, which does not use
them. -/
def Computer.start : Computer.State := ⟨⟨0, 0, 0, 0, false⟩, 0, 0, 0, fun _ => 0, fun _ => 0⟩

/-- The file of the ROM words for `$readmemh`: 2048 lines, one for each address from 0. Each line
is a word in four hex digits. -/
def romHex (rom : BitVec 11 → Word) : String :=
  String.join ((List.range 2048).map fun a => (rom (.ofNat 11 a)).toHex ++ "\n")

/-- The test bench of the module `machine` with the ROM `rom`, for `edges` clock edges. `hex` is
the file of the ROM words. After each clock edge, the registers must equal the registers of
`Computer.run Computer.fn rom Computer.start`. `scanl` computes the states in sequence: each state
is one `Computer.tick` of the previous state. At the first mismatch, `$fatal` stops the simulation
with an error. -/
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
