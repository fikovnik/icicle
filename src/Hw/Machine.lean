import Hw.Computer
import Hw.Verilog

/-!
# The machine

The machine is the computer as Verilog modules for the FPGA: the circuit `computer`, the flip-flops
of the registers and of the port registers, and the three memories.

The file has three parts:

* `computerFlat`: the circuit `computer` with one input bus and one output bus. The printer of
  `Hw/Verilog.lean` emits it as the module `computer`.
* `machine`: the Verilog text of the module `machine`, with the flip-flops, the memories, and the
  module `computer`. Its `always` block is `Computer.tick` in Verilog.
* `machineBench`: a test bench. Before each clock edge, it drives a word of an input stream on the
  port `x`. After each clock edge, it compares the registers and the port registers of the module
  with the registers and the port registers of `Computer.run Computer.fn`.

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
  and `phase` 52), then the read data `ir` 53 to 68, `c` 69 to 84, and `m` 85 to 100. Then the
  input word `x` 101 to 116. Then the port registers 0 to 3, 16 bits each: 117 to 132, 133 to
  148, 149 to 164, and 165 to 180.
* The output `o`: the next registers 0 to 52, in the layout of the input. Then the read address of
  the ROM 53 to 63. Then the stack memory: the read address 64 to 71, the write enable 72, the
  write address 73 to 80, and the word 81 to 96. Then the data memory: the read address 97 to
  106, the write enable 107, the write address 108 to 117, and the word 118 to 133. Then the next
  port registers 0 to 3: 134 to 149, 150 to 165, 166 to 181, and 182 to 197.

The offsets are hard-coded numbers. No proof covers them: only the test bench detects a wrong
offset. -/
def computerFlat (i : Bus V 181) : Circuit V (Bus V 198) := do
  let r : RegsB V := ⟨Bus.take 12 i, Bus.take 16 (Bus.drop 12 i), Bus.take 16 (Bus.drop 28 i),
    Bus.take 8 (Bus.drop 44 i), i[52]⟩
  let io : BitVec 2 → Bus V 16
    | 0 => Bus.take 16 (Bus.drop 117 i) | 1 => Bus.take 16 (Bus.drop 133 i)
    | 2 => Bus.take 16 (Bus.drop 149 i) | 3 => Bus.drop 165 i
  let o ← computer r io (Bus.take 16 (Bus.drop 101 i)) (Bus.take 16 (Bus.drop 53 i))
    (Bus.take 16 (Bus.drop 69 i)) (Bus.take 16 (Bus.drop 85 i))
  let n := o.next
  let regs : Bus V 53 :=
    .append (.cons n.phase .nil) (.append n.sp (.append n.n (.append n.t n.pc)))
  pure (.append (o.io 3) (.append (o.io 2) (.append (o.io 1) (.append (o.io 0)
    (.append o.ram.flat (.append o.stk.flat (.append o.rom regs)))))))

/-- The Verilog module `machine`: the computer with its clock. The parameter `ROM` is the file of
the ROM words. The port `x` is the input word. The port `regs` exposes the registers, and the port
`io` exposes the four port registers. The module is independent of the pin assignment. The parts:

* `r`: one 53-bit register for all the registers. Its initial value is 0, thus the first cycle is
  a fetch cycle at the address 0. The module does not decode the register fields: it feeds the
  low 53 bits of `o` back to `i`.
* `p`: one 64-bit register for the four port registers, with the port register 0 in the low 16
  bits. Its initial value is 0. The module feeds the bits 134 to 197 of `o` back to `i`.
* `ir`, `c`, and `m`: the read data of the three memories. They have no initial value. The first
  cycle is a fetch cycle, and a fetch cycle does not use them.
* `rom`, `stk`, and `ram`: the three memories. The `initial` block loads the ROM words from the
  file `ROM`, and it sets each word of the two other memories to 0.
* `comb`: the module `computer`, the combinational logic. It takes `x` directly from the port.
* The `always` block: one clock edge. Each line computes one field of the state of
  `Computer.tick`. The two lines with `if` are `Port.tick`. All nonblocking assignments `<=` take
  effect at the same edge, thus each memory reads the word from before the edge.

`(* no_rw_check *)` tells `yosys` to add no logic for a read and a write to the same address on
the same edge. The read data of such an edge has no effect. A memory writes only at the edge of
an execute cycle, and the next cycle is a fetch cycle. A fetch cycle does not use the read data. -/
def machine : String :=
  "module machine #(parameter ROM = \"rom.hex\")
    (input clk, input [15:0] x, output [52:0] regs, output [63:0] io);
  reg [52:0] r = 0;
  reg [63:0] p = 0;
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
  wire [197:0] o;
  computer comb(.i({p, x, m, c, ir, r}), .o(o));
  always @(posedge clk) begin
    r <= o[52:0];
    ir <= rom[o[63:53]];
    c <= stk[o[71:64]];
    if (o[72]) stk[o[80:73]] <= o[96:81];
    m <= ram[o[106:97]];
    if (o[107]) ram[o[117:108]] <= o[133:118];
    p <= o[197:134];
  end
  assign regs = r;
  assign io = p;
endmodule
"

/-- The registers as one 53-bit value, in the layout of the port `regs`: the same order as the bus
`regs` of `computerFlat`. -/
def Regs.flat (r : Regs) : BitVec 53 := BitVec.ofBool r.phase ++ r.sp ++ r.n ++ r.t ++ r.pc

/-- The initial state of the module `machine`: all registers 0, all words 0, and all port
registers 0. The module has no initial value for `ir`, `c`, and `m`, but the first cycle is a
fetch cycle, which does not use them. -/
def Computer.start : Computer.State :=
  ⟨⟨0, 0, 0, 0, false⟩, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- The file of the ROM words for `$readmemh`: 2048 lines, one for each address from 0. Each line
is a word in four hex digits. -/
def romHex (rom : BitVec 11 → Word) : String :=
  String.join ((List.range 2048).map fun a => (rom (.ofNat 11 a)).toHex ++ "\n")

/-- The test bench of the module `machine` with the ROM `rom` and the input stream `x`, for `edges`
clock edges. `hex` is the file of the ROM words. Before the clock edge `i`, the test bench drives
`x i` on the port `x`. After each clock edge, the registers and the port registers must equal the
registers and the port registers of `Computer.run Computer.fn rom x Computer.start`. `scanl`
computes the states in sequence: each state is one `Computer.tick` of the previous state. `io`
packs the port registers in the layout of the port `io`. At the first mismatch, `$fatal` stops
the simulation with an error. -/
def machineBench (rom : BitVec 11 → Word) (x : Nat → Word) (hex : String) (edges : Nat) :
    String :=
  let states :=
    (List.range edges).scanl (fun s i => Computer.tick Computer.fn rom (x i) s) Computer.start
  let io (s : Computer.State) : BitVec 64 := s.io 3 ++ s.io 2 ++ s.io 1 ++ s.io 0
  let line (i : Nat) (s : Computer.State) :=
    s!"    step(16'd{(x i).toNat}, 53'd{s.regs.flat.toNat}, 64'd{(io s).toNat});"
  "\n".intercalate ([
    "module machine_tb;",
    "  reg clk = 0;",
    "  reg [15:0] x;",
    "  wire [52:0] regs;",
    "  wire [63:0] io;",
    s!"  machine #(.ROM(\"{hex}\")) dut(.clk(clk), .x(x), .regs(regs), .io(io));",
    "  task step(input [15:0] xi, input [52:0] want, input [63:0] wantIo); begin",
    "    x = xi; #1 clk = 1; #1 clk = 0;",
    "    if (regs !== want || io !== wantIo)",
    "      $fatal(1, \"FAIL regs=%h io=%h want=%h %h\", regs, io, want, wantIo);",
    "  end endtask",
    "  initial begin"] ++ states.tail.mapIdx line ++ [
    s!"    $display(\"machine_tb: {edges} clock edges, 0 failures\");",
    "    $finish;",
    "  end",
    "endmodule", ""])

end Hw
