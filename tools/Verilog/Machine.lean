import Hw.Computer
import Verilog.Printer

/-!
# The machine

The machine is the computer as Verilog modules for the FPGA: the circuit `computer`, the flip-flops
of the registers and of the port registers, and the three memories.

The file has three parts:

* `computerFlat`: the circuit `computer` with one input bus and one output bus, together with
  `eval_computerFlat`, which verifies every input and output bit offset against `Computer.cycle`.
  The printer of `tools/Verilog/Printer.lean` emits it as the module `computer`.
* `machine`: the Verilog text of the module `machine`, with the flip-flops, the memories, and the
  module `computer`. Its `always` block is `Computer.tick` in Verilog.
* `machineBench`: a test bench. Before each clock edge, it drives a word of an input stream on the
  port `x`. After each clock edge, it compares the registers and the port registers of the module
  with the registers and the port registers of `Computer.run Computer.fn`.

The Verilog strings `machine` and `machineBench` are part of the trusted base: no proof shows that
the module `machine` implements `Computer.tick`. The test bench is a test, not a proof.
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

`eval_computerFlat` verifies every input and output bit offset against `Computer.cycle`. -/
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

/-- Unpack a 53-bit register bus into `Regs`, with the layout of `o[52:0]` in the Verilog module
`machine`. -/
def Regs.ofBits (w : BitVec 53) : Regs :=
  ⟨w.extractLsb' 0 12, w.extractLsb' 12 16, w.extractLsb' 28 16, w.extractLsb' 44 8, w[52]⟩

/-- Unpack a memory port bus (`word ++ addr ++ we ++ read`) into `Port a`, with the layout of the
`stk` (`o[96:64]`) and `ram` (`o[133:97]`) slices of the Verilog module `machine`. -/
def Port.ofBits {a : Nat} (w : BitVec (16 + (a + (1 + a)))) : Port a :=
  ⟨w.extractLsb' 0 a,
    if w[a] then some (w.extractLsb' (a + 1) a, w.extractLsb' (2 * a + 1) 16) else none⟩

/-- Unpack the 198-bit output port `o` of `computerFlat` back into `Computer.Out`. The bit slices
are exactly the slices that the Verilog module `machine` reads (`o[52:0]`, `o[63:53]`,
`o[96:64]`, `o[133:97]`, and `o[197:134]`). -/
def Computer.Out.ofBits (o : BitVec 198) : Computer.Out where
  next := Regs.ofBits (o.extractLsb' 0 53)
  rom := o.extractLsb' 53 11
  stk := Port.ofBits (o.extractLsb' 64 33)
  ram := Port.ofBits (o.extractLsb' 97 37)
  io
    | 0 => o.extractLsb' 134 16 | 1 => o.extractLsb' 150 16
    | 2 => o.extractLsb' 166 16 | 3 => o.extractLsb' 182 16

/-- A slice wholly inside the low vector `b` of `a ++ b` ignores `a`. `ofBits_pack` uses this
lemma and `extractLsb'_append_hi` to unpack nested `Bus.append` trees. -/
theorem extractLsb'_append_lo {n m s l : Nat} (a : BitVec n) (b : BitVec m) (h : s + l ≤ m) :
    (a ++ b).extractLsb' s l = b.extractLsb' s l := by
  ext k hk; simp [BitVec.getLsbD_append, show s + k < m by omega]

/-- A slice wholly inside the high vector `a` of `a ++ b` shifts its start index by `m`. -/
theorem extractLsb'_append_hi {n m s l : Nat} (a : BitVec n) (b : BitVec m) (h : m ≤ s) :
    (a ++ b).extractLsb' s l = a.extractLsb' (s - m) l := by
  ext k hk; simp [BitVec.getLsbD_append, show ¬(s + k < m) by omega,
    show s + k - m = s - m + k by omega]

/-- `extractLsb' 0 n` of an `n`-bit vector is the vector itself. -/
theorem extractLsb'_self {n : Nat} (a : BitVec n) : a.extractLsb' 0 n = a := by
  ext k hk; simp

/-- Bit `k` of `a ++ b` comes from `b` when `k < m`. -/
theorem getElem_append_lo {n m k : Nat} (a : BitVec n) (b : BitVec m) (hk : k < n + m)
    (h : k < m) : (a ++ b)[k] = b[k] := by
  simp [BitVec.getElem_append, h]

/-- Bit `k` of `a ++ b` comes from `a` at index `k - m` when `m ≤ k`. -/
theorem getElem_append_hi {n m k : Nat} (a : BitVec n) (b : BitVec m) (hk : k < n + m)
    (h : m ≤ k) : (a ++ b)[k] = a[k - m] := by
  simp [BitVec.getElem_append, show ¬(k < m) by omega]

/-- The low `l₂` bits of a slice `x.extractLsb' s l₁` (with `l₂ ≤ l₁`) are `x.extractLsb' s l₂`.
`eval_computerFlat` uses this lemma to simplify `Bus.take l₂ (Bus.drop s i)`. -/
theorem extractLsb'_zero_extractLsb' {w s l₁ l₂ : Nat} (x : BitVec w) (h : l₂ ≤ l₁) :
    (x.extractLsb' s l₁).extractLsb' 0 l₂ = x.extractLsb' s l₂ := by
  ext k hk; simp [show k < l₁ by omega]

/-- `Regs.ofBits` recovers `r.toRegs` from a packed `RegsB Bool`. `ofBits_pack` uses it for
`o.next`. -/
theorem ofBits_regs (r : RegsB Bool) :
    Regs.ofBits (Bus.append (.cons r.phase .nil)
      (.append r.sp (.append r.n (.append r.t r.pc)))).toBitVec = r.toRegs := by
  simp only [Regs.ofBits, RegsB.toRegs, Bus.toBitVec_append, Bus.toBitVec]
  congr 1
  · repeat rw [extractLsb'_append_lo _ _ (by omega)]
    exact extractLsb'_self _
  · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_append_lo _ _ (by omega),
      extractLsb'_append_lo _ _ (by omega), extractLsb'_append_hi _ _ (by omega)]
    exact extractLsb'_self _
  · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_append_lo _ _ (by omega),
      extractLsb'_append_hi _ _ (by omega)]
    exact extractLsb'_self _
  · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_append_hi _ _ (by omega)]
    exact extractLsb'_self _
  · rw [getElem_append_hi _ _ _ (by omega)]
    simp

/-- `Port.ofBits` recovers `p.toPort` from `p.flat`, for any address width `a`. `ofBits_pack` uses
it for both `stk` (`a = 8`) and `ram` (`a = 10`). -/
theorem ofBits_port {a : Nat} (p : PortB Bool a) :
    Port.ofBits p.flat.toBitVec = p.toPort := by
  simp only [Port.ofBits, PortB.toPort, PortB.flat, Bus.toBitVec_append, Bus.toBitVec]
  congr 1
  · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_append_lo _ _ (by omega),
      extractLsb'_append_lo _ _ (by omega)]
    exact extractLsb'_self _
  · have hwe : (p.word.toBitVec ++ (p.addr.toBitVec ++ (BitVec.nil.concat p.we ++ p.read.toBitVec)))[a] =
        p.we := by
      rw [getElem_append_lo _ _ _ (by omega), getElem_append_lo _ _ _ (by omega),
        getElem_append_hi _ _ _ (by omega)]
      simp
    rw [hwe]
    cases p.we
    · rfl
    · simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_append_hi _ _ (by omega),
          show a + 1 - (1 + a) = 0 by omega]
        exact extractLsb'_self _
      · rw [extractLsb'_append_hi _ _ (by omega), show 2 * a + 1 - (a + (1 + a)) = 0 by omega]
        exact extractLsb'_self _

/-- `Computer.Out.ofBits` recovers `o.toOut` from the packed 198-bit bus of
`o : Computer.OutB Bool`. `eval_computerFlat` uses this lemma to verify all output bit offsets.

The proof strips the seven top-level `Bus.append` layers for each field (`next`, `rom`, `stk`,
`ram`, and `io 0..3`). It delegates the register and port layouts to `ofBits_regs` and
`ofBits_port`. -/
theorem ofBits_pack (o : Computer.OutB Bool) :
    let n := o.next
    let regs : Bus Bool 53 :=
      .append (.cons n.phase .nil) (.append n.sp (.append n.n (.append n.t n.pc)))
    let bus : Bus Bool 198 := .append (o.io 3) (.append (o.io 2) (.append (o.io 1)
      (.append (o.io 0) (.append o.ram.flat (.append o.stk.flat (.append o.rom regs))))))
    Computer.Out.ofBits bus.toBitVec = o.toOut := by
  intro n regs bus
  simp only [Computer.Out.ofBits, Computer.OutB.toOut, bus, Bus.toBitVec_append]
  congr 1
  · -- `next` (bits 0..52): strip all outer layers, then unpack with `ofBits_regs`.
    repeat rw [extractLsb'_append_lo _ _ (by omega)]
    rw [extractLsb'_self]
    exact ofBits_regs o.next
  · -- `rom` (bits 53..63).
    repeat rw [extractLsb'_append_lo _ _ (by omega)]
    rw [extractLsb'_append_hi _ _ (by omega)]
    exact extractLsb'_self _
  · -- `stk` (bits 64..96): strip the layers around `o.stk.flat`, then unpack with `ofBits_port`.
    repeat rw [extractLsb'_append_lo _ _ (by omega)]
    rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_self]
    exact ofBits_port o.stk
  · -- `ram` (bits 97..133): strip the layers around `o.ram.flat`, then unpack with `ofBits_port`.
    repeat rw [extractLsb'_append_lo _ _ (by omega)]
    rw [extractLsb'_append_hi _ _ (by omega), extractLsb'_self]
    exact ofBits_port o.ram
  · -- `io` (bits 134..197): check each of the four port registers `0..3`.
    funext idx
    match idx with
    | 0#2 =>
      simp only
      repeat rw [extractLsb'_append_lo _ _ (by omega)]
      rw [extractLsb'_append_hi _ _ (by omega)]
      exact extractLsb'_self _
    | 1#2 =>
      simp only
      repeat rw [extractLsb'_append_lo _ _ (by omega)]
      rw [extractLsb'_append_hi _ _ (by omega)]
      exact extractLsb'_self _
    | 2#2 =>
      simp only
      rw [extractLsb'_append_lo _ _ (by omega), extractLsb'_append_hi _ _ (by omega)]
      exact extractLsb'_self _
    | 3#2 =>
      simp only
      rw [extractLsb'_append_hi _ _ (by omega)]
      exact extractLsb'_self _

/-- `computerFlat` computes `Computer.cycle` with the bit layout of the Verilog module `machine`.
If any input or output bit offset in `computerFlat` is wrong, this proof fails.

The proof unfolds `computerFlat` and rewrites with `ofBits_pack` to unpack the 198-bit output. It
rewrites with `eval_computer` to replace the circuit with `Computer.cycle`. Then `simp` normalizes
each input slice with `BitVec.setWidth_eq_extractLsb'` and `extractLsb'_zero_extractLsb'`. -/
theorem eval_computerFlat (i : Bus Bool 181) :
    let v := i.toBitVec
    let r : Regs := ⟨v.extractLsb' 0 12, v.extractLsb' 12 16, v.extractLsb' 28 16,
      v.extractLsb' 44 8, v[52]⟩
    let io : BitVec 2 → Word
      | 0 => v.extractLsb' 117 16 | 1 => v.extractLsb' 133 16
      | 2 => v.extractLsb' 149 16 | 3 => v.extractLsb' 165 16
    Computer.Out.ofBits (computerFlat i).eval.toBitVec =
      Computer.cycle r io (v.extractLsb' 101 16) (v.extractLsb' 53 16)
        (v.extractLsb' 69 16) (v.extractLsb' 85 16) := by
  -- Evaluate `computerFlat` by `ofBits_pack` and `eval_computer`, then normalize all input slices.
  simp only [computerFlat, Circuit.eval_bind, Circuit.eval_pure]
  rw [ofBits_pack, eval_computer]
  -- Rewrite each input bus (`RegsB.toRegs` and the four `io` slices) as `extractLsb'` of `i.toBitVec`.
  simp (disch := omega) [RegsB.toRegs, BitVec.setWidth_eq_extractLsb',
    extractLsb'_zero_extractLsb']
  congr 1
  funext idx
  match idx with
  | 0 | 1 | 2 | 3 =>
    simp (disch := omega) [BitVec.setWidth_eq_extractLsb', extractLsb'_zero_extractLsb']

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
  `Computer.tick`. The two lines with `if` are `put`. All nonblocking assignments `<=` take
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
