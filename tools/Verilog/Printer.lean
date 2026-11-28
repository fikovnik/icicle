import Hw.Bus

/-!
# Verilog

The printer emits a circuit as a Verilog module. A module is a polymorphic circuit `f` (over wire
type `V`) from an `n`-wire input bus to an `m`-wire output bus. With `V := String`, each wire is
its Verilog net name. For `alu` and `demo`, the same value `f` goes to the printer, to
`Circuit.eval` in the test bench, and to the theorems. As a result, the emitted module and the
proven circuit come from the same definition.

The `computer` module works differently. The printer takes `computerFlat` from
`tools/Verilog/Machine.lean`, which wraps `computer` into one input bus and one output bus. No
theorem covers `computerFlat`. The test bench `machine_tb` detects a wrong offset because its
expected values come from `Computer.fn`, not from `computerFlat`.

The input port is always `i`, and the output port is always `o`. Because cell nets use names
`w{k}`, port names cannot clash with cell nets. The port widths come from the type of `f`.

The printer uses structural recursion on the circuit, like `Circuit.eval` and `Circuit.gateCount`.
Each cell emits one `wire` line.

This file has no proofs. It is part of the trusted base.
-/

namespace Hw

/-- Verilog line for a cell with output wire `w`. -/
def Cell.verilog (w : String) : Cell String → String
  | .const b => s!"  wire {w} = 1'b{b.toNat};"
  | .nand x y => s!"  wire {w} = ~({x} & {y});"

/-- Return the result and emitted Verilog lines for a circuit with net names as wires. `ls` holds
the lines from previous cells, so its size gives the index of the next cell. Cell `k` drives net
`w{k}`. -/
def Circuit.verilog {α : Type} : Circuit String α → Array String → α × Array String
  | .ret a, ls => (a, ls)
  | .cell c rest, ls => verilog (rest s!"w{ls.size}") (ls.push (c.verilog s!"w{ls.size}"))

/-- Emit circuit `f` as Verilog module `name`. Bit `k` of input port `i` feeds wire `i[k]` of `f`.
One `assign` connects each output wire of `f` to its bit of output port `o`.

Widths `n` and `m` must be positive. If a width is 0, `n - 1` truncates to 0 in `Nat`. The module
header then declares a 1-bit port instead of a 0-bit port. -/
def verilog {n m : Nat} (name : String) (f : {V : Type} → Bus V n → Circuit V (Bus V m)) :
    String :=
  let (o, cells) := (f (.ofFn n fun k => s!"i[{k}]")).verilog #[]
  let assigns := List.ofFn fun k : Fin m => s!"  assign o[{k}] = {o[k]};"
  "\n".intercalate
    ([s!"module {name}(input [{n - 1}:0] i, output [{m - 1}:0] o);"] ++ cells.toList ++ assigns ++
      ["endmodule", ""])

/-- Test bench for module `name` emitted from circuit `f`. For each value `x` in `xs`, it drives
the input port with `x`. Then it compares the output port against `Circuit.eval` of `f` on `x`. At
the first mismatch, `$fatal` stops the simulation with an error. As a result, the final line (with
0 failures) appears only if all vectors pass. -/
def testbench {n m : Nat} (name : String) (f : {V : Type} → Bus V n → Circuit V (Bus V m))
    (xs : List (BitVec n)) : String :=
  let check (x : BitVec n) :=
    s!"    check({n}'d{x.toNat}, {m}'d{(f (.ofFn n fun k => x[k])).eval.toBitVec.toNat});"
  "\n".intercalate ([
    s!"module {name}_tb;",
    s!"  reg [{n - 1}:0] i;",
    s!"  wire [{m - 1}:0] o;",
    s!"  {name} dut(.i(i), .o(o));",
    s!"  task check(input [{n - 1}:0] x, input [{m - 1}:0] want); begin",
    "    i = x; #1;",
    "    if (o !== want) $fatal(1, \"FAIL i=%h o=%h want=%h\", x, o, want);",
    "  end endtask",
    "  initial begin"] ++ xs.map check ++ [
    s!"    $display(\"{name}_tb: {xs.length} vectors, 0 failures\");",
    "    $finish;",
    "  end",
    "endmodule", ""])

/-- Pin file for a module. Bit `k` of input port `i` maps to pin `ins[k]`, and bit `k` of output
port `o` maps to pin `outs[k]`. -/
def pcf (ins outs : List Nat) : String :=
  let pins (port : String) (ps : List Nat) := ps.mapIdx fun k p => s!"set_io {port}[{k}] {p}\n"
  String.join (pins "i" ins ++ pins "o" outs)

end Hw
