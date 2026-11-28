import Hw.Bus

/-!
# Verilog

The printer emits a circuit as a Verilog module. A module is one circuit `f`, polymorphic in `V`,
from an input bus of `n` wires to an output bus of `m` wires. With `V := String`, a wire is its
Verilog net name. For the modules `alu` and `demo`, the same value `f` goes to the printer, to
`Circuit.eval` in the test bench, and to the theorems. Thus the emitted module and the circuit of
the proofs come from the same value.

The module `computer` is different. The printer takes `computerFlat` of
`tools/Verilog/Machine.lean`: the circuit `computer` with one input bus and one output bus. No
theorem covers `computerFlat`. The test bench `machine_tb` detects a wrong offset in it, because
its expected values come from `Computer.fn`, not from `computerFlat`.

The input port is always `i`, and the output port is always `o`. Thus a port name cannot clash
with the name `w{k}` of a cell net. The port widths come from the type of `f`.

The printer is a structural recursion on the circuit, the same as `Circuit.eval` and
`Circuit.gateCount`. Each cell emits one `wire` line.

This file has no proofs. It is part of the trusted base.

-/

namespace Hw

/-- The Verilog line of a cell with the output wire `w`. -/
def Cell.verilog (w : String) : Cell String → String
  | .const b => s!"  wire {w} = 1'b{b.toNat};"
  | .nand x y => s!"  wire {w} = ~({x} & {y});"

/-- The result and the Verilog lines of a circuit with net names as wires. `ls` holds the lines of
the previous cells, thus its size is the index of the next cell. Cell `k` drives the net `w{k}`. -/
def Circuit.verilog {α : Type} : Circuit String α → Array String → α × Array String
  | .ret a, ls => (a, ls)
  | .cell c rest, ls => verilog (rest s!"w{ls.size}") (ls.push (c.verilog s!"w{ls.size}"))

/-- The Verilog module `name` of the circuit `f`. Bit `k` of the input port `i` is the wire
`i[k]` of `f`. One `assign` connects each output wire of `f` to its bit of the output port `o`.

The widths `n` and `m` must be positive. With the width 0, `n - 1` truncates to 0 in `Nat`. Thus
the header declares a 1-bit port, not a 0-bit port. -/
def verilog {n m : Nat} (name : String) (f : {V : Type} → Bus V n → Circuit V (Bus V m)) :
    String :=
  let (o, cells) := (f (.ofFn n fun k => s!"i[{k}]")).verilog #[]
  let assigns := List.ofFn fun k : Fin m => s!"  assign o[{k}] = {o[k]};"
  "\n".intercalate
    ([s!"module {name}(input [{n - 1}:0] i, output [{m - 1}:0] o);"] ++ cells.toList ++ assigns ++
      ["endmodule", ""])

/-- A test bench for the module `name` of the circuit `f`. For each value `x` of `xs`, it drives
the input port with `x`. Then it compares the output port with the result of `Circuit.eval` of `f`
on `x`. At the first mismatch, `$fatal` stops the simulation with an error. Thus the final line,
with 0 failures, appears only if all vectors pass. -/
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

/-- The pin file. Bit `k` of the input port `i` is on the pin `ins[k]`. Bit `k` of the output
port `o` is on the pin `outs[k]`. -/
def pcf (ins outs : List Nat) : String :=
  let pins (port : String) (ps : List Nat) := ps.mapIdx fun k p => s!"set_io {port}[{k}] {p}\n"
  String.join (pins "i" ins ++ pins "o" outs)

end Hw
