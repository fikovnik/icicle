import Hw.Bus

/-!
# The selector

`select s f` selects one of `2^k` buses with the `k` wires of the select bus `s`. The table `f`
gives the leaves: for each value `i` of `s`, the circuit `f i` makes the bus of entry `i`. A tree
of bus multiplexers selects the bus of the entry for the value of `s`.

The law of `select` states that the result is the bus of the leaf for the value of `s`. Thus a
proof about a circuit with `select` is a case split on the value of `s`, with no multiplexer in it.

The leaves are circuits, not buses. Thus three kinds of table have the same form:

* A table of constants: each leaf is a constant bus, `Bus.const x`.
* A table of operations: each leaf is a circuit, for example `Bus.and2 a b`.
* A table of buses that the circuit makes before the `select`: each leaf is `pure x`.

The selector instantiates the circuit `f i` once for each entry `i` of the table. Thus if many
entries use the same circuit, for example an adder, the selector instantiates many copies of it.
To share one copy, make the circuit before the `select` with `let x ← ...`. Then each of these
entries is `pure x`, and `pure` has no cells.

The tree has `k` levels, and level `j` has `2^j` bus multiplexers. Thus the selector has
`2^k - 1` bus multiplexers. A bus multiplexer with `n` wires has `3 * n + 1` NAND gates.

This file is a part of step 5 of `docs/plan.md`, and of link 5 of the chain of proofs.
-/

namespace Hw

open Bus (nil cons)

variable {V : Type} {n : Nat}

/-- A tree of bus multiplexers over the table `f`. The result is the bus of the leaf `f i`, with
`i` the value of the select bus `s`. With no select wires, the table has one leaf, `f 0#0`.

Wire 0 of `s` is bit 0 of `i`. Its multiplexer selects between two halves of the table: the leaves
with bit 0 equal to 1, and the leaves with bit 0 equal to 0. The higher wires of `s` select within
each half. `i.concat b` is the value with the bit `b` as bit 0, and the bits of `i` above it. -/
def select {k : Nat} : Bus V k → (BitVec k → Circuit V (Bus V n)) → Circuit V (Bus V n)
  | nil, f => f 0#0
  | cons s ss, f => do
    let x1 ← select ss fun i => f (i.concat true)
    let x0 ← select ss fun i => f (i.concat false)
    Bus.mux2 s x1 x0

/-- The law of `select`: the result is the bus of the leaf for the value of `s`.

The proof is an induction on `s`, generalized over the table `f`, because the step uses `ih` with
the two halves of `f`. The type of `f` depends on the width `k`, thus `induction s` also
generalizes `f`.

With no select wires, `select` gives the leaf `f 0#0`, and the value of `s` is `BitVec.nil`. Core
defines `BitVec.nil` as 0, thus `rfl` proves the two sides equal. In the step, `cases` on the wire
`x` gives one goal for each value of bit 0. Then `simp` uses `eval_mux2` to select one half, and
`ih` on that half. -/
@[simp] theorem eval_select {k : Nat} (s : Bus Bool k)
    (f : BitVec k → Circuit Bool (Bus Bool n)) :
    (select s f).eval.toBitVec = (f s.toBitVec).eval.toBitVec := by
  induction s with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [select, ih]

/-! ## Examples -/

/-- A table of constants: leaf `i` is the 8-bit constant `i + 10`. `simp` uses the law of `select`
and the law of `Bus.const`. -/
example (s : Bus Bool 2) :
    (select s fun i => Bus.const (i.setWidth 8 + 10)).eval.toBitVec =
      s.toBitVec.setWidth 8 + 10 := by
  simp

/-- An 8-way selector of 16-bit buses has 7 bus multiplexers of 49 NAND gates each. The constant
leaves have no NAND gates. Lean calculates the number of NAND gates. For this circuit, `rfl`
reaches the maximum recursion depth of the elaborator. Thus `decide +kernel` does the evaluation
in the kernel. -/
example :
    (select (Bus.ofFn 3 fun _ => ()) fun _ => Bus.const (0 : BitVec 16)).gateCount = 343 := by
  decide +kernel

end Hw
