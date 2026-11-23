import Hw.Bus

/-!
# The selector

`select s f` uses the `k`-bit select bus `s` to pick one of `2^k` buses. The table `f` defines the
leaves: for each value `i` of `s`, the circuit `f i` builds entry `i`. A binary tree of bus
multiplexers routes the entry selected by `s` to the output.

`eval_select` states that the output equals the leaf circuit evaluated at `s.toBitVec`. As a
result, proofs about circuits that use `select` split by cases on `s` without reasoning about
individual multiplexers.

Because the leaves are circuits rather than plain buses, three kinds of table share one interface:

* A table of constants: each leaf is a constant bus (`Bus.const x`).
* A table of operations: each leaf is a subcircuit, such as `Bus.and2 a b`.
* A table of precomputed buses: each leaf is `pure x`.

`select` instantiates `f i` once for every entry `i` in the table. If several entries build the
same subcircuit, such as an adder, the selector duplicates it for each entry. To share one copy,
build it before `select` with `let x ← ...`. Then each leaf returns `pure x`, which adds no cells.

The multiplexer tree has `k` levels, with `2^j` bus multiplexers at level `j`, for `2^k - 1` bus
multiplexers in total. Each `n`-bit bus multiplexer uses `3 * n + 1` NAND gates.

This file is a part of step 5 of `docs/plan.md`, and of link 5 of the chain of proofs.
-/

namespace Hw

open Bus (nil cons)

variable {V : Type} {n : Nat}

/-- Builds a tree of bus multiplexers over table `f`. The output is the bus from leaf `f i`, where
`i` is the value of select bus `s`. With zero select wires, the table has one leaf, `f 0#0`.

Wire 0 of `s` is bit 0 of `i`. Its multiplexer chooses between leaves with bit 0 equal to 1 and
leaves with bit 0 equal to 0. The higher wires of `s` select within each half. `i.concat b` puts
bit `b` at bit 0 and places the bits of `i` above it. -/
def select {k : Nat} : Bus V k → (BitVec k → Circuit V (Bus V n)) → Circuit V (Bus V n)
  | nil, f => f 0#0
  | cons s ss, f => do
    let x1 ← select ss fun i => f (i.concat true)
    let x0 ← select ss fun i => f (i.concat false)
    Bus.mux2 s x1 x0

/-- `select s f` evaluates to the leaf circuit `f` applied to `s.toBitVec`.

The proof inducts on `s` while generalizing `f`, because the induction step applies `ih` to both
halves of `f`. Because the type of `f` depends on `k`, `induction s` generalizes `f` automatically.

With zero select wires, `select` returns `f 0#0` and `s.toBitVec` is `BitVec.nil`. Because core
defines `BitVec.nil` as 0, `rfl` closes the base case. In the induction step, `cases x` splits on
bit 0. Then `simp` selects the matching half with `eval_mux2` and closes it with `ih`. -/
@[simp] theorem eval_select {k : Nat} (s : Bus Bool k)
    (f : BitVec k → Circuit Bool (Bus Bool n)) :
    (select s f).eval.toBitVec = (f s.toBitVec).eval.toBitVec := by
  induction s with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [select, ih]

/-! ## Examples -/

/-- A table of constants where leaf `i` is the 8-bit constant `i + 10`. `simp` reduces it with
`eval_select` and `Bus.eval_const`. -/
example (s : Bus Bool 2) :
    (select s fun i => Bus.const (i.setWidth 8 + 10)).eval.toBitVec =
      s.toBitVec.setWidth 8 + 10 := by
  simp

/-- An 8-way selector over 16-bit buses uses 7 bus multiplexers of 49 NAND gates each, while the
constant leaves use no NAND gates. Because `rfl` hits the maximum recursion depth of the elaborator
on this circuit, `decide +kernel` computes the gate count in the kernel. -/
example :
    (select (Bus.ofFn 3 fun _ => ()) fun _ => Bus.const (0 : BitVec 16)).gateCount = 343 := by
  decide +kernel

end Hw
