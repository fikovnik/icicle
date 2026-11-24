import Hw.Alu

/-!
# Step 6 modules

Step 6 writes two circuits as Verilog modules: the board demo and the 16-bit ALU. Each module
has one input bus and one output bus. This file defines both circuits in that form, with a
theorem for each.

Because `alu` takes three input buses, `aluFlat` wraps it with a single input bus. The adapter
from port `i` to the three arguments of `alu` lives inside `aluFlat`, not in the printer. As a
result, `eval_aluFlat` covers the adapter as well. If an adapter offset is wrong, the proof of
`eval_aluFlat` fails.

This file is part of step 6 of `docs/plan.md`.
-/

namespace Hw

open Isa (AluOp)

/-- The demo for the board. A button of the board is active-low: it gives 0 when it is pushed. The
two LEDs show the number of pushed buttons in binary: `o[0]` (LED1) is bit 0, and `o[1]` (LED2) is
bit 1. Two inverters give 1 for each pushed button. A full adder adds the two bits and a constant
0. It returns the pair `(carry, sum)`. -/
def demo {V : Type} (but : Bus V 2) : Circuit V (Bus V 2) := do
  let a ← inv but[0]
  let b ← inv but[1]
  let (c, s) ← fullAdder a b (← const false)
  pure (.cons s (.cons c .nil))

/-- The value of the LEDs is the number of pushed buttons: the sum of the inverted inputs. The
proof is by truth table. `match` destructures the bus into the two wires `x` and `y`. Then `cases`
on each wire gives one goal for each of the 4 rows, and `rfl` proves each row by evaluation. -/
theorem eval_demo (but : Bus Bool 2) :
    (demo but).eval.toBitVec.toNat = (!but[0]).toNat + (!but[1]).toNat := by
  match but with
  | .cons x (.cons y .nil) => cases x <;> cases y <;> rfl

/-- The 16-bit ALU as a single circuit with 35 input wires. The input layout `op ++ a ++ b`
matches the argument order of `alu`. Bits 0 to 15 hold `b`, bits 16 to 31 hold `a`, and bits
32 to 34 hold `op`. Lean infers every width from 35. -/
def aluFlat {V : Type} (i : Bus V 35) : Circuit V (Bus V 16) :=
  alu (i.drop 32) ((i.take 32).drop 16) (i.take 16)

/-- The module applies the operation in bits 32 to 34 to `a` (bits 16 to 31) and `b` (bits 0
to 15). Because `extractLsb' s l` extracts `l` bits starting at bit `s`, the theorem statement
directly shows the port layout.

A single `simp` proves the theorem by unfolding `aluFlat` and applying `eval_alu`. The `take`
and `drop` lemmas rewrite the arguments of `alu` into `setWidth` and `extractLsb'`. Next,
`BitVec.setWidth_eq_extractLsb'` rewrites each `setWidth` into an `extractLsb'` from bit 0, and
`simp` discharges side conditions such as `16 ≤ 35`. Finally,
`BitVec.extractLsb'_extractLsb'_of_le` merges the two nested `extractLsb'` calls on `a` into
one. -/
theorem eval_aluFlat (i : Bus Bool 35) :
    (aluFlat i).eval.toBitVec =
      (AluOp.ofCode (i.toBitVec.extractLsb' 32 3)).eval
        (i.toBitVec.extractLsb' 16 16) (i.toBitVec.extractLsb' 0 16) := by
  simp [aluFlat, BitVec.setWidth_eq_extractLsb']

end Hw
