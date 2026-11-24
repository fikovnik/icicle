import Hw.Alu

/-!
# The modules of step 6

Step 6 writes two circuits as Verilog modules: the demo for the board and the 16-bit ALU. A module
has one input bus and one output bus. This file defines the two circuits in this form, with a
theorem for each circuit.

`alu` has three input buses, thus `aluFlat` is the ALU with one input bus. The adapter from the
port `i` to the three arguments of `alu` is part of the circuit `aluFlat`, not of the printer.
Thus the theorem `eval_aluFlat` also covers the adapter. If an offset in the adapter is wrong, the
proof of `eval_aluFlat` fails.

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

/-- The 16-bit ALU as one circuit from 35 wires. The input is `op ++ a ++ b`, the same order as
the arguments of `alu`: `b` is bits 0 to 15, `a` is bits 16 to 31, and `op` is bits 32 to 34.
Lean infers each width from the width 35. -/
def aluFlat {V : Type} (i : Bus V 35) : Circuit V (Bus V 16) :=
  alu (i.drop 32) ((i.take 32).drop 16) (i.take 16)

/-- The module applies the operation in bits 32 to 34 to `a`, bits 16 to 31, and to `b`, bits 0
to 15. `extractLsb' s l` is the `l` bits from bit `s`, thus the statement shows the port layout.

The proof is one `simp`. It unfolds `aluFlat` and uses `eval_alu`. The lemmas about `take` and
`drop` rewrite the arguments of `alu` into `setWidth` and `extractLsb'`. The core lemma
`BitVec.setWidth_eq_extractLsb'` rewrites each `setWidth` into `extractLsb'` from bit 0, and
`simp` discharges its side condition, for example `16 ≤ 35`. Then the core `simp` lemma
`BitVec.extractLsb'_extractLsb'_of_le` merges the two nested `extractLsb'` of `a` into one. -/
theorem eval_aluFlat (i : Bus Bool 35) :
    (aluFlat i).eval.toBitVec =
      (AluOp.ofCode (i.toBitVec.extractLsb' 32 3)).eval
        (i.toBitVec.extractLsb' 16 16) (i.toBitVec.extractLsb' 0 16) := by
  simp [aluFlat, BitVec.setWidth_eq_extractLsb']

end Hw
