import Hw.Adder
import Hw.Select
import Isa

/-!
# The ALU

The ALU implements the eight operations of `Isa.AluOp` on two buses of `n` wires. `b` is the top
word of the stack and `a` is the word below it, the same as in `Isa.step`.

The select bus `op` has three wires: the code of `Isa.AluOp.ofCode`, bits 2 to 0 of the operation
word. `Isa.decode` decodes the operation from the same three bits of the word, through
`Isa.Instr.ofOp` and `AluOp.ofCode`. Thus the CPU can connect these bits of the instruction to
`op` with no gate. The operation word of `ltu` is 8, thus its code is 0.

| code      | 0     | 1     | 2     | 3     | 4    | 5     | 6     | 7    |
| --------- | ----- | ----- | ----- | ----- | ---- | ----- | ----- | ---- |
| operation | `ltu` | `add` | `sub` | `and` | `or` | `not` | `shr` | `eq` |

Four operations share one adder. It calculates `a + y + sub`:

* `add` calculates `a + b + 0`.
* `sub`, `eq`, and `ltu` calculate `a + ~~~b + 1`, which is `a - b`. `eq` is the zero test of the
  difference. `ltu` is the inverted carry out.

`shr` has no gate. `Bus.shr` connects the wires 1 to `n - 1` of `b` to the result bits 0 to
`n - 2`, and a constant 0 wire to the top bit.

The result is `select` over the table of the result buses. The adder is before the `select`, thus
the ALU has only one adder.

The proof of `eval_alu` has two parts. First, `simp` rewrites with the laws of the components. The
law of `select` gives the leaf for the value of `op`. Then a case split on this value gives eight
goals. In each goal, `simp` evaluates the control wire and the leaf. Three operations also need
lemmas about `BitVec`: `ltu` and `sub` need one lemma each, and `eq` needs two lemmas.

This file is link 5 of the chain of proofs.
-/

namespace Hw

open Isa (AluOp)

variable {V : Type} {n : Nat}

/-! ## Lemmas about subtraction

The adder calculates `a - b` as `a + ~~~b + 1`. `eval_adder` states the carry in `c` as the word
`(BitVec.ofBool c).setWidth n`, and `simp` rewrites `BitVec.ofBool true` to `1#1`. -/

/-- The carry in `true` is the word `1`. Core has this lemma for the constant `1` of each width
above 0. `decide` proves that the width 1 is above 0. -/
@[simp] theorem setWidth_one_one : (1#1).setWidth n = 1#n :=
  BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide)

/-- `a + ~~~b + 1` is `a - b`. The proof uses two core lemmas: `a - b` is `a + -b`, and `-b` is
`~~~b + 1`. Then the two sides differ only by associativity. -/
theorem add_not_add_one (a b : BitVec n) : a + ~~~b + 1#n = a - b := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]

/-- The carry out of `a + ~~~b + 1` is 0 if and only if `a < b`. The left side has the form that
`simp` produces from the inverted carry `!c`. The proof has three rewrites: `c = false` is
`(!c) = true`, core states that `!c` is `a.ult b`, and `a.ult b` is `a < b`. -/
theorem carry_eq_false_iff_lt (a b : BitVec n) :
    BitVec.carry n a (~~~b) true = false ↔ a < b := by
  rw [← Bool.not_eq_true', ← BitVec.ult_eq_not_carry, BitVec.ult_iff_lt]

/-! ## The right shift -/

/-- The wires 1 to `n - 1` of `b` as the wires 0 to `n - 2`, and the wire `zero` as wire `n - 1`.
It only connects wires, the same as the wiring functions of `Hw/Bus.lean`. A wiring function such
as `Bus.drop 1` needs the width in the form `k + 1`, but the ALU is generic in the width `n`. The
test `i.1 + 1 < n` inspects the bit index, not a wire. Thus `Bus.shr` respects parametricity. -/
def Bus.shr (zero : V) (b : Bus V n) : Bus V n :=
  Bus.ofFn n fun i => if h : i.1 + 1 < n then b[i.1 + 1] else zero

/-- `Bus.shr false b` gives `b >>> 1`. The proof compares bit `i`, and `by_cases` gives one goal
for `i + 1 < n` and one goal for `i + 1 ≥ n`. Core states bit `i` of `x >>> 1` as bit `1 + i` of
`x`, thus `Nat.add_comm 1 i` rewrites it to bit `i + 1`. If `i + 1 ≥ n`, `hi` and
`BitVec.getLsbD_eq_decide_getElem` show that bit `i` of the right side is 0. -/
@[simp] theorem Bus.toBitVec_shr (b : Bus Bool n) :
    (Bus.shr false b).toBitVec = b.toBitVec >>> 1 := by
  ext i h; by_cases hi : i + 1 < n <;>
    simp [Bus.shr, hi, Nat.add_comm 1 i, BitVec.getLsbD_eq_decide_getElem]

/-! ## The ALU -/

/-- The ALU. The control wire `sub` comes from the wires of `op`. It is 1 if the adder subtracts.
The formula is `sub = !(op[0] && !op[1])`, with two NAND gates.

| code      | 0     | 1     | 2     | 3     | 4    | 5     | 6     | 7    |
| --------- | ----- | ----- | ----- | ----- | ---- | ----- | ----- | ---- |
| operation | `ltu` | `add` | `sub` | `and` | `or` | `not` | `shr` | `eq` |
| `sub`     | 1     | 0     | 1     | (1)   | (1)  | (0)   | (1)   | 1    |

A value in parentheses has no effect, because `and`, `or`, `not`, and `shr` do not use the adder.
Of the operations that use the adder, only `add` needs `sub = 0`. Thus the formula can also be 0
for one operation that does not use the adder.

The two flags and `shr` use one constant 0 wire, `zero`, for their high bits. `Bus.ofBit` and
`Bus.shr` only connect wires. -/
def alu (op : Bus V 3) (a b : Bus V n) : Circuit V (Bus V n) := do
  let sub ← nand op[0] (← inv op[1])
  let zero ← const false
  let nb ← Bus.inv b
  let y ← Bus.mux2 sub nb b
  let (c, s) ← adder a y sub
  select op fun
    | 0 => return Bus.ofBit zero (← inv c)
    | 1 | 2 => pure s
    | 3 => Bus.and2 a b
    | 4 => Bus.or2 a b
    | 5 => pure nb
    | 6 => pure (Bus.shr zero b)
    | 7 => return Bus.ofBit zero (← Bus.isZero s)

/-- The ALU computes the operation that `AluOp.ofCode` gives for the value of `op`. `AluOp.eval`
is the function that `Isa.step` uses for the instruction `alu`. The theorem holds for each width
`n`.

The first `simp` rewrites with `eval_select` and the laws of the gates. The result is a `match` on
the value `op.toBitVec`, with one case for each leaf. In the leaves, the control wire is a Bool
expression over the bits of this value. `generalize` abstracts this value as `o`, and `match`
gives one goal for each of the eight values.

In each goal, `simp` evaluates the bits of `o`, the control wire, and the leaf. It also unfolds
`AluOp.ofCode` and `AluOp.eval`. Three goals also need lemmas about `BitVec`: one lemma each for
`ltu` and `sub`, and two lemmas for `eq`. The comment above each goal gives the operation and its
lemmas. -/
@[simp] theorem eval_alu (op : Bus Bool 3) (a b : Bus Bool n) :
    (alu op a b).eval.toBitVec = (AluOp.ofCode op.toBitVec).eval a.toBitVec b.toBitVec := by
  simp [alu]
  generalize op.toBitVec = o
  match o with
  -- 0 `ltu`: the carry out of `a + ~~~b + 1` is 0 if and only if `a < b`.
  | 0 => simp [AluOp.ofCode, AluOp.eval, carry_eq_false_iff_lt]
  -- 1 `add`: the adder calculates `a + b + 0`.
  | 1 => simp [AluOp.ofCode, AluOp.eval]
  -- 2 `sub`: `a + ~~~b + 1` is `a - b`.
  | 2 => simp [AluOp.ofCode, AluOp.eval, add_not_add_one]
  -- 3 `and`
  | 3 => simp [AluOp.ofCode, AluOp.eval]
  -- 4 `or`
  | 4 => simp [AluOp.ofCode, AluOp.eval]
  -- 5 `not`
  | 5 => simp [AluOp.ofCode, AluOp.eval]
  -- 6 `shr`: the law `Bus.toBitVec_shr` gives `b >>> 1`.
  | 6 => simp [AluOp.ofCode, AluOp.eval]
  -- 7 `eq`: `a + ~~~b + 1` is `a - b`, and `a - b = 0` if and only if `a = 0 + b`.
  | 7 => simp [AluOp.ofCode, AluOp.eval, add_not_add_one, BitVec.sub_eq_iff_eq_add]

/-! ## Examples -/

/-- The control wire has 2 NAND gates, the operand `y` of the adder 16 + 49, the adder 192, the
flags 1 + 48, `and` and `or` 32 + 48, and the selector 343. `shr` has no gate. Lean calculates the
number. -/
example : (alu (Bus.ofFn 3 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ())).gateCount = 731 := by
  decide +kernel

/-- The eight operations on `a = 5` and `b = 3`, in the order of the codes: `ltu`, `add`, `sub`,
`and`, `or`, `not`, `shr`, and `eq`. Constant buses give the inputs. `decide +kernel` evaluates
the circuit with `eval` in the kernel. -/
example : [0, 1, 2, 3, 4, 5, 6, 7].map (fun o : BitVec 3 =>
      (do alu (← Bus.const o) (← Bus.const 5) (← Bus.const 3) :
        Circuit Bool (Bus Bool 16)).eval.toBitVec) =
    [0, 8, 2, 1, 7, 0xFFFC, 1, 0] := by
  decide +kernel

/-- `ltu` on `a = 3` and `b = 5`, and `eq` on `a = 5` and `b = 5`. -/
example : (do alu (← Bus.const 0) (← Bus.const 3) (← Bus.const 5) :
        Circuit Bool (Bus Bool 16)).eval.toBitVec = 1 ∧
    (do alu (← Bus.const 7) (← Bus.const 5) (← Bus.const 5) :
        Circuit Bool (Bus Bool 16)).eval.toBitVec = 1 := by
  decide +kernel

/-- `simp` uses `eval_alu` in a `do` block. The code 2 is `sub`. -/
example (a b : Bus Bool n) :
    (do
      let op ← Bus.const 2
      alu op a b).eval.toBitVec = a.toBitVec - b.toBitVec := by
  simp [AluOp.ofCode, AluOp.eval]

end Hw
