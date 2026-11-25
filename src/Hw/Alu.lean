import Hw.Adder
import Hw.Select
import Isa

/-!
# The ALU

The ALU implements the eight operations of `Isa.AluOp` on two `n`-bit buses. As in `Isa.step`, `b`
is the top word of the stack and `a` is the word below it.

The 3-bit select bus `op` carries the operation code for `Isa.AluOp.ofCode`, which is bits 2 to 0
of the instruction word. `Isa.decode` decodes the operation from those same three bits through
`Isa.Instr.ofOp` and `AluOp.ofCode`.
As a result, the CPU wires those instruction bits straight to `op` without any gates. Because the
operation word for `ltu` is 8, its 3-bit code is 0.

| code      | 0     | 1     | 2     | 3     | 4    | 5     | 6     | 7    |
| --------- | ----- | ----- | ----- | ----- | ---- | ----- | ----- | ---- |
| operation | `ltu` | `add` | `sub` | `and` | `or` | `not` | `neg` | `eq` |

Five operations share one adder, which computes `x + y + sub`:

* `add` computes `a + b + 0`.
* `sub`, `eq`, and `ltu` compute `a + ~~~b + 1`, which equals `a - b`. `eq` tests whether the
  difference is zero, and `ltu` is the inverted carry-out.
* `neg` computes `0 + ~~~b + 1`, which equals `-b`.

The output comes from `select` over the table of result buses. Placing the adder before `select`
keeps the ALU to a single adder.

The proof of `eval_alu` has two stages. First, `simp` rewrites with the component laws, and
`eval_select` picks the leaf for `op`. Next, a case split on `op` creates eight goals, where `simp`
evaluates the control wires and leaf. Four operations also need `BitVec` lemmas: `ltu`, `sub`, and
`neg` need one lemma each, and `eq` needs two.

This file is step 5 of `docs/plan.md`, and link 5 of the chain of proofs.
-/

namespace Hw

open Isa (AluOp)

variable {V : Type} {n : Nat}

/-! ## Lemmas about subtraction

The adder calculates `a - b` as `a + ~~~b + 1`. `eval_adder` states the carry in `c` as the word
`(BitVec.ofBool c).setWidth n`, and `simp` rewrites `BitVec.ofBool true` to `1#1`. -/

/-- The carry-in `true` extends to the word `1`. Core provides this lemma for the constant `1` of
any nonzero width, and `decide` proves that width 1 is nonzero. -/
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

/-! ## The ALU -/

/-- The ALU. Two control wires come from `op`. `sub` is 1 when the adder subtracts, and `useA`
selects operand `x` (`a` when `useA` is 1, and 0 otherwise). Each formula uses two NAND gates:
`sub = !(op[0] && !op[1])` and `useA = !(op[2] && !op[0])`.

| code      | 0     | 1     | 2     | 3     | 4    | 5     | 6     | 7    |
| --------- | ----- | ----- | ----- | ----- | ---- | ----- | ----- | ---- |
| operation | `ltu` | `add` | `sub` | `and` | `or` | `not` | `neg` | `eq` |
| `sub`     | 1     | 0     | 1     | (1)   | (1)  | (0)   | 1     | 1    |
| `useA`    | 1     | 1     | 1     | (1)   | (0)  | (1)   | 0     | 1    |

Values in parentheses have no effect, because `and`, `or`, and `not` do not use the adder. Among
the operations that use the adder, only `add` needs `sub = 0` and only `neg` needs `useA = 0`.
Because of that, each formula can also evaluate to 0 for one non-adder operation.

Both flag outputs share one constant 0 wire, `zero`, for their high bits. `Bus.ofBit` only routes
wires. -/
def alu (op : Bus V 3) (a b : Bus V n) : Circuit V (Bus V n) := do
  let sub ← nand op[0] (← inv op[1])
  let useA ← nand op[2] (← inv op[0])
  let zero ← const false
  let nb ← Bus.inv b
  let x ← Bus.mux2 useA a (← Bus.const 0)
  let y ← Bus.mux2 sub nb b
  let (c, s) ← adder x y sub
  select op fun
    | 0 => return Bus.ofBit zero (← inv c)
    | 1 | 2 | 6 => pure s
    | 3 => Bus.and2 a b
    | 4 => Bus.or2 a b
    | 5 => pure nb
    | 7 => return Bus.ofBit zero (← Bus.isZero s)

/-- The ALU computes the operation selected by `AluOp.ofCode` from `op`. `AluOp.eval` is the
function that `Isa.step` uses for the `alu` instruction. The theorem holds for every width `n`.

The first `simp` rewrites with `eval_select` and the gate laws. The result is a `match` on
`op.toBitVec`, with one case per leaf. Inside the leaves, the control wires are `Bool` expressions
over the bits of `op.toBitVec`. `generalize` abstracts this value as `o`, and `match` splits the
goal into eight cases, one per code.

In each goal, `simp` evaluates the bits of `o`, the control wires, and the leaf. It also unfolds
`AluOp.ofCode` and `AluOp.eval`. Four goals also need `BitVec` lemmas: one lemma each for `ltu`,
`sub`, and `neg`, and two lemmas for `eq`. The comment above each goal names the operation and its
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
  -- 6 `neg`: `~~~b + 1` is `-b`, by the core lemma `BitVec.neg_eq_not_add` from right to left.
  | 6 => simp [AluOp.ofCode, AluOp.eval, ← BitVec.neg_eq_not_add]
  -- 7 `eq`: `a + ~~~b + 1` is `a - b`, and `a - b = 0` if and only if `a = 0 + b`.
  | 7 => simp [AluOp.ofCode, AluOp.eval, add_not_add_one, BitVec.sub_eq_iff_eq_add]

/-! ## Examples -/

/-- Gate count breakdown in NAND gates: 4 for the control wires, 16 + 49 + 49 for the adder
operands, and 192 for the adder. The flags take 1 + 48, `and` and `or` take 32 + 48, and the
selector takes 343. Lean computes the total. -/
example : (alu (Bus.ofFn 3 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ())).gateCount = 782 := by
  decide +kernel

/-- The eight operations on `a = 5` and `b = 3`, in the order of the codes: `ltu`, `add`, `sub`,
`and`, `or`, `not`, `neg`, and `eq`. Constant buses give the inputs. `decide +kernel` evaluates
the circuit with `eval` in the kernel. -/
example : [0, 1, 2, 3, 4, 5, 6, 7].map (fun o : BitVec 3 =>
      (do alu (← Bus.const o) (← Bus.const 5) (← Bus.const 3) :
        Circuit Bool (Bus Bool 16)).eval.toBitVec) =
    [0, 8, 2, 1, 7, 0xFFFC, 0xFFFD, 0] := by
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
