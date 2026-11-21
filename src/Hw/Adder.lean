import Hw.Bus

/-!
# The adder

The adder adds two buses of `n` wires and a carry bit. It is a ripple-carry adder: a chain of `n`
full adders. Each full adder adds one bit of each bus and the carry from the bit below it.

The result of each adder is the pair `(carry out, sum)`. This is the same order as in the core
full adder `BitVec.adcb` and the core adder `BitVec.adc`. Thus `eval_fullAdder` and
`eval_adder_eq_adc` relate the circuits to core with no swap of the pair.

The adder recurses on the two buses. Bit 0 is one full adder. Its carry out is the carry in of the
adder for the higher bits. Thus the proof is an induction on the first bus. The induction step
uses two lemmas about `BitVec`. They split a sum into bit 0 and the higher bits, the same way as
the adder splits the buses.

This file is step 4 of `docs/plan.md`, and link 4 of the chain of proofs.
-/

namespace Hw

open Bus (nil cons)

variable {V : Type} {n : Nat}

/-! ## The full adder -/

/-- A full adder: it adds the bits `a` and `b` and the carry in `c`. The result is
`(carry out, sum)`. Two XOR gates and a multiplexer: 12 NAND gates.

The wire `x` is `a ^^ b`, thus `x` is 1 if `a` and `b` are different. The sum is `x ^^ c`. If `a`
and `b` are different, `a + b` is 1, thus the carry out is the carry in `c`. Else `a + b` is 0 or
2, thus the carry out is `a`. The multiplexer selects `c` if `x` is 1, else `a`. -/
def fullAdder (a b c : V) : Circuit V (V × V) := do
  let x ← xor2 a b
  let sum ← xor2 x c
  let carry ← mux2 x c a
  pure (carry, sum)

/-- The full adder gives `BitVec.adcb`, the core full adder. `simp` uses this lemma in the proof
of `eval_adder`. The proof is a truth table: `cases` on each input gives one goal for each of the
8 rows, and `rfl` calculates the row. -/
@[simp] theorem eval_fullAdder (a b c : Bool) : (fullAdder a b c).eval = BitVec.adcb a b c := by
  cases a <;> cases b <;> cases c <;> rfl

example : (fullAdder () () ()).gateCount = 12 := by rfl

/-! ## Two lemmas about `BitVec`

These two lemmas are about `BitVec` only, with no circuits. Core does not have them. They split
the sum of `x.concat a`, `y.concat b`, and a carry `c` at bit 0. `BitVec.adcb a b c` gives bit 0
of the sum and the carry out of bit 0. The higher bits are the sum of `x`, `y`, and this carry.
The induction step of `eval_adder` uses the two lemmas.

In the comments, `x + y + c` denotes the sum of `x`, `y`, and the carry `c`. In the code, the
carry `c` on `n` bits is `(BitVec.ofBool c).setWidth n`, the same as in the core lemma
`BitVec.adc_spec`. -/

/-- The carry into bit `i + 1` of `x.concat a + y.concat b + c` is the carry into bit `i` of
`x + y + c1`. Here `c1` is `(BitVec.adcb a b c).1`, the carry out of bit 0.

The proof is an induction on `i`. `BitVec.carry_succ` gives the carry into bit `i + 1` from bit `i`
of the inputs and the carry into bit `i`. If `i` is 0, `simp` simplifies the two sides.

In the step, `rw` rewrites with `BitVec.carry_succ` on each side, and with `ih` on the carry into
bit `i + 1` of the left side. The step uses `rw`, not `simp`. With `BitVec.carry_succ`, `simp` also
rewrites the carry into bit `i + 1` of the left side, and then `ih` no longer applies. At the end,
`simp` shows that bit `i + 1` of `x.concat a` is bit `i` of `x`. -/
theorem carry_concat (i : Nat) (x y : BitVec n) (a b c : Bool) :
    BitVec.carry (i + 1) (x.concat a) (y.concat b) c =
      BitVec.carry i x y (BitVec.adcb a b c).1 := by
  induction i with
  | zero => simp [BitVec.carry_succ, BitVec.adcb]
  | succ i ih => rw [BitVec.carry_succ, ih, BitVec.carry_succ]; simp

/-- This lemma splits the sum `x.concat a + y.concat b + c` at bit 0. Bit 0 is the sum bit of
`BitVec.adcb a b c`. The higher bits are `x + y + c1`, with `c1` the carry out of bit 0.

The proof compares bit `i`. `ext (_ | i)` gives one goal for bit 0 and one goal for bit `i + 1`.
Then `simp` rewrites each bit with `BitVec.getElem_add_add_bool`, the core lemma for bit `i` of a
sum, and with `carry_concat` for the carries. -/
theorem add_concat (x y : BitVec n) (a b c : Bool) :
    x.concat a + y.concat b + (BitVec.ofBool c).setWidth (n + 1) =
      (x + y + (BitVec.ofBool (BitVec.adcb a b c).1).setWidth n).concat (BitVec.adcb a b c).2 := by
  ext (_ | i) h <;> simp [BitVec.getElem_add_add_bool, carry_concat, BitVec.adcb]

/-! ## The adder -/

/-- A ripple-carry adder: it adds two buses and the carry in `cin`. The result is
`(carry out, sum)`, the same order as `BitVec.adc`. With no bits, the carry out is the carry in.
Bit 0 is one full adder. Its carry out `c1` is the carry into bit 1, and the carry in of the adder
for the higher bits. The two buses have the same width, thus the match has no case for `nil` with
`cons`. -/
def adder {n : Nat} : Bus V n → Bus V n → V → Circuit V (V × Bus V n)
  | nil, nil, cin => pure (cin, nil)
  | cons a as, cons b bs, cin => do
    let (c1, s) ← fullAdder a b cin
    let (cout, ss) ← adder as bs c1
    pure (cout, cons s ss)

/-- The adder is correct. The theorem has two conjuncts. The carry out is `BitVec.carry n`: in
core, this is the carry into bit `n`, above the `n` bits of the sum. The value of the sum is
`a + b + c`. With `@[simp]`, each conjunct is a `simp` lemma. Thus `simp` rewrites the carry and
the sum of an adder in a `do` block.

The proof is an induction on `a`, generalized over `c`, because the step uses `ih` with the carry
out of bit 0. In each case, `cases b` gives `b` the same constructor as `a`. For `nil`,
`BitVec.of_length_zero` shows that each `BitVec 0` is 0. In the step, `simp` unfolds `adder` once.
Then `eval_fullAdder`, `ih`, and the two lemmas about `BitVec` show that the two sides are equal. -/
@[simp] theorem eval_adder (a b : Bus Bool n) (c : Bool) :
    (adder a b c).eval.1 = BitVec.carry n a.toBitVec b.toBitVec c ∧
      (adder a b c).eval.2.toBitVec =
        a.toBitVec + b.toBitVec + (BitVec.ofBool c).setWidth n := by
  induction a generalizing c with
  | nil => cases b; simp [adder, BitVec.of_length_zero]
  | cons x xs ih => cases b; simp [adder, ih, carry_concat, add_concat]

/-- The adder is `BitVec.adc`, the core ripple-carry adder. This theorem restates `eval_adder` as
one equation, with a core definition as the right side.

`Prod.map id Bus.toBitVec` keeps the carry and maps the sum bus to its value. The adder and
`BitVec.adc` give the two components in the same order, thus the equation has no `Prod.swap`. The
proof unfolds `Prod.map`. Then `simp` uses `eval_adder` and `BitVec.adc_spec`, the core theorem
that gives the carry and the sum of `BitVec.adc`. -/
theorem eval_adder_eq_adc (a b : Bus Bool n) (c : Bool) :
    (adder a b c).eval.map id Bus.toBitVec = BitVec.adc a.toBitVec b.toBitVec c := by
  simp [Prod.map, BitVec.adc_spec]

/-! ## Examples -/

/-- `simp` uses `eval_adder` in a `do` block. The circuit inverts the sum of `a` and `b`. -/
example (a b : Bus Bool n) :
    (do
      let zero ← const false
      let (_, s) ← adder a b zero
      Bus.inv s).eval.toBitVec = ~~~(a.toBitVec + b.toBitVec) := by
  simp

/-- The 16-bit adder has 16 full adders of 12 NAND gates each. Lean calculates the number of NAND
gates. -/
example : (adder (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ()) ()).gateCount = 192 := by rfl

end Hw
