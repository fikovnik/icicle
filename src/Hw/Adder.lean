import Hw.Bus

/-!
# The adder

The adder adds two `n`-bit buses and a carry-in bit. It is a ripple-carry adder built as a chain
of `n` full adders. Each full adder adds one bit from each bus and the carry from the bit below it.

Each adder returns the pair `(carry out, sum)`. This matches the order of the core full adder
`BitVec.adcb` and the core adder `BitVec.adc`. As a result, `eval_fullAdder` and `eval_adder_eq_adc`
relate the circuits to core without swapping the pair.

The adder recurses on the two buses. Bit 0 uses one full adder, and its carry-out becomes the
carry-in for the higher bits. Because of this structure, the proof uses induction on the first bus.
The induction step uses two `BitVec` lemmas. Like the adder, these lemmas split a sum into bit 0
and the higher bits.

This file is step 4 of `docs/plan.md`, and link 4 of the chain of proofs.
-/

namespace Hw

open Bus (nil cons)

variable {V : Type} {n : Nat}

/-! ## The full adder -/

/-- A full adder. It adds bits `a`, `b`, and the carry-in `c`, and returns `(carry out, sum)`. It
uses two XOR gates and a multiplexer, for 12 NAND gates in total.

The wire `x` is `a ^^ b`, so `x` is 1 when `a` and `b` differ. The sum bit is `x ^^ c`. When `a`
and `b` differ, `a + b` is 1, so the carry-out equals the carry-in `c`. Otherwise `a + b` is 0 or
2, so the carry-out equals `a`. The multiplexer selects `c` when `x` is 1 and `a` otherwise. -/
def fullAdder (a b c : V) : Circuit V (V × V) := do
  let x ← xor2 a b
  let sum ← xor2 x c
  let carry ← mux2 x c a
  pure (carry, sum)

/-- `fullAdder` agrees with `BitVec.adcb`, the core full adder. `simp` uses this lemma in
`eval_adder`. The proof splits by `cases` on all three inputs into the 8 truth-table rows, and
`rfl` closes each row. -/
@[simp] theorem eval_fullAdder (a b c : Bool) : (fullAdder a b c).eval = BitVec.adcb a b c := by
  cases a <;> cases b <;> cases c <;> rfl

example : (fullAdder () () ()).gateCount = 12 := by rfl

/-! ## Two lemmas about `BitVec`

These two lemmas apply to `BitVec` only and do not mention circuits. Lean core does not provide
them. They split the sum of `x.concat a`, `y.concat b`, and a carry `c` at bit 0. `BitVec.adcb a b c`
gives bit 0 of the sum and the carry-out of bit 0. The higher bits are the sum of `x`, `y`, and
this carry. The induction step of `eval_adder` uses these two lemmas.

In the comments, `x + y + c` denotes the sum of `x`, `y`, and the carry `c`. In the code, an `n`-bit
carry `c` is `(BitVec.ofBool c).setWidth n`, as in the core lemma `BitVec.adc_spec`. -/

/-- The carry into bit `i + 1` of `x.concat a + y.concat b + c` is the carry into bit `i` of
`x + y + c1`. Here `c1` is `(BitVec.adcb a b c).1`, the carry-out of bit 0.

The proof inducts on `i`. `BitVec.carry_succ` expresses the carry into bit `i + 1` in terms of bit
`i` of the inputs and the carry into bit `i`. When `i` is 0, `simp` closes both sides.

In the induction step, `rw` applies `BitVec.carry_succ` to each side and `ih` to the inner carry on
the left. The step uses `rw`, not `simp`. With `BitVec.carry_succ`, `simp` also rewrites the carry
into bit `i + 1` on the left, and then `ih` no longer applies. At the end, `simp` shows that bit
`i + 1` of `x.concat a` is bit `i` of `x`. -/
theorem carry_concat (i : Nat) (x y : BitVec n) (a b c : Bool) :
    BitVec.carry (i + 1) (x.concat a) (y.concat b) c =
      BitVec.carry i x y (BitVec.adcb a b c).1 := by
  induction i with
  | zero => simp [BitVec.carry_succ, BitVec.adcb]
  | succ i ih => rw [BitVec.carry_succ, ih, BitVec.carry_succ]; simp

/-- Splits the sum `x.concat a + y.concat b + c` at bit 0. Bit 0 is the sum bit of
`BitVec.adcb a b c`, and the higher bits are `x + y + c1` where `c1` is the carry-out of bit 0.

The proof compares bit `i`. `ext (_ | i)` gives one goal for bit 0 and one goal for bit `i + 1`.
Then `simp` rewrites each bit with `BitVec.getElem_add_add_bool`, the core lemma for bit `i` of a
sum, and with `carry_concat` for the carries. -/
theorem add_concat (x y : BitVec n) (a b c : Bool) :
    x.concat a + y.concat b + (BitVec.ofBool c).setWidth (n + 1) =
      (x + y + (BitVec.ofBool (BitVec.adcb a b c).1).setWidth n).concat (BitVec.adcb a b c).2 := by
  ext (_ | i) h <;> simp [BitVec.getElem_add_add_bool, carry_concat, BitVec.adcb]

/-! ## The adder -/

/-- A ripple-carry adder. It adds two buses and the carry-in `cin`, and returns `(carry out, sum)`
in the same order as `BitVec.adc`. With zero bits, the carry-out equals the carry-in. Bit 0 uses
one full adder. Its carry-out `c1` feeds bit 1 as the carry-in to the adder for the higher bits.
Because both buses have the same width, the `match` needs no case for `nil` paired with `cons`. -/
def adder {n : Nat} : Bus V n → Bus V n → V → Circuit V (V × Bus V n)
  | nil, nil, cin => pure (cin, nil)
  | cons a as, cons b bs, cin => do
    let (c1, s) ← fullAdder a b cin
    let (cout, ss) ← adder as bs c1
    pure (cout, cons s ss)

/-- Correctness of `adder`. The theorem has two conjuncts. The carry-out is `BitVec.carry n`, which
in core is the carry into bit `n` above the `n` sum bits. The sum value is `a + b + c`. With
`@[simp]`, each conjunct becomes a `simp` lemma. As a result, `simp` rewrites both the carry-out
and the sum of an adder in a `do` block.

The proof inducts on `a` while generalizing `c`, because the induction step applies `ih` to the
carry-out of bit 0. In each branch, `cases b` forces `b` to match the constructor of `a`. For `nil`,
`BitVec.of_length_zero` shows that every `BitVec 0` is 0. In the `cons` step, `simp` unfolds `adder`
once, and `eval_fullAdder`, `ih`, and the two `BitVec` lemmas close the goal. -/
@[simp] theorem eval_adder (a b : Bus Bool n) (c : Bool) :
    (adder a b c).eval.1 = BitVec.carry n a.toBitVec b.toBitVec c ∧
      (adder a b c).eval.2.toBitVec =
        a.toBitVec + b.toBitVec + (BitVec.ofBool c).setWidth n := by
  induction a generalizing c with
  | nil => cases b; simp [adder, BitVec.of_length_zero]
  | cons x xs ih => cases b; simp [adder, ih, carry_concat, add_concat]

/-- The adder agrees with `BitVec.adc`, the core ripple-carry adder. This theorem restates
`eval_adder` as one equation with a core definition on the right side.

`Prod.map id Bus.toBitVec` keeps the carry-out and maps the sum bus to its bit-vector value.
Because `adder` and `BitVec.adc` return both components in the same order, the equation needs no
`Prod.swap`. The proof unfolds `Prod.map`. Then `simp` uses `eval_adder` and `BitVec.adc_spec`, the
core theorem that gives the carry and sum of `BitVec.adc`. -/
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
