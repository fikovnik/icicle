import Hw.Circuit

/-!
# Gates

This file builds the basic logic gates from NAND gates alone. Each gate uses a standard
construction with few NAND gates, and the examples below record the gate counts. Following the Lava
hardware library, the names are `inv`, `and2`, `or2`, `xor2`, and `mux2`. That avoids clashes with
the Lean functions `not`, `and`, `or`, and `xor`.

Each gate has a `simp` lemma that expresses its `eval` as a `Bool` operator. Each proof works by
truth table: `cases` on the inputs generates one goal per row, and `rfl` closes each row.

This file is step 2 of `docs/plan.md`, and link 2 of the chain of proofs.
-/

namespace Hw

variable {V : Type}

/-- An inverter: a NAND gate with both inputs tied to the same wire. One NAND gate. -/
def inv (a : V) : Circuit V V := nand a a

/-- An AND gate: a NAND gate and an inverter. Two NAND gates. -/
def and2 (a b : V) : Circuit V V := do
  let x ← nand a b
  inv x

/-- An OR gate: `a || b` is `!(!a && !b)`. Three NAND gates. -/
def or2 (a b : V) : Circuit V V := do
  let na ← inv a
  let nb ← inv b
  nand na nb

/-- An XOR gate. Four NAND gates. -/
def xor2 (a b : V) : Circuit V V := do
  let x ← nand a b
  let y ← nand a x
  let z ← nand b x
  nand y z

/-- A 2-to-1 multiplexer that selects `a` when `s` is 1 and `b` otherwise. The argument order
matches Verilog `s ? a : b`. Uses 4 NAND gates. -/
def mux2 (s a b : V) : Circuit V V := do
  let ns ← inv s
  let x ← nand s a
  let y ← nand ns b
  nand x y

/-! ## Gate counts

Lean computes the NAND gate count of each gate. -/

example : (inv ()).gateCount = 1 := by rfl
example : (and2 () ()).gateCount = 2 := by rfl
example : (or2 () ()).gateCount = 3 := by rfl
example : (xor2 () ()).gateCount = 4 := by rfl
example : (mux2 () () ()).gateCount = 4 := by rfl

/-! ## Truth tables -/

/-- The inverter computes Boolean negation. -/
@[simp] theorem eval_inv (a : Bool) : (inv a).eval = !a := by
  cases a <;> rfl

/-- The AND gate computes Boolean AND. -/
@[simp] theorem eval_and2 (a b : Bool) : (and2 a b).eval = (a && b) := by
  cases a <;> cases b <;> rfl

/-- The OR gate computes Boolean OR. -/
@[simp] theorem eval_or2 (a b : Bool) : (or2 a b).eval = (a || b) := by
  cases a <;> cases b <;> rfl

/-- The XOR gate computes Boolean XOR. -/
@[simp] theorem eval_xor2 (a b : Bool) : (xor2 a b).eval = (a ^^ b) := by
  cases a <;> cases b <;> rfl

/-- The multiplexer selects `a` or `b`. The lemma uses `if`, as in `Isa.step` and the bus
multiplexer lemma. -/
@[simp] theorem eval_mux2 (s a b : Bool) : (mux2 s a b).eval = if s then a else b := by
  cases s <;> cases a <;> cases b <;> rfl

end Hw
