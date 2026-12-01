import Hw.Gates

/-!
# Buses

A bus is a group of `n` wires, wire 0 first. Wire `i` is bit `i` of the value of the bus. The
width is part of the type, thus the two buses of a gate always have the same width.

A bus is a length-indexed list. It is `nil`, or `cons a as` with the wire `a` as bit 0 and the
wires of `as` as the higher bits.

Four functions are the primitives. Each one is structurally recursive, and each one has one law
about bit `i` of a bus of `Bool` wires. The proof of each law is an induction:

* `a[i]` is wire `i`. Its law: `a[i]` is bit `i` of the value `a.toBitVec`.
* `ofFn n f` is the bus with `f i` as wire `i`. Its law: bit `i` is `f i`.
* `mapM f a` instantiates the circuit `f` on each wire of `a`, and `zipWithM f a b` instantiates
  `f` on each pair of wires of `a` and `b`. Their laws: bit `i` of the result is `f`, applied to
  bit `i` of the inputs.

The gates and the wiring use only the primitives. Their proofs use extensionality: two bit vectors
are equal if all their bits are equal. Thus each proof is `ext i`, then `simp`. The tactic `ext i`
gives one goal about bit `i`. Then `simp` proves it with the laws of the primitives and the core
lemmas about `BitVec`. In some proofs, `cases` or `by_cases` on a condition comes before `simp`.

The zero test does not use the primitives. In `mapM` and `zipWithM`, each output wire depends on
one bit. The zero test has one output wire, and it depends on all the bits: a chain of AND gates
propagates the result from one bit to the next bit. Thus `isZero` recurses on the bus, and its
proof is an induction.
-/

namespace Hw

/-- A bus of `n` wires of type `V`. The first wire is bit 0. -/
inductive Bus (V : Type) : Nat → Type where
  /-- The bus with no wires. -/
  | nil : Bus V 0
  /-- The wire `a` is bit 0, and the bus `as` gives the bits 1 to `n`. -/
  | cons {n : Nat} (a : V) (as : Bus V n) : Bus V (n + 1)

namespace Bus

variable {V α β γ : Type} {k m n : Nat}

/-! ## Wires and values

In a recursive function, the width changes from one call to the next call. A `variable` is a fixed
parameter: it has the same value in each recursive call. Thus each recursive function declares its
own width `n`, and does not use the `variable` `n`. -/

/-- The value of a bus of `Bool` wires. `concat` adds the wire `a` as bit 0, below the bits of
`as`. -/
@[simp] def toBitVec {n : Nat} : Bus Bool n → BitVec n
  | nil => .nil
  | cons a as => as.toBitVec.concat a

/-- Wire `i` of a bus. The match has no case for `nil`, because `Fin 0` is empty. -/
def get {n : Nat} : Bus α n → Fin n → α
  | cons a _, ⟨0, _⟩ => a
  | cons _ as, ⟨i + 1, h⟩ => as.get ⟨i, by omega⟩

/-- With this instance, `a[i]` is wire `i`. The notation needs a proof of `i < n`. Lean proves it
automatically if `i` is a constant, or from the hypotheses in the context. -/
instance : GetElem (Bus α n) Nat α (fun _ i => i < n) := ⟨fun a i h => a.get ⟨i, h⟩⟩

/-- Wire 0 of `cons a as` is `a`. With this lemma and the next lemma, `simp` simplifies a wire of
a bus `cons a as`. The law of `a[i]` below uses them. The proof is `rfl`: Lean unfolds the
notation to `get` and reduces it. -/
@[simp] theorem getElem_cons_zero (a : α) (as : Bus α n) : (cons a as)[0] = a := rfl

/-- Wire `i + 1` of `cons a as` is wire `i` of `as`. The hypothesis `h` is the bound of
`(cons a as)[i + 1]`. The proof is `rfl`, the same as the proof of the lemma above. -/
@[simp] theorem getElem_cons_succ (a : α) (as : Bus α n) (i : Nat) (h : i + 1 < n + 1) :
    (cons a as)[i + 1] = as[i] := rfl

/-- The law of `a[i]`: wire `i` is bit `i` of the value. As a `simp` lemma, it rewrites each wire
of a `Bool` bus to a bit of the value of the bus.

The proof is an induction on `a`, generalized over `i`, because the step uses `ih` at a different
bit. For `nil`, `omega` shows that `i < 0` is impossible. In the case `cons`, `cases i` gives two
goals: bit 0 and bit `i + 1`. Then `simp` simplifies the two sides with the two lemmas above, the
core lemmas about `concat`, and `ih`. -/
@[simp] theorem getElem_eq_toBitVec (a : Bus Bool n) (i : Nat) (h : i < n) :
    a[i] = a.toBitVec[i] := by
  -- Generalize `i`, because the induction step looks up bit `i - 1` of the tail `xs`.
  induction a generalizing i with
  -- No index `i` satisfies `i < 0` on `nil`.
  | nil => omega
  -- Case split on `i`: bit 0 is wire `x`, and `ih` on `xs` proves bit `i + 1`.
  | cons x xs ih => cases i <;> simp [ih]

/-- The bus with `f i` as wire `i`. `i.succ` is `i + 1` as a value of `Fin (n + 1)`. -/
def ofFn : (n : Nat) → (Fin n → α) → Bus α n
  | 0, _ => nil
  | n + 1, f => cons (f 0) (ofFn n fun i => f i.succ)

/-- The law of `ofFn`: bit `i` of `ofFn n f` is `f i`. The proof is an induction on `n`, then
`cases i`, the same as the proof of the law of `a[i]`. -/
@[simp] theorem getElem_ofFn (f : Fin n → Bool) (i : Nat) (h : i < n) :
    (ofFn n f).toBitVec[i] = f ⟨i, h⟩ := by
  -- Generalize `i`, because the induction step looks up bit `i - 1` of the `n`-bit bus.
  induction n generalizing i with
  -- No index `i` satisfies `i < 0`.
  | zero => omega
  -- Case split on `i`: bit 0 is `f 0`, and `ih` with `i.succ` proves bit `i + 1`.
  | succ n ih => cases i <;> simp [ofFn, ih]

/-! ## Traversals -/

/-- Instantiates the circuit `f` on each wire of `a`. -/
def mapM {n : Nat} (f : α → Circuit V β) : Bus α n → Circuit V (Bus β n)
  | nil => pure nil
  | cons a as => return cons (← f a) (← mapM f as)

/-- Instantiates the circuit `f` on each pair of wires of `a` and `b` with the same bit index.
The two buses have the same width, thus the match has no case for `nil` with `cons`. -/
def zipWithM {n : Nat} (f : α → β → Circuit V γ) : Bus α n → Bus β n → Circuit V (Bus γ n)
  | nil, nil => pure nil
  | cons a as, cons b bs => return cons (← f a b) (← zipWithM f as bs)

/-- The law of `mapM`: bit `i` of the result is `f` applied to bit `i` of `a`. The proof is an
induction on `a`, then `cases i`, the same as the proof of the law of `a[i]`. -/
@[simp] theorem getElem_eval_mapM (f : Bool → Circuit Bool Bool) (a : Bus Bool n) (i : Nat)
    (h : i < n) : (mapM f a).eval.toBitVec[i] = (f a.toBitVec[i]).eval := by
  -- Generalize `i`, because the induction step looks up bit `i - 1` of the tail `xs`.
  induction a generalizing i with
  -- No index `i` satisfies `i < 0` on `nil`.
  | nil => omega
  -- Case split on `i`: bit 0 is `f x`, and `ih` on `xs` proves bit `i + 1`.
  | cons x xs ih => cases i <;> simp [mapM, ih]

/-- The law of `zipWithM`: bit `i` of the result is `f` applied to bit `i` of `a` and of `b`.
The proof is the same as the proof of the law of `mapM`. The type of `b` depends on the width,
thus `induction a` also generalizes `b`. In the step, `cases b` gives `b` the form `cons`. -/
@[simp] theorem getElem_eval_zipWithM (f : Bool → Bool → Circuit Bool Bool) (a b : Bus Bool n)
    (i : Nat) (h : i < n) :
    (zipWithM f a b).eval.toBitVec[i] = (f a.toBitVec[i] b.toBitVec[i]).eval := by
  -- Generalize `i`, because the induction step looks up bit `i - 1` of the tails.
  induction a generalizing i with
  -- No index `i` satisfies `i < 0` on `nil`.
  | nil => omega
  -- `cases b` makes `b` a `cons`, thus `zipWithM` unfolds. Then case split on `i`, and `ih` proves
  -- bit `i + 1`.
  | cons x xs ih => cases b; cases i <;> simp [zipWithM, ih]

/-! ## Gates on buses

In `namespace Bus`, the name `inv` resolves to `Bus.inv`. The gate for one wire is `Hw.inv`. Each
proof compares bit `i` of the two sides: the law of the traversal gives the left side, and the core
lemmas about `~~~`, `&&&`, `|||`, and `^^^` give the right side. -/

/-- Inverts each wire. -/
def inv (a : Bus V n) : Circuit V (Bus V n) := mapM Hw.inv a

/-- The bitwise and. -/
def and2 (a b : Bus V n) : Circuit V (Bus V n) := zipWithM Hw.and2 a b

/-- The bitwise or. -/
def or2 (a b : Bus V n) : Circuit V (Bus V n) := zipWithM Hw.or2 a b

/-- The bitwise exclusive or. -/
def xor2 (a b : Bus V n) : Circuit V (Bus V n) := zipWithM Hw.xor2 a b

/-- A bus multiplexer: `a` if `s` is 1, else `b`. One inverter makes `!s`, and all the bits share
it. Then each bit has the three other NAND gates of `Hw.mux2`. -/
def mux2 (s : V) (a b : Bus V n) : Circuit V (Bus V n) := do
  let ns ← Hw.inv s
  zipWithM (fun x y => do nand (← nand s x) (← nand ns y)) a b

/-- A bus with the constant value `x`: one constant wire for each bit. -/
def const (x : BitVec n) : Circuit V (Bus V n) := mapM Hw.const (ofFn n fun i => x[i])

/-- `Bus.inv` gives the bitwise complement. -/
@[simp] theorem eval_inv (a : Bus Bool n) : (inv a).eval.toBitVec = ~~~a.toBitVec := by
  ext i; simp [inv]

/-- `Bus.and2` gives the bitwise and. -/
@[simp] theorem eval_and2 (a b : Bus Bool n) :
    (and2 a b).eval.toBitVec = a.toBitVec &&& b.toBitVec := by
  ext i; simp [and2]

/-- `Bus.or2` gives the bitwise or. -/
@[simp] theorem eval_or2 (a b : Bus Bool n) :
    (or2 a b).eval.toBitVec = a.toBitVec ||| b.toBitVec := by
  ext i; simp [or2]

/-- `Bus.xor2` gives the bitwise exclusive or. -/
@[simp] theorem eval_xor2 (a b : Bus Bool n) :
    (xor2 a b).eval.toBitVec = a.toBitVec ^^^ b.toBitVec := by
  ext i; simp [xor2]

/-- `Bus.mux2` gives the value of `a` or the value of `b`. In the proof, `simp` cannot rewrite bit
`i` of an `if` on an unknown `s`. `cases s` makes `s` a constant, and then the `if` reduces. -/
@[simp] theorem eval_mux2 (s : Bool) (a b : Bus Bool n) :
    (mux2 s a b).eval.toBitVec = if s then a.toBitVec else b.toBitVec := by
  ext i; cases s <;> simp [mux2]

/-- `Bus.const x` gives `x`. -/
@[simp] theorem eval_const (x : BitVec n) : (const x).eval.toBitVec = x := by
  ext i; simp [const]

/-! ## The zero test -/

/-- Gives 1 if all wires of `a` are 0. It is a chain of AND gates. Each AND gate gets the result
for the higher bits and the negation of its bit. For `nil`, the result is a constant wire with
the value 1. -/
def isZero {n : Nat} : Bus V n → Circuit V V
  | nil => Hw.const true
  | cons a as => do Hw.and2 (← isZero as) (← Hw.inv a)

/-- `isZero` is the test `= 0`. The proof is an induction on `a`. In the step, `BitVec.toNat_eq`
rewrites each test `= 0` to a test on a natural number. The number of `cons x xs` is
`xs.toBitVec.toNat * 2` plus bit 0, and `Nat.mul_eq_zero` removes the factor 2. -/
@[simp] theorem eval_isZero (a : Bus Bool n) : (isZero a).eval = decide (a.toBitVec = 0) := by
  induction a with
  -- The empty bus has the value `0#0`, thus `= 0` is `true`, the same as the constant wire.
  | nil => rfl
  -- `BitVec.toNat_eq` rewrites `= 0` to `xs.toBitVec.toNat * 2 + ... = 0`, and `Nat.mul_eq_zero`
  -- splits it into `xs = 0` (`ih`) and `x = false`.
  | cons x xs ih => simp [isZero, ih, BitVec.toNat_eq, Nat.mul_eq_zero]

/-! ## Wiring

These functions only connect wires, thus they are not circuits. A width is a sum, for example
`Bus α (k + m)`. Lean infers `k` from the width of the bus: on a bus `ir` of 16 wires, `take 12 ir`
gives `k = 4`. In the definitions, Lean proves the bound of each `a[i]`. -/

/-- The low `m` wires: the bits 0 to `m - 1`. -/
def take (m : Nat) (a : Bus α (k + m)) : Bus α m := ofFn m fun i => a[i.1]

/-- The wires from bit `m` up. -/
def drop (m : Nat) (a : Bus α (k + m)) : Bus α k := ofFn k fun i => a[m + i.1]

/-- The wires of `hi` above the wires of `lo`: the same order as `hi ++ lo` of `BitVec`. -/
def append (hi : Bus α k) (lo : Bus α m) : Bus α (k + m) :=
  ofFn (k + m) fun i => if h : i < m then lo[i.1] else hi[i.1 - m]

/-- The wires of `a` as the low bits, and the wire `zero` at each of the `k` high bits. -/
def zeroExtend (zero : α) (a : Bus α m) : Bus α (k + m) :=
  ofFn (k + m) fun i => if h : i < m then a[i.1] else zero

/-- The wire `a` as bit 0, and the wire `zero` at each higher bit. The test `i.1 = 0` inspects the
bit index, not a wire. Thus `ofBit` respects parametricity. If `n` is 0, the bus has no wires. -/
def ofBit (zero a : α) : Bus α n := ofFn n fun i => if i.1 = 0 then a else zero

/-- `take m` gives the low `m` bits. The proof compares bit `i`. Bit `i` of the right side is bit
`i` of `a.toBitVec`. For this step, `simp` needs the bound `i < k + m`, and `omega` proves it. -/
@[simp] theorem toBitVec_take (m : Nat) (a : Bus Bool (k + m)) :
    (take m a).toBitVec = a.toBitVec.setWidth m := by
  ext i h; simp [take, show i < k + m by omega]

/-- `drop m` gives the bits from bit `m`. The proof is the same as the proof for `take`, with the
bit `m + i`. -/
@[simp] theorem toBitVec_drop (m : Nat) (a : Bus Bool (k + m)) :
    (drop m a).toBitVec = a.toBitVec.extractLsb' m k := by
  ext i h; simp [drop, show m + i < k + m by omega]

/-- `append hi lo` gives `hi ++ lo`. The proof compares bit `i`, and `by_cases` gives one goal
for `i < m` and one goal for `i ≥ m`: bits below `m` come from `lo`, and bits from `m` up come
from `hi`. -/
@[simp] theorem toBitVec_append (hi : Bus Bool k) (lo : Bus Bool m) :
    (append hi lo).toBitVec = hi.toBitVec ++ lo.toBitVec := by
  ext i h; by_cases hm : i < m <;> simp [append, hm, BitVec.getElem_append]

/-- `zeroExtend false` gives the value of `a` with zeros above it. Bit `i` comes from `a` if
`i < m`, else it is 0. The proof compares bit `i`, and `by_cases` gives one goal for `i < m` and
one goal for `i ≥ m`. If `i ≥ m`, `BitVec.getLsbD_eq_decide_getElem` and `hm` show that bit `i`
of the right side is 0. -/
@[simp] theorem toBitVec_zeroExtend (a : Bus Bool m) :
    (zeroExtend false a : Bus Bool (k + m)).toBitVec = a.toBitVec.setWidth (k + m) := by
  ext i h; by_cases hm : i < m <;> simp [zeroExtend, hm, BitVec.getLsbD_eq_decide_getElem]

/-- `ofBit false a` gives 1 if `a` is 1, else 0. The proof compares bit `i`, and `cases a` gives
one goal for each value of `a`. Then `simp` uses `BitVec.getElem_one` of core: bit `i` of `1` is
1 if and only if `i = 0`. -/
@[simp] theorem toBitVec_ofBit (a : Bool) :
    (ofBit false a : Bus Bool n).toBitVec = if a then 1 else 0 := by
  ext i; cases a <;> simp [ofBit]

/-! ## Examples -/

/-- The wiring of the fields of a 16-bit word uses no cast and no proof. -/
example (ir : Bus Bool 16) (pc : Bus Bool 12) :
    (take 3 (drop 12 ir)).toBitVec = (ir.toBitVec.extractLsb' 12 4).setWidth 3 ∧
      ir[15] = ir.toBitVec[15] ∧
      (zeroExtend false pc : Bus Bool 16).toBitVec = pc.toBitVec.setWidth 16 ∧
      (zeroExtend false (cons true nil) : Bus Bool 16).toBitVec = 1#16 := by
  simp

/-- `simp` calculates the value of a `do` block with bus gates and wiring. -/
example (t ir : Bus Bool 16) (jz : Bool) :
    (do
      let z ← isZero t
      let taken ← Hw.and2 jz z
      let one ← const (1 : BitVec 12)
      mux2 taken (take 12 ir) one).eval.toBitVec =
      if jz ∧ t.toBitVec = 0 then ir.toBitVec.setWidth 12 else 1 := by
  simp

end Bus

end Hw
