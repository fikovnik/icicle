import Hw.Gates

/-!
# Buses

A bus is a bundle of `n` wires with wire 0 first. Wire `i` holds bit `i` of the bus value. Because
the width is part of the type, both input buses of a gate always have the same width.

Internally, a bus is a length-indexed list. It is either `nil`, or `cons a as` with wire `a` as
bit 0 and `as` as the higher bits.

Four structurally recursive primitives form the core API. Each has one law for bit `i` of a `Bool`
bus, proved by induction:

* `a[i]` is wire `i`. Its law states that `a[i]` equals bit `i` of `a.toBitVec`.
* `ofFn n f` builds the bus with `f i` at wire `i`. Its law states that bit `i` is `f i`.
* `mapM f a` instantiates `f` on each wire of `a`. `zipWithM f a b` instantiates `f` on each wire
  pair of `a` and `b`. Their laws state that bit `i` of the result applies `f` to bit `i` of the
  inputs.

All bus gates and wiring functions build on these primitives. Their proofs use extensionality: two
bit vectors are equal when all their bits match. Each proof runs `ext i` to focus on bit `i`, then
calls `simp` with the primitive laws and core `BitVec` lemmas. In some proofs, `cases` or `by_cases`
on a condition comes before `simp`.

The zero test does not use the primitives. In `mapM` and `zipWithM`, each output wire depends on
one bit. By contrast, the zero test produces one wire that depends on every bit. A chain of AND
gates propagates the result across the bus, so `isZero` recurses on the bus and its proof uses
induction.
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

In a recursive function, the width changes from one call to the next. A `variable` stays fixed and
holds the same value across recursive calls. Because of this, each recursive function declares its
own width `n` instead of reusing the `variable` `n`. -/

/-- Converts a `Bool` bus to a `BitVec`. `concat` places wire `a` at bit 0, below the bits of `as`. -/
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

/-- Wire 0 of `cons a as` is `a`. Together with `getElem_cons_succ`, this lets `simp` reduce
indexing on `cons a as` in `getElem_eq_toBitVec`. The proof is `rfl`, because Lean unfolds the
notation to `get` and reduces it. -/
@[simp] theorem getElem_cons_zero (a : α) (as : Bus α n) : (cons a as)[0] = a := rfl

/-- Wire `i + 1` of `cons a as` is wire `i` of `as`. The hypothesis `h` proves the bound for
`(cons a as)[i + 1]`. As in `getElem_cons_zero`, the proof is `rfl`. -/
@[simp] theorem getElem_cons_succ (a : α) (as : Bus α n) (i : Nat) (h : i + 1 < n + 1) :
    (cons a as)[i + 1] = as[i] := rfl

/-- Wire `i` of a `Bool` bus equals bit `i` of its `BitVec` value. As a `simp` lemma, it rewrites
each indexed wire of a `Bool` bus to a bit of `a.toBitVec`.

The proof inducts on `a` while generalizing `i`, because the induction step applies `ih` at a
different bit index. For `nil`, `omega` rules out `i < 0`. In the `cons` case, `cases i` splits the
goal into bit 0 and bit `i + 1`. Then `simp` closes both sides with the two lemmas above, the core
`concat` lemmas, and `ih`. -/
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

/-- Bit `i` of `ofFn n f` is `f i`. Like `getElem_eq_toBitVec`, the proof inducts on `n` and
splits with `cases i`. -/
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

/-- Instantiates the circuit `f` on each matching pair of wires from `a` and `b`. Because both
buses have the same width, the `match` needs no case for `nil` paired with `cons`. -/
def zipWithM {n : Nat} (f : α → β → Circuit V γ) : Bus α n → Bus β n → Circuit V (Bus γ n)
  | nil, nil => pure nil
  | cons a as, cons b bs => return cons (← f a b) (← zipWithM f as bs)

/-- Bit `i` of `(mapM f a).eval` is `f` applied to bit `i` of `a`. Like `getElem_eq_toBitVec`, the
proof inducts on `a` and splits with `cases i`. -/
@[simp] theorem getElem_eval_mapM (f : Bool → Circuit Bool Bool) (a : Bus Bool n) (i : Nat)
    (h : i < n) : (mapM f a).eval.toBitVec[i] = (f a.toBitVec[i]).eval := by
  -- Generalize `i`, because the induction step looks up bit `i - 1` of the tail `xs`.
  induction a generalizing i with
  -- No index `i` satisfies `i < 0` on `nil`.
  | nil => omega
  -- Case split on `i`: bit 0 is `f x`, and `ih` on `xs` proves bit `i + 1`.
  | cons x xs ih => cases i <;> simp [mapM, ih]

/-- Bit `i` of `(zipWithM f a b).eval` is `f` applied to bit `i` of `a` and `b`. The proof follows
`getElem_eval_mapM`. Because the type of `b` depends on the width, `induction a` generalizes `b` as
well. In the induction step, `cases b` exposes `b` as `cons`. -/
@[simp] theorem getElem_eval_zipWithM (f : Bool → Bool → Circuit Bool Bool) (a b : Bus Bool n)
    (i : Nat) (h : i < n) :
    (zipWithM f a b).eval.toBitVec[i] = (f a.toBitVec[i] b.toBitVec[i]).eval := by
  -- Generalize `i`, because the induction step looks up bit `i - 1` of the tails.
  induction a generalizing i with
  -- No index `i` satisfies `i < 0` on `nil`.
  | nil => omega
  -- `cases b` exposes `b` as `cons`, so `zipWithM` unfolds. Next, case split on `i`, and `ih` proves
  -- bit `i + 1`.
  | cons x xs ih => cases b; cases i <;> simp [zipWithM, ih]

/-! ## Gates on buses

Inside `namespace Bus`, `inv` resolves to `Bus.inv`, whereas the single-wire gate is `Hw.inv`. Each
proof compares bit `i` on both sides. The traversal law rewrites the left side, and core lemmas for
`~~~`, `&&&`, `|||`, and `^^^` rewrite the right side. -/

/-- Inverts each wire. -/
def inv (a : Bus V n) : Circuit V (Bus V n) := mapM Hw.inv a

/-- Bitwise AND of two buses. -/
def and2 (a b : Bus V n) : Circuit V (Bus V n) := zipWithM Hw.and2 a b

/-- Bitwise OR of two buses. -/
def or2 (a b : Bus V n) : Circuit V (Bus V n) := zipWithM Hw.or2 a b

/-- Bitwise XOR of two buses. -/
def xor2 (a b : Bus V n) : Circuit V (Bus V n) := zipWithM Hw.xor2 a b

/-- A bus multiplexer that selects `a` when `s` is 1 and `b` otherwise. One shared inverter computes
`!s` for every bit, and each bit uses the remaining three NAND gates of `Hw.mux2`. -/
def mux2 (s : V) (a b : Bus V n) : Circuit V (Bus V n) := do
  let ns ← Hw.inv s
  zipWithM (fun x y => do nand (← nand s x) (← nand ns y)) a b

/-- A bus with the constant value `x`: one constant wire for each bit. -/
def const (x : BitVec n) : Circuit V (Bus V n) := mapM Hw.const (ofFn n fun i => x[i])

/-- `Bus.inv` computes the bitwise complement. -/
@[simp] theorem eval_inv (a : Bus Bool n) : (inv a).eval.toBitVec = ~~~a.toBitVec := by
  ext i; simp [inv]

/-- `Bus.and2` computes the bitwise AND. -/
@[simp] theorem eval_and2 (a b : Bus Bool n) :
    (and2 a b).eval.toBitVec = a.toBitVec &&& b.toBitVec := by
  ext i; simp [and2]

/-- `Bus.or2` computes the bitwise OR. -/
@[simp] theorem eval_or2 (a b : Bus Bool n) :
    (or2 a b).eval.toBitVec = a.toBitVec ||| b.toBitVec := by
  ext i; simp [or2]

/-- `Bus.xor2` computes the bitwise XOR. -/
@[simp] theorem eval_xor2 (a b : Bus Bool n) :
    (xor2 a b).eval.toBitVec = a.toBitVec ^^^ b.toBitVec := by
  ext i; simp [xor2]

/-- `Bus.mux2` selects either `a` or `b`. In the proof, `simp` cannot simplify bit `i` of an `if`
over an unknown `s`. Running `cases s` turns `s` into a constant so the `if` reduces. -/
@[simp] theorem eval_mux2 (s : Bool) (a b : Bus Bool n) :
    (mux2 s a b).eval.toBitVec = if s then a.toBitVec else b.toBitVec := by
  ext i; cases s <;> simp [mux2]

/-- `Bus.const x` gives `x`. -/
@[simp] theorem eval_const (x : BitVec n) : (const x).eval.toBitVec = x := by
  ext i; simp [const]

/-! ## The zero test -/

/-- Outputs 1 if all wires of `a` are 0. A chain of AND gates combines the negated current bit with
the result for the higher bits. For `nil`, it returns a constant 1 wire. -/
def isZero {n : Nat} : Bus V n → Circuit V V
  | nil => Hw.const true
  | cons a as => do Hw.and2 (← isZero as) (← Hw.inv a)

/-- `isZero` tests whether a bus equals 0. The proof inducts on `a`. In the `cons` step,
`BitVec.toNat_eq` rewrites `= 0` into a natural-number equation. The value of `cons x xs` is
`xs.toBitVec.toNat * 2` plus bit 0, and `Nat.mul_eq_zero` cancels the factor 2. -/
@[simp] theorem eval_isZero (a : Bus Bool n) : (isZero a).eval = decide (a.toBitVec = 0) := by
  induction a with
  -- The empty bus has value `0#0`, so `= 0` is `true` and agrees with the constant wire.
  | nil => rfl
  -- `BitVec.toNat_eq` rewrites `= 0` to `xs.toBitVec.toNat * 2 + ... = 0`, and `Nat.mul_eq_zero`
  -- splits it into `xs = 0` (`ih`) and `x = false`.
  | cons x xs ih => simp [isZero, ih, BitVec.toNat_eq, Nat.mul_eq_zero]

/-! ## Wiring

These functions only route wires, so they do not return a `Circuit`. Widths use sums such as
`Bus α (k + m)`, and Lean infers `k` from the input width. For example, on a 16-bit bus `ir`,
`take 12 ir` infers `k = 4`. Inside the definitions, Lean proves each index bound for `a[i]`. -/

/-- The low `m` wires (bits 0 to `m - 1`). -/
def take (m : Nat) (a : Bus α (k + m)) : Bus α m := ofFn m fun i => a[i.1]

/-- The wires from bit `m` up. -/
def drop (m : Nat) (a : Bus α (k + m)) : Bus α k := ofFn k fun i => a[m + i.1]

/-- Concatenates `hi` above `lo` in the same bit order as `hi ++ lo` on `BitVec`. -/
def append (hi : Bus α k) (lo : Bus α m) : Bus α (k + m) :=
  ofFn (k + m) fun i => if h : i < m then lo[i.1] else hi[i.1 - m]

/-- Places the wires of `a` in the low bits and wire `zero` in each of the `k` high bits. -/
def zeroExtend (zero : α) (a : Bus α m) : Bus α (k + m) :=
  ofFn (k + m) fun i => if h : i < m then a[i.1] else zero

/-- Places wire `a` at bit 0 and wire `zero` at every higher bit. Because the test `i.1 = 0`
inspects the bit index and not a wire, `ofBit` preserves parametricity. When `n` is 0, the bus is
empty. -/
def ofBit (zero a : α) : Bus α n := ofFn n fun i => if i.1 = 0 then a else zero

/-- `take m` gives the low `m` bits. The proof compares bit `i`. Bit `i` of the right side is bit
`i` of `a.toBitVec`. For this step, `simp` needs the bound `i < k + m`, and `omega` proves it. -/
@[simp] theorem toBitVec_take (m : Nat) (a : Bus Bool (k + m)) :
    (take m a).toBitVec = a.toBitVec.setWidth m := by
  ext i h; simp [take, show i < k + m by omega]

/-- `drop m` extracts the bits from bit `m` upward. Like `toBitVec_take`, the proof compares each
bit at index `m + i`. -/
@[simp] theorem toBitVec_drop (m : Nat) (a : Bus Bool (k + m)) :
    (drop m a).toBitVec = a.toBitVec.extractLsb' m k := by
  ext i h; simp [drop, show m + i < k + m by omega]

/-- `append hi lo` evaluates to `hi ++ lo`. The proof compares bit `i` and splits with `by_cases`
on `i < m` versus `i ≥ m`. Bits below `m` come from `lo`, and bits from `m` up come from `hi`. -/
@[simp] theorem toBitVec_append (hi : Bus Bool k) (lo : Bus Bool m) :
    (append hi lo).toBitVec = hi.toBitVec ++ lo.toBitVec := by
  ext i h; by_cases hm : i < m <;> simp [append, hm, BitVec.getElem_append]

/-- `zeroExtend false` pads `a` with zeros in the high bits. Bit `i` comes from `a` when `i < m`
and is 0 otherwise. The proof compares bit `i` and splits with `by_cases` on `i < m` versus
`i ≥ m`. When `i ≥ m`, `BitVec.getLsbD_eq_decide_getElem` and `hm` show that bit `i` on the right
is 0. -/
@[simp] theorem toBitVec_zeroExtend (a : Bus Bool m) :
    (zeroExtend false a : Bus Bool (k + m)).toBitVec = a.toBitVec.setWidth (k + m) := by
  ext i h; by_cases hm : i < m <;> simp [zeroExtend, hm, BitVec.getLsbD_eq_decide_getElem]

/-- `ofBit false a` evaluates to 1 when `a` is 1 and 0 otherwise. The proof compares bit `i`, and
`cases a` splits on the two values of `a`. Then `simp` applies the core lemma `BitVec.getElem_one`,
which states that bit `i` of `1` is 1 if and only if `i = 0`. -/
@[simp] theorem toBitVec_ofBit (a : Bool) :
    (ofBit false a : Bus Bool n).toBitVec = if a then 1 else 0 := by
  ext i; cases a <;> simp [ofBit]

/-! ## Examples -/

/-- Wiring the fields of a 16-bit word needs no cast or proof. -/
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
