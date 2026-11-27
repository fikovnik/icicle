import Compile
import Compile.Run

/-! # The code of an expression

This file proves that the code of an expression computes the value of the expression.

* `Does rom m t Q r`: from `t`, the machine implements the source result `r`. Its composition
  lemma `Does.bind` follows a `do` block of the source: each bind maps to a sequence of code.
* `Layout` and `Holds`: the RAM holds the store, with one data word for each word of a variable.
* Code blocks: a constant, the jumps of `cond`, the bounds check, and the shifts.
* `expr_does`: the code of an expression implements `Expr.eval`. -/

namespace Compile
open Isa Isa.Ports Lang

/-! ## Results of the source on the machine -/

/-- `Does rom m t Q r`: from `t`, the machine implements the source result `r`. For the value `a`,
a run of at least `m` instructions reaches a state `t'` with `Q a t'`. For a trap, a run that keeps
the RAM reaches a halt loop. For `wrong`, the statement is `True`, because a well-typed program
does not give `wrong`. `Res.Safe` in `Lang/Typing.lean` has the same form. -/
def Does (rom : PAddr → Word) (m : Nat) (t : State) {α : Type} (Q : α → State → Prop) :
    Res α → Prop
  | .ok a => ∃ k t', m ≤ k ∧ Spec rom k t t' ∧ Q a t'
  | .trap => ∃ k t', Spec rom k t t' ∧ t'.ram = t.ram ∧ Halts rom t'
  | .wrong => True

section Does
variable {rom : PAddr → Word} {m : Nat} {t : State} {α β : Type} {Q : α → State → Prop}

/-- A run to a state with `Q a` gives `Does` for the value `a`. The bound `m ≤ k` is an auto-param
that `omega` proves. -/
theorem Does.ok {t' : State} {a : α} {k : Nat} (h : Spec rom k t t') (hq : Q a t')
    (hm : m ≤ k := by omega) : Does rom m t Q (.ok a) :=
  ⟨k, t', hm, h, hq⟩

/-- A run before `Does`: if a run from `t` keeps the RAM and reaches `t₁`, then `Does` from `t₁`
gives `Does` from `t`. `Spec.seq` joins the two runs. -/
theorem Does.pre {t₁ : State} {r : Res α} {k : Nat} (h : Spec rom k t t₁) (hr : t₁.ram = t.ram)
    (hd : Does rom m t₁ Q r) : Does rom m t Q r := by
  cases r with
  | ok a =>
    obtain ⟨k', t', hm, hs, hq⟩ := hd
    exact ⟨k + k', t', by omega, h.seq hr hs, hq⟩
  | trap =>
    obtain ⟨k', t', hs, hr', hh⟩ := hd
    exact ⟨k + k', t', h.seq hr hs, hr'.trans hr, hh⟩
  | wrong => trivial

/-- The composition lemma of `Does`: a `do` block of the source maps to a sequence of code. If the
machine implements `r` from `t`, and `f a` from each state with `Q a`, then it implements
`r >>= f` from `t`. The states with `Q a` must have the RAM of `t`. The proof is a case split on
the three constructors of `r`. A trap of `r` is a trap of `r >>= f`. -/
theorem Does.bind {Q' : β → State → Prop} {r : Res α} {f : α → Res β} (h : Does rom 0 t Q r)
    (hf : ∀ a t', Q a t' → t'.ram = t.ram ∧ Does rom m t' Q' (f a)) :
    Does rom m t Q' (r >>= f) := by
  cases r with
  | ok a =>
    obtain ⟨k, t', -, hs, hq⟩ := h
    obtain ⟨hr, hd⟩ := hf a t' hq
    exact Does.pre hs hr hd
  | trap => exact h
  | wrong => trivial

/-- `Does.bind` after the code of an expression. The code ends at `p` with the word of the value
on top of the stack, and it does not change the RAM. -/
theorem Does.andThen {pc p : PAddr} {st : List Word} {ram : DAddr → Word} {Q : β → State → Prop}
    {r : Res Val} {f : Val → Res β}
    (h : Does rom 0 ⟨pc, st, ram⟩ (fun a t' => t' = ⟨p, word a :: st, ram⟩) r)
    (hf : ∀ a, Does rom m ⟨p, word a :: st, ram⟩ Q (f a)) : Does rom m ⟨pc, st, ram⟩ Q (r >>= f) :=
  h.bind fun a _ h' => by subst h'; exact ⟨rfl, hf a⟩

end Does

/-! ## The store in the RAM -/

/-- The data address of the word `i` of the variable `x`. `v x` is the place of `x`: its first
address and its number of words. -/
def adr (v : Name → Place) (x : Name) (i : Nat) : DAddr := .ofNat 16 ((v x).1 + i)

/-- The layout `v` agrees with the context `Γ`. Each variable of `Γ` has its number of words, its
words are below the input address `0x403`, and distinct words have distinct addresses. -/
structure Layout (Γ : Ctx) (v : Name → Place) : Prop where
  size : ∀ {x τ n}, Γ x = some (τ, n) → (v x).2 = n
  below : ∀ {x τ n}, Γ x = some (τ, n) → (v x).1 + n ≤ 0x403
  disjoint : ∀ {x y τ τ' n n' i j}, Γ x = some (τ, n) → Γ y = some (τ', n') → i < n → j < n' →
    (v x).1 + i = (v y).1 + j → x = y ∧ i = j

/-- `Holds Γ v σ ram`: `ram` holds each word of each variable of `Γ` at its address, as the machine
word of its value. Thus by definition, a read of a variable gives the word of its value. The input
word is not a word of a variable (`Layout.below`), thus `Holds` says nothing about it. -/
def Holds (Γ : Ctx) (v : Name → Place) (σ : Store) (ram : DAddr → Word) : Prop :=
  ∀ x τ n i, Γ x = some (τ, n) → i < n → ram (adr v x i) = word (σ x i)

section Store
variable {Γ : Ctx} {v : Name → Place} {σ : Store} {ram : DAddr → Word} {x : Name} {τ : Ty}
  {n i : Nat}

/-- The address of a word of a variable, as a number, is its start plus its index. The sum is
less than `0x403`, thus the conversion to a 16-bit word does not overflow. -/
theorem adr_toNat (hL : Layout Γ v) (hx : Γ x = some (τ, n)) (hi : i < n) :
    (adr v x i).toNat = (v x).1 + i := by
  have := hL.below hx
  simp only [adr, BitVec.toNat_ofNat]
  omega

/-- A write to the word `i` of `x` preserves `Holds` for the updated store. The written word gets
the new value. Each other word has a different address (`Layout.disjoint`), thus the write does
not change it. -/
theorem Holds.set {a : Val} (hL : Layout Γ v) (h : Holds Γ v σ ram) (hx : Γ x = some (τ, n))
    (hi : i < n) : Holds Γ v (σ.set x i a) (write dataWords ram (adr v x i) (word a)) := by
  intro y τ' n' j hy hj
  have hxi := adr_toNat hL hx hi
  have hyj := adr_toNat hL hy hj
  have hb := hL.below hx
  have hw : (adr v x i).toNat < dataWords := by simp only [dataWords]; omega
  simp only [write, hw, ↓reduceIte, Store.set]
  by_cases e : y = x ∧ j = i
  · obtain ⟨rfl, rfl⟩ := e
    simp
  · have hne : adr v y j ≠ adr v x i := by
      intro h'
      have := congrArg BitVec.toNat h'
      rw [hxi, hyj] at this
      exact e (hL.disjoint hy hx hj hi this)
    rw [ite_eq_right hne, ite_eq_right e]
    exact h y τ' n' j hy hj

/-- `Holds` ignores the input word: a RAM that is equal except at `inAddr` also holds the store.
Each address of a variable is below `0x403`. -/
theorem Holds.near {ram' : DAddr → Word} (hL : Layout Γ v) (h : Holds Γ v σ ram)
    (he : ∀ a, a ≠ inAddr → ram' a = ram a) : Holds Γ v σ ram' := by
  intro y τ' n' j hy hj
  rw [he _ fun e => ?_]
  · exact h y τ' n' j hy hj
  · have h₁ := congrArg BitVec.toNat e
    have h₂ := hL.below hy
    have h₃ : inAddr.toNat = 0x403 := rfl
    rw [adr_toNat hL hy hj, h₃] at h₁
    omega

/-- `swa` with the address of the scalar `x` writes the word 0 of `x`. The address has 12 bits in
the instruction and 16 bits in the RAM, and it is less than 4096. -/
theorem spec_put {rom : PAddr → Word} {pc : PAddr} {st : List Word} {w : Word}
    (hL : Layout Γ v) (hx : Γ x = some (τ, 1)) (h : decode (rom pc) = put v x)
    (hd : st.length ≤ 255) :
    Spec rom 1 ⟨pc, w :: st, ram⟩ ⟨pc + 1, st, write dataWords ram (adr v x 0) w⟩ := by
  have := hL.below hx
  have e : (BitVec.ofNat 12 (v x).1).setWidth 16 = adr v x 0 := by
    simp only [adr]
    bv_omega
  rw [← e]
  exact spec_swa h hd

end Store

/-! ## Code blocks -/

section Blocks
variable {rom : PAddr → Word} {pc : PAddr} {st : List Word} {ram : DAddr → Word}

/-- The `jz` of an `if` on the word of a Boolean `b`: for `true` it falls through to the next
instruction, and for `false` it jumps to `pc + o`. The word of `true` is 1, and the word of
`false` is 0. -/
theorem spec_branch {o : PAddr} {b : Bool} (h : decode (rom pc) = .jz o) (hd : st.length ≤ 255) :
    Spec rom 1 ⟨pc, word (.bool b) :: st, ram⟩ ⟨if b then pc + 1 else pc + o, st, ram⟩ := by
  have := spec_jz (ram := ram) (b := word (.bool b)) h hd
  cases b <;> exact this

/-- The code of `pushConst k` pushes `k`. A constant below 32768 is one `push`. A larger constant
is a `push` of its bitwise complement, then `not`. In each case, a small `BitVec` identity gives
`k`, and `bv_omega` proves it. -/
theorem pushConst_spec {k : Word} (h : At rom (Asm.pushConst k) pc) (hd : st.length < 255) :
    ∃ n, Spec rom n ⟨pc, st, ram⟩ ⟨after pc (Asm.pushConst k), k :: st, ram⟩ := by
  cases hm : k.msb with
  | false =>
    simp only [Asm.pushConst, hm, Bool.false_eq_true, ↓reduceIte, At] at h ⊢
    have e : (k.setWidth 15).setWidth 16 = k := by
      rw [BitVec.msb_eq_decide] at hm; simp at hm; bv_omega
    have h1 := spec_push (ram := ram) h.1 hd
    rw [e] at h1
    exact ⟨1, by rwa [after_cons, after_nil]⟩
  | true =>
    simp only [Asm.pushConst, hm, ↓reduceIte, At] at h ⊢
    have e : ~~~(((~~~k).setWidth 15).setWidth 16) = k := by
      rw [BitVec.msb_eq_decide] at hm; simp at hm; bv_omega
    have h2 := spec_alu1 (ram := ram) (st := st) (b := ((~~~k).setWidth 15).setWidth 16)
      (c := ~~~(((~~~k).setWidth 15).setWidth 16)) h.2.1 rfl (fun _ => rfl) hd
    rw [e] at h2
    exact ⟨2, by rw [after_cons, after_cons, after_nil]; exact (spec_push h.1 hd).seq rfl h2⟩

/-- The parts of `cond t e` at `pc`: `jz` at `pc`, the code `t` after it, a `jmp` after `t`, and
the code `e` after the `jmp`. -/
theorem At.cond {t e : List Instr} (h : At rom (Compile.cond t e) pc) :
    decode (rom pc) = .jz (.ofNat 12 (t.length + 2)) ∧ At rom t (pc + 1) ∧
    decode (rom (after (pc + 1) t)) = .jmp (.ofNat 12 (e.length + 1)) ∧
    At rom e (after (pc + 1) t + 1) := by
  simp only [Compile.cond, Asm.ifNonzero, List.cons_append, At, At.append, List.length_append,
    List.length_cons, List.length_nil, after_append, after_cons, after_nil] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2.1, h.2.2⟩

/-- The targets of the two jumps of `cond t e`. The `jz` goes to the start of `e`, and the `jmp`
goes to the end. The end of `e` is the end of `cond t e`. Each equation is about addition modulo
4096, and `bv_omega` proves it. -/
theorem cond_addr (t e : List Instr) :
    pc + .ofNat 12 (t.length + 2) = after (pc + 1) t + 1 ∧
    after (pc + 1) t + .ofNat 12 (e.length + 1) = after pc (Compile.cond t e) ∧
    after (after (pc + 1) t + 1) e = after pc (Compile.cond t e) := by
  simp only [after, Compile.cond, Asm.ifNonzero, List.cons_append, List.length_append,
    List.length_cons, List.length_nil]
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-- The bounds check of the place `p` on the index `w`. If `w < p.2`, the code replaces `w` with
the address of the word `w` of `p`. Else the code enters its own halt loop.

The proof follows the instructions: `dup`, the push of the size, and `ltu` give the word of the
Boolean `w < p.2`. The `jz` of `cond` goes to the empty `then` code or to the halt loop. After
the empty `then` code, the `jmp` of `cond` skips the halt loop, and the code adds the start
address. -/
theorem index_does {p : Place} {w : Word} (h : At rom (index p) pc) (hp : p.1 + p.2 ≤ 0x403)
    (hd : st.length + 3 ≤ 255) :
    Does rom 0 ⟨pc, w :: st, ram⟩
      (fun _ t' => t' = ⟨after pc (index p), .ofNat 16 (p.1 + w.toNat) :: st, ram⟩)
      (if w.toNat < p.2 then .ok () else .trap) := by
  simp only [index, List.cons_append, List.append_assoc, At, At.append] at h
  obtain ⟨hdup, hn, hlt, hcd, hb, hadd, -⟩ := h
  obtain ⟨hjz, -, hjmp, hhalt, -⟩ := At.cond hcd
  obtain ⟨a1, a2, -⟩ := cond_addr (pc := after (pc + 1) (Asm.pushConst (.ofNat 16 p.2)) + 1)
    [] [.jmp 0]
  -- The comparison: `dup`, the size, and `ltu`.
  obtain ⟨k₁, s₁⟩ := pushConst_spec (st := w :: w :: st) (ram := ram) hn (by simp; omega)
  have e₁ : AluOp.ltu.eval w (BitVec.ofNat 16 p.2) = word (.bool (w.toNat < p.2)) := by
    simp only [AluOp.eval, word]
    by_cases hw : w.toNat < p.2
    · simp only [hw, decide_true, ↓reduceIte]
      rw [ite_eq_left (by bv_omega)]
    · simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right (by bv_omega)]
  have s₂ := (spec_dup (ram := ram) (w := w) hdup (by omega)).seq rfl (s₁.seq rfl
    (spec_alu (st := w :: st) hlt rfl (by simp; omega)))
  rw [e₁] at s₂
  -- The `jz` of `cond`.
  have s₃ := s₂.seq rfl (spec_branch (b := w.toNat < p.2) hjz (by simp; omega))
  by_cases hw : w.toNat < p.2
  · -- In range: the `jmp` over the halt loop, the start address, and `add`.
    simp only [hw, decide_true, ↓reduceIte] at s₃ ⊢
    rw [after_nil] at hjmp a2
    obtain ⟨k₄, s₄⟩ := pushConst_spec (st := w :: st) (ram := ram) hb (by simp; omega)
    have s₅ := s₃.seq rfl ((spec_jmp hjmp (by simp; omega)).seq rfl (by rw [a2]; exact s₄))
    refine Does.ok (s₅.seq rfl (spec_alu hadd rfl (by omega))) ?_
    simp only [index, List.cons_append, List.append_assoc, after_cons, after_append, after_nil,
      AluOp.eval]
    congr 2
    bv_omega
  · -- Out of range: the halt loop.
    simp only [hw, decide_false, Bool.false_eq_true, ↓reduceIte] at s₃ ⊢
    refine ⟨_, _, s₃, rfl, ?_, by simp; omega⟩
    rw [after_nil] at hhalt
    rw [a1, after_nil]
    exact hhalt

/-- `k` copies of the block `c`. If the block replaces the word `g i` with the word `g (i + 1)`,
for each `i`, then the `k` copies replace `g 0` with `g k`. The proof is an induction on `k` that
splits off the last copy. -/
theorem rep_spec {c : List Instr} {g : Nat → Word} (k : Nat)
    (hc : ∀ i p, At rom c p →
      Spec rom c.length ⟨p, g i :: st, ram⟩ ⟨after p c, g (i + 1) :: st, ram⟩)
    (h : At rom (List.replicate k c).flatten pc) :
    Spec rom (k * c.length) ⟨pc, g 0 :: st, ram⟩
      ⟨after pc (List.replicate k c).flatten, g k :: st, ram⟩ := by
  induction k with
  | zero => simpa [after_nil] using Spec.zero
  | succ k ih =>
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, At.append] at h
    rw [List.replicate_succ', List.flatten_append, List.flatten_singleton, after_append,
      Nat.succ_mul]
    exact (ih h.1).seq rfl (hc k _ h.2)

/-- `k` copies of `dup; add` replace `w` with `w <<< k`, because each copy multiplies the word by
2. -/
theorem shl_spec {w : Word} (k : Nat) (h : At rom (List.replicate k [.dup, .alu .add]).flatten pc)
    (hd : st.length + 2 ≤ 255) :
    Spec rom (k * 2) ⟨pc, w :: st, ram⟩
      ⟨after pc (List.replicate k [.dup, .alu .add]).flatten, (w <<< k) :: st, ram⟩ := by
  have := rep_spec (st := st) (ram := ram) (g := fun i => w <<< i) k (fun i p hp => ?_) h
  · simpa using this
  · simp only [At] at hp
    have e : (w <<< i) + (w <<< i) = w <<< (i + 1) := by
      rw [BitVec.shiftLeft_add]
      bv_omega
    have h2 := (spec_dup (ram := ram) (w := w <<< i) hp.1 hd).seq rfl
      (spec_alu (st := st) hp.2.1 rfl (by omega))
    simpa [AluOp.eval, e, after_cons, after_nil] using h2

/-- `k` copies of `alu shr` replace `w` with `w >>> k`. -/
theorem shr_spec {w : Word} (k : Nat) (h : At rom (List.replicate k (.alu .shr)) pc)
    (hd : st.length < 255) :
    Spec rom k ⟨pc, w :: st, ram⟩
      ⟨after pc (List.replicate k (.alu .shr)), (w >>> k) :: st, ram⟩ := by
  rw [← List.flatten_replicate_singleton] at h ⊢
  have := rep_spec (st := st) (ram := ram) (g := fun i => w >>> i) k (fun i p hp => ?_) h
  · simpa using this
  · simp only [At] at hp
    have h1 := spec_alu1 (ram := ram) (st := st) (b := w >>> i) (c := w >>> i >>> 1) hp.1 rfl
      (fun _ => rfl) hd
    simpa [AluOp.eval, BitVec.shiftRight_add, after_cons, after_nil] using h1

end Blocks

/-! ## Expressions -/

/-- The ALU operation of an operator, on the words of two values, gives the word of the result.
The proof is a case split on the operator and on the constructors of the two values. -/
theorem alu_word {o : Op2} {a b c : Val} (h : o.eval a b = .ok c) :
    (alu o).eval (word a) (word b) = word c := by
  cases o <;> cases a <;> cases b <;> cases h <;> simp [Compile.alu, AluOp.eval, word]

/-- A bind with `ok` gives the same result: the right identity law. The proof is a case split on
the three constructors of the result. -/
theorem Res.bind_ok {α : Type} (r : Res α) : (r >>= fun a => .ok a) = r := by
  cases r <;> rfl

/-- The code of each expression pushes at least one word. -/
theorem one_le_exprDepth (e : Expr) : 1 ≤ exprDepth e := by
  induction e <;> simp only [exprDepth] <;> omega

/-- The lemma for expressions. Let the code of `e` be at `pc`, let `Holds` be true for the store,
and let the stack have space for `exprDepth e` more words. Then the machine implements
`e.eval Γ σ`. For a value, the run ends after the code, with the word of the value on top of the
stack. For a trap, the run enters a halt loop. The RAM does not change, and the number of
instructions does not depend on the input stream.

The proof is an induction on the typing derivation. Each case follows the `do` block of
`Expr.eval` with `Does.bind`: each bind of the source maps to a sequence of code. The typing
derivation gives the place of each variable that the expression reads. -/
theorem expr_does {Γ : Ctx} {v : Name → Place} {σ : Store} {rom : PAddr → Word}
    {ram : DAddr → Word} (hL : Layout Γ v) (hσ : Holds Γ v σ ram) {e : Expr} {τ : Ty}
    (he : HasType Γ e τ) {pc : PAddr} {st : List Word} (hc : At rom (expr v e) pc)
    (hd : st.length + exprDepth e ≤ 255) :
    Does rom 0 ⟨pc, st, ram⟩ (fun a t' => t' = ⟨after pc (expr v e), word a :: st, ram⟩)
      (e.eval Γ σ) := by
  induction he generalizing pc st with
  | lit =>
    simp only [exprDepth] at hd
    obtain ⟨n, hn⟩ := pushConst_spec (st := st) (ram := ram) hc (by omega)
    exact Does.ok hn rfl
  | @var x τ hx =>
    -- `load`: push the address, then `lw`.
    simp only [expr, Asm.load, At.append, At] at hc
    obtain ⟨h1, h2, -⟩ := hc
    simp only [exprDepth] at hd
    have hb := hL.below hx
    obtain ⟨n, hn⟩ := pushConst_spec (st := st) (ram := ram) h1 (by omega)
    have hlw := spec_lw (st := st) (ram := ram) (p := .ofNat 16 (v x).1) h2 (by simp; omega)
      (by omega)
    have hval : ram (.ofNat 16 (v x).1) = word (σ x 0) := hσ x τ 1 0 hx Nat.one_pos
    rw [hval] at hlw
    refine Does.ok (hn.seq rfl hlw) ?_
    simp only [expr, Asm.load, after_append, after_cons, after_nil]
  | @idx x i τ n hx hi ih =>
    -- The index, the bounds check, then `lw`.
    simp only [expr, At.append, At] at hc
    obtain ⟨⟨hci, hcx⟩, hlw, -⟩ := hc
    rw [after_append] at hlw
    simp only [exprDepth] at hd
    have hn := hL.size hx
    have hb := hL.below hx
    refine (ih hci (by omega)).andThen fun a => ?_
    cases a with
    | u16 w =>
      simp only [hx]
      have hi := index_does (st := st) (ram := ram) (w := w) hcx (by omega) (by omega)
      rw [hn] at hi
      by_cases hw : w.toNat < n
      · simp only [hw, ↓reduceIte] at hi ⊢
        obtain ⟨k, t₂, -, hs, rfl⟩ := hi
        have hlw' := spec_lw (st := st) (ram := ram) (p := .ofNat 16 ((v x).1 + w.toNat)) hlw
          (by simp; omega) (by omega)
        rw [show ram (.ofNat 16 ((v x).1 + w.toNat)) = word (σ x w.toNat) from hσ x τ n _ hx hw]
          at hlw'
        refine Does.ok (hs.seq rfl hlw') ?_
        simp only [expr, after_append, after_cons, after_nil]
      · simp only [hw, ↓reduceIte] at hi ⊢
        exact hi
    | bool _ | unit => trivial
  | @op1 o e he ih =>
    simp only [exprDepth] at hd
    cases o with
    | not =>
      -- The Boolean `not` is a comparison with 0.
      simp only [expr, At.append, At] at hc
      obtain ⟨hce, h1, h2, -⟩ := hc
      refine (ih hce (by omega)).andThen fun a => ?_
      cases a with
      | bool b =>
        have hs := (spec_push (st := word (.bool b) :: st) (ram := ram) h1 (by simp; omega)).seq
          rfl (spec_alu (st := st) h2 rfl (by omega))
        have e : AluOp.eq.eval (word (.bool b)) ((0 : BitVec 15).setWidth 16) =
            word (.bool !b) := by
          cases b <;> rfl
        rw [e] at hs
        refine Does.ok hs ?_
        simp only [expr, after_append, after_cons, after_nil]
      | u16 _ | unit => trivial
    | shl k =>
      rw [expr, At.append] at hc
      refine (ih hc.1 (by omega)).andThen fun a => ?_
      cases a with
      | u16 w => exact Does.ok (shl_spec k hc.2 (by omega)) (by simp only [expr, after_append]; rfl)
      | bool _ | unit => trivial
    | shr k =>
      rw [expr, At.append] at hc
      refine (ih hc.1 (by omega)).andThen fun a => ?_
      cases a with
      | u16 w => exact Does.ok (shr_spec k hc.2 (by omega)) (by simp only [expr, after_append]; rfl)
      | bool _ | unit => trivial
  | @op2 o a b ha hb iha ihb =>
    -- The two operands, then the ALU operation.
    simp only [expr, At.append, At] at hc
    obtain ⟨⟨hca, hcb⟩, hop, -⟩ := hc
    rw [after_append] at hop
    simp only [exprDepth] at hd
    refine (iha hca (by omega)).andThen fun va => ?_
    refine (ihb hcb (by simp; omega)).andThen fun vb => ?_
    cases hr : o.eval va vb with
    | ok c =>
      have hs := spec_alu (st := st) (ram := ram) (a := word va) (b := word vb) hop
        (by cases o <;> rfl) (by omega)
      rw [alu_word hr] at hs
      refine Does.ok hs ?_
      simp only [expr, after_append, after_cons, after_nil]
    | trap => exact absurd hr (by cases o <;> cases va <;> cases vb <;> simp [Op2.eval])
    | wrong => trivial
  | @ite c t e τ hc' ht he ihc iht ihe =>
    -- The condition, the `jz` of `cond`, and one branch. The `then` branch ends with a `jmp`.
    simp only [expr, At.append] at hc
    obtain ⟨hcc, hcond⟩ := hc
    obtain ⟨hjz, hct, hjmp, hce⟩ := At.cond hcond
    obtain ⟨a1, a2, a3⟩ := cond_addr (pc := after pc (expr v c)) (expr v t) (expr v e)
    simp only [exprDepth] at hd
    simp only [expr, after_append]
    refine (ihc hcc (by omega)).andThen fun vc => ?_
    cases vc with
    | bool b =>
      have hs := spec_branch (st := st) (ram := ram) (b := b) hjz (by omega)
      cases b with
      | true =>
        simp only [↓reduceIte] at hs ⊢
        refine Does.pre hs rfl ?_
        rw [← Res.bind_ok (Expr.eval Γ σ t)]
        refine (iht hct (by omega)).andThen fun vt => ?_
        refine Does.ok (spec_jmp hjmp (by have := one_le_exprDepth t; simp; omega)) ?_
        rw [a2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hs ⊢
        rw [a1] at hs
        refine Does.pre hs rfl ?_
        have h := ihe (st := st) hce (by omega)
        rwa [a3] at h
    | u16 _ | unit => trivial

end Compile
