import Compile
import Compile.Run

/-! # Compiled expressions

This file proves that compiled expression code computes the value of each expression.

* `Does rom m t Q r`: from state `t`, the machine implements source result `r`. Its composition
  lemma `Does.bind` mirrors a source `do` block: each bind maps to a code sequence.
* `Layout` and `Holds`: RAM holds the store, with one data word per variable word.
* Code blocks: constants, `cond` jumps, bounds tests, and shifts.
* `expr_does`: compiled expression code implements `Expr.eval`. -/

namespace Compile
open Isa Isa.Ports Lang

/-! ## Source results on the machine -/

/-- `Does rom m t Q r`: from `t`, the machine implements source result `r`. For a value `a`, a
run of at least `m` instructions reaches a state `t'` satisfying `Q a t'`. For a trap, a run that
preserves RAM reaches a halt loop. For `wrong`, the statement is `True` because a well-typed
program never produces `wrong`. `Res.Safe` in `Lang/Typing.lean` has the same form. -/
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

/-- Prepend a run to `Does`: if a run from `t` preserves RAM and reaches `t₁`, `Does` from `t₁`
implies `Does` from `t`. `Spec.seq` joins the two runs. -/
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

/-- Composition lemma for `Does`: a source `do` block maps to sequential code. If the machine
implements `r` from `t` and implements `f a` from every state satisfying `Q a`, it implements
`r >>= f` from `t`. Every state satisfying `Q a` must have the same RAM as `t`. The proof splits
on the three constructors of `r`. A trap in `r` traps `r >>= f`. -/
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

/-- Apply `Does.bind` after compiled expression code. The expression code ends at `p` with the
result word on top of the stack and leaves RAM unchanged. -/
theorem Does.andThen {pc p : PAddr} {st : List Word} {ram : DAddr → Word} {Q : β → State → Prop}
    {r : Res Val} {f : Val → Res β}
    (h : Does rom 0 ⟨pc, st, ram⟩ (fun a t' => t' = ⟨p, word a :: st, ram⟩) r)
    (hf : ∀ a, Does rom m ⟨p, word a :: st, ram⟩ Q (f a)) : Does rom m ⟨pc, st, ram⟩ Q (r >>= f) :=
  h.bind fun a _ h' => by subst h'; exact ⟨rfl, hf a⟩

end Does

/-! ## The store in RAM -/

/-- Data address of word `i` in variable `x`. `v x` gives the place of `x`: its base address and
word count. -/
def adr (v : Name → Place) (x : Name) (i : Nat) : DAddr := .ofNat 16 ((v x).1 + i)

/-- Layout `v` agrees with typing context `Γ`. Each variable in `Γ` has its declared word count.
All variable words lie below input address `0x403`, and distinct words have distinct addresses. -/
structure Layout (Γ : Ctx) (v : Name → Place) : Prop where
  size : ∀ {x τ n}, Γ x = some (τ, n) → (v x).2 = n
  below : ∀ {x τ n}, Γ x = some (τ, n) → (v x).1 + n ≤ 0x403
  disjoint : ∀ {x y τ τ' n n' i j}, Γ x = some (τ, n) → Γ y = some (τ', n') → i < n → j < n' →
    (v x).1 + i = (v y).1 + j → x = y ∧ i = j

/-- `Holds Γ v σ ram`: `ram` stores every word of each variable in `Γ` at its assigned address as
a machine word. Reading a variable returns the machine word for its value by definition. The
input word is not a variable word (`Layout.below`), so `Holds` leaves it unconstrained. -/
def Holds (Γ : Ctx) (v : Name → Place) (σ : Store) (ram : DAddr → Word) : Prop :=
  ∀ x τ n i, Γ x = some (τ, n) → i < n → ram (adr v x i) = word (σ x i)

section Store
variable {Γ : Ctx} {v : Name → Place} {σ : Store} {ram : DAddr → Word} {x : Name} {τ : Ty}
  {n i : Nat}

/-- As a natural number, a variable word address equals the base address plus the index. The sum
is below `0x403`, so converting it to a 16-bit word does not overflow. -/
theorem adr_toNat (hL : Layout Γ v) (hx : Γ x = some (τ, n)) (hi : i < n) :
    (adr v x i).toNat = (v x).1 + i := by
  have := hL.below hx
  simp only [adr, BitVec.toNat_ofNat]
  omega

/-- Writing word `i` of variable `x` preserves `Holds` for the updated store. The target word
gets the new value. Every other word has a distinct address (`Layout.disjoint`), so the write
leaves it unchanged. -/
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

/-- `Holds` ignores the input word: any RAM equal everywhere except `inAddr` still holds the
store. Every variable address lies below `0x403`. -/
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

/-- `swa` with the address of scalar `x` writes word 0 of `x`. The address uses 12 bits in the
instruction and 16 bits in RAM, and stays below 4096. -/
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

/-- Branch behavior of `jz` for an `if` on the machine word of Boolean `b`. For `true` (word 1),
execution falls through to the next instruction. For `false` (word 0), it jumps to `pc + o`. -/
theorem spec_branch {o : PAddr} {b : Bool} (h : decode (rom pc) = .jz o) (hd : st.length ≤ 255) :
    Spec rom 1 ⟨pc, word (.bool b) :: st, ram⟩ ⟨if b then pc + 1 else pc + o, st, ram⟩ := by
  have := spec_jz (ram := ram) (b := word (.bool b)) h hd
  cases b <;> exact this

/-- `pushConst k` pushes `k` onto the stack. A constant below 32768 compiles to one `push`. A
larger constant pushes its bitwise complement and executes `not`. In each case, a `BitVec`
identity yields `k`, and `bv_omega` proves it. -/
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

/-- Layout of `cond t e` at `pc`: `jz` at `pc`, code `t` next, a `jmp` after `t`, and code `e`
after `jmp`. -/
theorem At.cond {t e : List Instr} (h : At rom (Compile.cond t e) pc) :
    decode (rom pc) = .jz (.ofNat 12 (t.length + 2)) ∧ At rom t (pc + 1) ∧
    decode (rom (after (pc + 1) t)) = .jmp (.ofNat 12 (e.length + 1)) ∧
    At rom e (after (pc + 1) t + 1) := by
  simp only [Compile.cond, Asm.ifNonzero, List.cons_append, At, At.append, List.length_append,
    List.length_cons, List.length_nil, after_append, after_cons, after_nil] at h
  exact ⟨h.1, h.2.1.1, h.2.1.2.1, h.2.2⟩

/-- Jump targets for `cond t e`. `jz` jumps to the start of `e`, and `jmp` jumps to the end. The
end of `e` is also the end of `cond t e`. Each equation reduces to addition modulo 4096, which
`bv_omega` proves. -/
theorem cond_addr (t e : List Instr) :
    pc + .ofNat 12 (t.length + 2) = after (pc + 1) t + 1 ∧
    after (pc + 1) t + .ofNat 12 (e.length + 1) = after pc (Compile.cond t e) ∧
    after (after (pc + 1) t + 1) e = after pc (Compile.cond t e) := by
  simp only [after, Compile.cond, Asm.ifNonzero, List.cons_append, List.length_append,
    List.length_cons, List.length_nil]
  refine ⟨?_, ?_, ?_⟩ <;> bv_omega

/-- Bounds test for place `p` at index `w`. If `w < p.2`, the code replaces `w` with the RAM
address of element `w` in `p`. Otherwise, it enters its own halt loop.

The proof follows the instructions: `dup`, a size push, and `ltu` compute the Boolean word
for `w < p.2`. The `jz` in `cond` selects either the empty `then` branch or the halt loop. After
the empty `then` branch, `jmp` skips the halt loop and the code adds the base address. -/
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
  -- The `jz` branch of `cond`.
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

/-- Applying the compiled ALU operation to the machine words of two values produces the machine
word of the result. The proof splits on the operator and both value constructors. -/
theorem alu_word {o : Op2} {a b c : Val} (h : o.eval a b = .ok c) :
    (alu o).eval (word a) (word b) = word c := by
  cases o <;> cases a <;> cases b <;> cases h <;> simp [Compile.alu, AluOp.eval, word]

/-- Binding with `ok` returns the same result (the right identity law). The proof splits on the
three constructors of the result. -/
theorem Res.bind_ok {α : Type} (r : Res α) : (r >>= fun a => .ok a) = r := by
  cases r <;> rfl

/-- Every compiled expression pushes at least one word. -/
theorem one_le_exprDepth (e : Expr) : 1 ≤ exprDepth e := by
  induction e <;> simp only [exprDepth] <;> omega

/-- Correctness of compiled expressions. Assume the code for `e` sits at `pc` and `Holds` connects
RAM to the store. Also assume the stack has room for `exprDepth e` more words. Then the machine
implements `e.eval Γ σ`. For a value, execution finishes after the code with the result word on
top of the stack. For a trap, execution enters a halt loop. RAM stays unchanged, and the
instruction count does not depend on the input stream.

The proof uses induction on the typing derivation. Each case mirrors the `do` block of `Expr.eval`
with `Does.bind`: each source bind maps to a code sequence. The typing derivation provides the
place of each variable that the expression reads. -/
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
    -- The index, the bounds test, then `lw`.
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
    -- The condition, the `jz` branch of `cond`, and one branch. The `then` branch ends with `jmp`.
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
