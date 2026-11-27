import Lang

/-! The typing rules, a type checker, and the proof of type safety.

The proofs use one predicate, `Res.Safe p r`: the result `r` is a trap, or a value that satisfies
`p`. Its bind lemma `Res.Safe.bind` lets a proof step through a `do` block, one bind at a time. The
lemma `eval_safe` proves `Safe` for an expression, and `step_safe` proves it for a step. The seven
theorems at the end follow from these two lemmas and from the soundness of the checker. -/

namespace Lang
open Isa (Word)

def Op1.sig : Op1 → Ty × Ty
  | .not => (.bool, .bool) | .shl _ | .shr _ => (.u16, .u16)

def Op2.sig : Op2 → Ty × Ty × Ty
  | .eq | .lt => (.u16, .u16, .bool)
  | _ => (.u16, .u16, .u16)

/-- `HasType Γ e τ`: the expression `e` has the type `τ`. A scalar is a variable with one word. -/
inductive HasType (Γ : Ctx) : Expr → Ty → Prop where
  | lit {v} : HasType Γ (.lit v) v.ty
  | var {x τ} : Γ x = some (τ, 1) → HasType Γ (.var x) τ
  | idx {x i τ n} : Γ x = some (τ, n) → HasType Γ i .u16 → HasType Γ (.idx x i) τ
  | op1 {o e} : HasType Γ e o.sig.1 → HasType Γ (.op1 o e) o.sig.2
  | op2 {o e₁ e₂} : HasType Γ e₁ o.sig.1 → HasType Γ e₂ o.sig.2.1 →
      HasType Γ (.op2 o e₁ e₂) o.sig.2.2
  | ite {c t e τ} : HasType Γ c .bool → HasType Γ t τ → HasType Γ e τ → HasType Γ (.ite c t e) τ

/-- `StmtOk Γ F s`: the statement `s` is well typed, and it calls only functions of the list `F`. -/
inductive StmtOk (Γ : Ctx) (F : List Fn) : Stmt → Prop where
  | skip : StmtOk Γ F .skip
  | set {x e τ} : Γ x = some (τ, 1) → HasType Γ e τ → StmtOk Γ F (.set x e)
  | setIdx {x i e τ n} : Γ x = some (τ, n) → HasType Γ i .u16 → HasType Γ e τ →
      StmtOk Γ F (.setIdx x i e)
  | seq {s₁ s₂} : StmtOk Γ F s₁ → StmtOk Γ F s₂ → StmtOk Γ F (.seq s₁ s₂)
  | ite {c t e} : HasType Γ c .bool → StmtOk Γ F t → StmtOk Γ F e → StmtOk Γ F (.ite c t e)
  | while {c s} : HasType Γ c .bool → StmtOk Γ F s → StmtOk Γ F (.while c s)
  | call {x f args fn} : F.find? (·.name == f) = some fn → Γ x = some (fn.ret, 1) →
      args.length = fn.params.length →
      (∀ pe ∈ fn.params.zip args, ∃ τ, Γ pe.1 = some (τ, 1) ∧ HasType Γ pe.2 τ) →
      StmtOk Γ F (.call x f args)
  | input {x} : Γ x = some (.u16, 1) → StmtOk Γ F (.input x)

/-- A program is well typed. The body of the function at index `i` calls only the first `i`
functions. Thus no function calls itself, directly or through other functions. -/
structure ProgOk (P : Program) : Prop where
  fns : ∀ i fn, P.fns[i]? = some fn →
    StmtOk P.ctx (P.fns.take i) fn.body ∧ HasType P.ctx fn.result fn.ret
  main : StmtOk P.ctx P.fns P.main

/-- The store is well typed: each word of each variable holds a value of the variable's type. -/
def StoreOk (Γ : Ctx) (σ : Store) : Prop :=
  ∀ x τ n i, Γ x = some (τ, n) → i < n → (σ x i).ty = τ

/-- `ListOk P m k`: the work list `k` is well typed. The statements before the first `ret` item call
only the first `m` functions. A `ret` item returns to a caller at a larger level `m'`. -/
inductive ListOk (P : Program) : Nat → List Item → Prop where
  | nil {m} : m ≤ P.fns.length → ListOk P m []
  | run {m s k} : StmtOk P.ctx (P.fns.take m) s → ListOk P m k → ListOk P m (.run s :: k)
  | ret {m m' x e τ k} : m < m' → P.ctx x = some (τ, 1) → HasType P.ctx e τ → ListOk P m' k →
      ListOk P m (.ret x e :: k)

def Ok (P : Program) (c : Config) : Prop := (∃ m, ListOk P m c.1) ∧ StoreOk P.ctx c.2

/-- The number of calls that did not return yet. -/
def rets : List Item → Nat
  | [] => 0
  | .run _ :: k => rets k
  | .ret _ _ :: k => rets k + 1

/-! ## The checker

The checker takes the expected type of each expression from its context. This type is the type of
the variable that receives the value, `bool` for a condition, or `u16` for an index. Thus the
checker only checks types, and it does not infer them. Each case of the checker tests the premises
of one typing rule. -/

/-- `e.check Γ τ`: the expression `e` has the type `τ`. -/
def Expr.check (Γ : Ctx) : Expr → Ty → Bool
  | .lit v, τ => v.ty == τ
  | .var x, τ => Γ x == some (τ, 1)
  | .idx x i, τ => (Γ x).any (·.1 == τ) && i.check Γ .u16
  | .op1 o e, τ => o.sig.2 == τ && e.check Γ o.sig.1
  | .op2 o e₁ e₂, τ => o.sig.2.2 == τ && e₁.check Γ o.sig.1 && e₂.check Γ o.sig.2.1
  | .ite c t e, τ => c.check Γ .bool && t.check Γ τ && e.check Γ τ

/-- `checkSet Γ x e`: the assignment of `e` to the scalar `x` is well typed. The checker uses it for
the statement `x = e` and for each parameter of a call. -/
def checkSet (Γ : Ctx) (x : Name) (e : Expr) : Bool :=
  (Γ x).any fun (τ, n) => n == 1 && e.check Γ τ

/-- `s.check Γ F`: the statement `s` is well typed, and it calls only functions of `F`. -/
def Stmt.check (Γ : Ctx) (F : List Fn) : Stmt → Bool
  | .skip => true
  | .set x e => checkSet Γ x e
  | .setIdx x i e => (Γ x).any fun (τ, _) => i.check Γ .u16 && e.check Γ τ
  | .seq s₁ s₂ => s₁.check Γ F && s₂.check Γ F
  | .ite c t e => c.check Γ .bool && t.check Γ F && e.check Γ F
  | .while c s => c.check Γ .bool && s.check Γ F
  | .call x f args => (F.find? (·.name == f)).any fun fn =>
    Γ x == some (fn.ret, 1) && args.length == fn.params.length &&
      (fn.params.zip args).all fun pe => checkSet Γ pe.1 pe.2
  | .input x => Γ x == some (.u16, 1)

/-- The program is well typed. The body of the function at index `i` can call only the first `i`
functions. `main` can call all functions. -/
def Program.check (P : Program) : Bool :=
  P.fns.zipIdx.all (fun (fn, i) =>
    fn.body.check P.ctx (P.fns.take i) && fn.result.check P.ctx fn.ret) &&
  P.main.check P.ctx P.fns

/-! ## Safe results -/

/-- `r.Safe p`: the result `r` is a trap, or a value that satisfies `p`. Thus `r` is not `wrong`. -/
def Res.Safe {α : Type} (p : α → Prop) : Res α → Prop
  | .ok a => p a
  | .trap => True
  | .wrong => False

/-- If `r` is safe, and `f` gives a safe result for each value that satisfies `p`, then `r >>= f` is
safe. The proof is a case split on the three constructors of `r`. -/
theorem Res.Safe.bind {α β : Type} {p : α → Prop} {q : β → Prop} {r : Res α} {f : α → Res β}
    (hr : r.Safe p) (hf : ∀ a, p a → (f a).Safe q) : (r >>= f).Safe q := by
  cases r with
  | ok a => exact hf a hr
  | trap => trivial
  | wrong => exact hr.elim

/-- A safe result is not `wrong`, because `Safe p .wrong` is `False`. -/
theorem Res.Safe.ne_wrong {α : Type} {p : α → Prop} {r : Res α} (h : r.Safe p) : r ≠ .wrong := by
  rintro rfl
  exact h

/-- The value of a safe result satisfies `p`, because `Safe p (.ok a)` is `p a`. -/
theorem Res.Safe.of_ok {α : Type} {p : α → Prop} {r : Res α} {a : α} (h : r.Safe p)
    (hr : r = .ok a) : p a := by
  subst hr
  exact h

/-! ## Lemmas -/

/-- A value of the type `u16` is a word. The other two constructors have other types. -/
theorem Val.u16_of_ty {v : Val} (h : v.ty = .u16) : ∃ w, v = .u16 w := by
  cases v with
  | u16 w => exact ⟨w, rfl⟩
  | bool => cases h
  | unit => cases h

/-- A value of the type `bool` is a Boolean. The other two constructors have other types. -/
theorem Val.bool_of_ty {v : Val} (h : v.ty = .bool) : ∃ b, v = .bool b := by
  cases v with
  | bool b => exact ⟨b, rfl⟩
  | u16 => cases h
  | unit => cases h

/-- A unary operation gives a value of its result type if the operand has its operand type. The type
of the operand fixes its constructor, and the operation is defined for that constructor. -/
theorem Op1.eval_safe {o : Op1} {v : Val} (h : v.ty = o.sig.1) :
    (o.eval v).Safe (·.ty = o.sig.2) := by
  cases o with
  | not =>
    obtain ⟨b, rfl⟩ := Val.bool_of_ty h
    rfl
  | shl _ | shr _ =>
    obtain ⟨w, rfl⟩ := Val.u16_of_ty h
    rfl

/-- A binary operation gives a value of its result type if the operands have its operand types. Each
binary operation takes two words, thus the two operands are words. -/
theorem Op2.eval_safe {o : Op2} {a b : Val} (ha : a.ty = o.sig.1) (hb : b.ty = o.sig.2.1) :
    (o.eval a b).Safe (·.ty = o.sig.2.2) := by
  have h₁ : o.sig.1 = .u16 := by cases o <;> rfl
  have h₂ : o.sig.2.1 = .u16 := by cases o <;> rfl
  obtain ⟨x, rfl⟩ := Val.u16_of_ty (ha.trans h₁)
  obtain ⟨y, rfl⟩ := Val.u16_of_ty (hb.trans h₂)
  cases o <;> rfl

/-- A write of a value of type `τ` to a variable of type `τ` keeps the store well typed. The write
changes only one word, and that word gets a value of the right type. The index `i` can be out of
bounds, because `StoreOk` constrains no word outside its variable. -/
theorem StoreOk.set {Γ : Ctx} {σ : Store} {x : Name} {τ : Ty} {n i : Nat} {v : Val}
    (hσ : StoreOk Γ σ) (hx : Γ x = some (τ, n)) (hv : v.ty = τ) : StoreOk Γ (σ.set x i v) := by
  intro y τ' n' j hy hj
  unfold Store.set
  split
  next h =>
    rw [h.1, hx] at hy
    cases hy
    exact hv
  next => exact hσ y τ' n' j hy hj

/-- If `find?` finds `a` in the prefix `l.take m`, then it finds `a` in `l` too, and `a` has an
index `j < m` in `l`. `find?` on `l` returns the same result, because `l` starts with the prefix. -/
theorem find?_take {α : Type} {p : α → Bool} {l : List α} {m : Nat} {a : α}
    (h : (l.take m).find? p = some a) : l.find? p = some a ∧ ∃ j < m, l[j]? = some a := by
  constructor
  · rw [← List.take_append_drop m l, List.find?_append, h]
    rfl
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_of_find?_eq_some h)
    rw [List.getElem?_take] at hj
    split at hj
    next hjm => exact ⟨j, hjm, hj⟩
    next => cases hj

/-- The items that assign the arguments of a call to its parameters keep a work list well typed at
its level. The proof is an induction on the list of parameter-argument pairs. -/
theorem ListOk.args {P : Program} {m : Nat} {k : List Item} {ps : List (Name × Expr)}
    (h : ∀ pe ∈ ps, ∃ τ, P.ctx pe.1 = some (τ, 1) ∧ HasType P.ctx pe.2 τ) (hk : ListOk P m k) :
    ListOk P m (ps.map (fun pe => .run (.set pe.1 pe.2)) ++ k) := by
  induction ps with
  | nil => exact hk
  | cons pe ps ih =>
    obtain ⟨τ, hx, he⟩ := h pe List.mem_cons_self
    exact .run (.set hx he) (ih fun q hq => h q (List.mem_cons_of_mem pe hq))

/-- A work list at level `m` has at most `P.fns.length - m` open calls. Each `ret` item increases
the level by at least one, and the level at the end of the list is at most `P.fns.length`. The proof
is an induction on `ListOk`. -/
theorem ListOk.rets_le {P : Program} {m : Nat} {k : List Item} (h : ListOk P m k) :
    m + rets k ≤ P.fns.length := by
  induction h with
  | nil hm => exact hm
  | run _ _ ih => exact ih
  | ret hm _ _ _ ih =>
    simp only [rets]
    omega

/-- If the checker accepts `e` with the type `τ`, then `HasType Γ e τ`. The proof is an induction on
`e`. Each case extracts the conditions of the checker and applies the typing rule to them. -/
theorem Expr.check_sound {Γ : Ctx} {e : Expr} {τ : Ty} (h : e.check Γ τ = true) :
    HasType Γ e τ := by
  induction e generalizing τ with
  | lit v =>
    simp only [Expr.check, beq_iff_eq] at h
    subst h
    exact .lit
  | var x =>
    simp only [Expr.check, beq_iff_eq] at h
    exact .var h
  | idx x i ih =>
    simp only [Expr.check, Bool.and_eq_true, Option.any_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨τ, n⟩, hx, rfl⟩, hi⟩ := h
    exact .idx hx (ih hi)
  | op1 o e ih =>
    simp only [Expr.check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, he⟩ := h
    exact .op1 (ih he)
  | op2 o e₁ e₂ ih₁ ih₂ =>
    simp only [Expr.check, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, h₁⟩, h₂⟩ := h
    exact .op2 (ih₁ h₁) (ih₂ h₂)
  | ite c t e ihc iht ihe =>
    simp only [Expr.check, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    exact .ite (ihc hc) (iht ht) (ihe he)

/-- If `checkSet` accepts the assignment of `e` to `x`, then `x` is a scalar and `e` has its type.
The proof unfolds `checkSet` and uses `Expr.check_sound`. -/
theorem checkSet_sound {Γ : Ctx} {x : Name} {e : Expr} (h : checkSet Γ x e = true) :
    ∃ τ, Γ x = some (τ, 1) ∧ HasType Γ e τ := by
  simp only [checkSet, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨τ, n⟩, hx, rfl, he⟩ := h
  exact ⟨τ, hx, Expr.check_sound he⟩

/-- If the checker accepts `s`, then `StmtOk Γ F s`. The proof is an induction on `s`, as for an
expression. -/
theorem Stmt.check_sound {Γ : Ctx} {F : List Fn} {s : Stmt} (h : s.check Γ F = true) :
    StmtOk Γ F s := by
  induction s with
  | skip => exact .skip
  | set x e =>
    obtain ⟨τ, hx, he⟩ := checkSet_sound h
    exact .set hx he
  | setIdx x i e =>
    simp only [Stmt.check, Option.any_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨τ, n⟩, hx, hi, he⟩ := h
    exact .setIdx hx (Expr.check_sound hi) (Expr.check_sound he)
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [Stmt.check, Bool.and_eq_true] at h
    exact .seq (ih₁ h.1) (ih₂ h.2)
  | ite c t e iht ihe =>
    simp only [Stmt.check, Bool.and_eq_true] at h
    obtain ⟨⟨hc, ht⟩, he⟩ := h
    exact .ite (Expr.check_sound hc) (iht ht) (ihe he)
  | «while» c s ih =>
    simp only [Stmt.check, Bool.and_eq_true] at h
    exact .while (Expr.check_sound h.1) (ih h.2)
  | call x f args =>
    simp only [Stmt.check, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨fn, hf, ⟨hx, hlen⟩, hargs⟩ := h
    exact .call hf hx hlen fun pe hpe => checkSet_sound (hargs pe hpe)
  | input x =>
    simp only [Stmt.check, beq_iff_eq] at h
    exact .input h

/-- A well-typed expression in a well-typed store gives a safe result of its type. The proof is an
induction on the typing derivation, and `Safe.bind` steps through the `do` block of `Expr.eval`.
`StoreOk` gives the type of each value that the expression reads from the store. Lean unfolds
`Expr.eval` to its `do` block when it applies `Safe.bind`. -/
theorem eval_safe {Γ : Ctx} {σ : Store} (hσ : StoreOk Γ σ) {e : Expr} {τ : Ty}
    (h : HasType Γ e τ) : (e.eval Γ σ).Safe (·.ty = τ) := by
  induction h with
  | lit => rfl
  | var hx => exact hσ _ _ _ 0 hx Nat.one_pos
  | idx hx _ ih =>
    refine ih.bind fun v hv => ?_
    obtain ⟨w, rfl⟩ := Val.u16_of_ty hv
    simp only [hx]
    split
    next hw => exact hσ _ _ _ _ hx hw
    next => trivial
  | op1 _ ih => exact ih.bind fun _ hv => Op1.eval_safe hv
  | op2 _ _ ih₁ ih₂ => exact ih₁.bind fun _ ha => ih₂.bind fun _ hb => Op2.eval_safe ha hb
  | ite _ _ _ ihc iht ihe =>
    refine ihc.bind fun v hv => ?_
    obtain ⟨b, rfl⟩ := Val.bool_of_ty hv
    cases b with
    | false => exact ihe
    | true => exact iht

/-- A step of a well-typed configuration gives a safe result, and the new configuration is well
typed. The proof is a case split on the first work list item, and `Safe.bind` steps through the `do`
block of `step` for that item. A call pushes its items at the level `j` of its function, and its
`ret` item returns to the level `m` of the caller. -/
theorem step_safe {P : Program} (hP : ProgOk P) (inp : Word) {c : Config} (hc : Ok P c) :
    (step P inp c).Safe (Ok P) := by
  obtain ⟨k, σ⟩ := c
  obtain ⟨⟨m, hk⟩, hσ⟩ := hc
  cases hk with
  | nil hm => exact ⟨⟨m, .nil hm⟩, hσ⟩
  | ret _ hx he hk => exact (eval_safe hσ he).bind fun _ hv => ⟨⟨_, hk⟩, hσ.set hx hv⟩
  | run hs hk =>
    cases hs with
    | skip => exact ⟨⟨m, hk⟩, hσ⟩
    | set hx he => exact (eval_safe hσ he).bind fun _ hv => ⟨⟨m, hk⟩, hσ.set hx hv⟩
    | setIdx hx hi he =>
      refine (eval_safe hσ hi).bind fun v hv => ?_
      obtain ⟨w, rfl⟩ := Val.u16_of_ty hv
      simp only [hx]
      split
      next => exact (eval_safe hσ he).bind fun _ hv => ⟨⟨m, hk⟩, hσ.set hx hv⟩
      next => trivial
    | seq h₁ h₂ => exact ⟨⟨m, .run h₁ (.run h₂ hk)⟩, hσ⟩
    | ite hc ht he =>
      refine (eval_safe hσ hc).bind fun v hv => ?_
      obtain ⟨b, rfl⟩ := Val.bool_of_ty hv
      cases b with
      | false => exact ⟨⟨m, .run he hk⟩, hσ⟩
      | true => exact ⟨⟨m, .run ht hk⟩, hσ⟩
    | «while» hc hs =>
      refine (eval_safe hσ hc).bind fun v hv => ?_
      obtain ⟨b, rfl⟩ := Val.bool_of_ty hv
      cases b with
      | false => exact ⟨⟨m, hk⟩, hσ⟩
      | true => exact ⟨⟨m, .run hs (.run (.while hc hs) hk)⟩, hσ⟩
    | call hf hx hlen hargs =>
      obtain ⟨hfind, j, hj, hfj⟩ := find?_take hf
      have ⟨hbody, hres⟩ := hP.fns j _ hfj
      simp only [step, hfind, hlen]
      exact ⟨⟨j, ListOk.args hargs (.run hbody (.ret hj hx hres hk))⟩, hσ⟩
    | input hx => exact ⟨⟨m, hk⟩, hσ.set hx rfl⟩

/-! ## The theorems -/

/-- A well-typed expression in a well-typed store gives a trap or a value of its type. This is
`eval_safe`, stated with the three constructors of the result. -/
theorem eval_ok {Γ : Ctx} {σ : Store} {e : Expr} {τ : Ty} (hσ : StoreOk Γ σ)
    (h : HasType Γ e τ) : e.eval Γ σ = .trap ∨ ∃ v, e.eval Γ σ = .ok v ∧ v.ty = τ :=
  match e.eval Γ σ, eval_safe hσ h with
  | .ok v, hv => .inr ⟨v, rfl, hv⟩
  | .trap, _ => .inl rfl
  | .wrong, hw => hw.elim

/-- Progress: a step of a well-typed configuration is not a type error. This is the first half
of `step_safe`. -/
theorem progress {P : Program} {inp : Word} {c : Config} (hP : ProgOk P) (hc : Ok P c) :
    step P inp c ≠ .wrong :=
  (step_safe hP inp hc).ne_wrong

/-- Preservation: a step of a well-typed configuration gives a well-typed configuration. This is
the second half of `step_safe`. -/
theorem preservation {P : Program} {inp : Word} {c c' : Config} (hP : ProgOk P) (hc : Ok P c)
    (h : step P inp c = .ok c') : Ok P c' :=
  (step_safe hP inp hc).of_ok h

/-- The initial configuration of a well-typed program is well typed. The work list holds only
`main`, at the level of all functions. Each word of each variable holds the initial value of its
type. -/
theorem init_ok {P : Program} (hP : ProgOk P) : Ok P P.init := by
  refine ⟨⟨P.fns.length, .run ?_ (.nil (Nat.le_refl _))⟩, ?_⟩
  · rw [List.take_length]
    exact hP.main
  · intro x τ n i hx _
    simp only [Program.init, hx]
    cases τ <;> rfl

/-- Type safety: a well-typed program never reaches a type error, for each number of steps and each
sequence of input words. Each reachable configuration is well typed. The proof is an induction on
the number of steps, with `init_ok` for the base case and `step_safe` for each step. -/
theorem run_ok {P : Program} (inp : Nat → Word) (n : Nat) (hP : ProgOk P) :
    run P inp n ≠ .wrong ∧ ∀ c, run P inp n = .ok c → Ok P c := by
  have h : (run P inp n).Safe (Ok P) := by
    induction n with
    | zero => exact init_ok hP
    | succ n ih => exact ih.bind fun _ hc => step_safe hP (inp n) hc
  exact ⟨h.ne_wrong, fun _ => h.of_ok⟩

/-- The call depth: a well-typed work list has at most one open call for each function. This
follows from `ListOk.rets_le`. -/
theorem depth {P : Program} {c : Config} (h : Ok P c) : rets c.1 ≤ P.fns.length := by
  obtain ⟨⟨m, hk⟩, _⟩ := h
  have := hk.rets_le
  omega

/-- If the checker accepts a program, then the program is well typed. The checker checks each
function against its prefix of the function list, and `main` against all functions. -/
theorem check_sound {P : Program} (h : P.check = true) : ProgOk P := by
  simp only [Program.check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hfns, hmain⟩ := h
  refine ⟨fun i fn hi => ?_, Stmt.check_sound hmain⟩
  have hfn := hfns (fn, i) (List.mem_zipIdx_iff_getElem?.mpr hi)
  exact ⟨Stmt.check_sound hfn.1, Expr.check_sound hfn.2⟩

end Lang
