import Lang.Display

/-! # Execution with the display, and the specification predicate `Ends`

* `exec`: steps of the semantics, and the display samples the pins after each step. Its key lemma
  is `exec_add`: a run of `m + n` steps is a run of `m` steps followed by a run of `n` steps.
* `Ends P l Q σ d`: from the store `σ` and the display `d`, the work list `l` runs to completion,
  and `Q` holds for the final store and display. This is a total-correctness Hoare triple whose
  precondition fixes the initial state.
* One proof rule for each statement form that the library uses: `Ends.set`, `Ends.seq`,
  `Ends.ite`, `Ends.while`, and `Ends.call` with `Ends.ret` for the return of a call. `Ends.count`
  is `Ends.while` for a loop with a known iteration count.
* Three rules for the work list: `Ends.nil` for the empty list, `Ends.cons` for a statement before
  other items, and `Ends.mono` to weaken the postcondition. `Ends.step` is the single-step rule
  under the statement rules.
* `Frame W σ σ'`: only the variables of `W` change.

The display clocks in a bit only at a rising edge of `sck`. Thus `see` is idempotent: a second
sample of the same pins does not change the display (`see_see`). `Ends` requires a display that
has sampled the pins of the store, as it has after each step of a run. Then a step that does not
change the store does not change the display, and the rules for `seq`, `if`, `while`, and `call`
do not mention the display. -/

namespace Lang
open Isa (Word)

/-! ## Runs with the display -/

/-- The left-identity law of bind for `Res`. With it, `simp` reduces the `do` block of
`Expr.eval` on concrete values. -/
@[simp] theorem Res.ok_bind {α β : Type} (a : α) (f : α → Res β) : (Res.ok a >>= f) = f a := rfl

/-- `n` steps from the configuration `c`. The display `d` samples the pins after each step, and
step `i` gets the input word `inp i`. -/
def exec (P : Program) (inp : Nat → Word) : Nat → Config × Display → Res (Config × Display)
  | 0, s => .ok s
  | n + 1, (c, d) => do
    let c' ← step P (inp 0) c
    exec P (fun i => inp (i + 1)) n (c', d.see (pins c'.2))

/-- Additivity of `exec`: `m + n` steps are `m` steps, then `n` steps with the input words after
the first `m`. The proof is by induction on `m`, with a case split on the first step. Each case
gives the same result on both sides. -/
theorem exec_add (P : Program) (inp : Nat → Word) (m n : Nat) (s : Config × Display) :
    exec P inp (m + n) s = exec P inp m s >>= exec P (fun i => inp (i + m)) n := by
  induction m generalizing inp s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    obtain ⟨c, d⟩ := s
    rw [Nat.add_right_comm]
    show (step P (inp 0) c >>= _) = (step P (inp 0) c >>= _) >>= _
    cases step P (inp 0) c with
    | ok c' => exact ih _ _
    | trap => rfl
    | wrong => rfl

/-- `read` does not change the clock level of the display. -/
theorem read_sck (d : Display) (dc : Bool) (b : Nat) : (d.read dc b).sck = d.sck := by
  unfold Display.read
  split
  · rfl
  · split <;> rfl

/-- After `see`, the clock level of the display is the level of the pin. -/
theorem see_sck (d : Display) (p : Pins) : (d.see p).sck = p.sck := by
  unfold Display.see
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at h
    dsimp only
    split
    · rw [read_sck, h.1]
    · exact h.1.symm
  · rfl

/-- `see` is idempotent: a second sample of the same pins does not change the display. After the
first sample, the clock level of the display is the level of the pin (`see_sck`), thus the second
sample sees no rising edge. -/
theorem see_see (d : Display) (p : Pins) : (d.see p).see p = d.see p := by
  generalize he : d.see p = e
  have h := see_sck d p
  rw [he] at h
  unfold Display.see
  rw [h, Bool.and_not_self, ← h]
  rfl

/-- If the `sck` pin is low and the clock level of the display is low, `see` does not change the
display. -/
theorem see_low {d : Display} {p : Pins} (hd : d.sck = false) (hp : p.sck = false) :
    d.see p = d := by
  unfold Display.see
  simp only [hp, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [← hd]

/-- A run preserves the property that the display has sampled the pins of the store. After each
step, the display samples the pins of the new store (`see_see`). The proof is by induction on the
number of steps. -/
theorem exec_seen {P : Program} {inp : Nat → Word} {n : Nat} {c c' : Config} {d d' : Display}
    (hd : d.see (pins c.2) = d) (h : exec P inp n (c, d) = .ok (c', d')) :
    d'.see (pins c'.2) = d' := by
  induction n generalizing inp c d with
  | zero => cases h; exact hd
  | succ n ih =>
    revert h
    show (step P (inp 0) c >>= _) = _ → _
    cases step P (inp 0) c with
    | ok c₁ => exact ih (see_see _ _)
    | trap => intro h; cases h
    | wrong => intro h; cases h

/-! ## The specification predicate -/

/-- `Ends P l Q σ d`: the work list `l` runs to completion from the store `σ` and the display `d`.
For each input stream and each continuation `k`, some steps go from `l ++ k` to `k`, and `Q`
holds for the store and the display after them. The display must have sampled the pins of `σ`. -/
def Ends (P : Program) (l : List Item) (Q : Store → Display → Prop) (σ : Store) (d : Display) :
    Prop :=
  d.see (pins σ) = d → ∀ inp k, ∃ n σ' d', exec P inp n ((l ++ k, σ), d) = .ok ((k, σ'), d') ∧
    Q σ' d'

section Laws
variable {P : Program} {l l' : List Item} {Q R : Store → Display → Prop} {σ σ' : Store}
  {d : Display}

/-- The empty work list completes at once, with zero steps. -/
theorem Ends.nil (h : Q σ d) : Ends P [] Q σ d :=
  fun _ _ _ => ⟨0, σ, d, rfl, h⟩

/-- A proof of `Ends` can assume that the display has sampled the pins of the store, because
`Ends` has this premise. -/
theorem Ends.stable (h : d.see (pins σ) = d → Ends P l Q σ d) : Ends P l Q σ d :=
  fun hd => h hd hd

/-- The consequence rule: weaken the postcondition. -/
theorem Ends.mono (h : Ends P l R σ d) (hQ : ∀ σ' d', R σ' d' → Q σ' d') : Ends P l Q σ d :=
  fun hd inp k =>
    let ⟨n, σ', d', hr, hR⟩ := h hd inp k
    ⟨n, σ', d', hr, hQ σ' d' hR⟩

/-- The single-step rule. Assume that the first item `it` of the work list steps to the items `l'`
and the store `σ'` for every input word. Then it suffices that `l'` completes from `σ'` and the
display after the step. The input word is irrelevant, because `l'` completes for each input
stream. -/
theorem Ends.step {it : Item}
    (h : ∀ inp k, Lang.step P inp (it :: (l ++ k), σ) = .ok (l' ++ k, σ'))
    (h' : Ends P l' Q σ' (d.see (pins σ'))) : Ends P (it :: l) Q σ d := by
  intro _ inp k
  obtain ⟨n, σ'', d'', hr, hQ⟩ := h' (see_see _ _) (fun i => inp (i + 1)) k
  refine ⟨n + 1, σ'', d'', ?_, hQ⟩
  show (Lang.step P (inp 0) (it :: (l ++ k), σ) >>= _) = _
  rw [h]
  exact hr

/-- `Ends.step` for a step that does not change the store. The display has already sampled the
pins, thus it does not change. -/
theorem Ends.skipStep {it : Item}
    (h : ∀ inp k, Lang.step P inp (it :: (l ++ k), σ) = .ok (l' ++ k, σ))
    (h' : Ends P l' Q σ d) : Ends P (it :: l) Q σ d := fun hd =>
  Ends.step h (by rw [hd]; exact h') hd

/-- The composition rule for the work list: if `it` completes with `R`, and `l` completes from
each state that satisfies `R`, then `it :: l` completes. The proof concatenates the two runs with
`exec_add`. After the first run, the display has sampled the pins of its store (`exec_seen`), as
the second run requires. -/
theorem Ends.cons {it : Item} (h : Ends P [it] R σ d) (hl : ∀ σ' d', R σ' d' → Ends P l Q σ' d') :
    Ends P (it :: l) Q σ d := by
  intro hd inp k
  obtain ⟨n₁, σ₁, d₁, hr₁, hR⟩ := h hd inp (l ++ k)
  have hd₁ : d₁.see (pins (l ++ k, σ₁).2) = d₁ :=
    exec_seen (c := ([it] ++ (l ++ k), σ)) (c' := (l ++ k, σ₁)) hd hr₁
  obtain ⟨n₂, σ₂, d₂, hr₂, hQ⟩ := hl σ₁ d₁ hR hd₁ (fun i => inp (i + n₁)) k
  refine ⟨n₁ + n₂, σ₂, d₂, ?_, hQ⟩
  rw [exec_add]
  show exec P inp n₁ (([it] ++ (l ++ k), σ), d) >>= _ = _
  rw [hr₁]
  exact hr₂

/-- `x = e` writes the value of `e` to the word 0 of `x`. -/
theorem Ends.set {x : Name} {e : Expr} {v : Val} (he : e.eval P.ctx σ = .ok v)
    (h : Ends P l Q (σ.set x 0 v) (d.see (pins (σ.set x 0 v)))) :
    Ends P (.run (.set x e) :: l) Q σ d :=
  Ends.step (fun _ _ => by simp only [Lang.step, he]; rfl) h

/-- The return of a call writes the result `e` to `x`, as `x = e` does. -/
theorem Ends.ret {x : Name} {e : Expr} {v : Val} (he : e.eval P.ctx σ = .ok v)
    (h : Ends P l Q (σ.set x 0 v) (d.see (pins (σ.set x 0 v)))) :
    Ends P (.ret x e :: l) Q σ d :=
  Ends.step (fun _ _ => by simp only [Lang.step, he]; rfl) h

/-- A sequence pushes its two statements onto the work list. -/
theorem Ends.seq {s₁ s₂ : Stmt} (h : Ends P (.run s₁ :: .run s₂ :: l) Q σ d) :
    Ends P (.run (.seq s₁ s₂) :: l) Q σ d :=
  Ends.skipStep (fun _ _ => rfl) h

/-- `if` pushes the branch that its condition selects onto the work list. -/
theorem Ends.ite {c : Expr} {b : Bool} {s₁ s₂ : Stmt} (hc : c.eval P.ctx σ = .ok (.bool b))
    (h : Ends P (.run (if b then s₁ else s₂) :: l) Q σ d) :
    Ends P (.run (.ite c s₁ s₂) :: l) Q σ d :=
  Ends.skipStep (fun _ _ => by simp only [Lang.step, hc]; rfl) h

/-- A call writes the arguments to the parameters, then it runs the body, and then it writes the
result to `x`. -/
theorem Ends.call {x f : Name} {args : List Expr} {fn : Fn}
    (hf : P.fns.find? (·.name == f) = some fn) (hn : args.length = fn.params.length)
    (h : Ends P ((fn.params.zip args).map (fun pe => .run (.set pe.1 pe.2)) ++
      .run fn.body :: .ret x fn.result :: l) Q σ d) :
    Ends P (.run (.call x f args) :: l) Q σ d :=
  Ends.skipStep
    (fun _ _ => by simp only [Lang.step, hf, hn, ↓reduceIte, List.append_assoc]; rfl) h

/-- The `while` rule, with an invariant `I n` and a measure `n` that decreases. Before each test
of the condition, `I n` holds for some `n`. If the condition is true, the body completes with `I m`
for some `m < n`. If it is false, the rest `l` completes. The proof is by strong induction on
`n`. -/
theorem Ends.while {c : Expr} {s : Stmt} {I : Nat → Store → Display → Prop}
    (h : ∀ n σ d, I n σ d → ∃ b, c.eval P.ctx σ = .ok (.bool b) ∧
      if b then Ends P [.run s] (fun σ' d' => ∃ m < n, I m σ' d') σ d else Ends P l Q σ d)
    (n : Nat) (hI : I n σ d) : Ends P (.run (.while c s) :: l) Q σ d := by
  induction n using Nat.strongRecOn generalizing σ d with
  | ind n ih =>
    obtain ⟨b, hc, hb⟩ := h n σ d hI
    cases b with
    | false => exact Ends.skipStep (fun _ _ => by simp only [Lang.step, hc]; rfl) hb
    | true =>
      refine Ends.skipStep (l' := .run s :: .run (.while c s) :: l)
        (fun _ _ => by simp only [Lang.step, hc]; rfl) ?_
      exact Ends.cons hb fun σ' d' ⟨m, hm, hI'⟩ => ih m hm hI'

/-- A loop with `N` iterations, from `Ends.while` with the measure `N - i`. `I i` holds before
test `i` of the condition, and the condition there is `i < N`. The body takes `I i` to
`I (i + 1)`. After the last iteration, `I N` holds, and the rest `l` completes. -/
theorem Ends.count {c : Expr} {s : Stmt} {N : Nat} {I : Nat → Store → Display → Prop}
    (hc : ∀ i σ d, i ≤ N → I i σ d → c.eval P.ctx σ = .ok (.bool (decide (i < N))))
    (hs : ∀ i σ d, i < N → I i σ d → Ends P [.run s] (I (i + 1)) σ d)
    (hl : ∀ σ d, I N σ d → Ends P l Q σ d) (h0 : I 0 σ d) :
    Ends P (.run (.while c s) :: l) Q σ d := by
  refine Ends.while (I := fun m σ d => m ≤ N ∧ I (N - m) σ d) (fun m σ d ⟨hm, hI⟩ => ?_) N
    ⟨Nat.le_refl N, by rwa [Nat.sub_self]⟩
  refine ⟨decide (N - m < N), hc _ σ d (Nat.sub_le N m) hI, ?_⟩
  by_cases h : N - m < N
  · simp only [h, decide_true, ↓reduceIte]
    refine (hs _ σ d h hI).mono fun σ' d' hI' => ⟨m - 1, by omega, by omega, ?_⟩
    rwa [show N - (m - 1) = N - m + 1 by omega]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact hl σ d (by rwa [show N - m = N by omega] at hI)

end Laws

/-! ## Stores -/

/-- The second write of the same word wins. -/
theorem Store.set_set {σ : Store} {x : Name} {i : Nat} {v v' : Val} :
    (σ.set x i v).set x i v' = σ.set x i v' := by
  funext y j
  simp only [Store.set]
  split <;> rfl

/-- A write of the current value of a word does not change the store. -/
theorem Store.set_self {σ : Store} {x : Name} {i : Nat} {v : Val} (h : σ x i = v) :
    σ.set x i v = σ := by
  funext y j
  simp only [Store.set]
  split
  · next e => rw [e.1, e.2, h]
  · rfl

/-- `Frame W σ σ'`: each variable that is not in `W` has the same words in `σ'` as in `σ`. The
specification of a library function uses it to state that no other variable changes. -/
def Frame (W : List Name) (σ σ' : Store) : Prop := ∀ y, y ∉ W → σ' y = σ y

/-- Reflexivity: a store that does not change satisfies the frame. -/
theorem Frame.refl {W : List Name} {σ : Store} : Frame W σ σ := fun _ _ => rfl

/-- Transitivity: two changes in `W` compose to one change in `W`. -/
theorem Frame.trans {W : List Name} {σ σ₁ σ₂ : Store} (h₁ : Frame W σ σ₁) (h₂ : Frame W σ₁ σ₂) :
    Frame W σ σ₂ := fun y hy => (h₂ y hy).trans (h₁ y hy)

/-- A write to a variable of `W` preserves `Frame W`. -/
theorem Frame.set {W : List Name} {σ σ' : Store} {x : Name} {i : Nat} {v : Val} (hx : x ∈ W)
    (h : Frame W σ σ') : Frame W σ (σ'.set x i v) := by
  intro y hy
  have hne : y ≠ x := fun e => hy (e ▸ hx)
  funext j
  simp [Store.set, hne, h y hy]

/-- Monotonicity: a frame in `W` is also a frame in each superset of `W`. -/
theorem Frame.mono {W W' : List Name} {σ σ' : Store} (hW : W ⊆ W') (h : Frame W σ σ') :
    Frame W' σ σ' := fun y hy => h y fun hm => hy (hW hm)

end Lang
