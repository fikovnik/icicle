import Lang.BytesProof

/-! # The proofs of `key_press`, `wait`, and `init`

* `key_press_spec`: the result is the input word of the second step of the call.
* `wait_spec`: `wait` terminates, and the pins and the display do not change.
* `init_spec`: the display receives the commands and the data bytes of the initialization
  sequence in order. -/

namespace Lang.Lib
open Isa (Word)

variable {P : Program} {w h turns : Nat}

/-- `key_press()`: the call takes three steps: the call, `input`, and the return. The result is
the input word of the second step. The statement uses `exec` and not `Ends`, because `Ends`
quantifies over all input streams. -/
theorem key_press_spec (hP : Has P w h turns) {t : Name} (ht : t ≠ "sck") (inp : Nat → Word)
    (k : List Item) {σ : Store} {d : Display} (hI : Idle σ d) :
    exec P inp 3 ((.run (.call t "key_press" []) :: k, σ), d) =
      .ok ((k, (σ.set "key_press._0u16" 0 (.u16 (inp 1))).set t 0 (.u16 (inp 1))), d) := by
  have h₁ : Lang.step P (inp 0) (.run (.call t "key_press" []) :: k, σ) =
      .ok (.run (.input "key_press._0u16") :: .ret t (.var "key_press._0u16") :: k, σ) := by
    simp [Lang.step, hP.find (f := "key_press") (fn := keyPress) rfl, keyPress]
  have h₂ : Lang.step P (inp 1) (.run (.input "key_press._0u16") ::
      .ret t (.var "key_press._0u16") :: k, σ) =
      .ok (.ret t (.var "key_press._0u16") :: k, σ.set "key_press._0u16" 0 (.u16 (inp 1))) := rfl
  have hI₁ := hI.set (x := "key_press._0u16") (i := 0) (v := .u16 (inp 1)) (by decide)
  have h₃ : Lang.step P (inp 2) (.ret t (.var "key_press._0u16") :: k,
      σ.set "key_press._0u16" 0 (.u16 (inp 1))) =
      .ok (k, (σ.set "key_press._0u16" 0 (.u16 (inp 1))).set t 0 (.u16 (inp 1))) := by
    simp [Lang.step, Expr.eval, Store.set]
  simp only [exec, Nat.zero_add, Nat.reduceAdd, h₁, h₂, h₃, Res.ok_bind, hI.see, hI₁.see,
    (hI₁.set ht).see]

/-- The variables of `wait`. -/
def waitVars : List Name := ["wait.ms", "wait.i", "wait.n"]

/-- If the frame `W` contains no port variable, the new store has the same pins as the old one. -/
theorem pins_frame {W : List Name} {σ σ' : Store} (hF : Frame W σ σ')
    (hW : ∀ x ∈ ["ctl", "mosi", "sck"], x ∉ W) : pins σ' = pins σ := by
  simp only [pins, word, hF "ctl" (hW _ (by decide)), hF "mosi" (hW _ (by decide)),
    hF "sck" (hW _ (by decide))]

/-- `wait(e)`: the call terminates. The display, the bus, and the pins do not change, and only the
variables of `wait` and `t` change. The outer loop runs `ms` times (`Ends.count`). The inner loop
counts `n` down to 0, with the measure `n` (`Ends.while`). -/
theorem wait_spec (hP : Has P w h turns) {t : Name} {e : Expr} {ms : Word} {σ : Store}
    {d : Display} (he : e.eval P.ctx σ = .ok (.u16 ms)) (ht : t ∉ ["ctl", "mosi", "sck"])
    (hI : Idle σ d) :
    Ends P [.run (.call t "wait" [e])] (fun σ' d' => Idle σ' d' ∧ d' = d ∧ pins σ' = pins σ ∧
      Frame (t :: waitVars) σ σ') σ d := by
  have hts : t ≠ "sck" := fun e => ht (by rw [e]; decide)
  have hI₁ := hI.set (x := "wait.ms") (i := 0) (v := .u16 ms) (by decide)
  refine call1 hP rfl (by decide) he (Ends.seq (set_idle hI₁ (by decide) rfl ?_))
  have hms := ms.isLt
  refine Ends.count (N := ms.toNat) (I := fun i σ' d' =>
      Frame ["wait.i", "wait.n"] (σ.set "wait.ms" 0 (.u16 ms)) σ' ∧
      σ' "wait.i" 0 = .u16 (.ofNat 16 i) ∧ Idle σ' d' ∧ d' = d)
    ?_ ?_ ?_ ⟨.set (by decide) .refl, by simp [Store.set], hI₁.set (by decide), rfl⟩
  · rintro i σ' d' hi ⟨hF, hiv, -, -⟩
    simp only [Expr.eval, hiv, hF "wait.ms" (by decide), Store.set, Res.ok_bind, Op2.eval]
    simp only [and_self, ↓reduceIte, Res.ok.injEq, Val.bool.injEq]
    apply decide_eq_decide.mpr
    bv_omega
  · rintro i σ' d' hi ⟨hF, hiv, hI', hd'⟩
    subst d'
    refine Ends.seq (Ends.seq (set_idle hI' (by decide) (v := .u16 (.ofNat 16 turns)) rfl ?_))
    -- The inner loop: the measure is the value of `n`.
    refine Ends.while (I := fun m σ'' d'' => Frame ["wait.i", "wait.n"]
        (σ.set "wait.ms" 0 (.u16 ms)) σ'' ∧ σ'' "wait.i" 0 = .u16 (.ofNat 16 i) ∧
        (∃ v : Word, σ'' "wait.n" 0 = .u16 v ∧ v.toNat = m) ∧ Idle σ'' d'' ∧ d'' = d)
      (fun m σ'' d'' ⟨hF'', hiv'', ⟨v, hv, hvm⟩, hI'', hd''⟩ => ?_) _
      ⟨.set (by decide) hF, by simp [Store.set, hiv], ⟨.ofNat 16 turns, by simp [Store.set], rfl⟩,
        hI'.set (by decide), rfl⟩
    refine ⟨decide (0 < v), by simp [Expr.eval, hv, Op2.eval, Parser.u], ?_⟩
    by_cases hv0 : 0 < v
    · simp only [hv0, decide_true, ↓reduceIte]
      refine set_idle hI'' (by decide) (v := .u16 (v - 1)) (by simp [Expr.eval, hv, Op2.eval,
        Parser.u]) (Ends.nil ⟨(v - 1).toNat, by bv_omega, .set (by decide) hF'',
          by simp [Store.set, hiv''], ⟨v - 1, by simp [Store.set], rfl⟩, hI''.set (by decide),
          hd''⟩)
    · simp only [hv0, decide_false, Bool.false_eq_true, ↓reduceIte]
      refine set_idle hI'' (by decide) (v := .u16 (.ofNat 16 (i + 1)))
        (by simp [Expr.eval, hiv'', Op2.eval, Parser.u]; bv_omega)
        (Ends.nil ⟨.set (by decide) hF'', by simp [Store.set], hI''.set (by decide), hd''⟩)
  · rintro σ' d' ⟨hF, -, hI', rfl⟩
    have hF' : Frame (t :: waitVars) σ σ' :=
      Frame.trans (.set (by simp [waitVars]) .refl) (hF.mono (by simp [waitVars]))
    refine ret_idle hI' hts ⟨hI'.set hts, rfl, ?_, .set List.mem_cons_self hF'⟩
    have hpw : ∀ x ∈ ["ctl", "mosi", "sck"], x ∉ waitVars := by decide
    exact pins_frame (.set List.mem_cons_self hF') fun x hx hxW =>
      (List.mem_cons.1 hxW).elim (fun e => ht (e ▸ hx)) (hpw x hx)

/-- The variables that `init` writes. -/
def initVars : List Name := waitVars ++ byteVars

/-- `init()`: from an idle bus, the display receives the initialization sequence: the commands
`0x01`, `0x11`, `0x36`, the data byte `0x28`, the command `0x3A`, the data byte `0x55`, and the
command `0x29`. The bus is idle after the call, and only the variables of `initVars` and `t`
change. The proof steps through the ten calls of the body, with `cmd_spec`, `data_spec`, and
`wait_spec`. -/
theorem init_spec (hP : Has P w h turns) {t : Name} {σ : Store} {d : Display} (ht : t ≠ "sck")
    (hI : Idle σ d) :
    Ends P [.run (.call t "init" [])] (fun σ' d' => Idle σ' d' ∧
      d' = ((((((d.read false 0x01).read false 0x11).read false 0x36).read true 0x28).read false
        0x3A).read true 0x55).read false 0x29 ∧ Frame (t :: initVars) σ σ') σ d := by
  refine Ends.call (fn := init) (hP.find rfl) rfl ?_
  simp only [init, proc, List.zip_nil_left, List.map_nil, List.nil_append]
  -- Each call preserves the frame `initVars` from `σ`.
  have keep : ∀ {σ₁ σ₂ : Store} {W : List Name}, Frame initVars σ σ₁ → Frame W σ₁ σ₂ →
      W ⊆ initVars → Frame initVars σ σ₂ := fun h₁ h₂ hW => h₁.trans (h₂.mono hW)
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI) ?_)
  rintro σ₁ _ ⟨hI₁, rfl, hF₁⟩
  refine Ends.seq (Ends.cons (wait_spec hP rfl (by decide) hI₁) ?_)
  rintro σ₂ _ ⟨hI₂, rfl, -, hF₂⟩
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI₂) ?_)
  rintro σ₃ _ ⟨hI₃, rfl, hF₃⟩
  refine Ends.seq (Ends.cons (wait_spec hP rfl (by decide) hI₃) ?_)
  rintro σ₄ _ ⟨hI₄, rfl, -, hF₄⟩
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI₄) ?_)
  rintro σ₅ _ ⟨hI₅, rfl, hF₅⟩
  refine Ends.seq (Ends.cons (data_spec hP rfl (by decide) hI₅) ?_)
  rintro σ₆ _ ⟨hI₆, rfl, hF₆⟩
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI₆) ?_)
  rintro σ₇ _ ⟨hI₇, rfl, hF₇⟩
  refine Ends.seq (Ends.cons (data_spec hP rfl (by decide) hI₇) ?_)
  rintro σ₈ _ ⟨hI₈, rfl, hF₈⟩
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI₈) ?_)
  rintro σ₉ _ ⟨hI₉, rfl, hF₉⟩
  refine Ends.cons (wait_spec hP rfl (by decide) hI₉) ?_
  rintro σ₁₀ _ ⟨hI₁₀, rfl, -, hF₁₀⟩
  refine ret_idle hI₁₀ ht ⟨hI₁₀.set ht, rfl, .set List.mem_cons_self (Frame.mono
    (List.subset_cons_of_subset t (List.Subset.refl _)) ?_)⟩
  exact keep (keep (keep (keep (keep (keep (keep (keep (keep (keep .refl hF₁ (by decide)) hF₂
    (by decide)) hF₃ (by decide)) hF₄ (by decide)) hF₅ (by decide)) hF₆ (by decide)) hF₇
    (by decide)) hF₈ (by decide)) hF₉ (by decide)) hF₁₀ (by decide)

end Lang.Lib
