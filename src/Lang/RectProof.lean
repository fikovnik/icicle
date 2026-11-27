import Lang.BytesProof

/-! # The proofs of `set_color`, `draw_rect`, and `clear_screen`

* The display: `fill` is the display after a prefix of the pixels of the window, with one lemma
  for a pixel, one for the end of a row, one for the start, and one for the end.
* The program: the header of `draw_rect` sets the window (`header_ends`), the inner loop paints a
  row (`cols_ends`), and the outer loop paints all rows (`rows_ends`).
* `draw_rect_spec`: each pixel of the rectangle gets the color, and each other pixel keeps its
  color. `clear_screen_spec` follows from it. -/

namespace Lang.Lib
open Isa (Word)

/-! ## The pixels -/

section Pixels

/-- The display of `draw_rect` after its window and the command `0x2C`: in the window of `d`, `j`
full rows and `i` more pixels have the color `c`, and the cursor is at the next pixel. -/
def fill (d : Display) (c j i : Nat) : Display :=
  { d with
    px := fun a b =>
      if d.x1 ≤ a ∧ a ≤ d.x2 ∧ d.y1 ≤ b ∧ (b < d.y1 + j ∨ b = d.y1 + j ∧ a < d.x1 + i)
      then c else d.px a b
    x := if d.x1 + i ≤ d.x2 then d.x1 + i else d.x1
    y := if d.x1 + i ≤ d.x2 then d.y1 + j else if d.y1 + j < d.y2 then d.y1 + j + 1 else d.y1 }

/-- One pixel: the two data bytes of the color `c` paint the pixel at the cursor, and the cursor
advances to the next pixel of the window. -/
theorem fill_pixel {d : Display} {c j i : Nat} (hd : d.cmd = 0x2C) (ha : d.args = [])
    (hi : d.x1 + i ≤ d.x2) :
    ((fill d c j i).read true (c / 256)).read true (c % 256) = fill d c j (i + 1) := by
  simp only [fill, Display.read, hd, ha, hi, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
  rw [show 256 * (c / 256) + c % 256 = c by omega]
  congr 1
  · split <;> split <;> simp_all <;> omega
  · split <;> split <;> simp_all <;> omega
  · funext a b
    split <;> split <;> (try split) <;> omega

/-- The end of a row that is not the last one is the start of the next row. -/
theorem fill_row {d : Display} {c j : Nat} (hx : d.x1 ≤ d.x2) (hj : d.y1 + j < d.y2) :
    fill d c j (d.x2 + 1 - d.x1) = fill d c (j + 1) 0 := by
  simp only [fill]
  congr 1
  · split <;> split <;> omega
  · split <;> split <;> (try split) <;> omega
  · funext a b
    split <;> split <;> omega

/-- No pixel yet: the display after the command `0x2C`, with the cursor at the first pixel. -/
theorem fill_zero {d : Display} {c : Nat} (hx : d.x1 ≤ d.x2) (h1 : d.x = d.x1) (h2 : d.y = d.y1) :
    fill d c 0 0 = d := by
  obtain ⟨⟩ := d
  simp only at hx h1 h2
  subst h1 h2
  simp only [fill, Nat.add_zero, hx, ↓reduceIte, Display.mk.injEq, true_and]
  funext a b
  split <;> omega

/-- All rows: each pixel of the window has the color `c`, and the cursor is at the first pixel. -/
theorem fill_end {d : Display} {c : Nat} (hx : d.x1 ≤ d.x2) (hy : d.y1 ≤ d.y2) :
    fill d c (d.y2 - d.y1) (d.x2 + 1 - d.x1) = { d with
      px := fun a b => if d.x1 ≤ a ∧ a ≤ d.x2 ∧ d.y1 ≤ b ∧ b ≤ d.y2 then c else d.px a b,
      x := d.x1, y := d.y1 } := by
  simp only [fill]
  congr 1
  · split <;> omega
  · split <;> (try split) <;> omega
  · funext a b
    split <;> split <;> omega

end Pixels

/-! ## `draw_rect` -/

section Rect
variable {P : Program} {w h turns : Nat} {l : List Item} {Q : Store → Display → Prop}

/-- The variables that the calls of `cmd`, `data`, and `data16` write. -/
def wordVars : List Name := "data16.w" :: byteVars

/-- The display after the header of `draw_rect`: the window from `(x1, y1)` to `(x2, y2)`, the
command `0x2C`, and the cursor at the first pixel. -/
def head (d : Display) (x1 y1 x2 y2 : Nat) : Display :=
  { d with cmd := 0x2C, args := [], x1 := x1, x2 := x2, y1 := y1, y2 := y2, x := x1, y := y1 }

/-- The header of `draw_rect`: it sets the window with `0x2A` and `0x2B`, then sends the command
`0x2C`. The display receives the 11 bytes, and the result is `head`. `cmd` and `data16` do not
write the parameters, thus each call reads the initial parameter values. -/
theorem header_ends (hP : Has P w h turns) {x1 y1 x2 y2 : Word} {rest : Stmt} {σ : Store}
    {d : Display} (hx1 : σ "draw_rect.x1" 0 = .u16 x1) (hy1 : σ "draw_rect.y1" 0 = .u16 y1)
    (hx2 : σ "draw_rect.x2" 0 = .u16 x2) (hy2 : σ "draw_rect.y2" 0 = .u16 y2) (hI : Idle σ d)
    (h : ∀ σ', Frame wordVars σ σ' → Idle σ' (head d x1.toNat y1.toNat x2.toNat y2.toNat) →
      Ends P (.run rest :: l) Q σ' (head d x1.toNat y1.toNat x2.toNat y2.toNat)) :
    Ends P (.run (call "cmd" [u 0x2A] ;; call "data16" [.var "draw_rect.x1"] ;;
      call "data16" [.var "draw_rect.x2"] ;; call "cmd" [u 0x2B] ;;
      call "data16" [.var "draw_rect.y1"] ;; call "data16" [.var "draw_rect.y2"] ;;
      call "cmd" [u 0x2C] ;; rest) :: l) Q σ d := by
  -- Each call preserves the frame `wordVars` from `σ`, thus the parameters keep their values.
  have keep : ∀ {σ₁ σ₂ : Store} {W : List Name}, Frame wordVars σ σ₁ → Frame W σ₁ σ₂ →
      W ⊆ wordVars → Frame wordVars σ σ₂ := fun h₁ h₂ hW => h₁.trans (h₂.mono hW)
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI) ?_)
  rintro σ₁ _ ⟨hI₁, rfl, hF₁⟩
  have hF₁ := keep .refl hF₁ (by decide)
  refine Ends.seq (Ends.cons (data16_spec hP (v := x1)
    (by simp [Expr.eval, hF₁ "draw_rect.x1" (by decide), hx1]) (by decide) hI₁) ?_)
  rintro σ₂ _ ⟨hI₂, rfl, hF₂⟩
  have hF₂ := keep hF₁ hF₂ (by decide)
  refine Ends.seq (Ends.cons (data16_spec hP (v := x2)
    (by simp [Expr.eval, hF₂ "draw_rect.x2" (by decide), hx2]) (by decide) hI₂) ?_)
  rintro σ₃ _ ⟨hI₃, rfl, hF₃⟩
  have hF₃ := keep hF₂ hF₃ (by decide)
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI₃) ?_)
  rintro σ₄ _ ⟨hI₄, rfl, hF₄⟩
  have hF₄ := keep hF₃ hF₄ (by decide)
  refine Ends.seq (Ends.cons (data16_spec hP (v := y1)
    (by simp [Expr.eval, hF₄ "draw_rect.y1" (by decide), hy1]) (by decide) hI₄) ?_)
  rintro σ₅ _ ⟨hI₅, rfl, hF₅⟩
  have hF₅ := keep hF₄ hF₅ (by decide)
  refine Ends.seq (Ends.cons (data16_spec hP (v := y2)
    (by simp [Expr.eval, hF₅ "draw_rect.y2" (by decide), hy2]) (by decide) hI₅) ?_)
  rintro σ₆ _ ⟨hI₆, rfl, hF₆⟩
  have hF₆ := keep hF₅ hF₆ (by decide)
  refine Ends.seq (Ends.cons (cmd_spec hP rfl (by decide) hI₆) ?_)
  rintro σ₇ d₇ ⟨hI₇, hd₇, hF₇⟩
  have hd : d₇ = head d x1.toNat y1.toNat x2.toNat y2.toNat := by
    have := x1.isLt; have := y1.isLt; have := x2.isLt; have := y2.isLt
    subst hd₇
    simp [Display.read, head]
    omega
  subst hd
  exact h σ₇ (keep hF₆ hF₇ (by decide)) hI₇

/-- The variables that the two loops of `draw_rect` write. -/
def loopVars : List Name := "draw_rect.j" :: "draw_rect.i" :: wordVars

/-- The variables that the loops of `draw_rect` read: the corners, the color, and its high
byte. -/
structure Corners (σ : Store) (x1 y1 x2 y2 c : Word) : Prop where
  hx1 : σ "draw_rect.x1" 0 = .u16 x1
  hy1 : σ "draw_rect.y1" 0 = .u16 y1
  hx2 : σ "draw_rect.x2" 0 = .u16 x2
  hy2 : σ "draw_rect.y2" 0 = .u16 y2
  hc : σ "color" 0 = .u16 c
  hhi : σ "draw_rect.hi" 0 = .u16 (c >>> 8)

/-- The loops do not write the variables of `Corners`. -/
theorem Corners.frame {σ σ' : Store} {x1 y1 x2 y2 c : Word} (h : Corners σ x1 y1 x2 y2 c)
    (hF : Frame loopVars σ σ') : Corners σ' x1 y1 x2 y2 c := by
  constructor
  · rw [hF _ (by decide)]; exact h.hx1
  · rw [hF _ (by decide)]; exact h.hy1
  · rw [hF _ (by decide)]; exact h.hx2
  · rw [hF _ (by decide)]; exact h.hy2
  · rw [hF _ (by decide)]; exact h.hc
  · rw [hF _ (by decide)]; exact h.hhi

/-- The body of the inner loop: one pixel. -/
abbrev pixel : Stmt := call "data" [.var "draw_rect.hi"] ;; call "data" [.var "color"]

/-- The inner loop of `draw_rect` paints row `j`: it goes from `fill` with no pixel of the row to
`fill` with all `x2 - x1 + 1` pixels of the row. The invariant before test `i`: the counter is
`i`, and the display is `fill` with `i` pixels of the row (`fill_pixel`). -/
theorem cols_ends (hP : Has P w h turns) {x1 y1 x2 y2 c : Word} {j : Nat} {σ : Store}
    {d : Display} (hC : Corners σ x1 y1 x2 y2 c) (hx : x1 ≤ x2) (hx2 : x2 < 0xFFFF)
    (hI : Idle σ (fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat j 0))
    (h : ∀ σ', Frame ("draw_rect.i" :: wordVars) σ σ' →
      Idle σ' (fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat j
        (x2.toNat + 1 - x1.toNat)) →
      Ends P l Q σ' (fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat j
        (x2.toNat + 1 - x1.toNat))) :
    Ends P (.run (Parser.loop "draw_rect.i" (span "draw_rect.x1" "draw_rect.x2") pixel) :: l) Q σ
      (fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat j 0) := by
  have hxn : x1.toNat ≤ x2.toNat := hx
  have hx2n : x2.toNat < 65535 := hx2
  refine Ends.seq (set_idle hI (by decide) rfl ?_)
  refine Ends.count (N := x2.toNat + 1 - x1.toNat) (I := fun i σ' d' =>
      Frame ("draw_rect.i" :: wordVars) σ σ' ∧ σ' "draw_rect.i" 0 = .u16 (.ofNat 16 i) ∧
      Idle σ' d' ∧ d' = fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat j i)
    ?_ ?_ (fun σ' d' ⟨hF, _, hI', hd'⟩ => hd' ▸ h σ' hF (hd' ▸ hI'))
    ⟨.set (by simp) .refl, by simp [Store.set], hI.set (by decide), rfl⟩
  · rintro i σ' d' hi ⟨hF, hiv, -, -⟩
    have hC' := hC.frame (hF.mono (by decide))
    simp only [Expr.eval, hiv, hC'.hx1, hC'.hx2, Res.ok_bind, Op2.eval, Parser.u]
    congr 2
    apply decide_eq_decide.mpr
    bv_omega
  · rintro i σ' d' hi ⟨hF, hiv, hI', rfl⟩
    have hC' := hC.frame (hF.mono (by decide))
    refine Ends.seq (Ends.seq (Ends.cons (data_spec hP (b := c >>> 8)
      (by simp [Expr.eval, hC'.hhi]) (by decide) hI') ?_))
    rintro σ₂ _ ⟨hI₂, rfl, hF₂⟩
    refine Ends.cons (data_spec hP (b := c) (by simp [Expr.eval, hF₂ "color" (by decide), hC'.hc])
      (by decide) hI₂) ?_
    rintro σ₃ _ ⟨hI₃, rfl, hF₃⟩
    have hv : (c >>> 8).toNat % 256 = c.toNat / 256 := by
      have := c.isLt
      simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    refine set_idle hI₃ (by decide) (v := .u16 (.ofNat 16 (i + 1)))
      (by simp [Expr.eval, hF₃ "draw_rect.i" (by decide), hF₂ "draw_rect.i" (by decide), hiv,
        Op2.eval, Parser.u]; bv_omega) (Ends.nil ⟨?_, by simp [Store.set], hI₃.set (by decide), ?_⟩)
    · exact .set (by simp) (hF.trans ((hF₂.trans hF₃).mono (by decide)))
    · rw [hv, fill_pixel rfl rfl (by simp only [head]; omega)]

/-- The outer loop of `draw_rect` paints the rows from `y1` to `y2`. The invariant before test
`j`: the counter is `j`, and the display is `fill` with `j` full rows. After the last row, the
cursor wraps around to the first pixel, thus the display is not `fill` with `j` rows and no
pixel. For this case, the invariant uses the display after the last pixel. Each iteration is the
inner loop (`cols_ends`), and the end of a row is the start of the next row (`fill_row`). -/
theorem rows_ends (hP : Has P w h turns) {x1 y1 x2 y2 c : Word} {σ : Store} {d : Display}
    (hC : Corners σ x1 y1 x2 y2 c) (hx : x1 ≤ x2) (hy : y1 ≤ y2) (hx2 : x2 < 0xFFFF)
    (hy2 : y2 < 0xFFFF) (hI : Idle σ (head d x1.toNat y1.toNat x2.toNat y2.toNat))
    (h : ∀ σ', Frame loopVars σ σ' →
      Idle σ' (fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat (y2.toNat - y1.toNat)
        (x2.toNat + 1 - x1.toNat)) →
      Ends P l Q σ' (fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat
        (y2.toNat - y1.toNat) (x2.toNat + 1 - x1.toNat))) :
    Ends P (.run (Parser.loop "draw_rect.j" (span "draw_rect.y1" "draw_rect.y2")
      (Parser.loop "draw_rect.i" (span "draw_rect.x1" "draw_rect.x2") pixel)) :: l) Q σ
      (head d x1.toNat y1.toNat x2.toNat y2.toNat) := by
  have hxn : x1.toNat ≤ x2.toNat := hx
  have hyn : y1.toNat ≤ y2.toNat := hy
  have hy2n : y2.toNat < 65535 := hy2
  -- The display of the invariant: `j` full rows, or all rows at the end.
  let D := fun j => if j < y2.toNat + 1 - y1.toNat
    then fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat j 0
    else fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat (y2.toNat - y1.toNat)
      (x2.toNat + 1 - x1.toNat)
  refine Ends.seq (set_idle hI (by decide) rfl ?_)
  refine Ends.count (N := y2.toNat + 1 - y1.toNat) (I := fun j σ' d' =>
      Frame loopVars σ σ' ∧ σ' "draw_rect.j" 0 = .u16 (.ofNat 16 j) ∧ Idle σ' d' ∧ d' = D j)
    ?_ ?_ ?_ ⟨.set (by simp [loopVars]) .refl, by simp [Store.set], hI.set (by decide), ?_⟩
  · rintro j σ' d' hj ⟨hF, hjv, -, -⟩
    have hC' := hC.frame hF
    simp only [Expr.eval, hjv, hC'.hy1, hC'.hy2, Res.ok_bind, Op2.eval, Parser.u]
    congr 2
    apply decide_eq_decide.mpr
    bv_omega
  · rintro j σ' d' hj ⟨hF, hjv, hI', rfl⟩
    simp only [D, hj, ↓reduceIte] at hI' ⊢
    refine Ends.seq (cols_ends hP (hC.frame hF) hx hx2 hI' fun σ'' hF'' hI'' => ?_)
    refine set_idle hI'' (by decide) (v := .u16 (.ofNat 16 (j + 1)))
      (by simp [Expr.eval, hF'' "draw_rect.j" (by decide), hjv, Op2.eval, Parser.u]; bv_omega)
      (Ends.nil ⟨.set (by simp [loopVars]) (hF.trans (hF''.mono (by decide))),
        by simp [Store.set], hI''.set (by decide), ?_⟩)
    by_cases hj1 : j + 1 < y2.toNat + 1 - y1.toNat
    · simp only [hj1, ↓reduceIte]
      exact fill_row hxn (by simp only [head]; omega)
    · simp only [hj1, ↓reduceIte]
      rw [show y2.toNat - y1.toNat = j by omega]
  · rintro σ' d' ⟨hF, -, hI', rfl⟩
    simp only [D, Nat.lt_irrefl, ↓reduceIte] at hI' ⊢
    exact h σ' hF hI'
  · simp only [D, show 0 < y2.toNat + 1 - y1.toNat by omega, ↓reduceIte]
    exact (fill_zero hxn rfl rfl).symm

/-- The parameters of `draw_rect`. -/
def rectParams : List Name := ["draw_rect.x1", "draw_rect.y1", "draw_rect.x2", "draw_rect.y2"]

/-- The variables that `draw_rect` writes. -/
def rectVars : List Name := rectParams ++ "draw_rect.hi" :: loopVars

/-- `draw_rect(e₁, e₂, e₃, e₄)`: from an idle bus, each pixel of the rectangle from `(x1, y1)` to
`(x2, y2)` inclusive gets the color `c`, and each other pixel keeps its color. The window of the
display is the rectangle, and its cursor is at the first pixel. The bus is idle after the call,
and only the variables of `rectVars` and `t` change.

The premises: the arguments evaluate to the corners, also after the call writes some parameters,
and `x1 ≤ x2 < 65535` and `y1 ≤ y2 < 65535`. With `x2 = 65535`, the row length `x2 - x1 + 1` can
be 65536, which wraps around to 0 as a word.

The proof: the call writes the four parameters, `header_ends` gives the window, and `rows_ends`
gives the pixels. `fill_end` gives the display after the last pixel. -/
theorem draw_rect_spec (hP : Has P w h turns) {t : Name} {e₁ e₂ e₃ e₄ : Expr}
    {x1 y1 x2 y2 c : Word} {σ : Store} {d : Display}
    (he : ∀ σ', Frame rectParams σ σ' → e₁.eval P.ctx σ' = .ok (.u16 x1) ∧
      e₂.eval P.ctx σ' = .ok (.u16 y1) ∧ e₃.eval P.ctx σ' = .ok (.u16 x2) ∧
      e₄.eval P.ctx σ' = .ok (.u16 y2))
    (hx : x1 ≤ x2) (hy : y1 ≤ y2) (hx2 : x2 < 0xFFFF) (hy2 : y2 < 0xFFFF)
    (hc : σ "color" 0 = .u16 c) (ht : t ≠ "sck") (hI : Idle σ d) :
    Ends P [.run (.call t "draw_rect" [e₁, e₂, e₃, e₄])] (fun σ' d' => Idle σ' d' ∧
      d' = { d with
        cmd := 0x2C, args := [], x1 := x1.toNat, x2 := x2.toNat, y1 := y1.toNat, y2 := y2.toNat,
        x := x1.toNat, y := y1.toNat,
        px := fun a b => if x1.toNat ≤ a ∧ a ≤ x2.toNat ∧ y1.toNat ≤ b ∧ b ≤ y2.toNat
          then c.toNat else d.px a b } ∧
      Frame (t :: rectVars) σ σ') σ d := by
  refine Ends.call (fn := drawRect) (hP.find rfl) rfl ?_
  simp only [drawRect, proc, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append]
  -- The four parameters.
  have F₁ : Frame rectParams σ (σ.set "draw_rect.x1" 0 (.u16 x1)) := .set (by decide) .refl
  have F₂ : Frame rectParams σ ((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0
    (.u16 y1)) := .set (by decide) F₁
  have F₃ : Frame rectParams σ (((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0
    (.u16 y1)).set "draw_rect.x2" 0 (.u16 x2)) := .set (by decide) F₂
  refine set_idle hI (by decide) (he σ .refl).1 ?_
  refine set_idle (hI.set (by decide)) (by decide) (he _ F₁).2.1 ?_
  refine set_idle ((hI.set (by decide)).set (by decide)) (by decide) (he _ F₂).2.2.1 ?_
  refine set_idle (((hI.set (by decide)).set (by decide)).set (by decide)) (by decide)
    (he _ F₃).2.2.2 ?_
  have F₄ := Frame.set (i := 0) (v := .u16 y2) (show "draw_rect.y2" ∈ rectParams by decide) F₃
  have hI₄ := (((hI.set (x := "draw_rect.x1") (i := 0) (v := .u16 x1) (by decide)).set
    (x := "draw_rect.y1") (i := 0) (v := .u16 y1) (by decide)).set (x := "draw_rect.x2") (i := 0)
    (v := .u16 x2) (by decide)).set (x := "draw_rect.y2") (i := 0) (v := .u16 y2) (by decide)
  have hσ₄ : ∀ y, y ∉ rectParams → ((((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0
      (.u16 y1)).set "draw_rect.x2" 0 (.u16 x2)).set "draw_rect.y2" 0 (.u16 y2)) y = σ y := F₄
  have h₁ : ((((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0 (.u16 y1)).set
      "draw_rect.x2" 0 (.u16 x2)).set "draw_rect.y2" 0 (.u16 y2)) "draw_rect.x1" 0 = .u16 x1 := by
    simp [Store.set]
  have h₂ : ((((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0 (.u16 y1)).set
      "draw_rect.x2" 0 (.u16 x2)).set "draw_rect.y2" 0 (.u16 y2)) "draw_rect.y1" 0 = .u16 y1 := by
    simp [Store.set]
  have h₃ : ((((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0 (.u16 y1)).set
      "draw_rect.x2" 0 (.u16 x2)).set "draw_rect.y2" 0 (.u16 y2)) "draw_rect.x2" 0 = .u16 x2 := by
    simp [Store.set]
  have h₄ : ((((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0 (.u16 y1)).set
      "draw_rect.x2" 0 (.u16 x2)).set "draw_rect.y2" 0 (.u16 y2)) "draw_rect.y2" 0 = .u16 y2 := by
    simp [Store.set]
  generalize (((σ.set "draw_rect.x1" 0 (.u16 x1)).set "draw_rect.y1" 0 (.u16 y1)).set
    "draw_rect.x2" 0 (.u16 x2)).set "draw_rect.y2" 0 (.u16 y2) = σ₄ at F₄ hI₄ hσ₄ h₁ h₂ h₃ h₄ ⊢
  have hc₄ : σ₄ "color" 0 = .u16 c := by rw [hσ₄ "color" (by decide), hc]
  -- The header, then `hi`, then the two loops.
  refine header_ends hP h₁ h₂ h₃ h₄ hI₄ fun σ₅ hF₅ hI₅ => ?_
  refine Ends.seq (set_idle hI₅ (by decide) (v := .u16 (c >>> 8))
    (by simp [Expr.eval, Op1.eval, hF₅ "color" (by decide), hc₄]) ?_)
  have hC₅ : Corners (σ₅.set "draw_rect.hi" 0 (.u16 (c >>> 8))) x1 y1 x2 y2 c :=
    ⟨by simp [Store.set, hF₅ "draw_rect.x1" (by decide), h₁],
     by simp [Store.set, hF₅ "draw_rect.y1" (by decide), h₂],
     by simp [Store.set, hF₅ "draw_rect.x2" (by decide), h₃],
     by simp [Store.set, hF₅ "draw_rect.y2" (by decide), h₄],
     by simp [Store.set, hF₅ "color" (by decide), hc₄], by simp [Store.set]⟩
  refine rows_ends hP hC₅ hx hy hx2 hy2 (hI₅.set (by decide)) fun σ₆ hF₆ hI₆ => ?_
  have e : fill (head d x1.toNat y1.toNat x2.toNat y2.toNat) c.toNat (y2.toNat - y1.toNat)
      (x2.toNat + 1 - x1.toNat) = _ := fill_end (d := head d x1.toNat y1.toNat x2.toNat y2.toNat)
    (c := c.toNat) hx hy
  rw [e] at hI₆ ⊢
  refine ret_idle hI₆ ht ⟨hI₆.set ht, rfl, ?_⟩
  have sub : ∀ {W : List Name}, W ⊆ rectVars → W ⊆ t :: rectVars := List.subset_cons_of_subset t
  exact .set List.mem_cons_self ((F₄.mono (sub (by decide))).trans
    ((hF₅.mono (sub (by decide))).trans ((Frame.set (x := "draw_rect.hi") (by simp [rectVars])
      .refl).trans (hF₆.mono (sub (by decide))))))

/-- `set_color(e)`: the color variable gets the value `c` of `e`. The display does not change. -/
theorem set_color_spec (hP : Has P w h turns) {t : Name} {e : Expr} {c : Word} {σ : Store}
    {d : Display} (he : e.eval P.ctx σ = .ok (.u16 c)) (ht : t ≠ "sck") (hI : Idle σ d) :
    Ends P [.run (.call t "set_color" [e])] (fun σ' d' => Idle σ' d' ∧ d' = d ∧
      σ' = ((σ.set "set_color.c" 0 (.u16 c)).set "color" 0 (.u16 c)).set t 0 .unit) σ d := by
  have hI₁ := hI.set (x := "set_color.c") (i := 0) (v := .u16 c) (by decide)
  refine call1 hP rfl (by decide) he (set_idle hI₁ (by decide) (v := .u16 c)
    (by simp [Expr.eval, Store.set]) ?_)
  have hI₂ := hI₁.set (x := "color") (i := 0) (v := .u16 c) (by decide)
  exact ret_idle hI₂ ht ⟨hI₂.set ht, rfl, rfl⟩

/-- `clear_screen()` on a screen of `w` x `h` pixels: from an idle bus, each pixel `(a, b)` with
`a < w` and `b < h` gets the color `c`, and each other pixel keeps its color. This is
`draw_rect(0, 0, w - 1, h - 1)`. -/
theorem clear_screen_spec (hP : Has P w h turns) (hw : 0 < w ∧ w < 65536) (hh : 0 < h ∧ h < 65536)
    {t : Name} {c : Word} {σ : Store} {d : Display} (hc : σ "color" 0 = .u16 c) (ht : t ≠ "sck")
    (hI : Idle σ d) :
    Ends P [.run (.call t "clear_screen" [])] (fun σ' d' => Idle σ' d' ∧
      d' = { d with
        cmd := 0x2C, args := [], x1 := 0, x2 := w - 1, y1 := 0, y2 := h - 1, x := 0, y := 0,
        px := fun a b => if a < w ∧ b < h then c.toNat else d.px a b } ∧
      Frame (t :: rectVars) σ σ') σ d := by
  refine Ends.call (fn := clearScreen w h) (hP.find rfl) rfl ?_
  simp only [clearScreen, proc, List.zip_nil_left, List.map_nil, List.nil_append]
  have hw1 : (BitVec.ofNat 16 w - 1).toNat = w - 1 := by bv_omega
  have hh1 : (BitVec.ofNat 16 h - 1).toNat = h - 1 := by bv_omega
  refine Ends.cons (draw_rect_spec hP (x1 := 0) (y1 := 0) (x2 := .ofNat 16 w - 1)
    (y2 := .ofNat 16 h - 1) (fun _ _ => by simp [Expr.eval, Op2.eval, Parser.u])
    (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) hc (by decide) hI) ?_
  rintro σ' d' ⟨hI', rfl, hF'⟩
  refine ret_idle hI' ht ⟨hI'.set ht, ?_, .set List.mem_cons_self
    (hF'.mono (List.subset_cons_of_subset t (by decide)))⟩
  have h0 : (0 : Word).toNat = 0 := rfl
  simp only [hw1, hh1, h0]
  congr 1
  funext a b
  split <;> split <;> omega

end Rect

end Lang.Lib
