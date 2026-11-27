import Lang.Ends
import Lang.LibraryCore

/-! # The proofs of `send8`, `cmd`, `data`, and `data16`

* The bus is idle (`Idle`): the clock pin is low, and the display is at a byte boundary.
* The display: 8 clock pulses with the bits of `send8` deliver one byte (`byte_read`).
* The program: the 8 unrolled copies of the code for one bit give the 8 pulses (`clocks_ends`).
* `send8_spec`, `byte_spec`, `cmd_spec`, `data_spec`, and `data16_spec`: from an idle bus, the
  display receives the byte or the two bytes, and the bus is idle again. -/

namespace Lang.Lib
open Isa (Word)

/-- The bus is idle: the clock pin is low, and the display is at a byte boundary. -/
def Idle (σ : Store) (d : Display) : Prop := σ "sck" 0 = .u16 0 ∧ d.sck = false ∧ d.bits = []

/-- One clock pulse with the level `dc` on DC and the bit `m` on MOSI. -/
def pulse (dc : Bool) (d : Display) (m : Bool) : Display :=
  (d.see ⟨dc, m, true⟩).see ⟨dc, m, false⟩

/-- The MOSI bits of `send8`: bit 7 of the word, then bit 7 after each shift. -/
def bitsOf (w : Word) : Nat → List Bool
  | 0 => [w[7]]
  | n + 1 => w[7] :: bitsOf (w <<< 1) n

/-- `read` does not change the bits of the current byte. -/
theorem read_bits (d : Display) (dc : Bool) (b : Nat) : (d.read dc b).bits = d.bits := by
  unfold Display.read
  split
  · rfl
  · split <;> rfl

/-- `read` commutes with an update of the clock level and the bits, because it does not read or
change them. -/
theorem read_with (d : Display) (s : Bool) (bs : List Bool) (dc : Bool) (b : Nat) :
    ({ d with sck := s, bits := bs }).read dc b = { d.read dc b with sck := s, bits := bs } := by
  unfold Display.read
  split
  · rfl
  · dsimp only
    split <;> simp_all

/-- A pulse before the 8th bit of a byte appends the bit to the bits of the display. -/
theorem pulse_bit {d : Display} {dc m : Bool} (hs : d.sck = false) (hl : d.bits.length < 7) :
    pulse dc d m = { d with bits := d.bits ++ [m] } := by
  have : (d.bits ++ [m]).length ≠ 8 := by simp; omega
  simp only [pulse, Display.see, hs, Bool.not_false, Bool.and_self, ↓reduceIte, this,
    Bool.false_and, Bool.false_eq_true]

/-- The pulse of the 8th bit delivers the byte of the 8 bits, the first bit as the most significant
bit. -/
theorem pulse_last {d : Display} {dc m : Bool} (hs : d.sck = false) (hl : d.bits.length = 7) :
    pulse dc d m = { d.read dc ((d.bits ++ [m]).foldl (fun v (b : Bool) => 2 * v + b.toNat) 0) with
      bits := [] } := by
  have : (d.bits ++ [m]).length = 8 := by simp; omega
  simp only [pulse, Display.see, hs, Bool.not_false, Bool.and_self, ↓reduceIte, this,
    Bool.false_and, Bool.false_eq_true]
  rw [read_with]
  have hr := read_sck d dc ((d.bits ++ [m]).foldl (fun v (b : Bool) => 2 * v + b.toNat) 0)
  generalize d.read dc _ = r at hr ⊢
  rw [hr, hs]

/-- Pulses that do not complete a byte append their bits to the bits of the display. The proof is
by induction on the bits, with `pulse_bit` for each bit. -/
theorem pulses_bits {dc : Bool} (ms : List Bool) {d : Display} (hs : d.sck = false)
    (hl : d.bits.length + ms.length < 8) :
    ms.foldl (pulse dc) d = { d with bits := d.bits ++ ms } := by
  induction ms generalizing d with
  | nil => simp
  | cons m ms ih =>
    simp only [List.length_cons] at hl
    rw [List.foldl_cons, pulse_bit hs (by omega), ih (d := { d with bits := d.bits ++ [m] }) hs
      (by simp; omega)]
    simp

/-- The display receives a byte at a byte boundary: the partial bits of the byte do not change
the other fields. -/
theorem read_idle {d : Display} {dc : Bool} {v : Nat} (X : List Bool) (hb : d.bits = []) :
    { ({ d with bits := X }).read dc v with bits := [] } = d.read dc v := by
  show { ({ d with sck := d.sck, bits := X }).read dc v with bits := [] } = _
  rw [read_with]
  have h1 := read_sck d dc v
  have h2 := read_bits d dc v
  generalize d.read dc v = r at h1 h2 ⊢
  rw [hb] at h2
  rw [← h1, ← h2]

/-- The value of the bits of `send8` is the low byte of the word. -/
theorem bits_val (b : Word) :
    [b[7], b[6], b[5], b[4], b[3], b[2], b[1], b[0]].foldl (fun v (c : Bool) => 2 * v + c.toNat) 0 =
      b.toNat % 256 := by
  simp only [BitVec.getElem_eq_testBit_toNat, Nat.toNat_testBit, List.foldl_cons, List.foldl_nil]
  generalize b.toNat = n
  simp only [Nat.reducePow, Nat.pow_zero, Nat.div_one]
  omega

/-- Eight pulses with the bits of `send8` deliver one byte: bits 7 to 0 of the word. -/
theorem byte_read {d : Display} {dc : Bool} (b : Word) (hs : d.sck = false) (hb : d.bits = []) :
    (bitsOf b 7).foldl (pulse dc) d = d.read dc (b.toNat % 256) := by
  have e : bitsOf b 7 = [b[7], b[6], b[5], b[4], b[3], b[2], b[1]] ++ [b[0]] := by
    simp [bitsOf]
  rw [e, List.foldl_append, pulses_bits _ hs (by simp [hb]), List.foldl_cons, List.foldl_nil,
    pulse_last (d := { d with bits := d.bits ++ _ }) hs (by simp [hb]), ← bits_val, hb,
    List.nil_append]
  exact read_idle _ hb

/-! ## `send8` -/

section Send
variable {P : Program} {l : List Item} {Q : Store → Display → Prop}

/-- The pins after a write of `sck`. -/
theorem pins_sck (σ : Store) (w : Word) :
    pins (σ.set "sck" 0 (.u16 w)) = ⟨(pins σ).dc, (pins σ).mosi, w[0]⟩ := by
  simp [pins, word, Store.set]

/-- The pins after a write of `mosi`. -/
theorem pins_mosi (σ : Store) (w : Word) :
    pins (σ.set "mosi" 0 (.u16 w)) = ⟨(pins σ).dc, w[7], (pins σ).sck⟩ := by
  simp [pins, word, Store.set]

/-- `sck = 1; sck = 0` is one pulse with bit 7 of `mosi`, and it leaves the store unchanged. -/
theorem sck_pulse {σ : Store} {d : Display} {w : Word} (hm : σ "mosi" 0 = .u16 w)
    (hs : σ "sck" 0 = .u16 0#16) :
    (d.see (pins (σ.set "sck" 0 (.u16 1#16)))).see
        (pins ((σ.set "sck" 0 (.u16 1#16)).set "sck" 0 (.u16 0#16))) = pulse (pins σ).dc d w[7] ∧
      (σ.set "sck" 0 (.u16 1#16)).set "sck" 0 (.u16 0#16) = σ := by
  rw [Store.set_set, Store.set_self hs, pins_sck]
  simp [pulse, pins, word, hm, hs]

/-- The code of the bits: `clocks n` sends the `n + 1` bits of `bitsOf w n` to the display, and
the clock is low after it. The proof is by induction on `n`. The two writes of `sck` give a pulse
(`sck_pulse`). The shift of `mosi` does not change the display, because the clock stays low. -/
theorem clocks_ends (n : Nat) {σ : Store} {d : Display} {w : Word}
    (hm : σ "mosi" 0 = .u16 w) (hs : σ "sck" 0 = .u16 0#16)
    (h : Ends P l Q (σ.set "mosi" 0 (.u16 (w <<< n))) ((bitsOf w n).foldl (pulse (pins σ).dc) d)) :
    Ends P (.run (clocks n) :: l) Q σ d := by
  induction n generalizing σ d w with
  | zero =>
    refine Ends.seq (Ends.set rfl (Ends.set rfl ?_))
    rw [(sck_pulse (d := d) hm hs).1, (sck_pulse (d := d) hm hs).2]
    rw [BitVec.shiftLeft_zero, Store.set_self hm] at h
    exact h
  | succ n ih =>
    refine Ends.seq (Ends.set rfl (Ends.seq (Ends.set rfl (Ends.seq (Ends.set (v := .u16 (w <<< 1))
      ?_ ?_)))))
    · simp [Expr.eval, Op1.eval, Store.set, hm]
    rw [(sck_pulse (d := d) hm hs).1, (sck_pulse (d := d) hm hs).2, pins_mosi]
    have hσ : (pins σ).sck = false := by simp [pins, word, hs]
    rw [hσ, see_low (see_sck _ _) rfl]
    refine ih (w := w <<< 1) (by simp [Store.set]) (by simp [Store.set, hs]) ?_
    rw [Store.set_set, pins_mosi, ← BitVec.shiftLeft_add, Nat.add_comm 1 n]
    exact h

/-- A write to a variable that is not a port does not change the pins. -/
theorem pins_other {σ : Store} {x : Name} {i : Nat} {v : Val} (h : x ∉ ["ctl", "mosi", "sck"]) :
    pins (σ.set x i v) = pins σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  simp [pins, word, Store.set, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2]

/-- An idle display has sampled the pins of the store: the clock is low. -/
theorem Idle.see {σ : Store} {d : Display} (hI : Idle σ d) : d.see (pins σ) = d :=
  see_low hI.2.1 (by simp [pins, word, hI.1])

/-- A write to a variable other than `sck` keeps the bus idle. -/
theorem Idle.set {σ : Store} {d : Display} {x : Name} {i : Nat} {v : Val} (hI : Idle σ d)
    (hx : x ≠ "sck") : Idle (σ.set x i v) d :=
  ⟨by simp [Store.set, Ne.symm hx, hI.1], hI.2⟩

/-- `read` preserves `Idle`: the display stays at a byte boundary, with a low clock level. -/
theorem Idle.read {σ : Store} {d : Display} {dc : Bool} {b : Nat} (hI : Idle σ d) :
    Idle σ (d.read dc b) :=
  ⟨hI.1, (read_sck ..).trans hI.2.1, (read_bits ..).trans hI.2.2⟩

/-- On an idle bus, `x = e` for an `x` other than `sck` does not change the display. -/
theorem set_idle {σ : Store} {d : Display} {x : Name} {e : Expr} {v : Val} (hI : Idle σ d)
    (hx : x ≠ "sck") (he : e.eval P.ctx σ = .ok v) (h : Ends P l Q (σ.set x 0 v) d) :
    Ends P (.run (.set x e) :: l) Q σ d :=
  Ends.set he (by rw [(hI.set hx).see]; exact h)

/-- On an idle bus, the return of a call of a function of type `unit` writes the unit value to
`t`, and the display does not change. -/
theorem ret_idle {σ : Store} {d : Display} {t : Name} (hI : Idle σ d) (ht : t ≠ "sck")
    (h : Q (σ.set t 0 .unit) d) : Ends P [.ret t (.lit .unit)] Q σ d :=
  Ends.ret rfl (by rw [(hI.set ht).see]; exact Ends.nil h)

/-- A call of a library function runs its core term. -/
theorem Has.find {w h turns : Nat} {f : Name} {fn : Fn} (hP : Has P w h turns)
    (hf : (fns w h turns).find? (·.name == f) = some fn) : P.fns.find? (·.name == f) = some fn := by
  obtain ⟨rest, e⟩ := hP
  rw [e, List.find?_append, hf]
  rfl

/-- A call of a library function of type `unit` with one parameter `p` that is not a port: the
call writes the value of the argument to `p`, runs the body, and writes the unit value to `t`.
The write of `p` does not change the pins, thus the display does not change. -/
theorem call1 {w h turns : Nat} (hP : Has P w h turns) {f p : Name} {body : Stmt}
    (hf : (fns w h turns).find? (·.name == f) = some (proc f [p] body))
    (hp : p ∉ ["ctl", "mosi", "sck"]) {t : Name} {e : Expr} {v : Val} {σ : Store} {d : Display}
    (he : e.eval P.ctx σ = .ok v) (h : Ends P [.run body, .ret t (.lit .unit)] Q (σ.set p 0 v) d) :
    Ends P [.run (.call t f [e])] Q σ d :=
  Ends.stable fun hd =>
    Ends.call (hP.find hf) rfl (Ends.set he (by rw [pins_other hp, hd]; exact h))

/-- `send8(e)`: from an idle bus, the display receives bits 7 to 0 of the value `b` of `e`, with
the DC level from `ctl`. The bus is idle after the call. The call writes `b` to its parameter,
`b << 7` to `mosi`, and the unit value to `t`, and it changes no other variable. The proof:
`clocks_ends` gives the 8 pulses, and `byte_read` gives the byte. -/
theorem send8_spec {w h turns : Nat} (hP : Has P w h turns) {t : Name} {e : Expr} {b : Word}
    {σ : Store} {d : Display} (he : e.eval P.ctx σ = .ok (.u16 b)) (ht : t ≠ "sck")
    (hI : Idle σ d) :
    Ends P [.run (.call t "send8" [e])] (fun σ' d' => Idle σ' d' ∧
      d' = d.read (pins σ).dc (b.toNat % 256) ∧
      σ' = ((σ.set "send8.b" 0 (.u16 b)).set "mosi" 0 (.u16 (b <<< 7))).set t 0 .unit) σ d := by
  have hI₁ := hI.set (x := "send8.b") (i := 0) (v := .u16 b) (by decide)
  refine call1 hP rfl (by decide) he (Ends.seq (set_idle hI₁ (by decide) (v := .u16 b)
    (by simp [Expr.eval, Store.set]) ?_))
  have hI₂ := hI₁.set (x := "mosi") (i := 0) (v := .u16 b) (by decide)
  refine clocks_ends 7 (w := b) (by simp [Store.set]) hI₂.1 ?_
  rw [Store.set_set, pins_mosi, pins_other (by decide), byte_read b hI.2.1 hI.2.2]
  have hI₃ := (hI₁.set (x := "mosi") (i := 0) (v := .u16 (b <<< 7)) (by decide)).read
    (dc := (pins σ).dc) (b := b.toNat % 256)
  exact ret_idle hI₃ ht ⟨hI₃.set ht, rfl, rfl⟩

end Send

/-! ## The byte routines -/

section Bytes
variable {P : Program} {w h turns : Nat}

/-- The variables that `cmd`, `data`, and `send8` write. `_unit` receives the result of each call
of a function of type `unit` in the library. -/
def byteVars : List Name := ["cmd.b", "data.b", "ctl", "_unit", "send8.b", "mosi"]

/-- `cmd` and `data`: the control word `c` sets the DC level. From an idle bus, the display
receives bits 7 to 0 of the value `b` of `e` with this level. The bus is idle after the call, and
only the variables of `byteVars` and `t` change. The proof steps through the body, with
`send8_spec` for the call of `send8`. -/
theorem byte_spec (hP : Has P w h turns) {f : Name} {c : Nat}
    (hf : (fns w h turns).find? (·.name == f) = some (byte f c))
    (hfv : f ++ ".b" ∈ byteVars) (hfp : f ++ ".b" ∉ ["ctl", "mosi", "sck"]) {t : Name} {e : Expr}
    {b : Word} {σ : Store} {d : Display} (he : e.eval P.ctx σ = .ok (.u16 b)) (ht : t ≠ "sck")
    (hI : Idle σ d) :
    Ends P [.run (.call t f [e])] (fun σ' d' => Idle σ' d' ∧
      d' = d.read (BitVec.ofNat 16 c)[0] (b.toNat % 256) ∧ Frame (t :: byteVars) σ σ') σ d := by
  obtain ⟨h1, -, h3⟩ : f ++ ".b" ≠ "ctl" ∧ f ++ ".b" ≠ "mosi" ∧ f ++ ".b" ≠ "sck" := by
    simpa using hfp
  have hI₁ := hI.set (x := f ++ ".b") (i := 0) (v := .u16 b) h3
  refine call1 hP hf hfp he (Ends.seq (set_idle hI₁ (by decide) rfl ?_))
  have hI₂ := hI₁.set (x := "ctl") (i := 0) (v := .u16 (.ofNat 16 c)) (by decide)
  refine Ends.cons (send8_spec hP (t := "_unit") (b := b) (by simp [Expr.eval, Store.set, h1])
    (by decide) hI₂) ?_
  rintro σ₃ d₃ ⟨hI₃, rfl, rfl⟩
  have hdc : (pins ((σ.set (f ++ ".b") 0 (.u16 b)).set "ctl" 0 (.u16 (.ofNat 16 c)))).dc =
      (BitVec.ofNat 16 c)[0] := by simp [pins, word, Store.set]
  rw [hdc] at hI₃ ⊢
  refine ret_idle hI₃ ht ⟨hI₃.set ht, rfl, ?_⟩
  exact .set List.mem_cons_self (.set (by simp [byteVars]) (.set (by simp [byteVars])
    (.set (by simp [byteVars]) (.set (by simp [byteVars])
      (.set (List.mem_cons_of_mem _ hfv) .refl)))))

/-- `cmd(e)`: from an idle bus, the display receives bits 7 to 0 of the value `b` of `e` as a
command. -/
theorem cmd_spec (hP : Has P w h turns) {t : Name} {e : Expr} {b : Word} {σ : Store} {d : Display}
    (he : e.eval P.ctx σ = .ok (.u16 b)) (ht : t ≠ "sck") (hI : Idle σ d) :
    Ends P [.run (.call t "cmd" [e])] (fun σ' d' => Idle σ' d' ∧
      d' = d.read false (b.toNat % 256) ∧ Frame (t :: byteVars) σ σ') σ d :=
  byte_spec (f := "cmd") (c := 4) hP rfl (by decide) (by decide) he ht hI

/-- `data(e)`: from an idle bus, the display receives bits 7 to 0 of the value `b` of `e` as
data. -/
theorem data_spec (hP : Has P w h turns) {t : Name} {e : Expr} {b : Word} {σ : Store}
    {d : Display} (he : e.eval P.ctx σ = .ok (.u16 b)) (ht : t ≠ "sck") (hI : Idle σ d) :
    Ends P [.run (.call t "data" [e])] (fun σ' d' => Idle σ' d' ∧
      d' = d.read true (b.toNat % 256) ∧ Frame (t :: byteVars) σ σ') σ d :=
  byte_spec (f := "data") (c := 5) hP rfl (by decide) (by decide) he ht hI

/-- `data16(e)`: from an idle bus, the display receives the high byte and then the low byte of the
value `v` of `e` as data. The proof: two calls of `data` (`data_spec`). `data` does not write the
parameter `data16.w`, thus the second call reads `v` from it. -/
theorem data16_spec (hP : Has P w h turns) {t : Name} {e : Expr} {v : Word} {σ : Store}
    {d : Display} (he : e.eval P.ctx σ = .ok (.u16 v)) (ht : t ≠ "sck") (hI : Idle σ d) :
    Ends P [.run (.call t "data16" [e])] (fun σ' d' => Idle σ' d' ∧
      d' = (d.read true (v.toNat / 256)).read true (v.toNat % 256) ∧
      Frame (t :: "data16.w" :: byteVars) σ σ') σ d := by
  have hI₁ := hI.set (x := "data16.w") (i := 0) (v := .u16 v) (by decide)
  refine call1 hP rfl (by decide) he (Ends.seq ?_)
  refine Ends.cons (data_spec hP (b := v >>> 8) (by simp [Expr.eval, Store.set, Op1.eval])
    (by decide) hI₁) ?_
  rintro σ₂ d₂ ⟨hI₂, rfl, hF₂⟩
  refine Ends.cons (data_spec hP (b := v) (by simp [Expr.eval, hF₂ "data16.w" (by decide),
    Store.set]) (by decide) hI₂) ?_
  rintro σ₃ d₃ ⟨hI₃, rfl, hF₃⟩
  have hv : (v >>> 8).toNat % 256 = v.toNat / 256 := by
    have := v.isLt
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    omega
  refine ret_idle hI₃ ht ⟨hI₃.set ht, by rw [hv], ?_⟩
  exact .set List.mem_cons_self (Frame.trans (.set (by simp) .refl)
    ((hF₂.trans hF₃).mono (List.subset_cons_of_subset t (by decide))))

end Bytes

end Lang.Lib
