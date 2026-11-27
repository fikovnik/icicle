import Compile.Correct
import Lang.Ends

/-! # The display on the machine

The display reads the machine pins after every instruction. `compile_display` proves that
at time `t n` of `compile_correct`, this display matches the source display after `n` steps
(`Lang.exec`). As a result, every display property of a source run transfers to the machine
display.

The proof uses two facts. At time `t n`, RAM holds the source store (`compile_correct`),
and RAM keeps those words until time `t (n + 1)`. The machine outputs the pins of source
store `n` at every instruction in that interval. Because the display samples a bit only on
a rising edge of `sck`, `see` is idempotent. A second read of the same pin state changes
nothing (`see_see`). -/

namespace Compile
open Isa Isa.Ports Lang

/-- Extracts the `Ports.pins` bits from a machine state for the display model. -/
def view (s : State) : Lang.Pins := ⟨(Ports.pins s).dc, (Ports.pins s).mosi, (Ports.pins s).sck⟩

/-- Display `d` after it reads pins `p 0`, ..., `p (n - 1)` in order. -/
def reads (d : Display) (p : Nat → Lang.Pins) : Nat → Display
  | 0 => d
  | n + 1 => (reads d p n).see (p n)

theorem reads_succ (d : Display) (p : Nat → Lang.Pins) (n : Nat) :
    reads d p (n + 1) = (reads d p n).see (p n) := rfl

/-- After the display reads pins `q` once, repeated reads of `q` leave it unchanged. The
proof uses induction on the read count. -/
theorem reads_same {d : Display} {p : Nat → Lang.Pins} {q : Lang.Pins} {a : Nat} (k : Nat)
    (hp : ∀ j, j < k → p (a + j) = q) (hd : (reads d p a).see q = reads d p a) :
    reads d p (a + k) = reads d p a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, reads_succ, ih fun j hj => hp j (by omega), hp k (by omega), hd]

/-- Each port has its own storage place: its port address and a size of one word
(`layout_place`). -/
theorem place_port {P : Lang.Program} {x : Name} {q : Nat} (hx : P.ctx x = some (.u16, 1))
    (hq : ports.lookup x = some q) : place P x = (q, 1) := by
  simp only [Lang.Program.ctx, Option.map_eq_some_iff] at hx
  obtain ⟨var, hv, -⟩ := hx
  obtain ⟨p, hl, hc⟩ := layout_place (a := 0) hv
  rcases hc with ⟨h1, h2⟩ | ⟨h1, -⟩
  · rw [hq, Option.some.injEq] at h1
    obtain ⟨p1, p2⟩ := p
    simp only at h1 h2
    simp [place, hl, h1, h2]
  · rw [hq] at h1
    cases h1

/-- The three ports are scalars of type `u16`. The parser declares them in each program. -/
def PortsOk (P : Lang.Program) : Prop :=
  P.ctx "ctl" = some (.u16, 1) ∧ P.ctx "mosi" = some (.u16, 1) ∧ P.ctx "sck" = some (.u16, 1)

/-- When RAM holds a well-typed store, the machine pins match the store pins. `Holds` gives
each port word at its port address, and each port has type `u16`. -/
theorem view_eq {P : Lang.Program} (hp : PortsOk P) {σ : Store} {s : State}
    (hH : Holds P.ctx (place P) σ s.ram) (hσ : StoreOk P.ctx σ) : view s = pins σ := by
  -- The RAM word for a port equals the word of its value.
  have port : ∀ x q, P.ctx x = some (.u16, 1) → ports.lookup x = some q →
      s.ram (.ofNat 16 q) = Lang.word σ x := by
    intro x q hx hq
    have h := hH x .u16 1 0 hx Nat.one_pos
    simp only [adr, place_port hx hq, Nat.add_zero] at h
    obtain ⟨w, hw⟩ := Val.u16_of_ty (hσ x .u16 1 0 hx Nat.one_pos)
    rw [h, hw]
    simp [Lang.word, hw, Compile.word]
  show (⟨(s.ram (.ofNat 16 0x400))[0], (s.ram (.ofNat 16 0x401))[7],
    (s.ram (.ofNat 16 0x402))[0]⟩ : Lang.Pins) = Lang.pins σ
  rw [port "ctl" 0x400 hp.1 rfl, port "mosi" 0x401 hp.2.1 rfl, port "sck" 0x402 hp.2.2 rfl]
  rfl

/-- Relates the source run and its display step by step. Suppose `exec` reaches `(c, d)` in
`n` steps from the start. Then `Lang.run` reaches `c`, the machine display at time `t n`
equals `d`, and `d` already read the pins of `c`. The proof uses induction on `n`. Across
step `n`, the machine outputs the pins of store `n` (`view_eq`, `reads_same`), followed by
the pins of store `n + 1`. -/
theorem reads_exec {P : Lang.Program} (hP : ProgOk P) (hp : PortsOk P) {M : Nat → State}
    {t : Nat → Nat} {inp : Nat → Word} (ht0 : t 0 = 0) (hmono : ∀ n, t n ≤ t (n + 1))
    (hrun : ∀ n c, Lang.run P inp n = .ok c → Holds P.ctx (place P) c.2 (M (t n)).ram ∧
      ∀ j, t n ≤ j → j < t (n + 1) → ∀ a, a ≠ inAddr → (M j).ram a = (M (t n)).ram a)
    (n : Nat) (c : Config) (d : Display) (h : exec P inp n (P.init, {}) = .ok (c, d)) :
    Lang.run P inp n = .ok c ∧ reads {} (fun j => view (M (j + 1))) (t n) = d ∧
      d.see (pins c.2) = d := by
  induction n generalizing c d with
  | zero =>
    cases h
    refine ⟨rfl, by rw [ht0]; rfl, see_low rfl ?_⟩
    simp [Lang.pins, Lang.word, Lang.Program.init, hp.2.2, Ty.zero]
  | succ n ih =>
    rw [exec_add] at h
    rcases he : exec P inp n (P.init, {}) with ⟨c₀, d₀⟩ | _ | _ <;> rw [he] at h <;> try cases h
    obtain ⟨hr₀, hd₀, hs₀⟩ := ih c₀ d₀ he
    revert h
    show (Lang.step P (inp (0 + n)) c₀ >>= _) = _ → _
    rcases hs : Lang.step P (inp (0 + n)) c₀ with c₁ | _ | _ <;> intro h <;> cases h
    rw [Nat.zero_add] at hs
    have hr₁ : Lang.run P inp (n + 1) = .ok c := by rw [Lang.run, hr₀]; exact hs
    -- The machine pins at times `t n` and `t (n + 1)`.
    have ok₀ := (run_ok inp n hP).2 c₀ hr₀
    have ok₁ := (run_ok inp (n + 1) hP).2 c hr₁
    obtain ⟨H₀, hq⟩ := hrun n c₀ hr₀
    have v₀ := view_eq hp H₀ ok₀.2
    have v₁ := view_eq hp (hrun (n + 1) c hr₁).1 ok₁.2
    -- During the step interval, the machine outputs the pins of `c₀`.
    have hin : ∀ j, t n ≤ j → j < t (n + 1) → view (M j) = pins c₀.2 := by
      intro j h1 h2
      rw [← v₀]
      simp only [view, Ports.pins]
      rw [hq j h1 h2 _ (by decide), hq j h1 h2 _ (by decide), hq j h1 h2 _ (by decide)]
    refine ⟨hr₁, ?_, see_see _ _⟩
    obtain ⟨k, hk⟩ : ∃ k, t (n + 1) = t n + k := ⟨t (n + 1) - t n, by have := hmono n; omega⟩
    rw [← hd₀] at hs₀
    cases k with
    | zero =>
      -- No instruction: the two stores have the same pins.
      have hk : t (n + 1) = t n := by omega
      have e : Lang.pins c.2 = Lang.pins c₀.2 := by rw [← v₁, ← v₀, hk]
      rw [hk, e, ← hd₀, hs₀]
    | succ k =>
      rw [hk, ← Nat.add_assoc, reads_succ,
        reads_same k (fun j hj => hin _ (by omega) (by omega)) hs₀, Nat.add_assoc, ← hk, v₁, hd₀]

/-- Display correctness on the machine. Assume `P` compiles to `p` and all ports are `u16`
scalars. Let `x` be the input stream and `M j` be the state after `j` instructions. The
maps `t` and `r` from `compile_correct` satisfy an extra property. Suppose the source run
with inputs `x (r i)` reaches `(c, d)` after `n` steps. Then reading the machine pins after
each of the first `t n` instructions yields display `d`.

For the proof, `compile_correct` gives `t`, `r`, and the store in RAM, and `reads_exec`
gives the display. -/
theorem compile_display (P : Lang.Program) (p : Asm.Program) (hc : compile P = .ok p)
    (hp : PortsOk P) (x : Nat → Word) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M : Nat → State := Ports.run rom x ⟨0, [], fun _ => 0⟩
    ∃ t r : Nat → Nat,
      t 0 = 0 ∧ (∀ n, t n ≤ t (n + 1)) ∧ (∀ j, ∃ n, j < t n) ∧
      (∀ n, t n ≤ r n ∧ r n ≤ t (n + 1)) ∧
      ∀ n c d, exec P (fun i => x (r i)) n (P.init, {}) = .ok (c, d) →
        reads {} (fun j => view (M (j + 1))) (t n) = d := by
  intro rom M
  obtain ⟨t, r, ht0, hmono, hlim, hr, -, hrun⟩ := compile_correct P p hc x
  exact ⟨t, r, ht0, hmono, hlim, hr, fun n c d h => (reads_exec (compile_spec hc).1 hp ht0 hmono
    (fun n c hc' => ⟨(hrun n c hc').1, (hrun n c hc').2.1⟩) n c d h).2.1⟩

/-- Lifts an `Ends` specification to the machine. Assume the source run reaches work list
`l ++ k` with store `σ` and display `d` after `n` steps. Assume also that `l` ends from `σ`
and `d` with `Q`. Then for some `m`, `Q` holds for a store `σ'` and display `d'`. At time
`t (n + m)`, the machine display equals `d'`.

For the proof, `Ends` gives the `m` steps starting at step `n`. `exec_add` appends them to
the run from the start, and `reads_exec` gives the display. -/
theorem compile_ends (P : Lang.Program) (p : Asm.Program) (hc : compile P = .ok p)
    (hp : PortsOk P) (x : Nat → Word) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M : Nat → State := Ports.run rom x ⟨0, [], fun _ => 0⟩
    ∃ t r : Nat → Nat,
      t 0 = 0 ∧ (∀ n, t n ≤ t (n + 1)) ∧ (∀ j, ∃ n, j < t n) ∧
      (∀ n, t n ≤ r n ∧ r n ≤ t (n + 1)) ∧
      ∀ n l k σ d (Q : Store → Display → Prop),
        exec P (fun i => x (r i)) n (P.init, {}) = .ok ((l ++ k, σ), d) → Ends P l Q σ d →
        ∃ m σ' d', Q σ' d' ∧ reads {} (fun j => view (M (j + 1))) (t (n + m)) = d' := by
  intro rom M
  obtain ⟨t, r, ht0, hmono, hlim, hr, -, hrun⟩ := compile_correct P p hc x
  have R := reads_exec (compile_spec hc).1 hp ht0 hmono (M := M)
    (fun n c hc' => ⟨(hrun n c hc').1, (hrun n c hc').2.1⟩)
  refine ⟨t, r, ht0, hmono, hlim, hr, fun n l k σ d Q h hE => ?_⟩
  obtain ⟨m, σ', d', hm, hQ⟩ := hE (R n _ d h).2.2 (fun i => x (r (i + n))) k
  have h' : exec P (fun i => x (r i)) (n + m) (P.init, {}) = .ok ((k, σ'), d') := by
    rw [exec_add, h]
    exact hm
  exact ⟨m, σ', d', hQ, (R _ _ _ h').2.1⟩

/-- Display correctness on the computer with its memories, as in `compile_computer`. `M j`
is the ISA state after `2 * j` clock edges. The input word for step `i` comes from clock
edge `2 * r i + 1`. The proof follows `compile_display`. -/
theorem computer_display (P : Lang.Program) (p : Asm.Program) (hc : compile P = .ok p)
    (hp : PortsOk P) (x : Nat → Word) (s : Hw.Computer.State) (hph : s.regs.phase = false)
    (hs : s.abs = ⟨0, [], fun _ => 0⟩) :
    let M : Nat → State := fun j => (Hw.Computer.run Hw.Computer.fn p.rom x s (2 * j)).abs
    ∃ t r : Nat → Nat,
      t 0 = 0 ∧ (∀ n, t n ≤ t (n + 1)) ∧ (∀ j, ∃ n, j < t n) ∧
      (∀ n, t n ≤ r n ∧ r n ≤ t (n + 1)) ∧
      ∀ n c d, exec P (fun i => x (2 * r i + 1)) n (P.init, {}) = .ok (c, d) →
        reads {} (fun j => view (M (j + 1))) (t n) = d := by
  intro M
  obtain ⟨t, r, ht0, hmono, hlim, hr, -, hrun⟩ := compile_computer P p hc x s hph hs
  exact ⟨t, r, ht0, hmono, hlim, hr, fun n c d h => (reads_exec (compile_spec hc).1 hp ht0 hmono
    (fun n c hc' => ⟨(hrun n c hc').1, (hrun n c hc').2.1⟩) n c d h).2.1⟩

end Compile
