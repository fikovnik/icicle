import Compile.Stmt
import Hw.Computer

/-! # The correctness of the compiler

* The program: the variable layout, the function table, and the code in the ROM. `compile_spec`
  gives the facts that the step lemma uses, and `Rel` at the start.
* The schedule: the maps from source steps to machine times (`schedule`).
* `compile_correct`: the final theorem.
* `compile_computer`: the final theorem on the computer with its memories (`Hw.run_computer`). -/

namespace Compile
open Isa Isa.Ports Lang

/-! ## The code in the ROM -/

/-- The address after the code `c` at the address `a`, for a natural number `a`. -/
theorem after_ofNat (a : Nat) (c : List Instr) :
    after (.ofNat 12 a) c = .ofNat 12 (a + c.length) := by
  simp only [after]
  bv_omega

/-- A block of the program is in the ROM at its offset. The offset is below 2048, thus the
truncation to the 11-bit ROM address preserves it. The proof is an induction on the block. -/
theorem At.rom {p : Asm.Program} {pre c post : List Instr} (h : p.code = pre ++ c ++ post) :
    At (fun pc => p.rom (pc.setWidth 11)) c (.ofNat 12 pre.length) := by
  induction c generalizing pre with
  | nil => trivial
  | cons i c ih =>
    have hlen : pre.length < 2048 := by
      have := p.fits
      rw [h] at this
      simp only [List.length_append, List.length_cons, Asm.romSize] at this
      omega
    refine ⟨?_, ?_⟩
    · have e : ((BitVec.ofNat 12 pre.length).setWidth 11).toNat = pre.length := by simp; omega
      rw [Asm.Program.decode_rom, e, h]
      simp
    · have e : (BitVec.ofNat 12 pre.length + 1 : PAddr) = .ofNat 12 (pre ++ [i]).length := by
        simp only [List.length_append, List.length_singleton]
        bv_omega
      rw [e]
      exact ih (by rw [h]; simp)

/-- The code length of a statement does not depend on the addresses in the function table,
because `call` is one instruction for each address. The proof is an induction on the
statement. -/
theorem length_stmt {v : Name → Place} {fs fs' : Fns} (h : ∀ f, (fs f).1 = (fs' f).1)
    (s : Stmt) : (stmt v fs s).length = (stmt v fs' s).length := by
  induction s <;> simp [stmt, Compile.cond, Compile.loop, Asm.ifNonzero, *]

/-- `find?` by name gives the first element with this name. -/
theorem find?_eq {α : Type} {name : α → Name} {a : α} {l : List α} {x : Name} (h : name a = x) :
    (a :: l).find? (fun b => name b == x) = some a :=
  List.find?_cons_of_pos (by simpa using h)

/-- `find?` by name skips an element with a different name. -/
theorem find?_ne {α : Type} {name : α → Name} {a : α} {l : List α} {x : Name} (h : name a ≠ x) :
    (a :: l).find? (fun b => name b == x) = l.find? (fun b => name b == x) :=
  List.find?_cons_of_neg (by simpa using h)

/-- `lookup` skips a pair with a different name. -/
theorem lookup_ne {β : Type} {x y : Name} {b : β} {l : List (Name × β)} (h : y ≠ x) :
    ((y, b) :: l).lookup x = l.lookup x := by
  have : (x == y) = false := by simpa using Ne.symm h
  simp [List.lookup, this]

/-- The code length of a function does not depend on the addresses in the function table. -/
theorem length_fnCode {P : Lang.Program} {v : Name → Place} {as as' : List (Name × Nat)}
    {fn : Fn} : (fnCode v (table P as) fn).length = (fnCode v (table P as') fn).length := by
  simp only [fnCode, List.length_append]
  rw [length_stmt (fs := table P as) (fs' := table P as') (fun _ => rfl)]

/-- The code of the function `fn` is at its address in `addrs`, if the function codes are
contiguous from `a`. The proof is an induction on the function list. A function before `fn` has a
different name, thus `find?` and `lookup` skip it, and its code advances the address by its
length. -/
theorem addrs_find {rom : PAddr → Word} {code : Fn → List Instr} {len : Fn → Nat}
    (hlen : ∀ fn, len fn = (code fn).length) {fns : List Fn} {a : Nat} {f : Name} {fn : Fn}
    (hc : At rom (fns.map code).flatten (.ofNat 12 a)) (hf : fns.find? (·.name == f) = some fn) :
    At rom (code fn) (.ofNat 12 (((addrs len fns a).lookup f).getD 0)) := by
  induction fns generalizing a with
  | nil => cases hf
  | cons g fns ih =>
    rw [List.map_cons, List.flatten_cons, At.append, after_ofNat, ← hlen] at hc
    by_cases hg : g.name = f
    · rw [find?_eq hg, Option.some.injEq] at hf
      subst hf hg
      simpa [addrs, List.lookup] using hc.1
    · rw [find?_ne hg] at hf
      rw [addrs, lookup_ne hg]
      exact ih hc.2 hf

/-! ## The layout of the variables -/

/-- The port addresses: three names, each with its own address from `0x400` to `0x402`. -/
theorem ports_lookup {x : Name} {q : Nat} (h : ports.lookup x = some q) :
    (x = "ctl" ∧ q = 0x400) ∨ (x = "mosi" ∧ q = 0x401) ∨ (x = "sck" ∧ q = 0x402) := by
  simp only [ports, List.lookup] at h
  split at h <;> simp_all
  split at h <;> simp_all
  split at h <;> simp_all

/-- The place `p` of the variable `x` of `vs` in `layout vs a`. A port has its port address and
one word. Each other variable has its own word count, and lies between `a` and the end of the
data words of `vs`. The proof is an induction on `vs`. -/
theorem layout_place {vs : List Var} {a : Nat} {x : Name} {var : Var}
    (h : vs.find? (·.name == x) = some var) :
    ∃ p, (layout vs a).lookup x = some p ∧
      ((ports.lookup x = some p.1 ∧ p.2 = 1) ∨
       (ports.lookup x = none ∧ p.2 = var.size ∧ a ≤ p.1 ∧ p.1 + p.2 ≤ a + words vs)) := by
  induction vs generalizing a with
  | nil => cases h
  | cons w vs ih =>
    by_cases hw : w.name = x
    · rw [find?_eq hw, Option.some.injEq] at h
      subst h hw
      cases hq : ports.lookup w.name with
      | some q => exact ⟨(q, 1), by simp [layout, hq], .inl ⟨rfl, rfl⟩⟩
      | none =>
        exact ⟨(a, w.size), by simp [layout, hq],
          .inr ⟨rfl, rfl, Nat.le_refl _, by simp [words, hq]⟩⟩
    · rw [find?_ne hw] at h
      cases hq : ports.lookup w.name with
      | some q =>
        obtain ⟨p, hp, hc⟩ := ih (a := a) h
        have e : words (w :: vs) = words vs := by simp [words, hq]
        exact ⟨p, by rw [layout, hq, lookup_ne hw, hp], by rw [e]; exact hc⟩
      | none =>
        obtain ⟨p, hp, hc⟩ := ih (a := a + w.size) h
        have e : words (w :: vs) = w.size + words vs := by simp [words, hq]
        refine ⟨p, by rw [layout, hq, lookup_ne hw, hp], ?_⟩
        rcases hc with hc | ⟨h1, h2, h3, h4⟩
        · exact .inl hc
        · exact .inr ⟨h1, h2, by omega, by omega⟩

/-- Two distinct variables that are not ports occupy disjoint words in `layout vs a`. The proof
is an induction on `vs`. If the head variable is one of the two, it occupies the first words, and
`layout_place` places the words of the other one after them. -/
theorem layout_disjoint {vs : List Var} {a : Nat} {x y : Name} {vx vy : Var} {px py : Place}
    (hx : vs.find? (·.name == x) = some vx) (hy : vs.find? (·.name == y) = some vy) (hne : x ≠ y)
    (hpx : ports.lookup x = none) (hpy : ports.lookup y = none)
    (ex : (layout vs a).lookup x = some px) (ey : (layout vs a).lookup y = some py) :
    px.1 + px.2 ≤ py.1 ∨ py.1 + py.2 ≤ px.1 := by
  induction vs generalizing a with
  | nil => cases hx
  | cons w vs ih =>
    -- The other variable comes after `w`, and its words come after the words of `w`.
    have after_w : ∀ {z vz pz}, w.name ≠ z → ports.lookup z = none →
        (w :: vs).find? (·.name == z) = some vz →
        (layout (w :: vs) a).lookup z = some pz → ports.lookup w.name = none →
        a + w.size ≤ pz.1 := by
      intro z vz pz hwz hpz hz ez hq
      rw [find?_ne hwz] at hz
      rw [layout, hq, lookup_ne hwz] at ez
      obtain ⟨p, hp, hc⟩ := layout_place (a := a + w.size) hz
      rw [hp, Option.some.injEq] at ez
      subst ez
      rcases hc with ⟨h, -⟩ | ⟨-, -, h, -⟩
      · rw [hpz] at h; cases h
      · exact h
    by_cases h1 : w.name = x
    · subst h1
      rw [layout, hpx] at ex
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at ex
      subst ex
      exact .inl (after_w hne hpy hy ey hpx)
    · by_cases h2 : w.name = y
      · subst h2
        rw [layout, hpy] at ey
        simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at ey
        subst ey
        exact .inr (after_w (Ne.symm hne) hpx hx ex hpy)
      · rw [find?_ne h1] at hx
        rw [find?_ne h2] at hy
        cases hq : ports.lookup w.name <;> rw [layout, hq, lookup_ne h1] at ex <;>
          rw [layout, hq, lookup_ne h2] at ey <;> exact ih hx hy ex ey

/-- The layout of the compiler agrees with the variables, if the data words fit in the data
memory and each port has one word. A port has its own address from `0x400` to `0x402`, and each
other variable has its words below `0x400` (`layout_place`, `layout_disjoint`). -/
theorem layout_ok {P : Lang.Program} (hw : words P.vars ≤ 1024)
    (hp : ∀ x ∈ P.vars, (ports.lookup x.name).isSome → x.size = 1) : Layout P.ctx (place P) := by
  -- The variable of a name in the context, with its place.
  have hplace : ∀ {x τ n}, P.ctx x = some (τ, n) → ∃ var, P.vars.find? (·.name == x) = some var ∧
      var.size = n ∧ (layout P.vars 0).lookup x = some (place P x) ∧
      ((ports.lookup x = some (place P x).1 ∧ (place P x).2 = 1 ∧ n = 1) ∨
       (ports.lookup x = none ∧ (place P x).2 = n ∧ (place P x).1 + n ≤ 1024)) := by
    intro x τ n hx
    simp only [Lang.Program.ctx, Option.map_eq_some_iff, Prod.mk.injEq] at hx
    obtain ⟨var, hv, -, rfl⟩ := hx
    obtain ⟨p, hl, hc⟩ := layout_place (a := 0) hv
    have hpl : place P x = p := by simp [place, hl]
    have hname : var.name = x := by simpa using List.find?_some hv
    refine ⟨var, hv, rfl, by rw [hpl]; exact hl, ?_⟩
    rw [hpl]
    rcases hc with ⟨hq, h1⟩ | ⟨hq, h2, -, h4⟩
    · refine .inl ⟨hq, h1, hp var (List.mem_of_find?_eq_some hv) ?_⟩
      rw [hname, hq]; rfl
    · exact .inr ⟨hq, h2, by omega⟩
  -- The address of a port.
  have hport : ∀ {x q}, ports.lookup x = some q → 0x400 ≤ q ∧ q ≤ 0x402 := fun h => by
    rcases ports_lookup h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> decide
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx hy hi hj he => ?_⟩
  · obtain ⟨_, _, _, _, ⟨_, h, rfl⟩ | ⟨_, h, _⟩⟩ := hplace hx <;> exact h
  · obtain ⟨_, _, _, _, ⟨h, _, rfl⟩ | ⟨_, _, h⟩⟩ := hplace hx
    · have := hport h; omega
    · omega
  · rename_i x y τ τ' n n' i j
    by_cases hxy : x = y
    · subst hxy; exact ⟨rfl, by omega⟩
    · exfalso
      obtain ⟨vx, hvx, -, ex, ⟨qx, -, rfl⟩ | ⟨qx, sx, bx⟩⟩ := hplace hx <;>
      obtain ⟨vy, hvy, -, ey, ⟨qy, -, rfl⟩ | ⟨qy, sy, by'⟩⟩ := hplace hy
      · -- Two ports: the same address gives the same name.
        rcases ports_lookup qx with ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ | ⟨rfl, hx'⟩ <;>
        rcases ports_lookup qy with ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ | ⟨rfl, hy'⟩ <;>
        first | exact hxy rfl | omega
      · have := hport qx; omega
      · have := hport qy; omega
      · rcases layout_disjoint hvx hvy hxy qx qy ex ey with h | h <;> omega

/-! ## The program -/

/-- The facts about the compiled program: the program is well-typed, the ROM of `p` satisfies
`Compiled`, and `Rel` holds at the start. The ROM has the jump to `main` at address 0, the
functions from address 1, and `main` with its halt loop after them. -/
theorem compile_spec {P : Lang.Program} {p : Asm.Program} (h : compile P = .ok p) :
    ProgOk P ∧ ∃ fs, Compiled P (fun pc => p.rom (pc.setWidth 11)) (place P) fs ∧
      Rel P (fun pc => p.rom (pc.setWidth 11)) (place P) fs P.init ⟨0, [], fun _ => 0⟩ := by
  simp only [compile] at h
  split at h; · cases h
  rename_i hchk
  split at h; · cases h
  rename_i hw
  split at h; · cases h
  rename_i hB
  split at h; · cases h
  rename_i hport
  simp only [Asm.Program.ofCode] at h
  split at h
  case isFalse => cases h
  injection h with h
  have hcode := congrArg Asm.Program.code h
  simp only at hcode
  generalize has : addrs (fun fn => (fnCode (place P) (table P []) fn).length) P.fns 1 = as
    at hcode
  generalize hfns : (P.fns.map (fnCode (place P) (table P as))).flatten = fns at hcode
  generalize hmain : stmt (place P) (table P as) P.main = main at hcode
  -- The four parts of the code in the ROM.
  have hj := (At.rom (p := p) (pre := []) (c := [.jmp (.ofNat 12 (fns.length + 1))])
    (post := fns ++ main ++ [.jmp 0]) (by simp [← hcode])).1
  have hf := At.rom (p := p) (pre := [.jmp (.ofNat 12 (fns.length + 1))]) (c := fns)
    (post := main ++ [.jmp 0]) (by simp [← hcode])
  have hm := At.rom (p := p) (pre := .jmp (.ofNat 12 (fns.length + 1)) :: fns) (c := main)
    (post := [.jmp 0]) (by simp [← hcode])
  have hh := (At.rom (p := p) (pre := .jmp (.ofNat 12 (fns.length + 1)) :: fns ++ main)
    (c := [.jmp 0]) (post := []) (by simp [← hcode])).1
  simp only [List.length_cons, List.length_append, List.length_nil] at hj hf hm hh
  -- The stack bound of the compiler.
  simp only [stackBound] at hB
  have hD := le_foldr_max (l := P.fns.map fun f => max (stmtDepth f.body) (exprDepth f.result))
    (b := stmtDepth P.main)
  refine ⟨check_sound (by simpa using hchk), table P as,
    ⟨layout_ok (by omega) ?_, fun hf => by simp [table, hf], fun hf' => ?_, fun hfn => ?_⟩, ?_, ?_⟩
  · intro var hv hq
    simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, not_exists, not_and,
      Decidable.not_not] at hport
    exact hport var hv hq
  · -- The code of a function is at its address.
    subst hfns has
    exact addrs_find (fun fn => length_fnCode) hf hf'
  · have := hD.2 _ (List.mem_map_of_mem (f := fun f : Fn =>
      max (stmtDepth f.body) (exprDepth f.result)) hfn)
    omega
  · -- Each word of each variable is initially 0.
    intro x τ n i hx _
    simp only [Lang.Program.init, hx]
    cases τ <;> rfl
  · -- The jump to `main`, `main`, and its halt loop.
    show Code _ _ _ [.run P.main] 0 []
    refine .jmp hj ?_
    rw [show (0 : PAddr) + .ofNat 12 (fns.length + 1) = .ofNat 12 (fns.length + 1) by simp]
    subst hmain
    refine .run hm (Nat.le_refl _) (by simp; omega) (.halt ?_ (by simp))
    rwa [after_ofNat]

/-! ## The schedule -/

/-- `Quiet rom M J K`: before each instruction from time `J` to time `K` of the run `M`, the
stack premise of the hardware holds, and the RAM equals the RAM at time `J`, except for the input
word. -/
def Quiet (rom : PAddr → Word) (M : Nat → State) (J K : Nat) : Prop :=
  ∀ j, J ≤ j → j < K → StackOk 255 rom dataWords (M j) ∧
    ∀ a, a ≠ inAddr → (M j).ram a = (M J).ram a

/-- `Ran` from time `J` of a run implies `Quiet` from `J`: the state after `i` more instructions
is the state at time `J + i` (`run_add`). -/
theorem Ran.quiet {rom : PAddr → Word} {x : Nat → Word} {s₀ : State} {J k : Nat}
    (h : Ran rom (fun i => x (i + J)) (Ports.run rom x s₀ J) k) :
    Quiet rom (Ports.run rom x s₀) J (J + k) := by
  intro j h1 h2
  obtain ⟨i, rfl⟩ : ∃ i, j = J + i := ⟨j - J, by omega⟩
  rw [run_add]
  exact h i (by omega)

section Schedule
variable {P : Lang.Program} {rom : PAddr → Word} {M : Nat → State} {x : Nat → Word}
  {I : Config → Nat → Prop}

/-- `Good c j k d`: the source step from `c` at time `j` takes `k` instructions and reads the
input word `x (d + j)`, with `d ≤ k`. A step with zero instructions is a step that `zeros` counts.
If the step gives a new configuration, the `k` instructions are `Quiet`, and `I` holds after
them. If the step traps, each later instruction is `Quiet`. -/
def Good (P : Lang.Program) (rom : PAddr → Word) (M : Nat → State) (x : Nat → Word)
    (I : Config → Nat → Prop) (c : Config) (j k d : Nat) : Prop :=
  (k = 0 → 0 < zeros c.1) ∧ d ≤ k ∧
    match Lang.step P (x (d + j)) c with
    | .ok c' => Quiet rom M j (j + k) ∧ I c' (j + k)
    | .trap => ∀ K, Quiet rom M j K
    | .wrong => False

/-- One step of the schedule: the time and the result of the source after one more step. `f c j`
gives `k` and `d` for the step from `c` at time `j`. After a trap, each step takes one
instruction, and the result does not change. -/
def advance (P : Lang.Program) (x : Nat → Word) (f : Config → Nat → Nat × Nat) :
    Nat × Res Config → Nat × Res Config
  | (j, .ok c) => (j + (f c j).1, Lang.step P (x ((f c j).2 + j)) c)
  | (j, r) => (j + 1, r)

/-- The time and the result of the source after `n` steps. -/
def sched (P : Lang.Program) (x : Nat → Word) (f : Config → Nat → Nat × Nat) :
    Nat → Nat × Res Config
  | 0 => (0, .ok P.init)
  | n + 1 => advance P x f (sched P x f n)

/-- The invariant of the schedule: `I` holds for a configuration, and the stack premise holds at
each time after a trap. -/
def Inv (rom : PAddr → Word) (M : Nat → State) (I : Config → Nat → Prop) :
    Nat × Res Config → Prop
  | (j, .ok c) => I c j
  | (j, .trap) => ∀ i, j ≤ i → StackOk 255 rom dataWords (M i)
  | (_, .wrong) => False

/-- The time of the input word of the step after `p`. -/
def inTime (f : Config → Nat → Nat × Nat) : Nat × Res Config → Nat
  | (j, .ok c) => (f c j).2 + j
  | (j, _) => j

/-- One step of the schedule preserves the invariant. The time of its input word is in its
interval, and the stack premise holds at each time of the interval. The proof is a case split on
the result of the source step, with `Good`. -/
theorem advance_inv {f : Config → Nat → Nat × Nat}
    (hf : ∀ c j, I c j → Good P rom M x I c j (f c j).1 (f c j).2) {p : Nat × Res Config}
    (h : Inv rom M I p) : Inv rom M I (advance P x f p) ∧ p.1 ≤ inTime f p ∧
      inTime f p ≤ (advance P x f p).1 ∧
      ∀ i, p.1 ≤ i → i < (advance P x f p).1 → StackOk 255 rom dataWords (M i) := by
  obtain ⟨j, _ | _ | _⟩ := p
  case ok c =>
    obtain ⟨-, hd, hm⟩ := hf c j h
    simp only [advance, inTime]
    revert hm
    cases Lang.step P (x ((f c j).2 + j)) c with
    | ok c' => exact fun hm => ⟨hm.2, by omega, by omega, fun i h1 h2 => (hm.1 i h1 h2).1⟩
    | trap =>
      exact fun hm => ⟨fun i hi => (hm (i + 1) i (by omega) (by omega)).1, by omega, by omega,
        fun i h1 h2 => (hm _ i h1 h2).1⟩
    | wrong => exact False.elim
  case trap =>
    exact ⟨fun i hi => h i (by omega), Nat.le_refl _, by simp [advance, inTime],
      fun i h1 _ => h i h1⟩
  case wrong => exact h.elim

/-- The time of the schedule is unbounded. A step of the schedule takes one instruction or more,
unless it is a source step that `zeros` counts. Such a step decreases `zeros` (`zeros_step`),
thus a step with an instruction comes after finitely many of them. The proof is a strong induction
on `zeros`. -/
theorem sched_grows {f : Config → Nat → Nat × Nat}
    (hf : ∀ c j, I c j → Good P rom M x I c j (f c j).1 (f c j).2)
    (hinv : ∀ n, Inv rom M I (sched P x f n)) (n : Nat) :
    ∃ n', (sched P x f n).1 < (sched P x f n').1 := by
  generalize hz : (match (sched P x f n).2 with | .ok c => zeros c.1 | _ => 0) = z
  induction z using Nat.strongRecOn generalizing n with
  | ind z ih =>
    have hn := hinv n
    rcases hp : sched P x f n with ⟨j, c | _ | _⟩
    · -- The result is a configuration `c`.
      rw [hp] at hn hz
      obtain ⟨hz₀, -, hm⟩ := hf c j hn
      by_cases hk : (f c j).1 = 0
      · -- A step with no instruction: the next step starts at the same time.
        revert hm
        rcases hr : Lang.step P (x ((f c j).2 + j)) c with c' | _ | _
        · intro _
          have hlt := zeros_step (hz₀ hk) hr
          obtain ⟨n', h'⟩ := ih (zeros c'.1) (by simp at hz; omega) (n + 1)
            (by simp [sched, hp, advance, hr])
          exact ⟨n', by simpa [sched, hp, advance, hk] using h'⟩
        · exact fun _ => ⟨n + 2, by simp [sched, hp, advance, hr, hk]⟩
        · exact False.elim
      · exact ⟨n + 1, by simp [sched, hp, advance]; omega⟩
    · exact ⟨n + 1, by simp [sched, hp, advance]⟩
    · rw [hp] at hn
      exact hn.elim

/-- From the step lemma to the maps `t` and `r`. Let `I` hold at the start, and let each step
from a configuration that satisfies `I` be `Good` for some `k` and `d`. Then the schedule gives
the maps `t` (the time of each source step) and `r` (the time of its input word). The time is
unbounded (`sched_grows`). Each machine time is in the interval of a source step, thus the stack
premise holds at each time. -/
theorem schedule (h0 : I P.init 0) (hs : ∀ c j, I c j → ∃ k d, Good P rom M x I c j k d) :
    ∃ t r : Nat → Nat, t 0 = 0 ∧ (∀ n, t n ≤ t (n + 1)) ∧ (∀ j, ∃ n, j < t n) ∧
      (∀ n, t n ≤ r n ∧ r n ≤ t (n + 1)) ∧ (∀ j, StackOk 255 rom dataWords (M j)) ∧
      ∀ n c, Lang.run P (fun i => x (r i)) n = .ok c → I c (t n) ∧
        Quiet rom M (t n) (t (n + 1)) ∧
        (Lang.step P (x (r n)) c = .trap → ∀ K, Quiet rom M (t n) K) := by
  -- A choice of `k` and `d` for each configuration and time.
  have : ∀ c j, Decidable (I c j) := fun _ _ => Classical.propDecidable _
  obtain ⟨f, hf⟩ : ∃ f : Config → Nat → Nat × Nat,
      ∀ c j, I c j → Good P rom M x I c j (f c j).1 (f c j).2 :=
    ⟨fun c j => if h : I c j then ((hs c j h).choose, (hs c j h).choose_spec.choose) else (0, 0),
      fun c j h => by simp only [h, ↓reduceDIte]; exact (hs c j h).choose_spec.choose_spec⟩
  have hinv : ∀ n, Inv rom M I (sched P x f n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (advance_inv hf ih).1
  have hnext := fun n => advance_inv hf (hinv n)
  -- The source run is the result of the schedule.
  have hrun : ∀ n, Lang.run P (fun i => x (inTime f (sched P x f i))) n = (sched P x f n).2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Lang.run, ih]
      show _ = (advance P x f (sched P x f n)).2
      rcases sched P x f n with ⟨j, c | _ | _⟩ <;> rfl
  -- The stack premise holds at each time before the time of step `n`.
  have hstack : ∀ n j, j < (sched P x f n).1 → StackOk 255 rom dataWords (M j) := by
    intro n
    induction n with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ n ih =>
      intro j hj
      by_cases h : j < (sched P x f n).1
      · exact ih j h
      · exact (hnext n).2.2.2 j (by omega) hj
  -- The time is unbounded.
  have hlim : ∀ j, ∃ n, j < (sched P x f n).1 := by
    intro j
    induction j with
    | zero =>
      obtain ⟨n, h⟩ := sched_grows hf hinv 0
      exact ⟨n, by simpa [sched] using h⟩
    | succ j ih =>
      obtain ⟨n, h⟩ := ih
      obtain ⟨n', h'⟩ := sched_grows hf hinv n
      exact ⟨n', by omega⟩
  refine ⟨fun n => (sched P x f n).1, fun n => inTime f (sched P x f n), rfl,
    fun n => Nat.le_trans (hnext n).2.1 (hnext n).2.2.1, hlim,
    fun n => ⟨(hnext n).2.1, (hnext n).2.2.1⟩, fun j => ?_, fun n c hc => ?_⟩
  · obtain ⟨n, hn⟩ := hlim j
    exact hstack n j hn
  · -- A configuration of the source run.
    rw [hrun] at hc
    have hn := hinv n
    show I c (sched P x f n).1 ∧ Quiet rom M (sched P x f n).1 (advance P x f (sched P x f n)).1 ∧
      (Lang.step P (x (inTime f (sched P x f n))) c = .trap → ∀ K, Quiet rom M (sched P x f n).1 K)
    rcases hp : sched P x f n with ⟨j, c' | _ | _⟩ <;> rw [hp] at hc <;> cases hc
    rw [hp] at hn
    obtain ⟨-, -, hm⟩ := hf c j hn
    simp only [inTime, advance]
    revert hm
    cases Lang.step P (x ((f c j).2 + j)) c with
    | ok c' => exact fun hm => ⟨hn, hm.1, fun h => by cases h⟩
    | trap => exact fun hm => ⟨hn, hm _, fun _ => hm⟩
    | wrong => exact False.elim

end Schedule

/-! ## The final theorem -/

/-- The correctness of the compiler. Let `P` compile to `p`. Let `x` be the input stream, and let
`M j` be the state after `j` instructions from the start state. Then two maps go from source steps
to machine times: `t n` is the time of step `n`, and `r n` is the time of the input word of step
`n`.

* `t` starts at 0, is monotone, and is unbounded. Thus each machine time is in an interval
  `[t n, t (n + 1))`.
* The input word of step `n` is `x (r n)`, from the interval of the step.
* Before each instruction, the stack premise of the hardware holds.
* If the source run with these input words gives a configuration `c` after `n` steps, then the
  RAM of `M (t n)` holds the store of `c`. In the interval of step `n`, the RAM keeps its value at
  `t n`, except for the input word. Thus the pins change at most once in each interval, at its
  end.
* If the next source step traps, the RAM keeps its value at `t n` for each later time, except for
  the input word.

A step can start with jumps or other instructions, for example the jump at the end of a `then`
branch, a `call`, or the `drop` of `setIdx`. Thus the input word is `x (t n + d)`, where `d` is
the number of these instructions before the code of `input`. It is not always `x (t n)`.

The proof: `compile_spec` gives the facts about the code and `Rel` at the start. The step lemma
`step_run`, with `progress` and `preservation`, gives `Good` for each step. `schedule` gives the
maps. -/
theorem compile_correct (P : Lang.Program) (p : Asm.Program) (hc : compile P = .ok p)
    (x : Nat → Word) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M : Nat → State := Ports.run rom x ⟨0, [], fun _ => 0⟩
    ∃ t r : Nat → Nat,
      t 0 = 0 ∧ (∀ n, t n ≤ t (n + 1)) ∧ (∀ j, ∃ n, j < t n) ∧
      (∀ n, t n ≤ r n ∧ r n ≤ t (n + 1)) ∧
      (∀ j, StackOk 255 rom dataWords (M j)) ∧
      ∀ n c, Lang.run P (fun i => x (r i)) n = .ok c →
        Holds P.ctx (place P) c.2 (M (t n)).ram ∧
        (∀ j, t n ≤ j → j < t (n + 1) → ∀ a, a ≠ inAddr → (M j).ram a = (M (t n)).ram a) ∧
        (Lang.step P (x (r n)) c = .trap →
          ∀ j, t n ≤ j → ∀ a, a ≠ inAddr → (M j).ram a = (M (t n)).ram a) := by
  intro rom M
  obtain ⟨hP, fs, hC, h0⟩ := compile_spec hc
  -- The invariant at the time `j`: `Rel` and the types.
  let I : Config → Nat → Prop := fun c j => Rel P rom (place P) fs c (M j) ∧ Ok P c
  have hs : ∀ c j, I c j → ∃ k d, Good P rom M x I c j k d := by
    rintro ⟨l, σ⟩ j ⟨hR, hok⟩
    obtain ⟨⟨m, hk⟩, -⟩ := id hok
    obtain ⟨k, d, hm, hd, H⟩ := step_run hC hk hR.1 hR.2
    refine ⟨k, d, fun h => by omega, hd, ?_⟩
    have H' := H (fun i => x (i + j)) (M j) ⟨rfl, rfl, fun _ _ => rfl⟩
    revert H'
    rcases hr : Lang.step P (x (d + j)) (l, σ) with c' | _ | _
    · rintro ⟨hran, hrel⟩
      refine ⟨hran.quiet, ?_, preservation hP hok hr⟩
      show Rel P rom (place P) fs c' (Ports.run rom x _ (j + k))
      rw [run_add]
      exact hrel
    · exact fun hall K i h1 h2 => (hall K).quiet i h1 (by omega)
    · exact fun _ => progress hP hok hr
  obtain ⟨t, r, ht0, hmono, hlim, hr, hstack, hrun⟩ := schedule (I := I) ⟨h0, init_ok hP⟩ hs
  refine ⟨t, r, ht0, hmono, hlim, hr, hstack, fun n c hc => ?_⟩
  obtain ⟨⟨hR, -⟩, hq, htrap⟩ := hrun n c hc
  exact ⟨hR.1, fun j h1 h2 => (hq j h1 h2).2,
    fun ht j hj a ha => (htrap ht (j + 1) j hj (by omega)).2 a ha⟩

/-- The correctness of the compiler on the computer with its memories. The computer starts at a
fetch cycle, in a state that abstracts to the ISA start state, and `x e` is the input word of the
clock edge `e`. `M j` is the ISA state of the computer after `2 * j` clock edges. Then the
statement of `compile_correct` holds for `M` and for the input words at the second edge of each
instruction, `x (2 * i + 1)`.

The proof: `compile_correct` gives the stack premise before each instruction of the ISA run. Thus
`Hw.run_computer` shows that `M j` is the ISA state after `j` instructions, for each `j`. -/
theorem compile_computer (P : Lang.Program) (p : Asm.Program) (hc : compile P = .ok p)
    (x : Nat → Word) (s : Hw.Computer.State) (hp : s.regs.phase = false)
    (hs : s.abs = ⟨0, [], fun _ => 0⟩) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M : Nat → State := fun j => (Hw.Computer.run Hw.Computer.fn p.rom x s (2 * j)).abs
    ∃ t r : Nat → Nat,
      t 0 = 0 ∧ (∀ n, t n ≤ t (n + 1)) ∧ (∀ j, ∃ n, j < t n) ∧
      (∀ n, t n ≤ r n ∧ r n ≤ t (n + 1)) ∧
      (∀ j, StackOk 255 rom dataWords (M j)) ∧
      ∀ n c, Lang.run P (fun i => x (2 * r i + 1)) n = .ok c →
        Holds P.ctx (place P) c.2 (M (t n)).ram ∧
        (∀ j, t n ≤ j → j < t (n + 1) → ∀ a, a ≠ inAddr → (M j).ram a = (M (t n)).ram a) ∧
        (Lang.step P (x (2 * r n + 1)) c = .trap →
          ∀ j, t n ≤ j → ∀ a, a ≠ inAddr → (M j).ram a = (M (t n)).ram a) := by
  intro rom M
  have h := compile_correct P p hc (fun i => x (2 * i + 1))
  have hok : ∀ j, StackOk 255 rom dataWords
      (Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ j) := by
    obtain ⟨_, _, -, -, -, -, hok, -⟩ := h
    exact hok
  have e : M = Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ := by
    funext j
    rw [← hs]
    exact Hw.run_computer p.rom x s j hp fun i _ => by rw [hs]; exact hok i
  rw [e]
  exact h

end Compile
