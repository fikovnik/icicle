import Compile.Expr

/-! # The code of a statement

The proof is a forward simulation. The work list of `Lang.step` is a continuation. The simulation
relation `Rel` relates a source configuration to a machine state: the RAM holds the store
(`Holds`), and the code at `pc` with the stack implements the work list (`Code`). Each source step
maps to a run of zero or more instructions, and after the run `Rel` holds again.

* `zeros`: the number of source steps that take no instruction. The final theorem uses it to show
  that the machine time is unbounded.
* `Code`: the relation between a work list and a position in the code.
* `Step`: the machine simulates one source step. Only `input` reads the input word, thus `Step`
  gives the time at which the step reads the input word.
* `step_run`: the step lemma. -/

namespace Compile
open Isa Isa.Ports Lang

/-! ## Code blocks for statements -/

/-- The parts of `loop c s` at `pc`: the code `c`, a `jz` after it, the code `s` after the `jz`,
and a `jmp` after `s`. -/
theorem At.loop {rom : PAddr → Word} {pc : PAddr} {c s : List Instr}
    (h : At rom (Compile.loop c s) pc) :
    At rom c pc ∧ decode (rom (after pc c)) = .jz (.ofNat 12 (s.length + 2)) ∧
    At rom s (after pc c + 1) ∧
    decode (rom (after (after pc c + 1) s)) = .jmp (0 - .ofNat 12 (c.length + s.length + 1)) := by
  simp only [Compile.loop, Asm.ifNonzero, At, At.append, List.length_append,
    List.length_cons, List.length_nil] at h
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

/-- The targets of the two jumps of `loop c s`. The `jz` goes to the end, and the `jmp` goes back
to the start. Each equation is about addition modulo 4096, and `bv_omega` proves it. -/
theorem loop_addr {pc : PAddr} (c s : List Instr) :
    after pc c + .ofNat 12 (s.length + 2) = after pc (Compile.loop c s) ∧
    after (after pc c + 1) s + (0 - .ofNat 12 (c.length + s.length + 1)) = pc := by
  simp only [after, Compile.loop, Asm.ifNonzero, List.length_append, List.length_cons,
    List.length_nil]
  refine ⟨?_, ?_⟩ <;> bv_omega

/-- The start value and each element of a list are at most their `foldr max`. -/
theorem le_foldr_max {l : List Nat} {b : Nat} : b ≤ l.foldr max b ∧ ∀ y ∈ l, y ≤ l.foldr max b := by
  induction l with
  | nil => simp
  | cons z l ih =>
    simp only [List.foldr_cons, List.mem_cons]
    refine ⟨by omega, fun y hy => ?_⟩
    rcases hy with rfl | hy
    · omega
    · have := ih.2 y hy; omega

/-! ## Steps with no instruction -/

/-- The number of source steps with no instruction at the start of the work list `.run s :: k`,
if `k` starts with `n` such steps. A `skip` and a `seq` are such steps. A call with arguments is
one, and the write of its first argument comes after it. Each other statement starts with an
instruction. -/
def zero : Stmt → Nat → Nat
  | .skip, n => n + 1
  | .seq s₁ s₂, n => zero s₁ (zero s₂ n) + 1
  | .call _ _ (_ :: _), _ => 1
  | _, _ => 0

/-- The number of source steps with no instruction at the start of the work list. -/
def zeros : List Item → Nat
  | .run s :: k => zero s (zeros k)
  | _ => 0

/-- A source step that takes no instruction decreases `zeros`. Thus the source cannot take an
infinite sequence of such steps. The proof is a case split on the three statements. After a call
with arguments, the work list starts with the write of the first argument, and `zeros` is 0. -/
theorem zeros_step {P : Lang.Program} {w : Word} {c c' : Config} (hz : 0 < zeros c.1)
    (h : Lang.step P w c = .ok c') : zeros c'.1 < zeros c.1 := by
  obtain ⟨l, σ⟩ := c
  match l, hz with
  | .run .skip :: k, _ => cases h; simp [zeros, zero]
  | .run (.seq _ _) :: k, _ => cases h; simp [zeros, zero]
  | .run (.call x f (e :: args)) :: k, _ =>
    simp only [Lang.step] at h
    cases hf : P.fns.find? (·.name == f) with
    | none => simp [hf] at h
    | some fn =>
      cases hp : fn.params with
      | nil => simp [hf, hp] at h
      | cons p ps =>
        by_cases hl : args.length + 1 = fn.params.length
        · simp only [hf, List.length_cons, hl, ↓reduceIte] at h
          cases h
          simp [zeros, zero, hp]
        · simp [hf, hl] at h
  | [], hz | .ret _ _ :: _, hz | .run (.call _ _ []) :: _, hz | .run (.set _ _) :: _, hz
  | .run (.setIdx _ _ _) :: _, hz | .run (.ite _ _ _) :: _, hz | .run (.while _ _) :: _, hz
  | .run (.input _) :: _, hz => simp [zeros, zero] at hz

/-! ## The simulation relation -/

/-- `Code rom v fs k a stk`: the code at the address `a`, with the stack `stk`, implements the work
list `k`. The rules:

* `halt`: the empty work list is the halt loop `jmp 0`.
* `run`: the code of the statement `s` is at `a`, and the code after it implements the rest `k` of
  the work list. The stack has at most one word for each active call, and it has space for the
  words of `s`.
* `ret`: the code of the result `e` and `ret` are at `a`, and the return address `r` is on the
  stack. At `r`, the code writes the result to `x` and then implements the rest of the work list.
* `jmp`, `call`, and `drop`: one instruction before a position that implements `k` also
  implements `k`. `jmp` is the jump at the end of the `then` branch of an `if`, and the back jump
  of a `while`. `call` comes after the writes of the arguments. `drop` comes after the write of
  `setIdx`. -/
inductive Code (rom : PAddr → Word) (v : Name → Place) (fs : Fns) :
    List Item → PAddr → List Word → Prop where
  | halt {a stk} : decode (rom a) = .jmp 0 → stk.length ≤ 255 → Code rom v fs [] a stk
  | run {s k a stk} : At rom (stmt v fs s) a → stk.length ≤ rets k →
      stk.length + stmtDepth s ≤ 255 → Code rom v fs k (after a (stmt v fs s)) stk →
      Code rom v fs (.run s :: k) a stk
  | ret {x e k a r stk} : At rom (expr v e ++ [.ret]) a → stk.length + 1 + exprDepth e ≤ 255 →
      decode (rom (r.setWidth 12)) = put v x → Code rom v fs k (r.setWidth 12 + 1) stk →
      Code rom v fs (.ret x e :: k) a (r :: stk)
  | jmp {k a o stk} : decode (rom a) = .jmp o → Code rom v fs k (a + o) stk → Code rom v fs k a stk
  | call {k a b stk} : decode (rom a) = .call b →
      Code rom v fs k b ((a + 1).setWidth 16 :: stk) → Code rom v fs k a stk
  | drop {k a w stk} : decode (rom a) = .drop → stk.length < 255 → Code rom v fs k (a + 1) stk →
      Code rom v fs k a (w :: stk)

section Step
variable {P : Lang.Program} {rom : PAddr → Word} {v : Name → Place} {fs : Fns}

/-- The stack of `Code` has at most 255 words. Each rule states this bound, or gets it from its
premise. -/
theorem Code.stack_le {k : List Item} {a : PAddr} {stk : List Word}
    (h : Code rom v fs k a stk) : stk.length ≤ 255 := by
  induction h with
  | halt _ hd => exact hd
  | run _ _ hd _ _ => omega
  | ret _ hd _ _ _ => simp only [List.length_cons]; omega
  | jmp _ _ ih => exact ih
  | call _ _ ih => simp only [List.length_cons] at ih; omega
  | drop _ hd _ _ => simp only [List.length_cons]; omega

/-- The writes of the arguments of a call: each (parameter, argument) pair is a `set` item, and
the code of the pairs is the concatenated code of these items. The proof is an induction on the
pairs. -/
theorem Code.args {ps : List (Name × Expr)} {l : List Item} {a : PAddr} {stk : List Word}
    (h : At rom (ps.flatMap fun pe => expr v pe.2 ++ [put v pe.1]) a)
    (hd : ∀ pe ∈ ps, stk.length + exprDepth pe.2 ≤ 255) (hle : stk.length ≤ rets l)
    (hl : Code rom v fs l (after a (ps.flatMap fun pe => expr v pe.2 ++ [put v pe.1])) stk) :
    Code rom v fs (ps.map (fun pe => .run (.set pe.1 pe.2)) ++ l) a stk := by
  induction ps generalizing a with
  | nil => simpa [after_nil] using hl
  | cons pe ps ih =>
    rw [List.flatMap_cons, At.append] at h
    rw [List.flatMap_cons, after_append] at hl
    have hr : rets (ps.map (fun pe => .run (.set pe.1 pe.2)) ++ l) = rets l := by
      clear ih h hl hd; induction ps <;> simp [rets, *]
    rw [List.map_cons, List.cons_append]
    exact .run h.1 (by rw [hr]; exact hle) (hd pe List.mem_cons_self)
      (ih h.2 (fun q hq => hd q (List.mem_cons_of_mem pe hq)) hl)

/-- The simulation relation: the RAM holds the store, and the code at `pc` with the stack
implements the work list. -/
def Rel (P : Lang.Program) (rom : PAddr → Word) (v : Name → Place) (fs : Fns) (c : Config)
    (t : State) : Prop :=
  Holds P.ctx v c.2 t.ram ∧ Code rom v fs c.1 t.pc t.stack

/-- `Rel` ignores the input word. -/
theorem Rel.near {c : Config} {t s : State} (hL : Layout P.ctx v) (hn : Near t s)
    (h : Rel P rom v fs c t) : Rel P rom v fs c s := by
  obtain ⟨hpc, hst, hram⟩ := hn
  exact ⟨h.1.near hL hram, by rw [hpc, hst]; exact h.2⟩

/-! ## One source step on the machine -/

/-- `Step P rom v fs m t c`: from each state near `t`, the machine simulates the source step from
`c`. The step takes `k` instructions, at least `m`, and the source step receives the input word
`x d` of the input stream `x`. `k` and `d` do not depend on the input stream. For a new
configuration `c'`, the `k` instructions satisfy the stack premise, only the last one can write,
and `Rel` holds after them. For a trap, each instruction after `t` satisfies the stack premise and
keeps the RAM. -/
def Step (P : Lang.Program) (rom : PAddr → Word) (v : Name → Place) (fs : Fns) (m : Nat)
    (t : State) (c : Config) : Prop :=
  ∃ k d, m ≤ k ∧ d ≤ k ∧ ∀ x s, Near t s →
    match Lang.step P (x d) c with
    | .ok c' => Ran rom x s k ∧ Rel P rom v fs c' (Ports.run rom x s k)
    | .trap => ∀ n, Ran rom x s n
    | .wrong => True

/-- A step that does not read the input word reduces to `Does`: the result `r` is the same for
each input word. -/
theorem Does.step {m : Nat} {t : State} {c : Config} (hL : Layout P.ctx v)
    (h : Does rom m t (Rel P rom v fs) (Lang.step P 0 c))
    (hc : ∀ w, Lang.step P w c = Lang.step P 0 c) : Step P rom v fs m t c := by
  generalize Lang.step P 0 c = r at h hc
  cases r with
  | ok c' =>
    obtain ⟨k, t', hm, hs, hq⟩ := h
    refine ⟨k, 0, hm, Nat.zero_le _, fun x s hn => ?_⟩
    rw [hc]
    obtain ⟨hn', hran⟩ := hs x s hn
    exact ⟨hran, hq.near hL hn'⟩
  | trap =>
    -- The run to the halt loop and `n` iterations of the loop keep the RAM.
    obtain ⟨k, t', hs, hr, hh⟩ := h
    refine ⟨m, 0, Nat.le_refl _, Nat.zero_le _, fun x s hn => ?_⟩
    rw [hc]
    exact fun n j hj => ((hs.seq hr (hh.stay n)) x s hn).2 j (by omega)
  | wrong => exact ⟨m, 0, Nat.le_refl _, Nat.zero_le _, fun x _ _ => by rw [hc]; trivial⟩

/-- A run before `Step`: if a run from `t` keeps the RAM and reaches `t₁`, then `Step` from `t₁`
gives `Step` from `t`. The time of the input word shifts by the length `k₀` of the run. `Ran.add`
joins the two runs. -/
theorem Step.pre {m k₀ : Nat} {t t₁ : State} {c : Config} (hs : Step P rom v fs m t₁ c)
    (h : Spec rom k₀ t t₁) (hr : t₁.ram = t.ram) : Step P rom v fs m t c := by
  obtain ⟨k, d, hm, hd, H⟩ := hs
  refine ⟨k₀ + k, d + k₀, by omega, by omega, fun x s hn => ?_⟩
  obtain ⟨hn₁, hran₁⟩ := h x s hn
  have hram : ∀ a, a ≠ inAddr → (Ports.run rom x s k₀).ram a = s.ram a := fun a ha => by
    rw [hn₁.2.2 a ha, hr, hn.2.2 a ha]
  have H' := H (fun i => x (i + k₀)) _ hn₁
  revert H'
  cases Lang.step P (x (d + k₀)) c with
  | ok c' =>
    rintro ⟨hran, hrel⟩
    exact ⟨hran₁.add hram hran, by rw [run_add]; exact hrel⟩
  | trap => exact fun hall n j hj => (hran₁.add hram (hall n)) j (by omega)
  | wrong => exact fun _ => trivial

/-- The facts about the compiled program that the step lemma uses. The layout agrees with the
variables. The table gives the parameters of each function, and the code of each function is at
its address. The stack has space for one return address for each function, and for the words of
each function above them. -/
structure Compiled (P : Lang.Program) (rom : PAddr → Word) (v : Name → Place) (fs : Fns) :
    Prop where
  layout : Layout P.ctx v
  params : ∀ {f fn}, P.fns.find? (·.name == f) = some fn → (fs f).1 = fn.params
  code : ∀ {f fn}, P.fns.find? (·.name == f) = some fn → At rom (fnCode v fs fn) (fs f).2
  depth : ∀ {fn}, fn ∈ P.fns → P.fns.length + max (stmtDepth fn.body) (exprDepth fn.result) ≤ 255

/-! ## The step lemma -/

/-- `lw` at the input address reads the input word of the state. -/
theorem step_in {pc : PAddr} {st : List Word} {ram : DAddr → Word} {s : State} (x : Word)
    (h : decode (rom pc) = .lw) (hs : Near ⟨pc, inAddr :: st, ram⟩ s) :
    Near ⟨pc + 1, s.ram inAddr :: st, ram⟩ (Ports.step rom x s) := by
  obtain ⟨spc, sst, sram⟩ := s
  obtain ⟨hpc, hst, hram⟩ := hs
  simp only at hpc hst hram
  subst hpc hst
  refine ⟨by simp [Ports.step, Isa.step, h], ?_, fun b hb => ?_⟩
  · simp [Ports.step, Isa.step, h, Isa.read, dataWords, inAddr]
  · simp [Ports.step, Isa.step, h, hb, hram b hb]

/-- The step lemma for a statement `s` at the head of the work list. The code of `s` is at `a`,
and the code after it implements the rest `k`. Then the machine simulates the source step, with
at least one instruction unless `zero` counts the step.

The proof is a case split on the statement. Only `input` reads the input word, thus each other
statement reduces to `Does`, and the proof follows its case of `Lang.step` with `Does.bind`.
`skip`, `seq`, and a call with arguments take no instruction. A call with no argument executes
the instruction `call`. The new work list of a call has the writes of the arguments, the body,
and the `ret` item. Their code is the code of the call, the code of the function, and the code
after the call. -/
theorem run_step (hC : Compiled P rom v fs) {m : Nat} {s : Stmt} {k : List Item} {σ : Store}
    {a : PAddr} {stk : List Word} {ram : DAddr → Word} (hs : StmtOk P.ctx (P.fns.take m) s)
    (hk : ListOk P m k) (hσ : Holds P.ctx v σ ram) (hat : At rom (stmt v fs s) a)
    (hle : stk.length ≤ rets k) (hd : stk.length + stmtDepth s ≤ 255)
    (hk' : Code rom v fs k (after a (stmt v fs s)) stk) :
    Step P rom v fs (1 - zero s (zeros k)) ⟨a, stk, ram⟩ (.run s :: k, σ) := by
  have hL := hC.layout
  cases s
  case input y =>
    -- `push 0x403`, `lw`, and the write. The world writes the input word `x 0` after `push`.
    cases hs with | input hy => ?_
    have e : stmt v fs (.input y) = [.push 0x403, .lw, put v y] := rfl
    rw [e] at hat hk'
    simp only [At] at hat
    obtain ⟨hpush, hlw, hput, -⟩ := hat
    simp only [stmtDepth] at hd
    refine ⟨3, 0, by omega, by omega, fun x s hn => ?_⟩
    obtain ⟨hn₁, hr₁⟩ := spec_push (ram := ram) hpush (by omega) x s hn
    have hin : (Ports.run rom x s 1).ram inAddr = x 0 := by simp [Ports.run, Ports.step]
    have hn₂ := step_in (x 1) hlw hn₁
    rw [hin] at hn₂
    obtain ⟨hn₃, hr₃⟩ := spec_put hL hy hput (by omega) (fun i => x (i + 2)) _ hn₂
    refine ⟨fun j hj => ?_, (hσ.set hL hy Nat.one_pos).near hL hn₃.2.2, ?_⟩
    · match j, hj with
      | 0, _ => exact hr₁ 0 (by omega)
      | 1, _ =>
        refine ⟨⟨?_, ?_⟩, fun b hb => by rw [hn₁.2.2 b hb, hn.2.2 b hb]⟩
        · rw [hn₁.1, hn₁.2.1, hlw]
          simp [Instr.needs]
        · show (Ports.step rom (x 1) (Ports.run rom x s 1)).stack.length ≤ 255
          rw [hn₂.2.1]
          simp; omega
      | 2, _ =>
        refine ⟨(hr₃ 0 (by omega)).1, fun b hb => ?_⟩
        show (Ports.step rom (x 1) (Ports.run rom x s 1)).ram b = s.ram b
        rw [hn₂.2.2 b hb, hn.2.2 b hb]
    · have e3 : Ports.run rom x s 3 =
          Ports.run rom (fun i => x (i + 2)) (Ports.step rom (x 1) (Ports.run rom x s 1)) 1 := rfl
      rw [e3, hn₃.1, hn₃.2.1]
      simpa only [after_cons, after_nil] using hk'
  all_goals refine Does.step hL ?_ fun _ => rfl
  case skip =>
    rw [stmt, after_nil] at hk'
    exact Does.ok Spec.zero ⟨hσ, hk'⟩ (by simp [zero])
  case set x e =>
    -- The expression, then `swa` to the scalar `x`.
    cases hs with | set hx he => ?_
    simp only [stmt, At.append, At] at hat
    obtain ⟨hce, hsw, -⟩ := hat
    simp only [stmtDepth] at hd
    refine (expr_does hL hσ he hce (by omega)).andThen fun val => ?_
    refine Does.ok (spec_put hL hx hsw hk'.stack_le) ⟨hσ.set hL hx Nat.one_pos, ?_⟩
    simpa only [stmt, after_append, after_cons, after_nil] using hk'
  case setIdx x i e =>
    -- The index, the bounds check, the value, then `sw`. The `drop` of the address comes in the
    -- next step.
    cases hs with | setIdx hx hi he => ?_
    rename_i τ n
    simp only [stmt, At.append, At, after_append] at hat
    obtain ⟨⟨⟨hci, hcx⟩, hce⟩, hsw, hdr, -⟩ := hat
    simp only [stmtDepth] at hd
    have hn := hL.size hx
    have hb := hL.below hx
    refine (expr_does hL hσ hi hci (by omega)).andThen fun vi => ?_
    cases vi with
    | u16 w =>
      simp only [hx]
      have hidx := index_does (st := stk) (ram := ram) (w := w) hcx (by omega) (by omega)
      rw [hn] at hidx
      by_cases hw : w.toNat < n
      · simp only [hw, ↓reduceIte] at hidx ⊢
        obtain ⟨_, t₂, -, hs₁, rfl⟩ := hidx
        refine Does.pre hs₁ rfl ((expr_does hL hσ he hce
          (st := .ofNat 16 ((v x).1 + w.toNat) :: stk) (by simp only [List.length_cons]; omega)
          ).andThen fun ve => ?_)
        refine Does.ok (spec_sw hsw (by omega)) ⟨hσ.set hL hx hw, .drop hdr (by omega) ?_⟩
        simpa only [stmt, after_append, after_cons, after_nil] using hk'
      · simp only [hw, ↓reduceIte] at hidx ⊢
        exact hidx
    | bool _ | unit => trivial
  case seq s₁ s₂ =>
    cases hs with | seq h₁ h₂ => ?_
    simp only [stmt, At.append] at hat
    simp only [stmt, after_append] at hk'
    simp only [stmtDepth] at hd
    exact Does.ok Spec.zero
      ⟨hσ, .run hat.1 hle (by dsimp only; omega) (.run hat.2 hle (by dsimp only; omega) hk')⟩
      (by simp [zero])
  case ite c t e =>
    -- The condition and the `jz` of `cond`. The `then` branch ends with the `jmp` of `cond`.
    cases hs with | ite hc ht he => ?_
    simp only [stmt, At.append] at hat
    obtain ⟨hcc, hcond⟩ := hat
    obtain ⟨hjz, hct, hjmp, hce⟩ := At.cond hcond
    obtain ⟨a1, a2, a3⟩ := cond_addr (pc := after a (expr v c)) (stmt v fs t) (stmt v fs e)
    simp only [stmt, after_append] at hk'
    simp only [stmtDepth] at hd
    refine (expr_does hL hσ hc hcc (by omega)).andThen fun vc => ?_
    cases vc with
    | bool b =>
      refine Does.ok (spec_branch (st := stk) (ram := ram) (b := b) hjz hk'.stack_le) ⟨hσ, ?_⟩
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact .run hct hle (by omega) (.jmp hjmp (by rwa [a2]))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [a1]
        exact .run hce hle (by omega) (by rwa [a3])
    | u16 _ | unit => trivial
  case «while» c s =>
    -- The condition and the `jz`. The body ends with the `jmp` back to the condition.
    cases hs with | «while» hc hs₁ => ?_
    have hloop := Code.run hat hle hd hk'
    obtain ⟨hcc, hjz, hcs, hjmp⟩ := At.loop hat
    obtain ⟨a1, a2⟩ := loop_addr (pc := a) (expr v c) (stmt v fs s)
    simp only [stmtDepth] at hd
    refine (expr_does hL hσ hc hcc (by omega)).andThen fun vc => ?_
    cases vc with
    | bool b =>
      refine Does.ok (spec_branch (st := stk) (ram := ram) (b := b) hjz hk'.stack_le) ⟨hσ, ?_⟩
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact .run hcs (by simpa [rets] using hle) (by omega) (.jmp hjmp (by rwa [a2]))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [a1]
        exact hk'
    | u16 _ | unit => trivial
  case call x f args =>
    -- The new work list: the writes of the arguments, the body, and the `ret` item.
    cases hs with | call hf hx hlen hargs => ?_
    rename_i fn
    obtain ⟨hfind, j, hj, hfj⟩ := find?_take hf
    simp only [Lang.step, hfind, hlen, ↓reduceIte]
    have hfn := hC.code hfind
    rw [fnCode, List.append_assoc, At.append] at hfn
    have hB := hC.depth (List.mem_of_getElem? hfj)
    have hrets := hk.rets_le
    simp only [stmt, hC.params hfind, At.append, At] at hat
    obtain ⟨hargsAt, hcall, hput, -⟩ := hat
    simp only [stmt, hC.params hfind, after_append, after_cons, after_nil] at hk'
    simp only [stmtDepth] at hd
    -- The call pushes the return address `ra`, and `ret` goes to the write of the result.
    generalize hc : after a ((fn.params.zip args).flatMap fun pe => expr v pe.2 ++ [put v pe.1])
      = c at hcall hput hk'
    have hra : ((c + 1).setWidth 16 : Word).setWidth 12 = c + 1 := by simp
    have hbody : Code rom v fs (.run fn.body :: .ret x fn.result :: k) (fs f).2
        ((c + 1).setWidth 16 :: stk) :=
      .run hfn.1 (by simp only [rets, List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
        (.ret hfn.2 (by omega) (by rw [hra]; exact hput) (by rw [hra]; exact hk'))
    cases args with
    | nil =>
      -- No argument: the step executes the instruction `call`.
      have hp : fn.params = [] := List.eq_nil_of_length_eq_zero hlen.symm
      simp only [hp, List.zip_nil_left, List.flatMap_nil, after_nil] at hc
      subst hc
      simp only [hp, List.zip_nil_left, List.map_nil, List.nil_append]
      exact Does.ok (spec_call hcall (by omega)) ⟨hσ, hbody⟩
    | cons e args =>
      -- The step takes no instruction. The machine does the writes in the next steps.
      refine Does.ok Spec.zero ⟨hσ, Code.args hargsAt (fun pe hpe => ?_) (by simp [rets]; omega)
        (by rw [hc]; exact .call hcall hbody)⟩ (by simp [zero])
      have := (le_foldr_max (b := 1)).2 _ (List.mem_map_of_mem (f := exprDepth)
        (List.of_mem_zip hpe).2)
      dsimp only
      omega

/-- The step lemma for a `ret` item. The code of the result and `ret` is at `a`, and the return
address `r` is on the stack. The run is the expression, `ret`, and the write of the result to `x`
after the call. -/
theorem ret_step (hC : Compiled P rom v fs) {x : Name} {e : Expr} {τ : Ty} {k : List Item}
    {σ : Store} {a : PAddr} {r : Word} {stk : List Word} {ram : DAddr → Word}
    (hx : P.ctx x = some (τ, 1)) (he : HasType P.ctx e τ) (hσ : Holds P.ctx v σ ram)
    (hat : At rom (expr v e ++ [.ret]) a) (hd : stk.length + 1 + exprDepth e ≤ 255)
    (hput : decode (rom (r.setWidth 12)) = put v x)
    (hk : Code rom v fs k (r.setWidth 12 + 1) stk) :
    Step P rom v fs 1 ⟨a, r :: stk, ram⟩ (.ret x e :: k, σ) := by
  have hL := hC.layout
  rw [At.append] at hat
  refine Does.step hL ?_ fun _ => rfl
  refine (expr_does hL hσ he hat.1 (by simp; omega)).andThen fun val => ?_
  have hs := (spec_ret (ram := ram) (v := word val) hat.2.1 (by have := hk.stack_le; omega)).seq
    rfl (spec_put hL hx hput hk.stack_le)
  exact Does.ok hs ⟨hσ.set hL hx Nat.one_pos, hk⟩

/-- The step lemma. Let `Rel` hold for the configuration `(k, σ)` and the state `⟨a, stk, ram⟩`,
and let the work list be well typed. Then the machine simulates the source step (`Step`). The
step takes at least one instruction, unless `zeros k` counts it.

The proof is an induction on `Code`. A `jmp`, a `call`, or a `drop` adds one instruction before
the step (`Step.pre`). The empty work list takes one instruction of its halt loop, thus each step
after the end takes time. -/
theorem step_run (hC : Compiled P rom v fs) {m : Nat} {k : List Item} {σ : Store} {a : PAddr}
    {stk : List Word} {ram : DAddr → Word} (hk : ListOk P m k) (hσ : Holds P.ctx v σ ram)
    (hc : Code rom v fs k a stk) : Step P rom v fs (1 - zeros k) ⟨a, stk, ram⟩ (k, σ) := by
  induction hc generalizing m with
  | halt h0 hd =>
    have hh : Halts rom ⟨_, _, ram⟩ := ⟨h0, hd⟩
    exact Does.step hC.layout (Does.ok (hh.stay 1) ⟨hσ, .halt h0 hd⟩) fun _ => rfl
  | jmp hj hc' ih => exact (ih hk).pre (spec_jmp hj hc'.stack_le) rfl
  | call hj hc' ih =>
    exact (ih hk).pre (spec_call hj (by have := hc'.stack_le; simp at this; omega)) rfl
  | drop hj hlt _ ih => exact (ih hk).pre (spec_drop hj (by omega)) rfl
  | run hat hle hd hk' _ => cases hk with | run hs hk => exact run_step hC hs hk hσ hat hle hd hk'
  | ret hat hd hput hk' _ =>
    cases hk with | ret _ hx he _ => exact ret_step hC hx he hσ hat hd hput hk'

end Step

end Compile
