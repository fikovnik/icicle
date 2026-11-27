import Isa.Ports
import Isa.Stack

/-! # Runs of the machine

This file is the base of the compiler proof: code in the ROM, and runs of the ISA with ports. It
is independent of the source language.

* `At rom c a`: the ROM holds the block `c` from the address `a`. `after a c` is the address after
  the block.
* `Ran rom x s k`: the first `k` instructions from `s` satisfy the stack premise of the hardware,
  and each one sees the RAM of `s`, except for the input word.
* `Spec rom k t t'`: `k` instructions go from `t` to `t'`, and only the last one can write to the
  RAM. Its composition lemma is `Spec.seq`.
* One lemma for each instruction that the compiler uses.
* `Halts`: a halt loop `jmp 0`.

The world writes the input word after each instruction. Thus a statement about a run cannot
fix the input word of its final state. `Near` ignores the input word. -/

namespace Compile
open Isa Isa.Ports

/-! ## Code in the ROM -/

/-- The address after the code `c` at the address `a`. An address has 12 bits, thus the sum wraps
around modulo 4096. -/
def after (a : PAddr) (c : List Instr) : PAddr := a + .ofNat 12 c.length

/-- `At rom c a`: the ROM holds the instructions `c` from the address `a`. The definition is a
recursion on `c`, thus `simp only [At]` unfolds it on a concrete block to one equation for each
instruction. -/
def At (rom : PAddr → Word) : List Instr → PAddr → Prop
  | [], _ => True
  | i :: c, a => decode (rom a) = i ∧ At rom c (a + 1)

/-- The address after the empty code is the start address. -/
theorem after_nil (a : PAddr) : after a [] = a := by
  simp [after]

/-- The address after `i :: c` at `a` is the address after `c` at `a + 1`. Addition modulo 4096
is associative, and `bv_omega` proves it. -/
theorem after_cons (a : PAddr) (i : Instr) (c : List Instr) :
    after a (i :: c) = after (a + 1) c := by
  simp only [after, List.length_cons]
  bv_omega

/-- The address after `c ++ d` is the address after `d`, which starts after `c`. The proof is the
same as for `after_cons`. -/
theorem after_append (a : PAddr) (c d : List Instr) : after a (c ++ d) = after (after a c) d := by
  simp only [after, List.length_append]
  bv_omega

/-- The append lemma of `At`: the code `c ++ d` is at `a` if and only if `c` is at `a` and `d` is
at the address after `c`. The proof is an induction on `c`. Each instruction advances the start
address by one, and `after_cons` gives the same address after it. -/
theorem At.append {rom : PAddr → Word} {c d : List Instr} {a : PAddr} :
    At rom (c ++ d) a ↔ At rom c a ∧ At rom d (after a c) := by
  induction c generalizing a with
  | nil => simp [At, after_nil]
  | cons i c ih => simp [At, ih, after_cons, and_assoc]

/-! ## Runs -/

/-- `Near t s`: the state `s` equals the state `t`, except possibly at the input word. -/
def Near (t s : State) : Prop :=
  s.pc = t.pc ∧ s.stack = t.stack ∧ ∀ a, a ≠ inAddr → s.ram a = t.ram a

/-- `Ran rom x s k`: before each of the first `k` instructions from `s` with the input stream `x`,
the stack premise of the hardware holds, and the RAM equals the RAM of `s`, except at the input
word. Thus none of the first `k - 1` instructions writes to the RAM. -/
def Ran (rom : PAddr → Word) (x : Nat → Word) (s : State) (k : Nat) : Prop :=
  ∀ j, j < k → StackOk 255 rom dataWords (Ports.run rom x s j) ∧
    ∀ a, a ≠ inAddr → (Ports.run rom x s j).ram a = s.ram a

/-- `Spec rom k t t'`: `k` instructions go from `t` to `t'`. From each state near `t`, and for
each input stream `x`, the `k` instructions reach a state near `t'`, and `Ran` holds for them.
Thus only the last instruction can write to the RAM. `k` is outside the quantifier over `x`, thus
the number of instructions does not depend on the input stream. -/
def Spec (rom : PAddr → Word) (k : Nat) (t t' : State) : Prop :=
  ∀ x s, Near t s → Near t' (Ports.run rom x s k) ∧ Ran rom x s k

/-- `m + n` instructions are `m` instructions, then `n` instructions with the rest of the input
stream. The proof is an induction on `m`. Each case follows from the definition of `Ports.run`. -/
theorem run_add (rom : PAddr → Word) (x : Nat → Word) (s : State) (m n : Nat) :
    Ports.run rom x s (m + n) = Ports.run rom (fun i => x (i + m)) (Ports.run rom x s m) n := by
  induction m generalizing x s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih => rw [Nat.add_right_comm, Ports.run, ih]; rfl

/-- The composition lemma of `Ran`: two consecutive runs form one run, if the first run does not
write to the RAM. An instruction of the second run sees the RAM at the start of that run, which
equals the RAM of `s`. -/
theorem Ran.add {rom : PAddr → Word} {x : Nat → Word} {s : State} {k₁ k₂ : Nat}
    (h₁ : Ran rom x s k₁) (hr : ∀ a, a ≠ inAddr → (Ports.run rom x s k₁).ram a = s.ram a)
    (h₂ : Ran rom (fun i => x (i + k₁)) (Ports.run rom x s k₁) k₂) : Ran rom x s (k₁ + k₂) := by
  intro j hj
  by_cases hj₁ : j < k₁
  · exact h₁ j hj₁
  · obtain ⟨i, rfl⟩ : ∃ i, j = k₁ + i := ⟨j - k₁, by omega⟩
    obtain ⟨hok, hram⟩ := h₂ i (by omega)
    rw [run_add]
    exact ⟨hok, fun a ha => (hram a ha).trans (hr a ha)⟩

/-- Zero instructions go from a state to the same state. There is no instruction, thus `Ran` holds
vacuously. -/
theorem Spec.zero {rom : PAddr → Word} {t : State} : Spec rom 0 t t :=
  fun _ _ h => ⟨h, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩

/-- The composition lemma of `Spec`: two consecutive runs form one run. The first run must keep
the RAM, because each instruction before the last must see the RAM of the start. `Ran.add` joins
the two runs. The state after the first run is near `t₁`, and `hr` gives it the RAM of `t`. -/
theorem Spec.seq {rom : PAddr → Word} {k₁ k₂ : Nat} {t t₁ t₂ : State} (h₁ : Spec rom k₁ t t₁)
    (hr : t₁.ram = t.ram) (h₂ : Spec rom k₂ t₁ t₂) : Spec rom (k₁ + k₂) t t₂ := by
  intro x s hs
  obtain ⟨hs₁, hb₁⟩ := h₁ x s hs
  obtain ⟨hs₂, hb₂⟩ := h₂ (fun i => x (i + k₁)) _ hs₁
  refine ⟨by rw [run_add]; exact hs₂, hb₁.add (fun a ha => ?_) hb₂⟩
  rw [hs₁.2.2 a ha, hr, hs.2.2 a ha]

/-- One instruction preserves `Near`, if the instruction does not read the input word. The proof
is a case split on the instruction. Only `lw` reads the RAM, and the premise `hlw` makes sure that
its address is not the input address. A write changes the same word in the two RAMs, and then the
world writes only the input word. -/
theorem step_near {rom : PAddr → Word} {t s : State} (x : Word) (h : Near t s)
    (hlw : decode (rom t.pc) = .lw → t.stack.headD 0 ≠ inAddr) :
    Near (Isa.step rom dataWords t) (Ports.step rom x s) := by
  obtain ⟨pc, st, tram⟩ := t
  obtain ⟨spc, sst, sram⟩ := s
  obtain ⟨hpc, hst, hram⟩ := h
  simp only at hpc hst hram hlw
  subst hpc hst
  have hw : ∀ (a : DAddr) (b : Word) (c : DAddr), c ≠ inAddr →
      write dataWords sram a b c = write dataWords tram a b c := by
    intro a b c hc
    simp only [write]
    split <;> simp [hram c hc]
  simp only [Near, Ports.step, Isa.step]
  generalize decode (rom spc) = i at hlw ⊢
  cases i <;> simp_all [Isa.read]

/-- One instruction from `t` to `t'`, where `e` computes `t'`. The premises are the stack premise
of the hardware and the premise of `step_near`. The proof uses `step_near`. The stack premise
depends only on the instruction and the stack, and two near states have the same instruction and
the same stack. -/
theorem Spec.one {rom : PAddr → Word} {t t' : State} (e : Isa.step rom dataWords t = t')
    (hn : (decode (rom t.pc)).needs ≤ t.stack.length) (hd : t'.stack.length ≤ 255)
    (hlw : decode (rom t.pc) = .lw → t.stack.headD 0 ≠ inAddr) : Spec rom 1 t t' := by
  subst e
  intro x s hs
  have hs' := step_near (x 0) hs hlw
  refine ⟨hs', fun j hj => ?_⟩
  obtain rfl : j = 0 := by omega
  refine ⟨⟨?_, ?_⟩, fun _ _ => rfl⟩
  · show (decode (rom s.pc)).needs ≤ s.stack.length
    rw [hs.1, hs.2.1]
    exact hn
  · show (Ports.step rom (x 0) s).stack.length ≤ 255
    rw [hs'.2.1]
    exact hd

/-! ## The instructions

The instructions that the compiled code uses. Each lemma is an instance of `Spec.one`, and
`rw [Isa.step, h]` computes the next state. Each lemma states the weakest bound on the stack length
that the stack premise of the hardware needs. -/

section Instr
variable {rom : PAddr → Word} {pc : PAddr} {st : List Word} {ram : DAddr → Word}

/-- `push k` puts `k` on the stack. -/
theorem spec_push {k : BitVec 15} (h : decode (rom pc) = .push k) (hd : st.length < 255) :
    Spec rom 1 ⟨pc, st, ram⟩ ⟨pc + 1, k.setWidth 16 :: st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]) (by simp [h, Instr.needs]) (by simp; omega) (by simp [h])

/-- `dup` pushes a copy of the top word. -/
theorem spec_dup {w : Word} (h : decode (rom pc) = .dup) (hd : st.length + 2 ≤ 255) :
    Spec rom 1 ⟨pc, w :: st, ram⟩ ⟨pc + 1, w :: w :: st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]; rfl) (by simp [h, Instr.needs]) (by simp; omega) (by simp [h])

/-- A binary ALU operation replaces the two top words with its result. -/
theorem spec_alu {op : AluOp} {a b : Word} (h : decode (rom pc) = .alu op) (hu : op.unary = false)
    (hd : st.length < 255) :
    Spec rom 1 ⟨pc, b :: a :: st, ram⟩ ⟨pc + 1, op.eval a b :: st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]; simp [hu]) (by simp [h, Instr.needs, hu]) (by simp; omega)
    (by simp [h])

/-- A unary ALU operation replaces the top word with its result `c`. The operation ignores its
second operand, thus `he` gives `c` for each second operand `a`. -/
theorem spec_alu1 {op : AluOp} {b c : Word} (h : decode (rom pc) = .alu op)
    (hu : op.unary = true) (he : ∀ a, op.eval a b = c) (hd : st.length < 255) :
    Spec rom 1 ⟨pc, b :: st, ram⟩ ⟨pc + 1, c :: st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]; simp [hu, he]) (by simp [h, Instr.needs, hu]) (by simp; omega)
    (by simp [h])

/-- `jz o` pops the top word `b`. If `b = 0`, it jumps to `pc + o`, else to `pc + 1`. -/
theorem spec_jz {o : PAddr} {b : Word} (h : decode (rom pc) = .jz o) (hd : st.length ≤ 255) :
    Spec rom 1 ⟨pc, b :: st, ram⟩ ⟨if b = 0 then pc + o else pc + 1, st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]; rfl) (by simp [h, Instr.needs]) hd (by simp [h])

/-- `jmp o` jumps to `pc + o`. -/
theorem spec_jmp {o : PAddr} (h : decode (rom pc) = .jmp o) (hd : st.length ≤ 255) :
    Spec rom 1 ⟨pc, st, ram⟩ ⟨pc + o, st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]) (by simp [h, Instr.needs]) hd (by simp [h])

/-- `lw` replaces the address `p` with the word at `p`. The address is below the input address,
thus the word comes from the RAM, and the input word has no effect. -/
theorem spec_lw {p : Word} (h : decode (rom pc) = .lw) (hp : p.toNat < 0x403)
    (hd : st.length < 255) : Spec rom 1 ⟨pc, p :: st, ram⟩ ⟨pc + 1, ram p :: st, ram⟩ := by
  refine Spec.one ?_ (by simp [h, Instr.needs]) (by simp; omega) fun _ => ?_
  · rw [Isa.step, h]
    simp [Isa.read, dataWords]
    omega
  · simp only [List.headD_cons, inAddr]
    bv_omega

/-- `swa p` pops the top word `b` and writes it to the address `p`. -/
theorem spec_swa {p : BitVec 12} {b : Word} (h : decode (rom pc) = .swa p) (hd : st.length ≤ 255) :
    Spec rom 1 ⟨pc, b :: st, ram⟩ ⟨pc + 1, st, write dataWords ram (p.setWidth 16) b⟩ :=
  Spec.one (by rw [Isa.step, h]; rfl) (by simp [h, Instr.needs]) hd (by simp [h])

/-- `sw` pops the top word `b` and writes it to the address `p` below it. The address stays on the
stack. -/
theorem spec_sw {p b : Word} (h : decode (rom pc) = .sw) (hd : st.length < 255) :
    Spec rom 1 ⟨pc, b :: p :: st, ram⟩ ⟨pc + 1, p :: st, write dataWords ram p b⟩ :=
  Spec.one (by rw [Isa.step, h]; rfl) (by simp [h, Instr.needs]) (by simp; omega) (by simp [h])

/-- `drop` pops the top word. -/
theorem spec_drop {w : Word} (h : decode (rom pc) = .drop) (hd : st.length ≤ 255) :
    Spec rom 1 ⟨pc, w :: st, ram⟩ ⟨pc + 1, st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]; rfl) (by simp [h, Instr.needs]) hd (by simp [h])

/-- `call b` pushes the return address `pc + 1`, zero-extended to a word, and jumps to `b`. -/
theorem spec_call {b : PAddr} (h : decode (rom pc) = .call b) (hd : st.length < 255) :
    Spec rom 1 ⟨pc, st, ram⟩ ⟨b, (pc + 1).setWidth 16 :: st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]) (by simp [h, Instr.needs]) (by simp; omega) (by simp [h])

/-- `ret` removes the return address `r` below the result `v`, and jumps to `r`. -/
theorem spec_ret {v r : Word} (h : decode (rom pc) = .ret) (hd : st.length < 255) :
    Spec rom 1 ⟨pc, v :: r :: st, ram⟩ ⟨r.setWidth 12, v :: st, ram⟩ :=
  Spec.one (by rw [Isa.step, h]; rfl) (by simp [h, Instr.needs]) (by simp; omega) (by simp [h])

end Instr

/-! ## The halt loop -/

/-- `Halts rom t`: the state `t` is at a halt loop `jmp 0`, and its stack has at most 255 words. -/
def Halts (rom : PAddr → Word) (t : State) : Prop :=
  decode (rom t.pc) = .jmp 0 ∧ t.stack.length ≤ 255

/-- A state at a halt loop stays there: `n` instructions go from `t` to `t`. The instruction
`jmp 0` changes nothing. The proof is an induction on `n` with `spec_jmp`. -/
theorem Halts.stay {rom : PAddr → Word} {t : State} (h : Halts rom t) (n : Nat) :
    Spec rom n t t := by
  obtain ⟨pc, st, ram⟩ := t
  have h1 : Spec rom 1 ⟨pc, st, ram⟩ ⟨pc, st, ram⟩ := by
    simpa using spec_jmp (pc := pc) (st := st) (ram := ram) h.1 h.2
  induction n with
  | zero => exact Spec.zero
  | succ n ih => exact ih.seq rfl h1

end Compile
