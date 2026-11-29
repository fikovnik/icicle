import Sw.Compiler
import Isa

/-! # The correctness of the compiler

The proof has five parts:

* The core: code in the ROM (`At`), the port writes of a run (`log`), and runs (`Reach`,
  `Spec`). The composition law of `Spec` is `Spec.seq`, written `h₁ ≫ h₂`.
* The relation `Is` between a machine state and a source state, and one lemma for each
  instruction that the compiler emits.
* `expr_correct` and `stmt_correct`: one case for each clause of `expr` and `stmt`. Each case
  splits the code of its clause into parts with `At.append`.
* `procs_correct`: the procedures compute `Program.env`.
* `compile_correct`: the frame loop, by induction on the frames.
-/

namespace Compiler
open Isa Isa.Ports CoreLang

variable {rom : PAddr → Word}

/-! ## Code in the ROM

`At` states that a list of instructions is in the ROM at an address. The proofs of the clauses
split their code into parts with the append law `At.append`. -/

/-- `At rom a c b`: the ROM has the code `c` from the address `a`, and `b` is the address after
it. -/
def At (rom : PAddr → Word) : Nat → List Instr → Nat → Prop
  | a, [], b => a = b
  | a, i :: c, b => decode (rom (.ofNat 12 a)) = i ∧ At rom (a + 1) c b

/-- The append law of `At`: the code `c ++ d` is in the ROM if `c` is, and `d` follows it. The
proof is an induction on `c`. -/
theorem At.append {a b : Nat} {c d : List Instr} :
    At rom a (c ++ d) b ↔ ∃ m, At rom a c m ∧ At rom m d b := by
  induction c generalizing a with
  | nil => simp [At]
  | cons i c ih => simp [At, ih, and_assoc]

/-- The address after the code is the start address plus the length of the code. -/
theorem At.length {a b : Nat} {c : List Instr} (h : At rom a c b) :
    b = a + c.length := by
  induction c generalizing a with
  | nil => exact h.symm
  | cons i c ih => rw [ih h.2]; simp; omega

/-- The code `c` is in the ROM from the address `a` if the ROM decodes each instruction of `c` at
its address. The proof is an induction on `c`. -/
theorem At.ofGet {a : Nat} {c : List Instr}
    (h : ∀ i (hi : i < c.length), decode (rom (.ofNat 12 (a + i))) = c[i]) :
    At rom a c (a + c.length) := by
  induction c generalizing a with
  | nil => rfl
  | cons j c ih =>
    -- `refine` is `exact` with holes `?_`. Each hole becomes a goal: here the code after `j`.
    refine ⟨h 0 (by simp), ?_⟩
    rw [show a + (j :: c).length = a + 1 + c.length by simp; omega]
    exact ih fun i hi => by
      rw [show a + 1 + i = a + (i + 1) by omega]
      exact h (i + 1) (by simp; omega)

/-! ## The port writes of a run -/

/-- A list of port writes, the newest first. -/
abbrev Log := List (Port × Word)

/-- The port write of the instruction at `m.pc`: a list with zero or one write. `swa a` writes the
top word to the address `a`, and `sw` writes it to the address in the word below it. -/
def portWrite (rom : PAddr → Word) (m : State) : Log :=
  let to (a : DAddr) : Log := match portAt a with
    | some p => [(p, m.stack.headD 0)]
    | none => []
  match decode (rom m.pc) with
  | .swa a => to (a.setWidth 16)
  | .sw => to (m.stack.tail.headD 0)
  | _ => []

/-- The port writes of the first `n` instructions of the run `M`, the newest first. -/
def log (rom : PAddr → Word) (M : Nat → State) : Nat → Log
  | 0 => []
  | n + 1 => portWrite rom (M n) ++ log rom M n

/-! ## Runs -/

/-- `n + k` instructions are `n` instructions, then `k` instructions with the rest of the input
stream. The proof is an induction on `n`. -/
theorem run_add (x : Nat → Word) (m : State) (n k : Nat) :
    Ports.run rom x m (n + k) = Ports.run rom (fun i => x (n + i)) (Ports.run rom x m n) k := by
  induction n generalizing x m with
  | zero => simp only [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.add_right_comm, Ports.run, ih, Ports.run]
    -- The two input streams differ only in the index: `n + i + 1` against `n + 1 + i`. `congr`
    -- and `funext` reduce the goal to the two indices, and `omega` closes it.
    congr; funext i; congr 1; omega

/-- The log of `n + k` instructions: the log of the last `k`, then the log of the first `n`. The
proof is an induction on `k`. -/
theorem log_add (x : Nat → Word) (m : State) (n k : Nat) :
    log rom (Ports.run rom x m) (n + k) =
      log rom (Ports.run rom (fun i => x (n + i)) (Ports.run rom x m n)) k ++
        log rom (Ports.run rom x m) n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, log, log, ih, run_add, List.append_assoc]

/-- `Reach rom x m w n Q`: the run from the state `m` with the input stream `x` and the log `w`.
Each of the first `n` instructions satisfies the stack premise, and the state after them, with the
log, satisfies `Q`. -/
def Reach (rom : PAddr → Word) (x : Nat → Word) (m : State) (w : Log) (n : Nat)
    (Q : State → Log → Prop) : Prop :=
  (∀ j < n, StackOk 255 rom dataWords (Ports.run rom x m j)) ∧
    Q (Ports.run rom x m n) (log rom (Ports.run rom x m) n ++ w)

/-- A run of `n` instructions to `Q`, then a run of `k` instructions from `Q` with the rest of the
input stream, is one run of `n + k` instructions. Instruction `i` of the second run is instruction
`n + i` of the whole run (`run_add`), and `log_add` concatenates the two logs. -/
theorem Reach.seq {x : Nat → Word} {m : State} {w : Log} {n k : Nat}
    {Q R : State → Log → Prop} (h₁ : Reach rom x m w n Q)
    (h₂ : ∀ m w, Q m w → Reach rom (fun i => x (n + i)) m w k R) : Reach rom x m w (n + k) R := by
  -- `obtain ⟨a, b⟩ := h` destructures the hypothesis `h` and names its components.
  obtain ⟨ok₁, hQ⟩ := h₁
  obtain ⟨ok₂, hR⟩ := h₂ _ _ hQ
  refine ⟨fun j hj => ?_, ?_⟩
  -- `by_cases h : P` makes two goals: one with `h : P`, and one with `h : ¬P`.
  · by_cases h : j < n
    -- An instruction of the first run.
    · exact ok₁ j h
    -- An instruction of the second run: it is instruction `i` of `h₂`. The pattern `rfl`
    -- replaces `j` with `n + i`.
    · obtain ⟨i, rfl⟩ : ∃ i, j = n + i := ⟨j - n, by omega⟩
      rw [run_add]
      exact ok₂ i (by omega)
  · rw [run_add, log_add, List.append_assoc]
    exact hR

/-- `Spec rom P Q`: from each state that satisfies `P`, and for each input stream, the machine
reaches `Q` in `n` instructions. `n` is quantified before `x`, thus `n` does not depend on the
input stream. -/
def Spec (rom : PAddr → Word) (P Q : State → Log → Prop) : Prop :=
  ∃ n, ∀ x m w, P m w → Reach rom x m w n Q

/-- Zero instructions. -/
theorem Spec.zero {P : State → Log → Prop} : Spec rom P P :=
  ⟨0, fun _ _ _ h => ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), h⟩⟩

/-- The composition law of `Spec`: two runs in sequence are one run. -/
theorem Spec.seq {P Q R : State → Log → Prop} (h₁ : Spec rom P Q)
    (h₂ : Spec rom Q R) : Spec rom P R := by
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨k, h₂⟩ := h₂
  exact ⟨n + k, fun x m w hP => (h₁ x m w hP).seq fun m w hQ => h₂ _ m w hQ⟩

@[inherit_doc] infixr:60 " ≫ " => Spec.seq

/-- A run to `P`, then a `Spec` from `P` to `Q`, is a longer run to `Q`. -/
theorem Reach.spec {x : Nat → Word} {m : State} {w : Log} {n : Nat}
    {P Q : State → Log → Prop} (h₁ : Reach rom x m w n P) (h₂ : Spec rom P Q) :
    ∃ k, Reach rom x m w (n + k) Q :=
  let ⟨k, h₂⟩ := h₂
  ⟨k, h₁.seq fun m w hP => h₂ _ m w hP⟩

/-! ## The relation

The `Holds` lemmas give the RAM after one instruction. The instruction lemmas use them. -/

/-- The RAM holds the source memory: the RAM word at each source address `a` is `mem a`. A source
address is a data address below `0x400`, thus it is not a port address and not the address of the
input word. -/
def Holds (ram : DAddr → Word) (mem : Addr → Word) : Prop :=
  ∀ a : Addr, ram (a.setWidth 16) = mem a

section Holds
variable {ram : DAddr → Word} {mem : Addr → Word}

/-- A read of a source address gives the source word. The address is below `dataWords`. -/
theorem Holds.read (h : Holds ram mem) (a : Addr) :
    Isa.read dataWords ram (a.setWidth 16) = mem a := by
  simp [Isa.read, dataWords, h a]
  omega

/-- A write to a source address is `upd` of the source memory. Two source addresses are equal as
data addresses only if they are equal. -/
theorem Holds.write (h : Holds ram mem) (a : Addr) (v : Word) :
    Holds (Isa.write dataWords ram (a.setWidth 16) v) (upd mem a v) := by
  intro b
  have hlt : (a.setWidth 16).toNat < dataWords := by have := a.isLt; simp [dataWords]; omega
  -- `bv_omega` is `omega` for `BitVec`: it converts each bitvector to a number below `2 ^ n`.
  have e : b.setWidth 16 = a.setWidth 16 ↔ b = a := ⟨fun e => by bv_omega, fun e => by rw [e]⟩
  simp only [Isa.write, hlt, ite_true, upd, e]
  -- `split` makes one goal for each branch of the `if` on `b = a`. Each goal has the same proof:
  -- `simp` closes it, with `h b` for the unchanged word.
  split <;> simp [h b]

/-- A write to a port preserves the source memory. A port address is `0x400` or more. -/
theorem Holds.port (h : Holds ram mem) (p : Port) (v : Word) :
    Holds (Isa.write dataWords ram (p.addr.setWidth 16) v) mem := by
  intro b
  -- The proof is the same for each of the three ports. `simp` unfolds its address to a literal,
  -- and `bv_omega` proves that a source address is below it.
  have e : b.setWidth 16 ≠ p.addr.setWidth 16 := by
    cases p <;> simp [Port.addr, ctlAddr, mosiAddr, sckAddr] <;> bv_omega
  -- `unfold Isa.write` replaces `Isa.write` with its definition.
  unfold Isa.write
  -- `Isa.write` writes only an address below `dataWords`. `split` makes one goal for each case of
  -- this test. In each goal, the word at `b` does not change (`e`), and `h b` gives it.
  split <;> simp [e, h b]

/-- The write of the input word by the world preserves the source memory. -/
theorem Holds.input (h : Holds ram mem) (y : Word) :
    Holds (fun b => if b = inAddr then y else ram b) mem := by
  intro b
  have e : b.setWidth 16 ≠ inAddr := by simp [inAddr]; bv_omega
  simp [e, h b]

end Holds

/-- No port has a source address. -/
theorem portAt_low (a : Addr) : portAt (a.setWidth 16) = none := by
  -- The same proof for each port as in `Holds.port`.
  have e : ∀ p : Port, p.addr.setWidth 16 ≠ a.setWidth 16 := by
    intro p; cases p <;> simp [Port.addr, ctlAddr, mosiAddr, sckAddr] <;> bv_omega
  simp [portAt, e]

/-- `portAt` finds each port at its own address. -/
theorem portAt_addr (p : Port) : portAt (p.addr.setWidth 16) = some p := by
  cases p <;> rfl

/-- The machine state `m` with the log `w` is at `pc` with the stack `st`, and it holds the source
state `s`: the RAM holds `s.mem`, and the log is `s.out`. -/
def Is (pc : Nat) (st : List Word) (s : St) (m : State) (w : Log) : Prop :=
  m.pc = .ofNat 12 pc ∧ m.stack = st ∧ Holds m.ram s.mem ∧ w = s.out

/-- One instruction. If the ISA step establishes `Is` after the instruction, then the step with
the input word establishes it too, because the world writes only the input word. The stack premise
follows from the lengths of the two stacks. -/
theorem Spec.one {pc pc' : Nat} {st st' : List Word} {s s' : St}
    (hn : (decode (rom (.ofNat 12 pc))).needs ≤ st.length) (hd : st'.length ≤ 255)
    (h : ∀ m w, Is pc st s m w → Is pc' st' s' (Isa.step rom dataWords m) (portWrite rom m ++ w)) :
    Spec rom (Is pc st s) (Is pc' st' s') := by
  refine ⟨1, fun x m w hm => ?_⟩
  obtain ⟨hpc, hst, hram, hw⟩ := h m w hm
  -- `simpa [..] using h` simplifies the goal and `h` with the same rules, then closes the goal
  -- with `h`.
  refine ⟨fun j hj => ?_, hpc, hst, hram.input _, by simpa [log, Ports.run] using hw⟩
  -- The run has one instruction, thus the only instruction is `j = 0`. The pattern `rfl`
  -- replaces `j` with 0.
  obtain rfl : j = 0 := by omega
  -- `StackOk` has two parts: the stack has enough words for the instruction (`hn`), and the stack
  -- after it has at most 255 words (`hd`). `hm.1` and `hm.2.1` give the `pc` and the stack of `m`.
  exact ⟨by rw [Ports.run, hm.1, hm.2.1]; exact hn, by rw [Ports.run, hst]; exact hd⟩

/-! ## The instructions

One lemma for each instruction form of the compiled code. `h` states that the instruction is at
`pc`, and `hd` that the stack after it has at most 255 words. Each proof is `Spec.one`, and `simp`
evaluates the step. -/

section Instr
variable {pc : Nat} {st : List Word} {s : St}

/-- `push k` pushes `k`. -/
theorem push_ok {k : BitVec 15} (h : decode (rom (.ofNat 12 pc)) = .push k) (hd : st.length < 255) :
    Spec rom (Is pc st s) (Is (pc + 1) (k.setWidth 16 :: st) s) :=
  Spec.one (by simp [h, Instr.needs]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add]

/-- `lw` replaces the source address `a` with the source word at `a`. -/
theorem lw_ok {a : Addr} (h : decode (rom (.ofNat 12 pc)) = .lw) (hd : st.length < 255) :
    Spec rom (Is pc (a.setWidth 16 :: st) s) (Is (pc + 1) (s.mem a :: st) s) :=
  Spec.one (by simp [h, Instr.needs]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add, hram.read]

/-- A binary operation replaces its two operands with its result. -/
theorem alu_ok {o : AluOp} {a b : Word} (h : decode (rom (.ofNat 12 pc)) = .alu o)
    (hu : o.unary = false) (hd : st.length < 255) :
    Spec rom (Is pc (b :: a :: st) s) (Is (pc + 1) (o.eval a b :: st) s) :=
  Spec.one (by simp [h, Instr.needs, hu]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add, hu]

/-- A unary operation replaces its operand with its result. `o.eval` ignores its first argument,
thus the result is `o.eval a b` for each `a`. -/
theorem alu1_ok {o : AluOp} {b : Word} (a : Word) (h : decode (rom (.ofNat 12 pc)) = .alu o)
    (hu : o.unary = true) (hd : st.length < 255) :
    Spec rom (Is pc (b :: st) s) (Is (pc + 1) (o.eval a b :: st) s) :=
  Spec.one (by simp [h, Instr.needs, hu]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    -- `cases o` makes one goal for each operation, and `simp_all` closes each one. `hu` is false
    -- for a binary operation, and `not` and `shr` do not read `c`.
    have e : ∀ c, o.eval c b = o.eval a b := by cases o <;> simp_all [AluOp.unary, AluOp.eval]
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add, hu, e]

/-- `dup` pushes a copy of the top word. -/
theorem dup_ok {v : Word} (h : decode (rom (.ofNat 12 pc)) = .dup) (hd : st.length + 2 ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is (pc + 1) (v :: v :: st) s) :=
  Spec.one (by simp [h, Instr.needs]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add]

/-- `drop` pops the top word. -/
theorem drop_ok {v : Word} (h : decode (rom (.ofNat 12 pc)) = .drop) (hd : st.length ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is (pc + 1) st s) :=
  Spec.one (by simp [h, Instr.needs]) hd fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add]

/-- `swa` of a source address writes the top word to the source memory. -/
theorem set_ok {a : Addr} {v : Word} (h : decode (rom (.ofNat 12 pc)) = .swa (a.setWidth 12))
    (hd : st.length ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is (pc + 1) st { s with mem := upd s.mem a v }) :=
  Spec.one (by simp [h, Instr.needs]) hd fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hw, BitVec.ofNat_add, portAt_low, hram.write]

/-- `swa` of a port address prepends the port write to the log. -/
theorem out_ok {p : Port} {v : Word} (h : decode (rom (.ofNat 12 pc)) = .swa p.addr)
    (hd : st.length ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is (pc + 1) st { s with out := (p, v) :: s.out }) :=
  Spec.one (by simp [h, Instr.needs]) hd fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hw, BitVec.ofNat_add, portAt_addr, hram.port]

/-- `sw` writes the top word to the source address in the word below it, and keeps the address. -/
theorem sw_ok {a : Addr} {v : Word} (h : decode (rom (.ofNat 12 pc)) = .sw)
    (hd : st.length < 255) :
    Spec rom (Is pc (v :: a.setWidth 16 :: st) s)
      (Is (pc + 1) (a.setWidth 16 :: st) { s with mem := upd s.mem a v }) :=
  Spec.one (by simp [h, Instr.needs]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hw, BitVec.ofNat_add, portAt_low, hram.write]

/-- `jz` with 0 on top jumps to `pc + o`, here the address `t`. -/
theorem jz_zero {o : PAddr} {t : Nat} {v : Word} (h : decode (rom (.ofNat 12 pc)) = .jz o)
    (hv : v = 0) (ht : BitVec.ofNat 12 pc + o = .ofNat 12 t) (hd : st.length ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is t st s) :=
  Spec.one (by simp [h, Instr.needs]) hd fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, hv, ht]

/-- `jz` with a nonzero top word falls through to the next instruction. -/
theorem jz_next {o : PAddr} {v : Word} (h : decode (rom (.ofNat 12 pc)) = .jz o)
    (hv : v ≠ 0) (hd : st.length ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is (pc + 1) st s) :=
  Spec.one (by simp [h, Instr.needs]) hd fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add]
    exact fun e => absurd e hv

/-- `jmp` jumps to `pc + o`, here the address `t`. -/
theorem jmp_ok {o : PAddr} {t : Nat} (h : decode (rom (.ofNat 12 pc)) = .jmp o)
    (ht : BitVec.ofNat 12 pc + o = .ofNat 12 t) (hd : st.length ≤ 255) :
    Spec rom (Is pc st s) (Is t st s) :=
  Spec.one (by simp [h, Instr.needs]) hd fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, ht]

/-- The return address of a `call` at `pc`, as a word. -/
def retAddr (pc : Nat) : Word := (BitVec.ofNat 12 (pc + 1)).setWidth 16

/-- `call` pushes the return address and jumps to the procedure. -/
theorem call_ok {a : Nat} (h : decode (rom (.ofNat 12 pc)) = .call (.ofNat 12 a))
    (hd : st.length < 255) : Spec rom (Is pc st s) (Is a (retAddr pc :: st) s) :=
  Spec.one (by simp [h, Instr.needs]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, retAddr, BitVec.ofNat_add]

/-- `ret` at `q` removes the return address below the result `v`, and jumps to the instruction
after the `call`. -/
theorem ret_ok {q : Nat} {v : Word} (h : decode (rom (.ofNat 12 q)) = .ret)
    (hd : st.length < 255) : Spec rom (Is q (v :: retAddr pc :: st) s) (Is (pc + 1) (v :: st) s) :=
  Spec.one (by simp [h, Instr.needs]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, retAddr]

end Instr

/-- A jump target: the address `pc + k`. -/
theorem fwd {pc k t : Nat} (h : pc + k = t) : BitVec.ofNat 12 pc + .ofNat 12 k = .ofNat 12 t := by
  rw [← h, BitVec.ofNat_add]

/-- A jump target: the address `pc - k`. -/
theorem back {pc k t : Nat} (h : t + k = pc) : BitVec.ofNat 12 pc + -.ofNat 12 k = .ofNat 12 t := by
  rw [← h, BitVec.ofNat_add, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

/-! ## Expressions -/

/-- `mask` changes the top word `v` to the source address of `v`: its bits 9 to 0. The `and` with
`0x3FF = 2 ^ 10 - 1` is `v` modulo `2 ^ 10`. -/
theorem mask_ok {pc b : Nat} {st : List Word} {s : St} {v : Word} (h : At rom pc mask b)
    (hd : st.length + 2 ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is b ((v.setWidth 10).setWidth 16 :: st) s) := by
  obtain ⟨h₁, h₂, rfl⟩ := h
  have e : AluOp.eval .and v ((0x3FF : BitVec 15).setWidth 16) = (v.setWidth 10).setWidth 16 := by
    apply BitVec.eq_of_toNat_eq
    rw [AluOp.eval, BitVec.toNat_and,
      show ((0x3FF : BitVec 15).setWidth 16).toNat = 2 ^ 10 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    simp [BitVec.toNat_setWidth]
    omega
  rw [← e]
  exact push_ok h₁ (by simp; omega) ≫ alu_ok h₂ rfl (by omega)

/-- The code of each expression pushes at least one word. -/
theorem depth_pos (e : Expr) : 0 < e.depth := by
  -- The same tactics close each clause: its depth is 1, a `max`, or the `if` of `op`. `try t` runs
  -- `t`, and does nothing if `t` fails. Thus `split` applies only to the `if` of `op`.
  induction e <;> simp only [Expr.depth] <;> (try split) <;> omega

/-- The code of `e` pushes the value of `e`. The proof is an induction on `e`, with one case for
each clause of `expr`.

In each case, `simp only` splits the code of the clause into its parts: a part is the code of a
subterm, or a block of instructions. `List.append_assoc` reassociates each `++` to the right, and
`At.append` splits the code at each `++`. Then `obtain` names each part, and the address after
it, in code order. `obtain` also splits a block into one fact for each instruction, and its `rfl`
replaces the address after the block with the start address plus the number of instructions. `≫`
composes the parts in sequence. Each `by omega` proves a stack bound from `hd`. -/
theorem expr_correct (e : Expr) {pc b : Nat} {st : List Word} {s : St} (hA : At rom pc (expr e) b)
    (hd : st.length + e.depth ≤ 255) : Spec rom (Is pc st s) (Is b (e.eval s.mem :: st) s) := by
  induction e generalizing pc b st with
  | lit k =>
    obtain ⟨h, rfl⟩ := hA
    exact push_ok h (by simp [Expr.depth] at hd; omega)
  | var a =>
    obtain ⟨h₁, h₂, rfl⟩ := hA
    simp only [Expr.depth] at hd
    -- The code pushes `a` as a 15-bit field, and `lw_ok` reads the address `a.setWidth 16`. The
    -- two words are equal, because `a` has 10 bits. `ha ▸ e` rewrites the type of the run `e`
    -- with the equation `ha`.
    have ha : (a.setWidth 15).setWidth 16 = a.setWidth 16 := by simp
    exact ha ▸ push_ok h₁ (by omega) ≫ lw_ok h₂ (by omega)
  | load i ih =>
    simp only [expr, List.append_assoc, At.append] at hA
    obtain ⟨m₁, hi, m₂, hm, hl, rfl⟩ := hA
    simp only [Expr.depth] at hd
    exact ih hi (by omega) ≫ mask_ok hm (by omega) ≫ lw_ok hl (by omega)
  | op o x y ihx ihy =>
    cases hu : o.unary
    · -- Two operands: `x`, then `y` above it. `↓reduceIte` is a simproc that reduces an `if`
      -- with a known condition.
      simp only [expr, hu, Bool.false_eq_true, ↓reduceIte, List.append_assoc, At.append] at hA
      obtain ⟨m₁, hx, m₂, hy, hl, rfl⟩ := hA
      simp only [Expr.depth, hu, Bool.false_eq_true, ↓reduceIte] at hd
      exact ihx hx (by omega) ≫ ihy hy (by simp; omega) ≫ alu_ok hl hu (by omega)
    · -- One operand: only `y`. The code has no part for `x`.
      simp only [expr, hu, ↓reduceIte, List.nil_append, At.append] at hA
      obtain ⟨m, hy, hl, rfl⟩ := hA
      simp only [Expr.depth, hu, ↓reduceIte] at hd
      -- `alu1_ok` needs `st.length < 255`. `hd` gives `st.length + y.depth ≤ 255`, thus `omega`
      -- also needs `0 < y.depth`.
      have := depth_pos y
      exact ihy hy (by omega) ≫ alu1_ok _ hl hu (by omega)
  | shl e ih =>
    obtain ⟨m, he, h₁, h₂, rfl⟩ := At.append.mp hA
    simp only [Expr.depth] at hd
    exact ih he (by omega) ≫ dup_ok h₁ (by omega) ≫ alu_ok h₂ rfl (by omega)

/-! ## Statements -/

/-- The procedures of the table `tbl` are in the ROM, and they compute `env`. For the procedure
`f` at the address `a` with the stack depth `d`: a `call a` from a stack with at most `255 - d`
words runs `env[f]`, and returns to the instruction after the `call` with the result 0. -/
def Procs (rom : PAddr → Word) (tbl : Table) (env : List (St → St)) : Prop :=
  tbl.length = env.length ∧
  ∀ f a d, tbl[f]? = some (a, d) → ∀ {pc st s}, decode (rom (.ofNat 12 pc)) = .call (.ofNat 12 a) →
    st.length + d ≤ 255 → Spec rom (Is pc st s) (Is (pc + 1) (0 :: st) (env.getD f id s))

/-- `repeat` applies `f` first, then the other `k` times. -/
theorem repeat_succ {α : Type} (f : α → α) (k : Nat) (a : α) :
    Nat.repeat f (k + 1) a = Nat.repeat f k (f a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.repeat, ih]; rfl

/-- The code of `c` executes `c`, and preserves the stack. The proof is an induction on `c`, with
one case for each clause of `stmt`. Each case splits its code as in `expr_correct`. The loop of
`rep` needs a nested induction on the number of iterations. -/
theorem stmt_correct {tbl : Table} {env : List (St → St)} (hP : Procs rom tbl env) (c : Stmt)
    {pc b : Nat} {st : List Word} {s : St} (hA : At rom pc (stmt tbl c) b)
    (hd : st.length + c.depth tbl ≤ 255) : Spec rom (Is pc st s) (Is b st (c.exec env s)) := by
  induction c generalizing pc b st s with
  | skip =>
    obtain rfl : pc = b := hA
    exact Spec.zero
  | set a e =>
    obtain ⟨m, he, h, rfl⟩ := At.append.mp hA
    simp only [Stmt.depth] at hd
    exact expr_correct e he hd ≫ set_ok h (by omega)
  | store i e =>
    simp only [stmt, List.append_assoc, At.append] at hA
    obtain ⟨m₁, hi, m₂, hm, m₃, he, hsw, hdrop, rfl⟩ := hA
    simp only [Stmt.depth] at hd
    exact expr_correct i hi (by omega) ≫ mask_ok hm (by omega) ≫
      expr_correct e he (by simp; omega) ≫ sw_ok hsw (by omega) ≫ drop_ok hdrop (by omega)
  | out p e =>
    obtain ⟨m, he, h, rfl⟩ := At.append.mp hA
    simp only [Stmt.depth] at hd
    exact expr_correct e he hd ≫ out_ok h (by omega)
  | seq c₁ c₂ ih₁ ih₂ =>
    obtain ⟨m, h₁, h₂⟩ := At.append.mp hA
    simp only [Stmt.depth] at hd
    exact ih₁ h₁ (by omega) ≫ ih₂ h₂ (by omega)
  | ite e c₁ c₂ ih₁ ih₂ =>
    -- The parts: the code of `e` to `m₁`, `jz`, the code of `c₁` to `m₂`, `jmp`, the code of `c₂`.
    simp only [stmt, List.append_assoc, At.append] at hA
    obtain ⟨m₁, he, _, ⟨hjz, rfl⟩, m₂, h₁, _, ⟨hjmp, rfl⟩, h₂⟩ := hA
    -- The jump offsets are code lengths. `omega` needs the address after each part for `fwd`.
    have hm₂ := h₁.length
    have hb := h₂.length
    simp only [Stmt.depth] at hd
    by_cases hv : e.eval s.mem = 0
    · -- `jz` jumps to `c₂`.
      simp only [Stmt.exec, hv, ne_eq, not_true_eq_false, ↓reduceIte]
      exact expr_correct e he (by omega) ≫ jz_zero hjz hv (fwd (by omega)) (by omega) ≫
        ih₂ h₂ (by omega)
    · -- `jz` falls through to `c₁`, and `jmp` jumps over `c₂`.
      simp only [Stmt.exec, hv, ne_eq, not_false_eq_true, ↓reduceIte]
      exact expr_correct e he (by omega) ≫ jz_next hjz hv (by omega) ≫ ih₁ h₁ (by omega) ≫
        jmp_ok hjmp (fwd (by omega)) (by omega)
  | rep n c ih =>
    -- The parts: the code of `n` to the loop head `l`, the four instructions of the head, the
    -- code of `c` to `m`, then `jmp` back to `l`, and `drop`.
    simp only [stmt, List.append_assoc, At.append] at hA
    obtain ⟨l, hn, _, ⟨hdup, hjz, hpush, hsub, rfl⟩, m, hc, hjmp, hdrop, rfl⟩ := hA
    -- The jump offsets are code lengths. `omega` needs the address after the body for `fwd` and
    -- `back`.
    have hm := hc.length
    simp only [Stmt.depth] at hd
    -- The loop at `l` with the counter `v` on the stack runs `c` `v.toNat` times.
    have loop : ∀ k (v : Word) s, v.toNat = k →
        Spec rom (Is l (v :: st) s) (Is (m + 1 + 1) st (Nat.repeat (c.exec env) k s)) := by
      intro k
      induction k with
      | zero =>
        -- The counter is 0: `jz` jumps to the `drop`.
        intro v s hv
        exact dup_ok hdup (by omega) ≫ jz_zero hjz (by bv_omega) (fwd (by omega)) (by simp; omega) ≫
          drop_ok hdrop (by omega)
      | succ k ihk =>
        -- Decrement the counter, run `c`, and jump back to `l`.
        intro v s hv
        rw [repeat_succ]
        exact dup_ok hdup (by omega) ≫ jz_next hjz (by bv_omega) (by simp; omega) ≫
          push_ok hpush (by simp; omega) ≫ alu_ok hsub rfl (by omega) ≫ ih hc (by simp; omega) ≫
          jmp_ok hjmp (back (by omega)) (by simp; omega) ≫ ihk _ _ (by simp [AluOp.eval]; bv_omega)
    exact expr_correct n hn (by omega) ≫ loop _ _ _ rfl
  | call f =>
    cases hf : tbl[f]? with
    | none =>
      -- No procedure `f`: the code is empty, and `env.getD f id` is `id`.
      simp only [stmt, hf, At] at hA
      -- `subst h` replaces a variable with its value from the equation `h`, everywhere.
      subst hA
      have : env.length ≤ f := hP.1 ▸ List.getElem?_eq_none_iff.mp hf
      simp only [Stmt.exec, List.getD_eq_getElem?_getD, List.getElem?_eq_none this,
        Option.getD_none, id]
      exact Spec.zero
    | some proc =>
      simp only [stmt, hf] at hA
      obtain ⟨hcall, hdrop, rfl⟩ := hA
      simp only [Stmt.depth, hf] at hd
      exact hP.2 f _ _ hf hcall hd ≫ drop_ok hdrop (by omega)

/-! ## Procedures -/

/-- The procedure lemma. The procedures of `tbl` compute `env`, and the code of the procedure `p`
is at `a`. Then the table with `p` at `a` computes `env` extended with the meaning of `p`. A
call of `p` runs `call`, the body, `push 0`, and `ret`. The body can call only the procedures
before it, thus `stmt_correct` for the body uses `hP`. -/
theorem Procs.snoc {tbl : Table} {env : List (St → St)} {p : Stmt} {a b : Nat}
    (hP : Procs rom tbl env) (hA : At rom a (stmt tbl p ++ [.push 0, .ret]) b) :
    Procs rom (tbl ++ [(a, max 2 (p.depth tbl + 1))]) (env ++ [p.exec env]) := by
  -- The code ends with `ret`, thus the address `b` after it is not used.
  obtain ⟨m, hp, hpush, hret, -⟩ := At.append.mp hA
  refine ⟨by simp [hP.1], fun f a' d hf pc st s hcall hd => ?_⟩
  -- `rcases h with h₁ | h₂` makes one goal for each side of the `∨` in `h`.
  rcases Nat.lt_or_ge f tbl.length with hlt | hge
  · -- A procedure before `p`: unchanged.
    rw [List.getElem?_append_left hlt] at hf
    have e : (env ++ [p.exec env]).getD f id = env.getD f id := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hP.1 ▸ hlt)]
    rw [e]
    exact hP.2 f a' d hf hcall hd
  · -- The procedure `p`, the last one in the table. Here only the bound of `f` is necessary: the
    -- entry of `f` comes from `hf` below.
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hf
    obtain rfl : f = tbl.length := by simp at hlt; omega
    rw [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have e : (env ++ [p.exec env]).getD tbl.length id = p.exec env := by
      simp [hP.1, List.getD_eq_getElem?_getD]
    rw [e]
    exact call_ok hcall (by omega) ≫ stmt_correct hP p hp (by simp; omega) ≫
      push_ok hpush (by simp; omega) ≫ ret_ok hret (by omega)

/-- The procedures compute `Program.env`. The proof is an induction on the list of procedures,
with `Procs.snoc` for each one. Each procedure appends its meaning to `env`, as in
`Program.env`. -/
theorem procs_correct (ps : List Stmt) {tbl : Table} {env : List (St → St)} {a b : Nat}
    (hP : Procs rom tbl env) (hA : At rom a (procs tbl a ps).1 b) :
    Procs rom (procs tbl a ps).2 (ps.foldl (fun env p => env ++ [p.exec env]) env) := by
  induction ps generalizing tbl env a with
  | nil => exact hP
  | cons p ps ih =>
    obtain ⟨m, hp, hps⟩ := At.append.mp hA
    rw [hp.length] at hps
    exact ih (hP.snoc hp) hps

/-! ## The program -/

/-- The ROM has the code of the program from the address 0. The proof is `At.ofGet`. Each address
`i` of the code is below 2048, thus bit 11 of `pc` has no effect, and `decode_rom` gives the
instruction `i` of the code. -/
theorem At.program (p : Asm.Program) :
    At (fun pc => p.rom (pc.setWidth 11)) 0 p.code p.code.length := by
  -- `omega` needs the size of the ROM as a number. `p.fits` gives it with the name `romSize`,
  -- which is 2048.
  have hfit : p.code.length ≤ 2048 := p.fits
  have h := At.ofGet (rom := fun pc => p.rom (pc.setWidth 11)) (a := 0) (c := p.code) fun i hi => by
    rw [Asm.Program.decode_rom]
    simp [Nat.mod_eq_of_lt (show i < 2048 by omega), hi]
  simpa using h

/-- A compiled program has the code `code P`, and `setup` and `loop` need at most 255 stack
words. -/
theorem compile_ok {P : Program} {p : Asm.Program} (hc : compile P = .ok p) :
    p.code = code P ∧
      max (P.setup.depth (procs [] 1 P.procs).2) (P.loop.depth (procs [] 1 P.procs).2) ≤ 255 := by
  unfold compile at hc
  by_cases hd :
      max (P.setup.depth (procs [] 1 P.procs).2) (P.loop.depth (procs [] 1 P.procs).2) ≤ 255
  · simp only [hd, ↓reduceIte, Asm.Program.ofCode] at hc
    split at hc
    · cases hc; exact ⟨rfl, hd⟩
    · cases hc
  · simp [hd] at hc

/-- The input read at the frame loop: `push 0x403`, then `lw`. The world writes `x 0` after the
`push`, and `lw` reads it. This is the only read of the input word. The two steps depend on the
input stream, thus the proof evaluates them directly, without `Spec`. -/
theorem input_ok {L : Nat} {s : St} (h₁ : decode (rom (.ofNat 12 L)) = .push 0x403)
    (h₂ : decode (rom (.ofNat 12 (L + 1))) = .lw) {x : Nat → Word} {m : State} {w : Log}
    (hm : Is L [] s m w) : Reach rom x m w 2 (Is (L + 1 + 1) [x 0] s) := by
  obtain ⟨hpc, hst, hram, hw⟩ := hm
  -- The step computes the next address as `.ofNat 12 L + 1`. The rewrite gives `h₂` the same
  -- form.
  rw [BitVec.ofNat_add] at h₂
  refine ⟨fun j hj => ?_, ?_⟩
  -- `j < 2`, thus `j` is 0 (the `push`) or 1 (the `lw`). Lean checks that the match is exhaustive.
  · match j, hj with
    | 0, _ => simp [StackOk, Ports.run, hpc, hst, h₁, Instr.needs, Isa.step]
    | 1, _ => simp [StackOk, Ports.run, Ports.step, Isa.step, hpc, hst, h₁, h₂, Instr.needs]
  · simp [Is, Ports.run, Ports.step, Isa.step, hpc, hst, h₁, h₂, BitVec.ofNat_add, log, portWrite,
      hw]
    exact ⟨by simp [Isa.read, dataWords, inAddr], (hram.input _).input _⟩

/-- The frames. Let `I T s` state that at time `T` the machine is at the frame loop with the
source state `s`. If `I` holds for the first frame, and each frame at `T` gives a later frame
with the input word `x T`, then there are times `t k`, one for each frame `k`, with the input
words `x (t k)`. The state of the first frame does not depend on the input words.

The proof has three steps. `nxt T s` is a later time from `h` if `I T s` holds, with
`Classical.choose`. `fr k` is the time and the state of frame `k`, by recursion on `k` with `nxt`
and with the source step. Then two inductions on `k` show that `I` holds at each frame, and that
the state of frame `k` is `P.state`. -/
theorem frames {I : Nat → St → Prop} (P : Program) (x : Nat → Word)
    (h₀ : ∃ T, I T (P.state (fun _ => 0) 0))
    (h : ∀ T s, I T s →
      ∃ T', T < T' ∧ I T' (P.loop.exec P.env { s with mem := upd s.mem P.key (x T) })) :
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ ∀ k, I (t k) (P.state (fun i => x (t i)) k) := by
  -- `classical` makes `I T s` decidable for the `if` of `nxt`.
  classical
  -- The source state after the frame that starts at the time `T` in the state `s`.
  let step (T : Nat) (s : St) : St := P.loop.exec P.env { s with mem := upd s.mem P.key (x T) }
  -- A later time, if `I T s` is true. The proof does not use the value 0 of the `else` branch.
  let nxt (T : Nat) (s : St) : Nat := if hI : I T s then Classical.choose (h T s hI) else 0
  have hnxt : ∀ T s, I T s → T < nxt T s ∧ I (nxt T s) (step T s) := fun T s hI => by
    simp only [nxt, hI, ↓reduceDIte]; exact Classical.choose_spec (h T s hI)
  -- The time and the state of frame `k`.
  let fr (k : Nat) : Nat × St :=
    Nat.repeat (fun q => (nxt q.1 q.2, step q.1 q.2)) k
      (Classical.choose h₀, P.state (fun _ => 0) 0)
  have hI : ∀ k, I (fr k).1 (fr k).2 := by
    intro k
    induction k with
    | zero => exact Classical.choose_spec h₀
    | succ k ih => exact (hnxt _ _ ih).2
  have e : ∀ k, (fr k).2 = P.state (fun i => x (fr i).1) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show step _ _ = _; rw [ih]; rfl
  exact ⟨fun k => (fr k).1, fun k => (hnxt _ _ (hI k)).1, fun k => e k ▸ hI k⟩

/-- The correctness of the compiler. Let `P` compile to `p`, let `x` be the input stream, and let
`M j` be the machine state after `j` instructions. Then there are strictly increasing times `t k`
such that:

* Each instruction satisfies the stack premise of the hardware.
* At time `t k`, the machine is at the frame loop, the RAM below `0x400` holds the memory of
  frame `k`, and the port writes of the machine up to then are the port writes of the source.
* Frame `k` reads the input word `x (t k)`: the world writes it after the instruction `t k`, the
  `push 0x403` of the frame loop.

The proof: the code facts from `compile_ok` and `At.program`, the procedures from `procs_correct`,
the start (`jmp`, `setup`), and one frame (`input_ok`, `swa key`, `loop`, the jump back). Then
`frames` gives the times. -/
theorem compile_correct (P : Program) (p : Asm.Program) (hc : compile P = .ok p)
    (x : Nat → Word) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M := Ports.run rom x ⟨0, [], fun _ => 0⟩
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ (∀ j, StackOk 255 rom dataWords (M j)) ∧
      ∀ k, let s := P.state (fun i => x (t i)) k
        (M (t k)).pc = .ofNat 12 (loopAddr P) ∧
          (∀ a : Addr, (M (t k)).ram (a.setWidth 16) = s.mem a) ∧ log rom M (t k) = s.out := by
  intro rom M
  -- The parts of the code in the ROM.
  obtain ⟨hcode, hd⟩ := compile_ok hc
  have hA : At rom 0 (code P) (code P).length := hcode ▸ At.program p
  simp only [code, List.append_assoc, At.append] at hA
  -- The `jmp` at 0, the procedures from 1 to `A`, and `setup` from `A` to the frame loop `L`.
  obtain ⟨_, ⟨hjmp, rfl⟩, A, hps, L, hsetup, hframe⟩ := hA
  -- The frame loop: `push 0x403`, `lw`, `swa key` at `L`, `loop` to `E`, and the jump back. The
  -- jump back is the last part, thus the address after it is not used.
  obtain ⟨_, ⟨hpush, hlw, hswa, rfl⟩, E, hloop, hback, -⟩ := hframe
  have hL : L = loopAddr P := by rw [hsetup.length, hps.length]; simp [loopAddr]
  have hE := hloop.length
  -- The procedures. The empty table computes the empty `env`.
  have hP := procs_correct (rom := rom) (env := []) P.procs ⟨rfl, by simp⟩ hps
  -- At the time `T`, the machine is at the frame loop with the empty stack and the state `s`.
  let I (T : Nat) (s : St) : Prop := Reach rom x ⟨0, [], fun _ => 0⟩ [] T (Is L [] s)
  -- The start: jump over the procedures, then run `setup`.
  have h₀ : ∃ T, I T (P.state (fun _ => 0) 0) := by
    have h : Spec rom (Is 0 [] ⟨fun _ => 0, []⟩) (Is L [] (P.state (fun _ => 0) 0)) :=
      jmp_ok hjmp (fwd (by rw [hps.length]; omega)) (by simp) ≫
        stmt_correct hP P.setup hsetup (by simp; omega)
    obtain ⟨n, h⟩ := h
    exact ⟨n, h x _ [] ⟨rfl, rfl, fun _ => rfl, rfl⟩⟩
  -- One frame: read the input word, write it to `key`, run `loop`, and jump back.
  have h₁ : ∀ T s, I T s →
      ∃ T', T < T' ∧ I T' (P.loop.exec P.env { s with mem := upd s.mem P.key (x T) }) := by
    intro T s hT
    have h₂ : Reach rom x ⟨0, [], fun _ => 0⟩ [] (T + 2) (Is (L + 1 + 1) [x T] s) :=
      hT.seq fun m w h => input_ok hpush hlw h
    have h : Spec rom (Is (L + 1 + 1) [x T] s)
        (Is L [] (P.loop.exec P.env { s with mem := upd s.mem P.key (x T) })) :=
      set_ok hswa (by simp) ≫ stmt_correct hP P.loop hloop (by simp; omega) ≫
        jmp_ok hback (back (by simp; omega)) (by simp)
    obtain ⟨n, hn⟩ := h₂.spec h
    exact ⟨T + 2 + n, by omega, hn⟩
  obtain ⟨t, ht, hI⟩ := frames P x h₀ h₁
  refine ⟨t, ht, fun j => ?_, fun k => ?_⟩
  · -- `t` increases, thus `j < t (j + 1)`, and `I` at `t (j + 1)` gives the stack premise at `j`.
    have : ∀ k, k ≤ t k := fun k => by
      induction k with
      | zero => omega
      | succ k ih => have := ht k; omega
    exact (hI (j + 1)).1 j (by have := this (j + 1); omega)
  · -- This part of the claim does not use the stack premises and the empty stack.
    obtain ⟨-, hpc, -, hram, hw⟩ := hI k
    rw [List.append_nil] at hw
    exact ⟨hL ▸ hpc, hram, hw⟩

end Compiler
