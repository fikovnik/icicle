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
  -- The empty code ends at its start address `a`, thus `b = a + 0`.
  | nil => exact h.symm
  -- For `i :: c`, `h.2` gives `b = (a + 1) + c.length`, which equals `a + (i :: c).length`.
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
    -- Index `0` of `h` gives the first instruction `j` at address `a`.
    refine ⟨h 0 (by simp), ?_⟩
    -- Shift the end address from `a + (j :: c).length` to `(a + 1) + c.length` to match `ih`.
    rw [show a + (j :: c).length = a + 1 + c.length by simp; omega]
    -- Apply `ih` to the tail `c` at `a + 1`, with each index `i` shifted to `i + 1` in `h`.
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

/-- The value of the output port `p` after the port writes `w` (newest first). The initial value
is 0. `ram_eq_portVal` and `Main.lean` use this function to relate each hardware output register
to the port-write log. -/
def portVal (w : Log) (p : Port) : Word :=
  match w with
  | [] => 0
  | (q, v) :: rest => if q = p then v else portVal rest p

/-! ## Runs -/

/-- `n + k` instructions are `n` instructions, then `k` instructions with the rest of the input
stream. The proof is an induction on `n`. -/
theorem run_add (x : Nat → Word) (m : State) (n k : Nat) :
    Ports.run rom x m (n + k) = Ports.run rom (fun i => x (n + i)) (Ports.run rom x m n) k := by
  induction n generalizing x m with
  -- Zero steps before `k`: `0 + k = k`, and the shifted stream `fun i => x (0 + i)` equals `x`.
  | zero => simp only [Nat.zero_add]; rfl
  | succ n ih =>
    -- Split off the first step of `n + 1 + k` on both sides, thus `ih` applies after one step.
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
  -- Zero extra steps: the empty log `[]` prepends nothing to `log rom ... n`.
  | zero => rfl
  | succ k ih =>
    -- Unfold step `n + k` on the left and step `k` on the right. `run_add` equates the two states.
    rw [← Nat.add_assoc, log, log, ih, run_add, List.append_assoc]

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
  -- Instantiate `h₂` at the intermediate state and log from `hQ`.
  obtain ⟨ok₂, hR⟩ := h₂ _ _ hQ
  refine ⟨fun j hj => ?_, ?_⟩
  -- `by_cases h : P` makes two goals: one with `h : P`, and one with `h : ¬P`.
  · by_cases h : j < n
    -- An instruction of the first run: `ok₁` gives its stack bound directly.
    · exact ok₁ j h
    -- An instruction of the second run: write `j = n + i` so `run_add` shifts to the second run.
    -- The pattern `rfl` replaces `j` with `n + i`.
    · obtain ⟨i, rfl⟩ : ∃ i, j = n + i := ⟨j - n, by omega⟩
      rw [run_add]
      exact ok₂ i (by omega)
  -- Combine the final state (`run_add`) and the two logs (`log_add`) to match `hR`.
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
  -- Unpack the fixed step counts `n` and `k` of the two specifications.
  obtain ⟨n, h₁⟩ := h₁
  obtain ⟨k, h₂⟩ := h₂
  -- Compose the two runs with `Reach.seq` into one run of `n + k` steps.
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
  -- Unfold `Isa.read` and use `h a` to rewrite `ram (a.setWidth 16)` to `mem a`.
  simp [Isa.read, dataWords, h a]
  -- A 10-bit source address `a` has `(a.setWidth 16).toNat < 1024 < 1028`, thus the read is in
  -- range.
  omega

/-- A write to a source address is `upd` of the source memory. A 10-bit source address is below
`dataWords` (1028), and two source addresses are equal as 16-bit data addresses only if they are
equal. -/
theorem Holds.write (h : Holds ram mem) (a : Addr) (v : Word) :
    Holds (Isa.write dataWords ram (a.setWidth 16) v) (upd mem a v) := by
  intro b
  -- `bv_omega` is `omega` for `BitVec`: it converts each bitvector to a number below `2 ^ n`.
  -- A 10-bit source address `a` is below `dataWords` (1028), thus `Isa.write` does the write.
  have hlt : a.toNat % 65536 < dataWords := by simp [dataWords]; bv_omega
  -- Split on `b = a`: at `a` both sides give `v`, and at `b ≠ a` both sides keep `mem b` via `h b`.
  by_cases hba : b = a <;> simp [Isa.write, upd, hlt, h b, hba] <;> bv_omega

/-- A write to a port preserves the source memory. A port address is `0x400` or more, above every
10-bit source address. -/
theorem Holds.port (h : Holds ram mem) (p : Port) (v : Word) :
    Holds (Isa.write dataWords ram (p.addr.setWidth 16) v) mem := by
  intro b
  -- For each port `0x400..0x402`, a 10-bit source address `b < 0x400` cannot match `p.addr`.
  cases p <;> simp [Isa.write, Port.addr, ctlAddr, mosiAddr, sckAddr, dataWords, h b] <;> bv_omega

/-- The write of the input word by the world preserves the source memory, because `inAddr`
(`0x403`) is above every 10-bit source address. -/
theorem Holds.input (h : Holds ram mem) (y : Word) :
    Holds (fun b => if b = inAddr then y else ram b) mem := by
  intro b
  -- A 10-bit source address `b < 0x400` is never `inAddr` (`0x403`), so `ram b` stays `mem b`.
  simp [inAddr, h b]; bv_omega

end Holds

/-- No port has a source address, because all three port addresses are `0x400` or more. -/
theorem portAt_low (a : Addr) : portAt (a.setWidth 16) = none := by
  -- Unfold `portAt` and the three port addresses `0x400..0x402`. `bv_omega` shows that `a < 0x400`
  -- matches none of them.
  simp [portAt, Port.addr, ctlAddr, mosiAddr, sckAddr]; bv_omega

/-- `portAt` finds each port at its own address. -/
theorem portAt_addr (p : Port) : portAt (p.addr.setWidth 16) = some p := by
  cases p <;> rfl

/-- An ISA write to the address `a` changes the RAM word of the output port `p` exactly as a
prepended `portAt a` entry changes `portVal`. `step_portVal` uses this lemma for both `swa` and
`sw`.

The proof splits on `portAt a`. If `a` is the address of an output port `q`, then `a` is below
`dataWords` (1028), and both sides give `v` if `q = p`, and keep the old value otherwise. If `a`
is not the address of an output port, then `a` differs from the address of `p`, thus both sides
keep the old value. -/
theorem write_portVal {ram : DAddr → Word} {w : Log} {p : Port}
    (h : ram (p.addr.setWidth 16) = portVal w p) (a : DAddr) (v : Word) :
    Isa.write dataWords ram a v (p.addr.setWidth 16) =
      portVal ((match portAt a with | some q => [(q, v)] | none => []) ++ w) p := by
  -- Split on whether `a` is one of the three output port addresses (`0x400..0x402`).
  cases ha : portAt a with
  | some q =>
    -- `List.find?_some` extracts the predicate of `portAt`: `a` is the 16-bit address of `q`.
    have heq : q.addr.setWidth 16 = a := by simpa using List.find?_some ha
    -- Replace `a` with `q`'s address, then check all nine pairs of output ports `p` and `q`.
    rw [← heq]
    cases p <;> cases q <;>
      simp [Isa.write, dataWords, Port.addr, ctlAddr, mosiAddr, sckAddr, portVal] at h ⊢ <;>
      exact h
  | none =>
    -- `a` cannot be the address of `p`, because then `portAt_addr` gives `some p` in `ha`.
    have hne : p.addr.setWidth 16 ≠ a := by
      intro heq
      rw [← heq, portAt_addr] at ha
      cases ha
    -- Whether `a` is in range or out of range, `Isa.write` leaves the word at `p` unchanged.
    by_cases hlt : a.toNat < dataWords
    · simp [Isa.write, hlt, hne, h]
    · simp [Isa.write, hlt, h]

/-- One `Ports.step` changes the RAM word of each output port `p` exactly as a prepended
`portWrite` changes `portVal`. `ram_eq_portVal` applies this lemma at each step of a run.

The world writes only `inAddr` (`0x403`), which is not an output port. Then a case split on the
decoded instruction leaves `swa` and `sw`, and `write_portVal` closes each of them. Each other
instruction keeps both the RAM and the log unchanged. -/
theorem step_portVal {m : State} {w : Log} {p : Port}
    (h : m.ram (p.addr.setWidth 16) = portVal w p) (y : Word) :
    (Ports.step rom y m).ram (p.addr.setWidth 16) = portVal (portWrite rom m ++ w) p := by
  -- The world writes `inAddr` (`0x403`), which differs from every output port (`0x400..0x402`).
  have hin : p.addr.setWidth 16 ≠ inAddr := by cases p <;> decide
  simp only [Ports.step, hin, ↓reduceIte, Isa.step, portWrite]
  -- Split on the decoded instruction: only `swa` and `sw` write RAM or emit a port write.
  cases decode (rom m.pc) with
  | swa a => exact write_portVal h (a.setWidth 16) (m.stack.headD 0)
  | sw => exact write_portVal h (m.stack.tail.headD 0) (m.stack.headD 0)
  | _ => simpa using h

/-- After `n` instructions from the zero start state, the RAM word of each output port `p` holds
`portVal` of the cumulative port-write log `log rom M n`. `Main.lean` uses this theorem to equate
each hardware output register with `portVal` of the log at each clock edge.

The proof is an induction on `n`. At step `n + 1`, `run_add` splits off the last instruction,
thus `step_portVal` advances the induction hypothesis. -/
theorem ram_eq_portVal (rom : PAddr → Word) (x : Nat → Word) (n : Nat) (p : Port) :
    (Ports.run rom x ⟨0, [], fun _ => 0⟩ n).ram (p.addr.setWidth 16) =
      portVal (log rom (Ports.run rom x ⟨0, [], fun _ => 0⟩) n) p := by
  induction n with
  -- Before any instruction, the RAM holds 0 and the log is empty.
  | zero => rfl
  | succ n ih =>
    -- Split the `n + 1` instructions into `n` instructions followed by one final `Ports.step`.
    rw [run_add, Ports.run, Ports.run, log]
    exact step_portVal ih (x (n + 0))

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
  -- Use the step count 1 as the witness, and destructure the state after the instruction from `h`.
  refine ⟨1, fun x m w hm => ?_⟩
  obtain ⟨hpc, hst, hram, hw⟩ := h m w hm
  -- `simpa [..] using h` simplifies the goal and `h` with the same rules, then closes the goal
  -- with `h`. The world writes the input word after the step (`hram.input _`).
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
    -- Reduce `Isa.step`, and use `e` to replace the ignored first operand (the word below the top)
    -- with `a`.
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
    -- Reduce `Isa.step` to the condition `v = 0 → False` for the not-taken jump branch.
    simp [Is, Isa.step, hpc, hst, h, portWrite, hram, hw, BitVec.ofNat_add]
    -- Close `v = 0 → False` directly from `hv : v ≠ 0`.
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
`0x3FF = 2 ^ 10 - 1` clears bits 15 to 10, thus the result is `v` modulo `2 ^ 10`. -/
theorem mask_ok {pc b : Nat} {st : List Word} {s : St} {v : Word} (h : At rom pc mask b)
    (hd : st.length + 2 ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is b ((v.setWidth 10).setWidth 16 :: st) s) := by
  -- Unpack the two instructions of `mask`: `push 0x3FF` (`h₁`) and `alu and` (`h₂`).
  obtain ⟨h₁, h₂, rfl⟩ := h
  -- Show that the bitwise AND with `0x3FF = 2 ^ 10 - 1` clears bits 15 to 10, which gives
  -- `(v.setWidth 10).setWidth 16`.
  have e : AluOp.eval .and v ((0x3FF : BitVec 15).setWidth 16) = (v.setWidth 10).setWidth 16 := by
    apply BitVec.eq_of_toNat_eq
    simp [AluOp.eval, Nat.and_two_pow_sub_one_eq_mod (n := 10)]; omega
  -- Rewrite the target stack word to the `and` form so `push_ok ≫ alu_ok` matches the goal.
  rw [← e]
  exact push_ok h₁ (by simp; omega) ≫ alu_ok h₂ rfl (by omega)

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
    -- Unpack the single `push k` instruction (`h`), and apply `push_ok` with `st.length + 1 ≤ 255`.
    obtain ⟨h, rfl⟩ := hA
    exact push_ok h (by simp [Expr.depth] at hd; omega)
  | var a =>
    -- Unpack `push (a.setWidth 15)` (`h₁`) and `lw` (`h₂`), and unfold `Expr.depth` (`1`) for the
    -- bounds.
    obtain ⟨h₁, h₂, rfl⟩ := hA
    simp only [Expr.depth] at hd
    -- The code pushes `a` as a 15-bit field, and `lw_ok` reads the address `a.setWidth 16`. The
    -- two words are equal, because `a` has 10 bits. `ha ▸ e` rewrites the type of the run `e`
    -- with the equation `ha`.
    have ha : (a.setWidth 15).setWidth 16 = a.setWidth 16 := by simp
    exact ha ▸ push_ok h₁ (by omega) ≫ lw_ok h₂ (by omega)
  | load i ih =>
    -- Split `expr (.load i)` into `expr i` (`hi`), `mask` (`hm`), and `lw` (`hl`).
    simp only [expr, List.append_assoc, At.append] at hA
    obtain ⟨m₁, hi, m₂, hm, hl, rfl⟩ := hA
    -- Unfold `Expr.depth` (`max i.depth 2`) so `omega` gets the stack bounds for `i` and `mask`.
    simp only [Expr.depth] at hd
    -- Evaluate `i`, mask it to a 10-bit source address, and read the RAM with `lw_ok`.
    exact ih hi (by omega) ≫ mask_ok hm (by omega) ≫ lw_ok hl (by omega)
  | op o x y ihx ihy =>
    -- Case split on whether `o` is unary (`not`, `shr`) or binary, and simplify the code and the
    -- depth in both cases.
    -- `↓reduceIte` is a simproc that reduces an `if` with a known condition.
    cases hu : o.unary <;>
      simp only [expr, Expr.depth, hu, Bool.false_eq_true, ↓reduceIte, List.nil_append,
        List.append_assoc, At.append] at hA hd
    · -- Two operands: evaluate `x`, then `y` above `x.eval`, then apply the binary `alu_ok`.
      obtain ⟨m₁, hx, m₂, hy, hl, rfl⟩ := hA
      exact ihx hx (by omega) ≫ ihy hy (by simp; omega) ≫ alu_ok hl hu (by omega)
    · -- One operand: `expr` skips `x`, evaluates `y`, and `alu1_ok` ignores the dummy first operand.
      obtain ⟨m, hy, hl, rfl⟩ := hA
      exact ihy hy (by omega) ≫ alu1_ok _ hl hu (by omega)
  | shl e ih =>
    -- Split `expr (.shl e)` into `expr e` (`he`), `dup` (`h₁`), and `alu add` (`h₂`).
    obtain ⟨m, he, h₁, h₂, rfl⟩ := At.append.mp hA
    -- Unfold `Expr.depth` (`max e.depth 2`) so `omega` gets the stack bounds for `e` and `dup`.
    simp only [Expr.depth] at hd
    -- Evaluate `e`, duplicate its value, and add it to itself (`v + v` equals `v <<< 1`).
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
  -- Zero remaining steps: both sides are `f a`.
  | zero => rfl
  -- Unfold `Nat.repeat` once to pull one `f` out of `Nat.repeat f (k + 1) a`, then apply `ih`.
  | succ k ih => rw [Nat.repeat, ih]; rfl

/-- The code of `c` executes `c`, and preserves the stack. The proof is an induction on `c`, with
one case for each clause of `stmt`. Each case splits its code as in `expr_correct`. The loop of
`rep` needs a nested induction on the number of iterations. -/
theorem stmt_correct {tbl : Table} {env : List (St → St)} (hP : Procs rom tbl env) (c : Stmt)
    {pc b : Nat} {st : List Word} {s : St} (hA : At rom pc (stmt tbl c) b)
    (hd : st.length + c.depth tbl ≤ 255) : Spec rom (Is pc st s) (Is b st (c.exec env s)) := by
  induction c generalizing pc b st s with
  | skip =>
    -- `stmt tbl .skip` is empty, so `pc = b` and zero machine steps preserve `Is`.
    obtain rfl : pc = b := hA
    exact Spec.zero
  | set a e =>
    -- Split `expr e` (`he`) and `swa a` (`h`), then unfold `Stmt.depth` (`e.depth`) for
    -- `expr_correct`.
    obtain ⟨m, he, h, rfl⟩ := At.append.mp hA
    simp only [Stmt.depth] at hd
    -- Push the value of `e`, and store it to the source address `a` via `set_ok`.
    exact expr_correct e he hd ≫ set_ok h (by omega)
  | store i e =>
    -- Split into `expr i` (`hi`), `mask` (`hm`), `expr e` (`he`), `sw` (`hsw`), and `drop`
    -- (`hdrop`).
    simp only [stmt, List.append_assoc, At.append] at hA
    obtain ⟨m₁, hi, m₂, hm, m₃, he, hsw, hdrop, rfl⟩ := hA
    -- Unfold `Stmt.depth` so `omega` gets the stack bounds for `i`, `mask`, and `e` on top of the
    -- address.
    simp only [Stmt.depth] at hd
    -- Evaluate address `i`, mask to 10 bits, evaluate `e`, write with `sw`, and drop the address.
    exact expr_correct i hi (by omega) ≫ mask_ok hm (by omega) ≫
      expr_correct e he (by simp; omega) ≫ sw_ok hsw (by omega) ≫ drop_ok hdrop (by omega)
  | out p e =>
    -- Split `expr e` (`he`) and `swa p.addr` (`h`), then unfold `Stmt.depth` (`e.depth`).
    obtain ⟨m, he, h, rfl⟩ := At.append.mp hA
    simp only [Stmt.depth] at hd
    -- Evaluate `e` and write it to port `p` via `out_ok`.
    exact expr_correct e he hd ≫ out_ok h (by omega)
  | seq c₁ c₂ ih₁ ih₂ =>
    -- Split `stmt tbl (seq c₁ c₂)` into `c₁` (`h₁`) and `c₂` (`h₂`), and unfold `Stmt.depth`.
    obtain ⟨m, h₁, h₂⟩ := At.append.mp hA
    simp only [Stmt.depth] at hd
    -- Run `c₁`, then `c₂`. `c₁` leaves the stack unchanged for `c₂`.
    exact ih₁ h₁ (by omega) ≫ ih₂ h₂ (by omega)
  | ite e c₁ c₂ ih₁ ih₂ =>
    -- The parts: the code of `e` to `m₁`, `jz`, the code of `c₁` to `m₂`, `jmp`, the code of `c₂`.
    simp only [stmt, List.append_assoc, At.append] at hA
    obtain ⟨m₁, he, _, ⟨hjz, rfl⟩, m₂, h₁, _, ⟨hjmp, rfl⟩, h₂⟩ := hA
    -- The jump offsets are code lengths. `omega` needs the address after each part for `fwd`.
    have hm₂ := h₁.length
    have hb := h₂.length
    -- Unfold `Stmt.depth` so `omega` gets the stack bounds for `e`, `c₁`, and `c₂`.
    simp only [Stmt.depth] at hd
    by_cases hv : e.eval s.mem = 0
    · -- Zero condition: `Stmt.exec` takes `c₂`, and `jz` jumps over `c₁` and `jmp` to `m₂ + 1`.
      simp only [Stmt.exec, hv, ne_eq, not_true_eq_false, ↓reduceIte]
      exact expr_correct e he (by omega) ≫ jz_zero hjz hv (fwd (by omega)) (by omega) ≫
        ih₂ h₂ (by omega)
    · -- Nonzero condition: `Stmt.exec` takes `c₁`, `jz` falls through, and `jmp` skips `c₂` to `b`.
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
    -- Unfold `Stmt.depth` so `omega` gets the stack bounds for `n`, the head (depth 2), and `c`.
    simp only [Stmt.depth] at hd
    -- Prove the loop invariant by induction on the trip count `k = v.toNat`: from `l`, with the
    -- counter `v` on top of `st`, the loop ends after the `drop`, at `m + 1 + 1`.
    have loop : ∀ k (v : Word) s, v.toNat = k →
        Spec rom (Is l (v :: st) s) (Is (m + 1 + 1) st (Nat.repeat (c.exec env) k s)) := by
      intro k
      induction k with
      | zero =>
        -- Counter 0 (`v = 0` by `bv_omega`): `dup` copies 0, `jz` jumps to the `drop`, and `drop`
        -- pops 0.
        intro v s hv
        exact dup_ok hdup (by omega) ≫ jz_zero hjz (by bv_omega) (fwd (by omega)) (by simp; omega) ≫
          drop_ok hdrop (by omega)
      | succ k ihk =>
        -- Counter `k + 1` (`v ≠ 0`): rewrite `Nat.repeat`, thus one execution of the body runs before
        -- `ihk`.
        intro v s hv
        rw [repeat_succ]
        -- `dup` copies `v`, `jz` falls through, `push 1` and `sub` decrement `v`, `c` runs, and `jmp`
        -- returns to `l`.
        exact dup_ok hdup (by omega) ≫ jz_next hjz (by bv_omega) (by simp; omega) ≫
          push_ok hpush (by simp; omega) ≫ alu_ok hsub rfl (by omega) ≫ ih hc (by simp; omega) ≫
          jmp_ok hjmp (back (by omega)) (by simp; omega) ≫ ihk _ _ (by simp [AluOp.eval]; bv_omega)
    -- Push the trip count `n.eval s.mem` onto the stack and enter the loop at `l`.
    exact expr_correct n hn (by omega) ≫ loop _ _ _ rfl
  | call f =>
    cases hf : tbl[f]? with
    | none =>
      -- No procedure `f` in `tbl`: `stmt` emits `[]` (`pc = b`), and `f ≥ env.length` gives
      -- `env.getD f id = id`.
      obtain rfl : pc = b := by simpa [stmt, hf, At] using hA
      have : env.length ≤ f := hP.1 ▸ List.getElem?_eq_none_iff.mp hf
      simpa [Stmt.exec, List.getD_eq_getElem?_getD, this] using Spec.zero
    | some proc =>
      -- Procedure `f` is in `tbl`: run the `call` instruction via `hP.2`, which leaves `0` on top,
      -- then `drop` it.
      simp only [stmt, Stmt.depth, hf] at hA hd
      obtain ⟨hcall, hdrop, rfl⟩ := hA
      exact hP.2 f _ _ hf hcall hd ≫ drop_ok hdrop (by omega)

/-! ## Procedures -/

/-- The procedure lemma. The procedures of `tbl` compute `env`, and the code of the procedure `p`
followed by `push 0` and `ret` is at `a`. Then the table with `(a, max 2 (p.depth tbl + 1))`
appended computes `env ++ [p.exec env]`. A call to an earlier procedure uses `hP`, and a call to
`p` runs `call`, the body `p` (via `stmt_correct` with `hP`), `push 0`, and `ret`. -/
theorem Procs.snoc {tbl : Table} {env : List (St → St)} {p : Stmt} {a b : Nat}
    (hP : Procs rom tbl env) (hA : At rom a (stmt tbl p ++ [.push 0, .ret]) b) :
    Procs rom (tbl ++ [(a, max 2 (p.depth tbl + 1))]) (env ++ [p.exec env]) := by
  -- Split the procedure code at `a` into the body `p` (which ends at `m`), `push 0`, and `ret`.
  obtain ⟨m, hp, hpush, hret, -⟩ := At.append.mp hA
  refine ⟨by simp [hP.1], fun f a' d hf pc st s hcall hd => ?_⟩
  -- `rcases h with h₁ | h₂` makes one goal for each side of the `∨` in `h`.
  -- Case split: `f` is an earlier procedure (`f < tbl.length`), or the appended procedure `p`.
  rcases Nat.lt_or_ge f tbl.length with hlt | hge
  · -- Earlier procedure: lookup in `tbl ++ [_]` and `env ++ [_]` reduces to `tbl[f]?` and `env[f]?`.
    rw [List.getElem?_append_left hlt] at hf
    simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (hP.1 ▸ hlt)] using
      hP.2 f a' d hf hcall hd
  · -- Appended procedure: `hf` is `some`, thus `f < tbl.length + 1`, and `f = tbl.length`.
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hf
    obtain rfl : f = tbl.length := by simp at hlt; omega
    -- The lookup at index `tbl.length` (equal to `env.length` by `hP.1`) gives `(a, d)` and
    -- `p.exec env`.
    simp [List.getD_eq_getElem?_getD, hP.1] at hf ⊢
    obtain ⟨rfl, rfl⟩ := hf
    -- Run `call a` (which pushes `retAddr pc`), the body `p`, `push 0` above `retAddr pc`, and
    -- `ret`.
    exact call_ok hcall (by omega) ≫ stmt_correct hP p hp (by simp; omega) ≫
      push_ok hpush (by simp; omega) ≫ ret_ok hret (by omega)

/-- The procedures compute `Program.env`. The proof is an induction on the list of procedures,
with `Procs.snoc` for each one. Each procedure appends its meaning to `env`, as in
`Program.env`. -/
theorem procs_correct (ps : List Stmt) {tbl : Table} {env : List (St → St)} {a b : Nat}
    (hP : Procs rom tbl env) (hA : At rom a (procs tbl a ps).1 b) :
    Procs rom (procs tbl a ps).2 (ps.foldl (fun env p => env ++ [p.exec env]) env) := by
  induction ps generalizing tbl env a with
  -- Empty procedure list: `procs` and `foldl` return `tbl` and `env` unchanged.
  | nil => exact hP
  | cons p ps ih =>
    -- Split the code into procedure `p` (to `m`) and the remaining procedures `ps` (from `m` to `b`).
    obtain ⟨m, hp, hps⟩ := At.append.mp hA
    -- Rewrite `m` to `a + c.length`, thus `hps` has the start address that `procs` uses for `ps`.
    rw [hp.length] at hps
    -- Extend `hP` with `p` via `Procs.snoc`, then apply `ih` to the remaining procedures `ps`.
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
  -- Build `At` with `At.ofGet`: each index `i < p.code.length` is below 2048, thus `setWidth 11`
  -- keeps `i`, and `decode_rom` gives `p.code[i]`.
  have h := At.ofGet (rom := fun pc => p.rom (pc.setWidth 11)) (a := 0) (c := p.code) fun i hi => by
    rw [Asm.Program.decode_rom]
    simp [Nat.mod_eq_of_lt (show i < 2048 by omega), hi]
  -- Simplify `0 + p.code.length` to `p.code.length`.
  simpa using h

/-- A compiled program has the code `code P`, and `setup` and `loop` need at most 255 stack
words. The proof splits on the stack depth guard and the ROM size guard in `compile`. -/
theorem compile_ok {P : Program} {p : Asm.Program} (hc : compile P = .ok p) :
    p.code = code P ∧
      max (P.setup.depth (procs [] 1 P.procs).2) (P.loop.depth (procs [] 1 P.procs).2) ≤ 255 := by
  -- Unfold `compile` and `ofCode`, and zeta-reduce `let tbl`, so that `split` can see the two
  -- `if` guards.
  dsimp only [compile, Asm.Program.ofCode] at hc
  -- Split on the stack depth bound (`≤ 255`) and the ROM size bound (`≤ 2048`).
  repeat' split at hc
  -- `cases hc` closes the two `.error = .ok p` branches, and gives `p = ⟨code P, [], _⟩` in the
  -- `.ok` branch.
  all_goals cases hc
  rename_i hd _
  exact ⟨rfl, hd⟩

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
  -- Split `Reach` into `StackOk` for steps `j < 2` and `Is` after 2 steps.
  refine ⟨fun j hj => ?_, ?_⟩
  -- `j < 2`, thus `j` is 0 (the `push`) or 1 (the `lw`). Lean checks that the match is exhaustive.
  · match j, hj with
    | 0, _ => simp [StackOk, Ports.run, hpc, hst, h₁, Instr.needs, Isa.step]
    | 1, _ => simp [StackOk, Ports.run, Ports.step, Isa.step, hpc, hst, h₁, h₂, Instr.needs]
  -- Evaluate 2 steps of `Ports.run` and `log` (`push 0x403`, then `lw`). The stack is then
  -- `[Isa.read ...]`.
  · simp [Is, Ports.run, Ports.step, Isa.step, hpc, hst, h₁, h₂, BitVec.ofNat_add, log, portWrite,
      hw]
    -- The world writes `x 0` to `inAddr` after step 0, thus `lw` reads `x 0`, and the source RAM
    -- does not change.
    exact ⟨by simp [Isa.read, dataWords, inAddr], (hram.input _).input _⟩

/-- The frames. Let `I T s` state that at time `T` the machine is at the frame loop with the
source state `s`. If `I` holds for the first frame (`h₀`), and each frame at `T` gives a later
frame `T' > T` with the input word `x T` (`h`), then there are strictly increasing times `t k`,
one for each frame `k`, where `I (t k)` holds for the source state
`P.state (fun i => x (t i)) k`.

The proof has three parts:

1. `step T s` is one frame of the source semantics with the input word `x T`.
2. `fr k` is the pair `(T, s)` of frame `k`, bundled in a subtype with its proof of `I T s`.
   Frame 0 uses `h₀.choose` and `h₀.choose_spec`. Each later frame uses `(h T s hI).choose` for
   the next time and `(h T s hI).choose_spec.2` for the proof that `I` holds after `step T s`.
   The subtype carries the proof `I T s`, thus `Nat.repeat` can apply `h` directly at each step.
3. `e k` proves by induction on `k` that the state `(fr k).1.2` equals `P.state` with the input
   stream `fun i => x (fr i).1.1`. Then `t k := (fr k).1.1` satisfies `t k < t (k + 1)` by
   `choose_spec.1`, and `I (t k) (P.state ... k)` by a rewrite of `(fr k).2` with `e k`. -/
theorem frames {I : Nat → St → Prop} (P : Program) (x : Nat → Word)
    (h₀ : ∃ T, I T (P.state (fun _ => 0) 0))
    (h : ∀ T s, I T s →
      ∃ T', T < T' ∧ I T' (P.loop.exec P.env { s with mem := upd s.mem P.key (x T) })) :
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ ∀ k, I (t k) (P.state (fun i => x (t i)) k) := by
  -- One frame of the source semantics from the state `s` at time `T`, with the input word `x T`.
  let step (T : Nat) (s : St) : St := P.loop.exec P.env { s with mem := upd s.mem P.key (x T) }
  -- Build the sequence of frames `k ↦ ((T_k, s_k), hI_k)` by primitive recursion (`Nat.repeat`).
  -- The subtype carries the proof `I q.1 q.2`, thus each step can give `q.2` directly to `h`.
  let fr (k : Nat) : { q : Nat × St // I q.1 q.2 } :=
    Nat.repeat (fun q => ⟨((h q.1.1 q.1.2 q.2).choose, step q.1.1 q.1.2),
      (h q.1.1 q.1.2 q.2).choose_spec.2⟩) k ⟨(h₀.choose, P.state (fun _ => 0) 0), h₀.choose_spec⟩
  -- The state `(fr k).1.2` that `step` accumulates is `P.state` for the chosen frame times
  -- `i ↦ (fr i).1.1`.
  have e (k : Nat) : (fr k).1.2 = P.state (fun i => x (fr i).1.1) k := by
    induction k with
    -- At frame 0, both sides are `P.setup.exec P.env ⟨fun _ => 0, []⟩` regardless of the key stream.
    | zero => rfl
    -- At frame `k + 1`, `(fr (k + 1)).1.2` is `step (fr k).1.1 (fr k).1.2`, and `ih` rewrites
    -- `(fr k).1.2`.
    | succ k ih => show step _ _ = _; rw [ih]; rfl
  -- Witness `t k := (fr k).1.1`: `choose_spec.1` gives `t k < t (k + 1)`, and `e k` rewrites
  -- `(fr k).2`.
  exact ⟨fun k => (fr k).1.1, fun k => (h _ _ (fr k).2).choose_spec.1, fun k => e k ▸ (fr k).2⟩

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
  -- Unpack the compiled code and the 255-word stack bound from `compile_ok`.
  obtain ⟨hcode, hd⟩ := compile_ok hc
  -- Place `code P` in the ROM at address 0 with `At.program`.
  have hA : At rom 0 (code P) (code P).length := hcode ▸ At.program p
  -- Split `code P` into its sequential blocks with `At.append`.
  simp only [code, List.append_assoc, At.append] at hA
  -- The `jmp` at 0, the procedures from 1 to `A`, and `setup` from `A` to the frame loop `L`.
  obtain ⟨_, ⟨hjmp, rfl⟩, A, hps, L, hsetup, hframe⟩ := hA
  -- The frame loop: `push 0x403`, `lw`, `swa key` at `L`, `loop` to `E`, and the jump back. The
  -- jump back is the last part, thus the address after it is not used.
  obtain ⟨_, ⟨hpush, hlw, hswa, rfl⟩, E, hloop, hback, -⟩ := hframe
  -- Prove that the start address `L` of the frame loop is `loopAddr P`.
  have hL : L = loopAddr P := by rw [hsetup.length, hps.length]; simp [loopAddr]
  -- Express the end address `E` of `loop` with `L` and the length of `loop`, for `back` below.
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
    -- Apply `h` to the initial machine state `⟨0, [], fun _ => 0⟩` with the empty log.
    exact ⟨n, h x _ [] ⟨rfl, rfl, fun _ => rfl, rfl⟩⟩
  -- One frame: read the input word, write it to `key`, run `loop`, and jump back.
  have h₁ : ∀ T s, I T s →
      ∃ T', T < T' ∧ I T' (P.loop.exec P.env { s with mem := upd s.mem P.key (x T) }) := by
    intro T s hT
    -- Append the 2-step input read (`push 0x403`, `lw`) onto the reachability invariant `hT`.
    have h₂ : Reach rom x ⟨0, [], fun _ => 0⟩ [] (T + 2) (Is (L + 1 + 1) [x T] s) :=
      hT.seq fun m w h => input_ok hpush hlw h
    -- From `[x T]`, write `x T` to `key`, execute `loop`, and jump back to the frame loop `L`.
    have h : Spec rom (Is (L + 1 + 1) [x T] s)
        (Is L [] (P.loop.exec P.env { s with mem := upd s.mem P.key (x T) })) :=
      set_ok hswa (by simp) ≫ stmt_correct hP P.loop hloop (by simp; omega) ≫
        jmp_ok hback (back (by simp; omega)) (by simp)
    -- Compose `h₂` with `h` to get the instruction count `n` of `h`, and the strict increase
    -- `T < T + 2 + n`.
    obtain ⟨n, hn⟩ := h₂.spec h
    exact ⟨T + 2 + n, by omega, hn⟩
  -- `frames` gives the sequence of frame times `t` from `h₀` and `h₁`.
  obtain ⟨t, ht, hI⟩ := frames P x h₀ h₁
  refine ⟨t, ht, fun j => ?_, fun k => ?_⟩
  · -- `t` increases, thus `j < t (j + 1)`, and `I` at `t (j + 1)` gives the stack premise at `j`.
    have : ∀ k, k ≤ t k := fun k => by
      induction k with
      | zero => omega
      | succ k ih => have := ht k; omega
    exact (hI (j + 1)).1 j (by have := this (j + 1); omega)
  · -- Unpack `pc`, `ram`, and `log` at frame `k`. `List.append_nil` drops the empty initial log `[]`.
    obtain ⟨-, hpc, -, hram, hw⟩ := hI k
    rw [List.append_nil] at hw
    exact ⟨hL ▸ hpc, hram, hw⟩

end Compiler
