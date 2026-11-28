import Compile
import Isa.Stack
import Hw.Computer

/-! # Compiler correctness

The proof has five parts:

* The core: code in ROM (`At`), port writes of a run (`log`), and runs (`Reach`, `Spec`).
  The composition law of `Spec` is `Spec.seq`, written `h₁ ≫ h₂`.
* The relation `Is` between a machine state and a source state, plus one lemma for each
  instruction that the compiler emits.
* `expr_correct` and `stmt_correct`: one case for each clause of `expr` and `stmt`. A
  helper lemma for each clause splits its code into parts.
* `procs_correct`: the procedures compute `Program.env`.
* `compile_correct`: the frame loop, by induction on frames.
-/

namespace Compile
open Isa Isa.Ports CoreLang

variable {rom : PAddr → Word}

/-! ## Code in the ROM -/

/-- `At rom a c b`: ROM holds code `c` from address `a`, and `b` is the address immediately
after `c`. -/
def At (rom : PAddr → Word) : Nat → List Instr → Nat → Prop
  | a, [], b => a = b
  | a, i :: c, b => decode (rom (.ofNat 12 a)) = i ∧ At rom (a + 1) c b

/-- Append law for `At`: the code `c ++ d` is in ROM if `c` is in ROM and `d` follows it.
The proof uses induction on `c`. -/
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

/-! ## The parts of the code

Each `expr` or `stmt` clause emits a list of parts joined with `++`. A part is either the
code for a subterm or a block of instructions. One lemma per clause exposes the parts in
ROM in code order, where each `∃` names the address after a part. A two-part clause, such
as `set`, needs no lemma because `At.append` splits its code directly.

Every proof follows the same pattern: `List.append_assoc` reassociates each `++` to the
right, and `At.append` splits the code at each `++`. In `expr_correct` and `stmt_correct`,
`obtain` splits an instruction block into one fact per instruction. Its `rfl` replaces the
end address of the block with the start address plus the instruction count. -/

section Parts
variable {pc b : Nat} {tbl : Table}

/-- Code layout for `load i`: `i`, `mask`, and `lw`. -/
theorem At.load {i : Expr} (h : At rom pc (expr (.load i)) b) :
    ∃ m₁, At rom pc (expr i) m₁ ∧ ∃ m₂, At rom m₁ mask m₂ ∧ At rom m₂ [.lw] b := by
  simpa only [expr, List.append_assoc, At.append] using h

/-- Code layout for a binary operation `op o x y`: `x`, `y`, and the ALU instruction. -/
theorem At.op₂ {o : AluOp} {x y : Expr} (hu : o.unary = false)
    (h : At rom pc (expr (.op o x y)) b) :
    ∃ m₁, At rom pc (expr x) m₁ ∧ ∃ m₂, At rom m₁ (expr y) m₂ ∧ At rom m₂ [.alu o] b := by
  simpa only [expr, hu, Bool.false_eq_true, ↓reduceIte, List.append_assoc, At.append] using h

/-- Code layout for a unary operation `op o x y`: `y` and the ALU instruction. The compiler
emits no code for `x`. -/
theorem At.op₁ {o : AluOp} {x y : Expr} (hu : o.unary = true)
    (h : At rom pc (expr (.op o x y)) b) :
    ∃ m, At rom pc (expr y) m ∧ At rom m [.alu o] b := by
  simpa only [expr, hu, ↓reduceIte, List.nil_append, At.append] using h

/-- Code layout for `store i e`: `i`, `mask`, `e`, and the trailing block `sw` and `drop`.
-/
theorem At.store {i e : Expr} (h : At rom pc (stmt tbl (.store i e)) b) :
    ∃ m₁, At rom pc (expr i) m₁ ∧ ∃ m₂, At rom m₁ mask m₂ ∧ ∃ m₃, At rom m₂ (expr e) m₃ ∧
      At rom m₃ [.sw, .drop] b := by
  simpa only [stmt, List.append_assoc, At.append] using h

/-- Code layout for `ite e c₁ c₂`: `e`, a `jz` over `c₁` and the jump, `c₁`, a `jmp` over
`c₂`, and `c₂`. -/
theorem At.ite {e : Expr} {c₁ c₂ : Stmt} (h : At rom pc (stmt tbl (.ite e c₁ c₂)) b) :
    ∃ m₁, At rom pc (expr e) m₁ ∧
      ∃ m₂, At rom m₁ [.jz (.ofNat 12 ((stmt tbl c₁).length + 2))] m₂ ∧
      ∃ m₃, At rom m₂ (stmt tbl c₁) m₃ ∧
      ∃ m₄, At rom m₃ [.jmp (.ofNat 12 ((stmt tbl c₂).length + 1))] m₄ ∧
      At rom m₄ (stmt tbl c₂) b := by
  simpa only [stmt, List.append_assoc, At.append] using h

/-- Code layout for `rep n c`: `n`, the loop head (`dup`, `jz` to `drop`, `push 1`, `sub`),
and `c`. A trailing block holds the `jmp` back to the head and `drop`. -/
theorem At.rep {n : Expr} {c : Stmt} (h : At rom pc (stmt tbl (.rep n c)) b) :
    ∃ l, At rom pc (expr n) l ∧
      ∃ m₁, At rom l [.dup, .jz (.ofNat 12 ((stmt tbl c).length + 4)), .push 1, .alu .sub] m₁ ∧
      ∃ m₂, At rom m₁ (stmt tbl c) m₂ ∧
      At rom m₂ [.jmp (-.ofNat 12 ((stmt tbl c).length + 4)), .drop] b := by
  simpa only [stmt, List.append_assoc, At.append] using h

/-- Code layout for a call to procedure `f` at address `a`: `call a`, then `drop` to
discard the result. The proof looks up `f` in the table. -/
theorem At.call {f a d : Nat} (hf : tbl[f]? = some (a, d)) (h : At rom pc (stmt tbl (.call f)) b) :
    At rom pc [.call (.ofNat 12 a), .drop] b := by
  simpa only [stmt, hf] using h

end Parts

/-! ## Port writes of a run -/

/-- A list of port writes, newest first. -/
abbrev Log := List (Port × Word)

/-- Returns the port mapped to data address `a`, if any. -/
def portAt (a : DAddr) : Option Port := [Port.ctl, .mosi, .sck].find? (·.addr.setWidth 16 = a)

/-- The port write produced by the instruction at `m.pc`, as a list of zero or one entry.
`swa a` writes the top word to address `a`, and `sw` writes it to the address in the word
below it. -/
def portWrite (rom : PAddr → Word) (m : State) : Log :=
  let to (a : DAddr) : Log := match portAt a with
    | some p => [(p, m.stack.headD 0)]
    | none => []
  match decode (rom m.pc) with
  | .swa a => to (a.setWidth 16)
  | .sw => to (m.stack.tail.headD 0)
  | _ => []

/-- The port writes from the first `n` instructions of run `M`, newest first. -/
def log (rom : PAddr → Word) (M : Nat → State) : Nat → Log
  | 0 => []
  | n + 1 => portWrite rom (M n) ++ log rom M n

/-! ## Runs -/

/-- Splits a run of `n + k` instructions into `n` instructions followed by `k` instructions
on the remaining input stream. The proof uses induction on `n`. -/
theorem run_add (x : Nat → Word) (m : State) (n k : Nat) :
    Ports.run rom x m (n + k) = Ports.run rom (fun i => x (n + i)) (Ports.run rom x m n) k := by
  induction n generalizing x m with
  | zero => simp only [Nat.zero_add]; rfl
  | succ n ih =>
    rw [Nat.add_right_comm, Ports.run, ih, Ports.run]
    congr; funext i; congr 1; omega

/-- Splits the log of `n + k` instructions into the log of the last `k` followed by the log
of the first `n`. The proof uses induction on `k`. -/
theorem log_add (x : Nat → Word) (m : State) (n k : Nat) :
    log rom (Ports.run rom x m) (n + k) =
      log rom (Ports.run rom (fun i => x (n + i)) (Ports.run rom x m n)) k ++
        log rom (Ports.run rom x m) n := by
  induction k with
  | zero => rfl
  | succ k ih => rw [← Nat.add_assoc, log, log, ih, run_add, List.append_assoc]

/-- `Reach rom x m w n Q`: describes a run of `n` instructions from state `m` with input
stream `x` and log `w`. Each of the first `n` instructions satisfies the stack premise, and
the final state and log satisfy `Q`. -/
def Reach (rom : PAddr → Word) (x : Nat → Word) (m : State) (w : Log) (n : Nat)
    (Q : State → Log → Prop) : Prop :=
  (∀ j < n, StackOk 255 rom dataWords (Ports.run rom x m j)) ∧
    Q (Ports.run rom x m n) (log rom (Ports.run rom x m) n ++ w)

/-- Composes a run of `n` instructions to `Q` with a run of `k` instructions from `Q` on
the remaining input stream. Together they form one run of `n + k` instructions. Instruction
`i` of the second run is instruction `n + i` of the combined run (`run_add`), and `log_add`
joins the two logs. -/
theorem Reach.seq {x : Nat → Word} {m : State} {w : Log} {n k : Nat}
    {Q R : State → Log → Prop} (h₁ : Reach rom x m w n Q)
    (h₂ : ∀ m w, Q m w → Reach rom (fun i => x (n + i)) m w k R) : Reach rom x m w (n + k) R := by
  obtain ⟨ok₁, hQ⟩ := h₁
  obtain ⟨ok₂, hR⟩ := h₂ _ _ hQ
  refine ⟨fun j hj => ?_, ?_⟩
  · by_cases h : j < n
    · exact ok₁ j h
    · obtain ⟨i, rfl⟩ : ∃ i, j = n + i := ⟨j - n, by omega⟩
      rw [run_add]
      exact ok₂ i (by omega)
  · rw [run_add, log_add, List.append_assoc]
    exact hR

/-- `Spec rom P Q`: from any state that satisfies `P` and any input stream, the machine
reaches `Q` in `n` instructions. Because the quantifier binds `n` before `x`, `n` does not
depend on the input stream. -/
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

/-- Extends a run to `P` with a `Spec` from `P` to `Q` to form a longer run to `Q`. -/
theorem Reach.spec {x : Nat → Word} {m : State} {w : Log} {n : Nat}
    {P Q : State → Log → Prop} (h₁ : Reach rom x m w n P) (h₂ : Spec rom P Q) :
    ∃ k, Reach rom x m w (n + k) Q :=
  let ⟨k, h₂⟩ := h₂
  ⟨k, h₁.seq fun m w hP => h₂ _ m w hP⟩

/-! ## The relation -/

/-- The RAM holds the source memory: at each source address `a`, RAM stores `mem a`. A
source address is a data address below `0x400`, so it never collides with a port address or
the input word address. -/
def Holds (ram : DAddr → Word) (mem : Addr → Word) : Prop :=
  ∀ a : Addr, ram (a.setWidth 16) = mem a

section Holds
variable {ram : DAddr → Word} {mem : Addr → Word}

/-- Reading a source address returns the source word. The address is below `dataWords`. -/
theorem Holds.read (h : Holds ram mem) (a : Addr) :
    Isa.read dataWords ram (a.setWidth 16) = mem a := by
  have := a.isLt
  simp [Isa.read, dataWords, h a]
  omega

/-- Writing to a source address updates source memory with `upd`. Two source addresses
match as data addresses only when they are equal. -/
theorem Holds.write (h : Holds ram mem) (a : Addr) (v : Word) :
    Holds (Isa.write dataWords ram (a.setWidth 16) v) (upd mem a v) := by
  intro b
  have hlt : (a.setWidth 16).toNat < dataWords := by have := a.isLt; simp [dataWords]; omega
  have e : b.setWidth 16 = a.setWidth 16 ↔ b = a := ⟨fun e => by bv_omega, fun e => by rw [e]⟩
  simp only [Isa.write, hlt, ite_true, upd, e]
  split <;> simp [h b]

/-- A write to a port preserves the source memory. A port address is `0x400` or more. -/
theorem Holds.port (h : Holds ram mem) (p : Port) (v : Word) :
    Holds (Isa.write dataWords ram (p.addr.setWidth 16) v) mem := by
  intro b
  have e : b.setWidth 16 ≠ p.addr.setWidth 16 := by cases p <;> simp [Port.addr] <;> bv_omega
  unfold Isa.write
  split <;> simp [e, h b]

/-- Writing the input word from the world preserves source memory. -/
theorem Holds.input (h : Holds ram mem) (y : Word) :
    Holds (fun b => if b = inAddr then y else ram b) mem := by
  intro b
  have e : b.setWidth 16 ≠ inAddr := by simp [inAddr]; bv_omega
  simp [e, h b]

end Holds

/-- No port has a source address. -/
theorem portAt_low (a : Addr) : portAt (a.setWidth 16) = none := by
  have e : ∀ p : Port, p.addr.setWidth 16 ≠ a.setWidth 16 := by
    intro p; cases p <;> simp [Port.addr] <;> bv_omega
  simp [portAt, e]

/-- `portAt` finds each port at its own address. -/
theorem portAt_addr (p : Port) : portAt (p.addr.setWidth 16) = some p := by
  cases p <;> rfl

/-- Relates machine state `m` and log `w` to program counter `pc`, stack `st`, and source
state `s`. The machine is at `pc` with stack `st`, RAM holds `s.mem`, and `w` equals
`s.out`. -/
def Is (pc : Nat) (st : List Word) (s : St) (m : State) (w : Log) : Prop :=
  m.pc = .ofNat 12 pc ∧ m.stack = st ∧ Holds m.ram s.mem ∧ w = s.out

/-- Single-instruction step rule. If the ISA step establishes `Is`, then stepping with an
external input word establishes `Is` as well. This holds because the world writes only the
input word. The stack premise follows from the two stack lengths. -/
theorem Spec.one {pc pc' : Nat} {st st' : List Word} {s s' : St}
    (hn : (decode (rom (.ofNat 12 pc))).needs ≤ st.length) (hd : st'.length ≤ 255)
    (h : ∀ m w, Is pc st s m w → Is pc' st' s' (Isa.step rom dataWords m) (portWrite rom m ++ w)) :
    Spec rom (Is pc st s) (Is pc' st' s') := by
  refine ⟨1, fun x m w hm => ?_⟩
  obtain ⟨hpc, hst, hram, hw⟩ := h m w hm
  refine ⟨fun j hj => ?_, hpc, hst, hram.input _, by simpa [log, Ports.run] using hw⟩
  obtain rfl : j = 0 := by omega
  exact ⟨by rw [Ports.run, hm.1, hm.2.1]; exact hn, by rw [Ports.run, hst]; exact hd⟩

/-! ## The instructions

One lemma for each instruction form in the compiled code. `h` states that the instruction
sits at `pc`, and `hd` states that the resulting stack has at most 255 words. Each proof
applies `Spec.one` and evaluates the step with `simp`. -/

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

/-- A unary operation replaces its operand with its result. Because `o.eval` ignores its
first argument, the result is `o.eval a b` for any `a`. -/
theorem alu1_ok {o : AluOp} {b : Word} (a : Word) (h : decode (rom (.ofNat 12 pc)) = .alu o)
    (hu : o.unary = true) (hd : st.length < 255) :
    Spec rom (Is pc (b :: st) s) (Is (pc + 1) (o.eval a b :: st) s) :=
  Spec.one (by simp [h, Instr.needs, hu]) (by simp; omega) fun m w ⟨hpc, hst, hram, hw⟩ => by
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

/-- `swa` to a source address writes the top word to source memory. -/
theorem set_ok {a : Addr} {v : Word} (h : decode (rom (.ofNat 12 pc)) = .swa (a.setWidth 12))
    (hd : st.length ≤ 255) :
    Spec rom (Is pc (v :: st) s) (Is (pc + 1) st { s with mem := upd s.mem a v }) :=
  Spec.one (by simp [h, Instr.needs]) hd fun m w ⟨hpc, hst, hram, hw⟩ => by
    simp [Is, Isa.step, hpc, hst, h, portWrite, hw, BitVec.ofNat_add, portAt_low, hram.write]

/-- `swa` to a port address prepends the port write to the log. -/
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

/-- `jz` with 0 on top of the stack jumps to `pc + o`, which equals `t`. -/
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

/-- `jmp` jumps to `pc + o`, which equals `t`. -/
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

/-- `mask` converts top word `v` to its source address (bits 9 to 0). Bitwise `and` with
`0x3FF = 2 ^ 10 - 1` computes `v` modulo `2 ^ 10`. -/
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

/-- Every compiled expression pushes at least one word. -/
theorem depth_pos (e : Expr) : 0 < e.depth := by
  induction e <;> simp only [Expr.depth] <;> (try split) <;> omega

/-- The compiled code for `e` pushes the value of `e`. The proof uses induction on `e` with
one case per clause of `expr`. In each case, a lemma from "The parts of the code" splits
the code into parts. Then `obtain` names them, `≫` composes them in sequence, and each
`by omega` proves a stack bound from `hd`. -/
theorem expr_correct (e : Expr) {pc b : Nat} {st : List Word} {s : St} (hA : At rom pc (expr e) b)
    (hd : st.length + e.depth ≤ 255) : Spec rom (Is pc st s) (Is b (e.eval s.mem :: st) s) := by
  induction e generalizing pc b st with
  | lit k =>
    obtain ⟨h, rfl⟩ := hA
    exact push_ok h (by simp [Expr.depth] at hd; omega)
  | var a =>
    obtain ⟨h₁, h₂, rfl⟩ := hA
    simp only [Expr.depth] at hd
    have ha : (a.setWidth 15).setWidth 16 = a.setWidth 16 := by simp
    exact ha ▸ push_ok h₁ (by omega) ≫ lw_ok h₂ (by omega)
  | load i ih =>
    obtain ⟨m₁, hi, m₂, hm, hl, rfl⟩ := At.load hA
    simp only [Expr.depth] at hd
    exact ih hi (by omega) ≫ mask_ok hm (by omega) ≫ lw_ok hl (by omega)
  | op o x y ihx ihy =>
    cases hu : o.unary
    · -- Two operands: `x`, then `y` above it.
      obtain ⟨m₁, hx, m₂, hy, hl, rfl⟩ := At.op₂ hu hA
      simp only [Expr.depth, hu, Bool.false_eq_true, ↓reduceIte] at hd
      exact ihx hx (by omega) ≫ ihy hy (by simp; omega) ≫ alu_ok hl hu (by omega)
    · -- One operand: only `y`.
      obtain ⟨m, hy, hl, rfl⟩ := At.op₁ hu hA
      simp only [Expr.depth, hu, ↓reduceIte] at hd
      have := depth_pos y
      exact ihy hy (by omega) ≫ alu1_ok _ hl hu (by omega)
  | shl e ih =>
    obtain ⟨m, he, h₁, h₂, rfl⟩ := At.append.mp hA
    simp only [Expr.depth] at hd
    exact ih he (by omega) ≫ dup_ok h₁ (by omega) ≫ alu_ok h₂ rfl (by omega)

/-! ## Statements -/

/-- States that the procedures in `tbl` sit in ROM and compute `env`. Consider procedure
`f` at address `a` with stack depth `d`. From a stack of at most `255 - d` words, `call a`
runs `env[f]` and returns to the instruction after `call` with result 0. -/
def Procs (rom : PAddr → Word) (tbl : Table) (env : List (St → St)) : Prop :=
  tbl.length = env.length ∧
  ∀ f a d, tbl[f]? = some (a, d) → ∀ {pc st s}, decode (rom (.ofNat 12 pc)) = .call (.ofNat 12 a) →
    st.length + d ≤ 255 → Spec rom (Is pc st s) (Is (pc + 1) (0 :: st) (env.getD f id s))

/-- `repeat` applies `f` once, then applies it `k` more times. -/
theorem repeat_succ {α : Type} (f : α → α) (k : Nat) (a : α) :
    Nat.repeat f (k + 1) a = Nat.repeat f k (f a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.repeat, ih]; rfl

/-- The compiled code for `c` executes `c` and preserves the stack. The proof uses
induction on `c` with one case per clause of `stmt`. The `rep` loop requires a nested
induction on the iteration count. -/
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
    obtain ⟨m₁, hi, m₂, hm, m₃, he, hsw, hdrop, rfl⟩ := At.store hA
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
    obtain ⟨m₁, he, _, ⟨hjz, rfl⟩, m₂, h₁, _, ⟨hjmp, rfl⟩, h₂⟩ := At.ite hA
    have := h₁.length
    have := h₂.length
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
    obtain ⟨l, hn, _, ⟨hdup, hjz, hpush, hsub, rfl⟩, m, hc, hjmp, hdrop, rfl⟩ := At.rep hA
    have := hc.length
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
      subst hA
      have : env.length ≤ f := hP.1 ▸ List.getElem?_eq_none_iff.mp hf
      simp only [Stmt.exec, List.getD_eq_getElem?_getD, List.getElem?_eq_none this,
        Option.getD_none, id]
      exact Spec.zero
    | some proc =>
      obtain ⟨hcall, hdrop, rfl⟩ := At.call hf hA
      simp only [Stmt.depth, hf] at hd
      exact hP.2 f _ _ hf hcall hd ≫ drop_ok hdrop (by omega)

/-! ## Procedures -/

/-- Extends the procedure table with one more procedure. Assume `tbl` computes `env` and
procedure `p` sits at address `a`. Then appending `p` at `a` computes `env` extended with
the semantics of `p`. Calling `p` runs `call`, the body, `push 0`, and `ret`. Because the
body can call only earlier procedures, `stmt_correct` for the body uses `hP`. -/
theorem Procs.snoc {tbl : Table} {env : List (St → St)} {p : Stmt} {a b : Nat}
    (hP : Procs rom tbl env) (hA : At rom a (stmt tbl p ++ [.push 0, .ret]) b) :
    Procs rom (tbl ++ [(a, max 2 (p.depth tbl + 1))]) (env ++ [p.exec env]) := by
  obtain ⟨m, hp, hpush, hret, -⟩ := At.append.mp hA
  refine ⟨by simp [hP.1], fun f a' d hf pc st s hcall hd => ?_⟩
  rcases Nat.lt_or_ge f tbl.length with hlt | hge
  · -- A procedure before `p`: unchanged.
    rw [List.getElem?_append_left hlt] at hf
    have e : (env ++ [p.exec env]).getD f id = env.getD f id := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hP.1 ▸ hlt)]
    rw [e]
    exact hP.2 f a' d hf hcall hd
  · -- The procedure `p`, the last one in the table.
    obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hf
    obtain rfl : f = tbl.length := by simp at hlt; omega
    rw [List.getElem?_concat_length, Option.some.injEq, Prod.mk.injEq] at hf
    obtain ⟨rfl, rfl⟩ := hf
    have e : (env ++ [p.exec env]).getD tbl.length id = p.exec env := by
      simp [hP.1, List.getD_eq_getElem?_getD]
    rw [e]
    exact call_ok hcall (by omega) ≫ stmt_correct hP p hp (by simp; omega) ≫
      push_ok hpush (by simp; omega) ≫ ret_ok hret (by omega)

/-- The compiled procedures compute `Program.env`. The proof uses induction on the
procedure list with `Procs.snoc` at each step. Each procedure appends its semantics to
`env`, as in `Program.env`. -/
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

/-- The ROM holds the program code from address 0. Every code address is below 2048, so bit
11 of `pc` has no effect. The proof uses induction on the code after `pre`. -/
theorem At.program (p : Asm.Program) :
    At (fun pc => p.rom (pc.setWidth 11)) 0 p.code p.code.length := by
  suffices ∀ c pre, pre ++ c = p.code →
      At (fun pc => p.rom (pc.setWidth 11)) pre.length c p.code.length from this p.code [] rfl
  intro c
  induction c with
  | nil => intro pre h; simp at h; simp [At, h]
  | cons i c ih =>
    intro pre h
    refine ⟨?_, by simpa using ih (pre ++ [i]) (by simp [← h])⟩
    have hlt : pre.length < 2048 := by
      have := p.fits; rw [← h] at this; simp [Asm.romSize] at this; omega
    rw [Asm.Program.decode_rom, ← h]
    simp [Nat.mod_eq_of_lt hlt]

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

/-- The input read at the frame loop: `push 0x403`, then `lw`. The world writes `x 0` after
the `push`, and `lw` reads it. This is the only input word read. Because these two steps
depend on the input stream, the proof evaluates them directly without `Spec`. -/
theorem input_ok {L : Nat} {s : St} (h₁ : decode (rom (.ofNat 12 L)) = .push 0x403)
    (h₂ : decode (rom (.ofNat 12 (L + 1))) = .lw) {x : Nat → Word} {m : State} {w : Log}
    (hm : Is L [] s m w) : Reach rom x m w 2 (Is (L + 1 + 1) [x 0] s) := by
  obtain ⟨hpc, hst, hram, hw⟩ := hm
  rw [BitVec.ofNat_add] at h₂
  refine ⟨fun j hj => ?_, ?_⟩
  · match j, hj with
    | 0, _ => simp [StackOk, Ports.run, hpc, hst, h₁, Instr.needs, Isa.step]
    | 1, _ => simp [StackOk, Ports.run, Ports.step, Isa.step, hpc, hst, h₁, h₂, Instr.needs]
  · simp [Is, Ports.run, Ports.step, Isa.step, hpc, hst, h₁, h₂, BitVec.ofNat_add, log, portWrite,
      hw]
    exact ⟨by simp [Isa.read, dataWords, inAddr], (hram.input _).input _⟩

/-- Builds the sequence of frame times. Let `I T s` mean the machine is at the frame loop
at time `T` with source state `s`. Assume `I` holds for the first frame, and every frame at
`T` advances to a later frame with input word `x T`. Then times `t k` exist for every frame
`k` with input words `x (t k)`. The first frame state does not depend on the input words.

The proof builds the frames by recursion. Each frame packs a time, a state, and a proof of
`I`. `next` picks the next time from `h` with `Classical.choose`. -/
theorem frames {I : Nat → St → Prop} (P : Program) (x : Nat → Word)
    (h₀ : ∃ T, I T (P.state (fun _ => 0) 0))
    (h : ∀ T s, I T s →
      ∃ T', T < T' ∧ I T' (P.loop.exec P.env { s with mem := upd s.mem P.key (x T) })) :
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ ∀ k, I (t k) (P.state (fun i => x (t i)) k) := by
  let next (q : {q : Nat × St // I q.1 q.2}) : {q : Nat × St // I q.1 q.2} :=
    ⟨(Classical.choose (h _ _ q.2), _), (Classical.choose_spec (h _ _ q.2)).2⟩
  let F (k : Nat) := Nat.repeat next k ⟨(Classical.choose h₀, _), Classical.choose_spec h₀⟩
  -- The state of frame `k` is `P.state`, by induction on `k`.
  have e : ∀ k, (F k).1.2 = P.state (fun i => x (F i).1.1) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show P.loop.exec P.env _ = _; rw [ih]; rfl
  exact ⟨fun k => (F k).1.1, fun k => (Classical.choose_spec (h _ _ (F k).2)).1,
    fun k => e k ▸ (F k).2⟩

/-- Compiler correctness. Assume `P` compiles to `p`, `x` is the input stream, and `M j` is
the machine state after `j` instructions. Then strictly increasing times `t k` exist with
three properties:

* Every instruction satisfies the hardware stack premise.
* At time `t k`, the machine is at the frame loop and RAM below `0x400` holds the memory of
  frame `k`. Up to time `t k`, the machine port writes match the source port writes.
* Frame `k` reads input word `x (t k)`. The world writes that word right after instruction
  `t k`, which is the `push 0x403` of the frame loop.

The proof combines code facts from `compile_ok` and `At.program`, procedures from
`procs_correct`, startup (`jmp`, `setup`), and one frame (`input_ok`, `swa key`, `loop`,
and the jump back). `frames` then produces the sequence `t`. -/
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
  obtain ⟨_, ⟨hjmp, rfl⟩, A, hps, L, hsetup, _, ⟨hpush, hlw, hswa, rfl⟩, E, hloop, hback, -⟩ := hA
  rw [Nat.zero_add] at hps
  have hL : L = loopAddr P := by rw [hsetup.length, hps.length]; simp [loopAddr]
  have hE := hloop.length
  -- The procedures. The empty table computes the empty `env`.
  have hP := procs_correct (rom := rom) (env := []) P.procs ⟨rfl, by simp⟩ hps
  -- At time `T`, the machine is at the frame loop with an empty stack and state `s`.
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
  · -- Because `t` increases, `j < t (j + 1)`, so `I` at `t (j + 1)` gives the stack premise at `j`.
    have : ∀ k, k ≤ t k := fun k => by
      induction k with
      | zero => omega
      | succ k ih => have := ht k; omega
    exact (hI (j + 1)).1 j (by have := this (j + 1); omega)
  · obtain ⟨-, hpc, -, hram, hw⟩ := hI k
    rw [List.append_nil] at hw
    exact ⟨hL ▸ hpc, hram, hw⟩

/-! ## The hardware -/

/-- Compiler correctness on the computer with its memories. The computer starts on a fetch
cycle in a state that abstracts to the ISA start state. Here `x e` is the input word at
clock edge `e`, and `M j` is the ISA state after `2 * j` clock edges. Then
`compile_correct` holds for `M` using the input words at the second edge of each
instruction, `x (2 * i + 1)`.

For the proof, `compile_correct` gives the stack premise before every instruction of the
ISA run. `Hw.run_computer` then shows that `M j` equals the ISA state after `j`
instructions for every `j`. -/
theorem compile_computer (P : Program) (p : Asm.Program) (hc : compile P = .ok p)
    (x : Nat → Word) (c : Hw.Computer.State) (hp : c.regs.phase = false)
    (hs : c.abs = ⟨0, [], fun _ => 0⟩) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M : Nat → State := fun j => (Hw.Computer.run Hw.Computer.fn p.rom x c (2 * j)).abs
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ (∀ j, StackOk 255 rom dataWords (M j)) ∧
      ∀ k, let s := P.state (fun i => x (2 * t i + 1)) k
        (M (t k)).pc = .ofNat 12 (loopAddr P) ∧
          (∀ a : Addr, (M (t k)).ram (a.setWidth 16) = s.mem a) ∧ log rom M (t k) = s.out := by
  intro rom M
  have h := compile_correct P p hc (fun i => x (2 * i + 1))
  have e : M = Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ := by
    obtain ⟨_, -, hok, -⟩ := h
    funext j
    rw [← hs]
    exact Hw.run_computer p.rom x c j hp fun i _ => by rw [hs]; exact hok i
  rw [e]
  exact h

end Compile
