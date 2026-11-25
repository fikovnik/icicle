import Isa.Stack

/-!
# The cycle model of the computer: a table of words

This file models the computer as functions on `BitVec`, without gates. It is step 8 of
`docs/plan.md`, the cycle model. Step 10 gave the memories their real sizes. The file proves link 6
of the chain of proofs: two clock edges do one `Isa.step`, if the stack premise of step 7 holds.

The file has four parts:

* The cycle model of the CPU. `Regs` holds the registers `pc`, `t`, `n`, `sp`, and `phase`.
  `cycle` gives the result `Out` of one cycle: the next registers and the two write ports.
* The model of a block RAM. `Port` holds the control signals of a memory at one clock edge, and
  `Port.tick` gives the memory contents after the edge.
* The computer. It has three memories: a ROM of 2048 words, a stack memory of 256 words, and a
  data memory of 1024 words. `Computer.cycle` adds the logic for these sizes to `cycle`.
  `Computer.State` holds the registers, the read data, and the two memories that the CPU writes.
  `Computer.tick` is one clock edge, and `Computer.run` is `k` clock edges.
* Link 6: `Computer.tick_tick`.

Each memory has a synchronous read: it reads at each clock edge, and the CPU gets the word in the
cycle after the edge. Thus each instruction takes two cycles:

* The fetch cycle (`phase = false`) only sets `phase`. The edge at its end reads `rom[pc]`,
  `stk[sp - 1]`, and the data word at the address `t`.
* The execute cycle (`phase = true`) uses these three words. `cycle` has one line for each
  instruction. Each line uses a helper for its kind of stack change: `grow`, `keep`, or `shrink`.

The data memory has one subtlety. It reads at the address `t` at each clock edge, but it has only
1024 words. `Computer.cycle` checks `t < 1024` in the cycle after the read. If the check fails, the
CPU gets the data word 0. The check uses the read address, because the fetch cycle does not change
`t`. After the edge of an execute cycle, `t` can change, but the read data is from the old `t`.
This stale read data has no effect, because the fetch cycle does not use it.

The proof of `Computer.tick_tick` has one case for each instruction. A case has no proof steps of
its own: it only selects the lemma of its kind. `grow_eq` and `shrink_eq` give the stack after the
two kinds that change `sp`. `read_data` and `write_data` give the data words. Then Lean reduces
the two sides of each case.
-/

namespace Hw
open Isa

/-- The registers of the CPU. `t` is the top word of the stack, and `n` is the word below it. `sp`
is the number of stack words. `phase` is `false` in the fetch cycle and `true` in the execute
cycle. -/
structure Regs where
  pc : PAddr
  t : Word
  n : Word
  sp : BitVec 8
  phase : Bool

/-- The result of one cycle of the CPU: the next registers and the two write ports. If `stackWe`
(write enable) is `true`, the stack memory writes `n` at the address `sp`, with the register values
from before the clock edge. `dataWrite` gives the address and the word of a write to the data
memory, or `none` if the cycle does not write. -/
structure Out where
  next : Regs
  stackWe : Bool
  dataWrite : Option (DAddr × Word)

/-- One cycle of the CPU. `ir`, `c`, and `m` are the read data of the ROM, of the stack memory,
and of the data memory.

The fetch cycle only sets `phase`. The execute cycle is a table with one line for each
instruction. As in `Isa.step`, `r.t` is the top word `b`, and `r.n` is the word `a` below it. Each
line uses a helper for its kind of stack change. Each helper sets `phase := false`, and its
argument `pc` is the next `pc`.

* `grow x pc`: the stack grows by one word. `x` becomes `t`, the old `t` becomes `n`, and the
  stack memory writes the old `n` at the address `sp`. `sp` increases by 1.
* `keep x pc`: the stack depth does not change. `x` becomes `t`. `n`, `sp`, and the stack memory
  do not change.
* `shrink x pc`: the stack shrinks by one word. `x` becomes `t`, and the word `c` from the stack
  memory becomes `n`. `sp` decreases by 1.

`alu op` is a `keep` line if `op.unary`, else a `shrink` line. `swa` and `sw` are `shrink` lines
that also write the data memory. -/
def cycle (r : Regs) (ir c m : Word) : Out :=
  let pc1 := r.pc + 1
  -- The form of `Out` is `⟨⟨pc, t, n, sp, phase⟩, stackWe, dataWrite⟩`.
  let grow (x : Word) (pc : PAddr) : Out := ⟨⟨pc, x, r.t, r.sp + 1, false⟩, true, none⟩
  let keep (x : Word) (pc : PAddr) : Out := ⟨⟨pc, x, r.n, r.sp, false⟩, false, none⟩
  let shrink (x : Word) (pc : PAddr) : Out := ⟨⟨pc, x, c, r.sp - 1, false⟩, false, none⟩
  match r.phase with
  | false => ⟨{ r with phase := true }, false, none⟩
  | true =>
    match decode ir with
    | .push k => grow (k.setWidth 16) pc1
    | .call a => grow (pc1.setWidth 16) a
    | .dup    => grow r.t pc1
    | .dup2nd => grow r.n pc1
    | .nop    => keep r.t pc1
    | .jmp o  => keep r.t (r.pc + o)
    | .lw     => keep m pc1
    | .alu op => if op.unary then keep (op.eval r.n r.t) pc1 else shrink (op.eval r.n r.t) pc1
    | .drop   => shrink r.n pc1
    | .jz o   => shrink r.n (if r.t = 0 then r.pc + o else pc1)
    | .ret    => shrink r.t (r.n.setWidth 12)
    | .swa p  => { shrink r.n pc1 with dataWrite := some (p.setWidth 16, r.t) }
    | .sw     => { shrink r.n pc1 with dataWrite := some (r.n, r.t) }

/-- The words of the stack memory below the address `k`, from the address `k - 1` to the address
0. -/
def below (stk : BitVec 8 → Word) : Nat → List Word
  | 0 => []
  | k + 1 => stk (BitVec.ofNat 8 k) :: below stk k

/-! ## The computer -/

/-- The control signals of a memory with `2 ^ a` words at one clock edge: the read address, and
the write (an address and a word), or no write. -/
structure Port (a : Nat) where
  read : BitVec a
  write : Option (BitVec a × Word)

/-- One clock edge of a memory: the memory contents after the edge. The write `some (w, v)` stores
`v` at the address `w`. `Computer.tick` does the read. This function is in the trusted base. -/
def Port.tick {a : Nat} : Port a → (BitVec a → Word) → BitVec a → Word
  | ⟨_, some (w, v)⟩, mem => fun x => if x = w then v else mem x
  | ⟨_, none⟩, mem => mem

namespace Computer

/-- The result of one cycle of the computer: the next registers, the read address of the ROM, and
the control signals of the stack memory and of the data memory. The ROM has 2048 words, the stack
memory has 256 words, and the data memory has 1024 words. -/
structure Out where
  next : Regs
  rom : BitVec 11
  stk : Port 8
  ram : Port 10

/-- One cycle of the computer at the word level: the cycle of the CPU, and the logic for the
memory sizes. A read of a data address of 1024 or more gives 0, and a write there has no effect.
The data memory reads at the address `t` in the fetch cycle. The fetch cycle does not change `t`.
Thus the execute cycle can check the same `t`. -/
def cycle (r : Regs) (ir c m : Word) : Out :=
  let o := Hw.cycle r ir c (if r.t.toNat < 1024 then m else 0)
  { next := o.next
    rom := r.pc.setWidth 11
    stk := ⟨r.sp - 1, if o.stackWe then some (r.sp, r.n) else none⟩
    ram := ⟨r.t.setWidth 10, o.dataWrite.bind fun (a, v) =>
      if a.toNat < 1024 then some (a.setWidth 10, v) else none⟩ }

/-- The computer: the registers, the read data of the three memories, and the two memories that
the CPU writes. -/
structure State where
  regs : Regs
  ir : Word
  c : Word
  m : Word
  stk : BitVec 8 → Word
  ram : BitVec 10 → Word

/-- One clock edge. `f` is the combinational logic: the circuit, or its model. `tick` has no logic
of its own. It passes the registers and the read data to `f`, and it passes the result of `f` to
the flip-flops and to the memories. The memories are read-before-write: `s.stk` and `s.ram` are
the memories before the write.

With `Port.tick`, this function is the model of the flip-flops and of the block RAMs. It is in the
trusted base: no proof shows that the FPGA does what this function says. -/
def tick (f : Regs → Word → Word → Word → Out) (rom : BitVec 11 → Word) (s : State) : State :=
  let o := f s.regs s.ir s.c s.m
  ⟨o.next, rom o.rom, s.stk o.stk.read, s.ram o.ram.read, o.stk.tick s.stk, o.ram.tick s.ram⟩

/-- `k` clock edges from `s`. As in `Isa.run`, the recursion applies the first edge first. -/
def run (f : Regs → Word → Word → Word → Out) (rom : BitVec 11 → Word) (s : State) : Nat → State
  | 0 => s
  | k + 1 => run f rom (tick f rom s) k

/-- The data words of the ISA: the 1024 words of the data memory, and 0 at each other address. -/
def data (ram : BitVec 10 → Word) (a : DAddr) : Word :=
  if a.toNat < 1024 then ram (a.setWidth 10) else 0

/-- The ISA program of a ROM of 2048 words. Bit 11 of `pc` has no effect on the word. -/
def program (rom : BitVec 11 → Word) : PAddr → Word := fun pc => rom (pc.setWidth 11)

/-- The ISA state that the computer represents (the abstraction function). The ISA stack is the
first `sp` words of `t :: n :: stk[sp - 1] :: ... :: stk[0]`. Thus the third stack word is at the
address `sp - 1` of the stack memory. If the stack has fewer than two words, then the `take`
removes the registers that hold no stack word. `data` gives the data words. -/
def State.abs (s : State) : Isa.State :=
  ⟨s.regs.pc, (s.regs.t :: s.regs.n :: below s.stk s.regs.sp.toNat).take s.regs.sp.toNat,
    data s.ram⟩

end Computer

/-! ## The stack memory -/

/-- `below stk k` has `k` words. The proof is by induction on `k`. -/
theorem length_below (stk : BitVec 8 → Word) (k : Nat) : (below stk k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [below, List.length_cons, ih]

/-- The ISA stack of `Computer.State.abs` has `sp` words. Here `k` is `sp`. The list before the
`take` has `k + 2` words, thus the `take` gives `k` words. `rw` rewrites the lengths, and `omega`
proves `min k (k + 1 + 1) = k`. -/
theorem length_stack (t n : Word) (stk : BitVec 8 → Word) (k : Nat) :
    ((t :: n :: below stk k).take k).length = k := by
  rw [List.length_take, List.length_cons, List.length_cons, length_below]
  omega

/-- The first word of `below stk (a.toNat + 1)` is the word at the address `a`. The definition of
`below` gives the address `BitVec.ofNat 8 a.toNat`. Two lemmas from Lean core show that this
address is `a`. -/
theorem below_succ (stk : BitVec 8 → Word) (a : BitVec 8) :
    below stk (a.toNat + 1) = stk a :: below stk a.toNat := by
  rw [below, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- If `k ≤ sp`, a write at the address `sp` does not change `below stk k`. The proof is by
induction on `k`. Each address in `below stk k` is less than `k`, thus it is not `sp`. -/
theorem below_write {stk : BitVec 8 → Word} {sp : BitVec 8} {x : Word} {k : Nat}
    (h : k ≤ sp.toNat) : below (fun a => if a = sp then x else stk a) k = below stk k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    -- If the address `k` is `sp`, then `h` becomes `k + 1 ≤ k % 2 ^ 8`. `omega` shows that this
    -- is false.
    have hne : BitVec.ofNat 8 k ≠ sp := by
      intro he
      rw [← he, BitVec.toNat_ofNat] at h
      omega
    rw [below, below, ite_eq_right hne, ih (by omega)]

/-! ## The two kinds that change `sp` -/

/-- The stack after a `grow` line: the new word `x` on the old stack. The line writes `n` at the
address `sp`. The old stack has fewer than 255 words (`h`), thus the 8-bit sum `sp + 1` does not
wrap around to 0.

The proof:

1. `h1` says that `(sp + 1).toNat = sp.toNat + 1`. `BitVec.toNat_add` gives
   `(sp.toNat + 1) % 2 ^ 8`, and `omega` removes the `%` with `h`.
2. `below_succ` gives the word at the address `sp`. After the write, this word is `n`.
3. The words below `sp` do not change (`below_write`).
4. `rfl` closes the goal: the two lists are equal by the definition of `take`. -/
theorem grow_eq {x t n : Word} {sp : BitVec 8} {stk : BitVec 8 → Word} (h : sp.toNat < 255) :
    (x :: t :: below (fun a => if a = sp then n else stk a) (sp + 1).toNat).take (sp + 1).toNat =
      x :: (t :: n :: below stk sp.toNat).take sp.toNat := by
  have h1 : (sp + 1).toNat = sp.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 8).toNat = 1 from rfl]
    omega
  rw [h1, below_succ, below_write (Nat.le_refl _), ite_eq_left rfl]
  rfl

/-- The stack after a `shrink` line: the new word `x` on the stack without the two top words. The
word `c = stk[sp - 1]` becomes `n`. The old stack has a word (`h`), thus the 8-bit difference
`sp - 1` does not wrap around to 255.

The proof:

1. `h1` says that `(sp - 1).toNat = sp.toNat - 1`. `BitVec.toNat_sub` gives
   `(2 ^ 8 - 1 + sp.toNat) % 2 ^ 8`, and `omega` simplifies this with `h`.
2. `below_succ`, rewritten right to left, folds `stk (sp - 1)` and the words below it into one
   list: `below stk ((sp - 1).toNat + 1)`.
3. `h1` and `h` make this list `below stk sp.toNat`. -/
theorem shrink_eq {x : Word} {sp : BitVec 8} {stk : BitVec 8 → Word} (h : 0 < sp.toNat) :
    (x :: stk (sp - 1) :: below stk (sp - 1).toNat).take (sp - 1).toNat =
      (x :: below stk sp.toNat).take (sp.toNat - 1) := by
  have h1 : (sp - 1).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1 : BitVec 8).toNat = 1 from rfl]
    omega
  rw [← below_succ, h1, Nat.sub_add_cancel h]

/-! ## The data memory -/

namespace Computer

/-- An ISA read of the data words `data ram` gives the word of `data ram`: a second bounds check
has no effect. `by_cases` gives one goal for each outcome of the check, and `simp` simplifies the
two sides. -/
theorem read_data (ram : BitVec 10 → Word) (a : DAddr) : read 1024 (data ram) a = data ram a := by
  by_cases h : a.toNat < 1024 <;> simp [Isa.read, data, h]

/-- A data memory write with the bounds check of `Computer.cycle` is the ISA write of the data
words. `r` is the read address, and it has no effect on the write.

The proof has a case for each outcome of the bounds check on the address `a`:

* `a` is 1024 or more: the memory does not change, and `Isa.write` has no effect.
* `a` is less than 1024: the two sides are functions. `funext` compares them at each address `x`.
  If `x` is less than 1024, then the 10-bit truncations of `x` and `a` are equal only if `x = a`
  (`hi`). `omega` shows this from the `toNat` values of the addresses. If `x` is 1024 or more,
  then `x` is not `a` (`hne`), and the two sides are 0. If `x = a`, then `h` says that `x` is less
  than 1024, and `hx` says the opposite. -/
theorem write_data (ram : BitVec 10 → Word) (r : BitVec 10) (a : DAddr) (v : Word) :
    data (Port.tick ⟨r, if a.toNat < 1024 then some (a.setWidth 10, v) else none⟩ ram) =
      write 1024 (data ram) a v := by
  by_cases h : a.toNat < 1024
  · funext x
    by_cases hx : x.toNat < 1024
    · have hi : x.setWidth 10 = a.setWidth 10 ↔ x = a := by
        simp only [BitVec.toNat_eq, BitVec.toNat_setWidth]
        omega
      simp [Isa.write, Port.tick, data, h, hx, hi]
    · have hne : x ≠ a := by intro e; rw [e] at hx; exact hx h
      simp [Isa.write, data, h, hx, hne]
  · simp [Isa.write, Port.tick, h]

/-! ## Link 6 -/

/-- Link 6: two clock edges of the computer do one instruction of the ISA, if the stack premise
`StackOk 255` holds. The ISA program is the ROM (`program rom`), and the ISA has 1024 data words.
The computer must be at the start of a fetch cycle (`hp`). The read data `ir`, `c`, and `m` can
have any value. After the two edges, the computer is again at the start of a fetch cycle. Thus the
hypothesis `hp` holds again for the next instruction.

The proof has four steps:

1. One case for each instruction, and for `alu`, one case for each operation: 20 cases.
2. `simp only` unfolds the two edges and the ISA step. In each case, the instruction is known,
   thus `simp only` eliminates each `match` and each `if` on the instruction. The premises become
   facts about the natural number `sp.toNat`: `hneeds` says `needs ≤ sp`, and `hdepth` says that
   the new ISA stack has at most 255 words. `read_data` and `write_data` give the data words after
   `lw`, `swa`, and `sw`. `simp only` also closes the cases `nop` and `jmp`: they change only
   `pc`, thus the two sides are equal.
3. Each other case uses the lemma of its kind. A `grow` case uses `grow_eq`, and a `shrink` case
   uses `shrink_eq`. `omega` proves their hypotheses from `hneeds` and `hdepth`. A `keep` case
   needs no lemma, because it does not change `sp` or the stack memory.
4. `hneeds` gives `sp = j + needs`. With this form, `take` and `pop` reduce: for example, the
   first two words of `take (j + 2) (t :: a :: l)` are `t` and `a`. Thus `rfl` closes each case.

`case'` selects goals by their tags, and it does not have to close them. -/
theorem tick_tick (rom : BitVec 11 → Word) (s : State) (hp : s.regs.phase = false)
    (hok : StackOk 255 (program rom) 1024 s.abs) :
    (tick cycle rom (tick cycle rom s)).abs = step (program rom) 1024 s.abs ∧
      (tick cycle rom (tick cycle rom s)).regs.phase = false := by
  -- `t` and `a` bind the registers `t` and `n`.
  obtain ⟨⟨pc, t, a, sp, phase⟩, ir, c, m, stk, ram⟩ := s
  cases hp
  obtain ⟨hneeds, hdepth⟩ := hok
  -- Step 1. `hi` is the equation `decode (rom (pc.setWidth 11)) = i` for the instruction `i` of
  -- the case. Step 2 uses it.
  cases hi : decode (rom (pc.setWidth 11))
  case' alu op => cases op
  -- Step 2. The left side is two edges of the computer, and the right side is `Isa.step`.
  -- * `tick`, `cycle`, `Hw.cycle`, `State.abs`, `step`, `program`, and `pop` are the definitions
  --   of the two sides. `Option.bind` reduces the write port of the data memory.
  -- * `Port.tick.eq_1` and `Port.tick.eq_2` are the equation lemmas of `Port.tick` for a write
  --   `some` and a write `none`. If the list has `Port.tick`, `simp only` also unfolds the write
  --   of the data memory, which is an `if`. Then `write_data` no longer matches the goal.
  -- * `read_data` and `write_data` give the data words.
  -- * `hi` gives the instruction, thus each `match` on the instruction selects one line.
  -- * `Instr.needs` and `AluOp.unary` are the two tables that the premise and the `alu` line read.
  -- * `length_stack`, `List.length_cons`, and `List.length_tail` simplify the stack lengths in
  --   `hneeds` and `hdepth`.
  -- * `Bool.false_eq_true`, `ite_true`, and `ite_false` remove each `if` on a known `Bool`.
  -- * `and_true` removes the conjunct `phase = false` of the goal after `simp only` proves it.
  all_goals simp only [tick, cycle, Hw.cycle, State.abs, step, program, pop, Option.bind,
    Port.tick.eq_1, Port.tick.eq_2, read_data, write_data, hi, Instr.needs, AluOp.unary,
    length_stack, List.length_cons, List.length_tail, Bool.false_eq_true, ite_true, ite_false,
    and_true] at hneeds hdepth ⊢
  -- Step 3. The cases `lw`, `not`, and `neg` are `keep` lines. They need no lemma.
  case' push | call | dup | dup2nd => rw [grow_eq (by omega)]
  case' drop | jz | swa | sw | ret | add | sub | and | or | eq | ltu => rw [shrink_eq (by omega)]
  -- Step 4. `rw [hj]` fails here, because of the `Decidable` instance of the `if` of `jz`.
  -- `simp only` can rewrite it.
  all_goals
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hneeds
    simp only [hj]
    rfl

end Computer

end Hw
