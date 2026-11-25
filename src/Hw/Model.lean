import Isa.Stack

/-!
# The cycle model of the computer: a table of words

This file models the computer as functions on `BitVec`, without gates. It is step 8 of
`docs/plan.md`, the cycle model. Step 10 gave the memories their real sizes. The file proves link
6 of the proof chain: two clock edges execute one `Isa.step` when the stack premise of step 7
holds.

The file has four parts:

* The CPU cycle model. `Regs` holds the registers `pc`, `t`, `n`, `sp`, and `phase`. `cycle`
  computes the `Out` result of one cycle: the next registers and the two write ports.
* The block RAM model. `Port` holds the control signals of a memory at one clock edge, and
  `Port.tick` returns the memory contents after that edge.
* The computer. It has three memories: a 2048-word ROM, a 256-word stack memory, and a 1024-word
  data memory. `Computer.cycle` wraps `cycle` with the memory-size logic. `Computer.State` holds
  the registers, the read data, and the two writable memories. `Computer.tick` models one clock
  edge, and `Computer.run` models `k` clock edges.
* Link 6: `Computer.tick_tick`.

Each memory has a synchronous read: it reads at each clock edge, and the CPU receives the word on
the next cycle. As a result, each instruction takes two cycles:

* The fetch cycle (`phase = false`) only sets `phase`. The edge at its end reads `rom[pc]`,
  `stk[sp - 1]`, and the data word at address `t`.
* The execute cycle (`phase = true`) uses those three words. `cycle` has one line per instruction,
  and each line calls a helper for its stack change: `grow`, `keep`, or `shrink`.

The data memory has one subtlety. It reads at address `t` on every clock edge, but it holds only
1024 words. On the cycle after the read, `Computer.cycle` tests `t < 1024`. When `t` is 1024 or
greater, the CPU receives 0 instead. This test still sees the read address because the fetch cycle
does not modify `t`. After an execute-cycle edge, `t` can change while the read data reflects the
old `t`. That stale word has no effect because the fetch cycle ignores it.

The proof of `Computer.tick_tick` splits into one case per instruction. No case needs custom
reasoning: each case only applies the stack lemma for its kind. `grow_eq` and `shrink_eq`
describe the stack after instructions that change `sp`, and `read_data` and `write_data` simplify
the data words. Then Lean reduces both sides of each case.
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

/-- The result of one CPU cycle: the next registers and the two write ports. When `stackWe`
(write enable) is `true`, stack memory writes `n` at address `sp` using the pre-edge register
values. `dataWrite` holds the address and word for a data memory write, or `none` when the cycle
does not write. -/
structure Out where
  next : Regs
  stackWe : Bool
  dataWrite : Option (DAddr × Word)

/-- One cycle of the CPU. `ir`, `c`, and `m` are the read data from the ROM, stack memory, and
data memory.

The fetch cycle only sets `phase`. The execute cycle is a table with one line per instruction. As
in `Isa.step`, `r.t` is the top word `b`, and `r.n` is the word `a` below it. Each line calls a
helper for its stack change. Every helper sets `phase := false` and takes the next `pc` as its
`pc` argument.

* `grow x pc`: the stack grows by one word. `x` becomes `t`, the old `t` becomes `n`, and the
  stack memory writes the old `n` at address `sp`. `sp` increments by 1.
* `keep x pc`: the stack depth stays the same. `x` becomes `t`, while `n`, `sp`, and the stack
  memory do not change.
* `shrink x pc`: the stack shrinks by one word. `x` becomes `t`, and the word `c` from the stack
  memory becomes `n`. `sp` decrements by 1.

`alu op` uses `keep` when `op.unary` is true and `shrink` otherwise. `swa` and `sw` use `shrink`
and also write to data memory. -/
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

/-- The stack memory words below address `k`, from address `k - 1` down to 0. -/
def below (stk : BitVec 8 → Word) : Nat → List Word
  | 0 => []
  | k + 1 => stk (BitVec.ofNat 8 k) :: below stk k

/-! ## The computer -/

/-- Control signals for a `2 ^ a`-word memory at one clock edge: the read address, plus an
optional write (address and word). -/
structure Port (a : Nat) where
  read : BitVec a
  write : Option (BitVec a × Word)

/-- One clock edge of a memory: the memory contents after the edge. `some (w, v)` stores `v` at
address `w`, while `Computer.tick` performs the read. This function is part of the trusted
base. -/
def Port.tick {a : Nat} : Port a → (BitVec a → Word) → BitVec a → Word
  | ⟨_, some (w, v)⟩, mem => fun x => if x = w then v else mem x
  | ⟨_, none⟩, mem => mem

namespace Computer

/-- The result of one computer cycle: the next registers, the ROM read address, and the memory
control signals. The control signals drive the 256-word stack memory and the 1024-word data
memory, and the ROM holds 2048 words. -/
structure Out where
  next : Regs
  rom : BitVec 11
  stk : Port 8
  ram : Port 10

/-- One word-level cycle of the computer: the CPU cycle plus the memory-size logic. Reading a data
address of 1024 or greater returns 0, and writing there has no effect. The data memory reads at
address `t` during the fetch cycle. Because the fetch cycle does not change `t`, the execute cycle
tests the same `t`. -/
def cycle (r : Regs) (ir c m : Word) : Out :=
  let o := Hw.cycle r ir c (if r.t.toNat < 1024 then m else 0)
  { next := o.next
    rom := r.pc.setWidth 11
    stk := ⟨r.sp - 1, if o.stackWe then some (r.sp, r.n) else none⟩
    ram := ⟨r.t.setWidth 10, o.dataWrite.bind fun (a, v) =>
      if a.toNat < 1024 then some (a.setWidth 10, v) else none⟩ }

/-- The computer state: the registers, the read data from the three memories, and the two writable
memories. -/
structure State where
  regs : Regs
  ir : Word
  c : Word
  m : Word
  stk : BitVec 8 → Word
  ram : BitVec 10 → Word

/-- One clock edge. `f` is the combinational logic, either the gate circuit or its word-level
model. `tick` adds no logic of its own. It feeds the registers and read data into `f` and routes
the output of `f` to the flip-flops and memories. The memories are read-before-write: `s.stk` and
`s.ram` hold the pre-write contents.

Together with `Port.tick`, this function models the flip-flops and block RAMs. It is part of the
trusted base: no proof shows that the FPGA behaves as this function specifies. -/
def tick (f : Regs → Word → Word → Word → Out) (rom : BitVec 11 → Word) (s : State) : State :=
  let o := f s.regs s.ir s.c s.m
  ⟨o.next, rom o.rom, s.stk o.stk.read, s.ram o.ram.read, o.stk.tick s.stk, o.ram.tick s.ram⟩

/-- `k` clock edges from `s`. As in `Isa.run`, the recursion applies the first edge first. -/
def run (f : Regs → Word → Word → Word → Out) (rom : BitVec 11 → Word) (s : State) : Nat → State
  | 0 => s
  | k + 1 => run f rom (tick f rom s) k

/-- The ISA data words: 1024 words of data memory, and 0 at all other addresses. -/
def data (ram : BitVec 10 → Word) (a : DAddr) : Word :=
  if a.toNat < 1024 then ram (a.setWidth 10) else 0

/-- The ISA program backed by a 2048-word ROM. Bit 11 of `pc` has no effect on the fetched word. -/
def program (rom : BitVec 11 → Word) : PAddr → Word := fun pc => rom (pc.setWidth 11)

/-- The ISA state that the computer represents (the abstraction function). The ISA stack is the
first `sp` words of `t :: n :: stk[sp - 1] :: ... :: stk[0]`. As a result, the third stack word is
at address `sp - 1` of stack memory. When the stack has fewer than two words, `take` drops the
registers that hold no stack word. `data` provides the data words. -/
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

/-- The ISA stack of `Computer.State.abs` has `sp` words (here `k` stands for `sp`). The list
before `take` has `k + 2` words, so `take` keeps `k` words. `rw` rewrites the lengths, and `omega`
proves `min k (k + 1 + 1) = k`. -/
theorem length_stack (t n : Word) (stk : BitVec 8 → Word) (k : Nat) :
    ((t :: n :: below stk k).take k).length = k := by
  rw [List.length_take, List.length_cons, List.length_cons, length_below]
  omega

/-- The first word of `below stk (a.toNat + 1)` is the word at address `a`. Unfolding `below`
produces `BitVec.ofNat 8 a.toNat`, and two lemmas from Lean core simplify it to `a`. -/
theorem below_succ (stk : BitVec 8 → Word) (a : BitVec 8) :
    below stk (a.toNat + 1) = stk a :: below stk a.toNat := by
  rw [below, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- If `k ≤ sp`, a write at address `sp` does not change `below stk k`. The proof runs by
induction on `k`. Every address in `below stk k` is less than `k`, so it cannot equal `sp`. -/
theorem below_write {stk : BitVec 8 → Word} {sp : BitVec 8} {x : Word} {k : Nat}
    (h : k ≤ sp.toNat) : below (fun a => if a = sp then x else stk a) k = below stk k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    -- If address `k` equals `sp`, then `h` becomes `k + 1 ≤ k % 2 ^ 8`. `omega` rules this out.
    have hne : BitVec.ofNat 8 k ≠ sp := by
      intro he
      rw [← he, BitVec.toNat_ofNat] at h
      omega
    rw [below, below, ite_eq_right hne, ih (by omega)]

/-! ## Stack operations that change `sp` -/

/-- The stack after a `grow` line: the new word `x` pushed onto the old stack. The line writes `n`
at address `sp`. Because the old stack has fewer than 255 words (`h`), the 8-bit sum `sp + 1` does
not wrap to 0.

The proof has four steps:

1. `h1` proves `(sp + 1).toNat = sp.toNat + 1`. `BitVec.toNat_add` gives `(sp.toNat + 1) % 2 ^ 8`,
   and `omega` removes `%` with `h`.
2. `below_succ` splits off the word at address `sp`, which holds `n` after the write.
3. The words below `sp` do not change (`below_write`).
4. `rfl` closes the goal because both lists are equal by the definition of `take`. -/
theorem grow_eq {x t n : Word} {sp : BitVec 8} {stk : BitVec 8 → Word} (h : sp.toNat < 255) :
    (x :: t :: below (fun a => if a = sp then n else stk a) (sp + 1).toNat).take (sp + 1).toNat =
      x :: (t :: n :: below stk sp.toNat).take sp.toNat := by
  have h1 : (sp + 1).toNat = sp.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : BitVec 8).toNat = 1 from rfl]
    omega
  rw [h1, below_succ, below_write (Nat.le_refl _), ite_eq_left rfl]
  rfl

/-- The stack after a `shrink` line: the new word `x` on the stack with the top two words removed.
The word `c = stk[sp - 1]` becomes `n`. Because the old stack is nonempty (`h`), the 8-bit
difference `sp - 1` does not wrap to 255.

The proof has three steps:

1. `h1` proves `(sp - 1).toNat = sp.toNat - 1`. `BitVec.toNat_sub` gives
   `(2 ^ 8 - 1 + sp.toNat) % 2 ^ 8`, and `omega` simplifies it with `h`.
2. Rewriting `below_succ` from right to left folds `stk (sp - 1)` and the words below it into
   `below stk ((sp - 1).toNat + 1)`.
3. `h1` and `h` simplify this list to `below stk sp.toNat`. -/
theorem shrink_eq {x : Word} {sp : BitVec 8} {stk : BitVec 8 → Word} (h : 0 < sp.toNat) :
    (x :: stk (sp - 1) :: below stk (sp - 1).toNat).take (sp - 1).toNat =
      (x :: below stk sp.toNat).take (sp.toNat - 1) := by
  have h1 : (sp - 1).toNat = sp.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1 : BitVec 8).toNat = 1 from rfl]
    omega
  rw [← below_succ, h1, Nat.sub_add_cancel h]

/-! ## The data memory -/

namespace Computer

/-- An ISA read from `data ram` returns `data ram a` directly because a second range test has no
effect. `by_cases` splits on the range test, and `simp` simplifies both sides. -/
theorem read_data (ram : BitVec 10 → Word) (a : DAddr) : read 1024 (data ram) a = data ram a := by
  by_cases h : a.toNat < 1024 <;> simp [Isa.read, data, h]

/-- Writing data memory with the range test of `Computer.cycle` matches an ISA write to the data
words. `r` is the read address and has no effect on the write.

The proof splits on the range test for address `a`:

* `a` is 1024 or greater: the memory does not change, and `Isa.write` has no effect.
* `a` is below 1024: both sides are functions, so `funext` compares them at each address `x`. When
  `x` is below 1024, the 10-bit truncations of `x` and `a` match only when `x = a` (`hi`), which
  `omega` proves from their `toNat` values. When `x` is 1024 or greater, `x` cannot equal `a`
  (`hne`), and both sides return 0. If `x = a`, then `h` implies `x` is below 1024, while `hx`
  says the opposite. -/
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

/-- Link 6: two clock edges of the computer execute one ISA instruction when the stack premise
`StackOk 255` holds. The ISA program is the ROM (`program rom`), and the ISA has 1024 data words.
The computer must start in a fetch cycle (`hp`), while `ir`, `c`, and `m` can hold any values.
After the two edges, the computer returns to a fetch cycle. As a result, `hp` holds again for the
next instruction.

The proof has four steps:

1. Split into one case per instruction and, for `alu`, one case per operation (20 cases in total).
2. `simp only` unfolds both clock edges and the ISA step. Because each case fixes the instruction,
   `simp only` reduces every `match` and `if` on the instruction. The premises become facts about
   the natural number `sp.toNat`. `hneeds` states `needs ≤ sp`, and `hdepth` bounds the new ISA
   stack to at most 255 words. `read_data` and `write_data` simplify the data words after `lw`,
   `swa`, and `sw`. `simp only` also closes `nop` and `jmp` because they update only `pc` and both
   sides match directly.
3. Each remaining case applies the stack lemma for its kind. A `grow` case uses `grow_eq`, and a
   `shrink` case uses `shrink_eq`. `omega` proves their preconditions from `hneeds` and `hdepth`.
   A `keep` case needs no lemma because it does not change `sp` or the stack memory.
4. `hneeds` gives `sp = j + needs`. In this form, `take` and `pop` reduce directly. For example,
   the first two words of `take (j + 2) (t :: a :: l)` are `t` and `a`. As a result, `rfl` closes
   every remaining case.

`case'` selects goals by their tags and does not have to close them. -/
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
  --   for both sides. `Option.bind` reduces the data memory write port.
  -- * `Port.tick.eq_1` and `Port.tick.eq_2` are the equation lemmas of `Port.tick` for `some`
  --   and `none` writes. Including `Port.tick` itself makes `simp only` also unfold the data
  --   memory write into an `if` expression, so `write_data` no longer matches.
  -- * `read_data` and `write_data` simplify the data words.
  -- * `hi` identifies the instruction, so each `match` on it selects one branch.
  -- * `Instr.needs` and `AluOp.unary` are the tables that the premise and the `alu` branch read.
  -- * `length_stack`, `List.length_cons`, and `List.length_tail` simplify the stack lengths in
  --   `hneeds` and `hdepth`.
  -- * `Bool.false_eq_true`, `ite_true`, and `ite_false` reduce each `if` on a known `Bool`.
  -- * `and_true` drops the `phase = false` conjunct from the goal after `simp only` proves it.
  all_goals simp only [tick, cycle, Hw.cycle, State.abs, step, program, pop, Option.bind,
    Port.tick.eq_1, Port.tick.eq_2, read_data, write_data, hi, Instr.needs, AluOp.unary,
    length_stack, List.length_cons, List.length_tail, Bool.false_eq_true, ite_true, ite_false,
    and_true] at hneeds hdepth ⊢
  -- Step 3. The cases `lw`, `not`, and `neg` are `keep` lines. They need no lemma.
  case' push | call | dup | dup2nd => rw [grow_eq (by omega)]
  case' drop | jz | swa | sw | ret | add | sub | and | or | eq | ltu => rw [shrink_eq (by omega)]
  -- Step 4. `rw [hj]` fails here because of the `Decidable` instance for the `if` in `jz`.
  -- `simp only` rewrites it instead.
  all_goals
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hneeds
    simp only [hj]
    rfl

end Computer

end Hw
