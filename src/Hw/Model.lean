import Isa.Stack

/-!
# The cycle model of the CPU: a table of words

This file models the CPU as functions on `BitVec`, without gates. It is step 8 of `docs/plan.md`:
the cycle model. It proves link 6 of the proof chain: two clock edges execute one `Isa.step` when
the stack premise of step 7 holds.

The CPU has the registers `pc`, `t`, `n`, `sp`, and `phase`. Each memory has a synchronous read:
it reads at each clock edge, and the CPU receives the word on the next cycle. As a result, each
instruction takes two cycles:

* The fetch cycle (`phase = false`) only sets `phase`. The edge at its end reads `rom[pc]`,
  `stk[sp - 1]`, and the data word at address `t`.
* The execute cycle (`phase = true`) uses those three words. `cycle` has one line per instruction,
  and each line calls a helper for its stack change: `grow`, `keep`, or `shrink`.

The proof of `tick_tick` splits into one case per instruction. No case needs custom reasoning:
each case only applies the stack lemma for its kind. `grow_eq` and `shrink_eq` describe the stack
after instructions that change `sp`. Then Lean reduces both sides of each case.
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

/-- The machine state: the registers, the read data from the three memories, and the two writable
memories. Because the ROM is read-only, it is a parameter of `tick` rather than a field of
`Machine`. -/
structure Machine where
  regs : Regs
  ir : Word
  c : Word
  m : Word
  stk : BitVec 8 → Word
  ram : DAddr → Word

/-- One clock edge. `cycle` uses the read data from the previous edge. At this edge, each memory
reads at the address that the registers hold before the edge. The read is read-before-write: a
write at the same edge does not alter the word it reads. `n` is the number of data words, as in
`Isa.step`. -/
def tick (rom : PAddr → Word) (n : Nat) (s : Machine) : Machine :=
  let o := cycle s.regs s.ir s.c s.m
  { regs := o.next
    ir := rom s.regs.pc
    c := s.stk (s.regs.sp - 1)
    m := read n s.ram s.regs.t
    stk := if o.stackWe then fun a => if a = s.regs.sp then s.regs.n else s.stk a else s.stk
    ram := match o.dataWrite with
      | some (a, v) => write n s.ram a v
      | none => s.ram }

/-- The stack memory words below address `k`, from address `k - 1` down to 0. -/
def below (stk : BitVec 8 → Word) : Nat → List Word
  | 0 => []
  | k + 1 => stk (BitVec.ofNat 8 k) :: below stk k

/-- The ISA state that the machine represents (the abstraction function). The ISA stack is the
first `sp` words of `t :: n :: stk[sp - 1] :: ... :: stk[0]`. As a result, the third stack word is
at address `sp - 1` of stack memory. When the stack has fewer than two words, `take` drops the
registers that hold no stack word. -/
def Machine.abs (s : Machine) : State :=
  ⟨s.regs.pc, (s.regs.t :: s.regs.n :: below s.stk s.regs.sp.toNat).take s.regs.sp.toNat, s.ram⟩

/-! ## The stack memory -/

/-- `below stk k` has `k` words. The proof is by induction on `k`. -/
theorem length_below (stk : BitVec 8 → Word) (k : Nat) : (below stk k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [below, List.length_cons, ih]

/-- The ISA stack of `Machine.abs` has `sp` words (here `k` stands for `sp`). The list before
`take` has `k + 2` words, so `take` keeps `k` words. `rw` rewrites the lengths, and `omega` proves
`min k (k + 1 + 1) = k`. -/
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

/-! ## Link 6 -/

/-- Link 6: two clock edges execute one ISA instruction when the stack premise `StackOk 255`
holds. The machine must start in a fetch cycle (`hp`), while `ir`, `c`, and `m` can hold any
values. After the two edges, the machine returns to a fetch cycle. As a result, `hp` holds again
for the next instruction.

The proof has four steps:

1. Split into one case per instruction and, for `alu`, one case per operation (20 cases in total).
2. `simp only` unfolds both clock edges and the ISA step. Because each case fixes the instruction,
   `simp only` reduces every `match` and `if` on the instruction. The premises become facts about
   the natural number `sp.toNat`. `hneeds` states `needs ≤ sp`, and `hdepth` bounds the new ISA
   stack to at most 255 words. `simp only` also closes `nop` and `jmp` because they update only
   `pc` and both sides match directly.
3. Each remaining case applies the stack lemma for its kind. A `grow` case uses `grow_eq`, and a
   `shrink` case uses `shrink_eq`. `omega` proves their preconditions from `hneeds` and `hdepth`.
   A `keep` case needs no lemma because it does not change `sp` or the stack memory.
4. `hneeds` gives `sp = j + needs`. In this form, `take` and `pop` reduce directly. For example,
   the first two words of `take (j + 2) (t :: a :: l)` are `t` and `a`. As a result, `rfl` closes
   every remaining case.

`case'` selects goals by their tags and does not have to close them. -/
theorem tick_tick (rom : PAddr → Word) (n : Nat) (s : Machine) (hp : s.regs.phase = false)
    (hok : StackOk 255 rom n s.abs) :
    (tick rom n (tick rom n s)).abs = step rom n s.abs ∧
      (tick rom n (tick rom n s)).regs.phase = false := by
  -- `t` and `a` bind the registers `t` and `n`, because `n` already names the number of data words.
  obtain ⟨⟨pc, t, a, sp, phase⟩, ir, c, m, stk, ram⟩ := s
  cases hp
  obtain ⟨hneeds, hdepth⟩ := hok
  -- Step 1. `hi` is the equation `decode (rom pc) = i` for the instruction `i` of the case. Step 2
  -- uses it.
  cases hi : decode (rom pc)
  case' alu op => cases op
  -- Step 2. The left side is two edges of the machine, and the right side is `Isa.step`. This step
  -- simplifies both sides and turns `hneeds` and `hdepth` into facts about natural numbers. The
  -- simp list is long because `simp only` uses only the lemmas in its list. The step needs seven
  -- definitions, the equation `hi`, and seven small lemmas. If any of these names is missing, a
  -- later step fails.
  -- * `tick`, `cycle`, `Machine.abs`, `step`, and `pop` are the definitions for both sides.
  -- * `hi` identifies the instruction, so each `match` on it selects one branch.
  -- * `Instr.needs` and `AluOp.unary` are the tables that the premise and the `alu` branch read.
  -- * `length_stack`, `List.length_cons`, and `List.length_tail` simplify the stack lengths in
  --   `hneeds` and `hdepth`.
  -- * `Bool.false_eq_true`, `ite_true`, and `ite_false` reduce each `if` on a known `Bool`.
  -- * `and_true` drops the `phase = false` conjunct from the goal after `simp only` proves it.
  all_goals simp only [tick, cycle, Machine.abs, step, hi, pop, Instr.needs, AluOp.unary,
    length_stack, List.length_cons, List.length_tail, Bool.false_eq_true, ite_true, ite_false,
    and_true] at hneeds hdepth ⊢
  -- Step 3. The cases `lw`, `not`, and `neg` are `keep` lines. They need no lemma.
  case' push | call | dup | dup2nd => rw [grow_eq (by omega)]
  case' drop | jz | swa | sw | ret | add | sub | and | or | eq | ltu => rw [shrink_eq (by omega)]
  -- Step 4. `rw [hj]` fails here. After step 2, the `Decidable` instance for the `if` in `jz`
  -- still holds the old stack form. `rw` cannot rewrite it, but `simp only` can.
  all_goals
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hneeds
    simp only [hj]
    rfl

end Hw
