import IsaPorts

/-!
# The cycle model of the computer: a table of words

This file models the computer as functions on `BitVec`, without gates: the cycle model. It proves
that two clock edges execute one `Ports.step` when the stack premise `StackOk` holds.

The file has four parts:

* The CPU cycle model. `Regs` holds the registers `pc`, `t`, `n`, `sp`, and `phase`. `cycle`
  computes the `Out` result of one cycle: the next registers and the two write ports.
* The block RAM model. `Port` holds the control signals of a memory at one clock edge, and `put`
  returns the memory contents after the write at that edge.
* The computer. It has three memories: a 2048-word ROM, a 256-word stack memory, and a 1024-word
  data memory. It also has four memory-mapped port registers at data addresses 1024 to 1027.
  `Computer.cycle` wraps `cycle` with the memory-size and port logic. `Computer.State` holds the
  registers, the read data, the two writable memories, and the port registers. `Computer.tick`
  models one clock edge, and `Computer.run` models `k` clock edges.
* The theorem `Computer.tick_tick`: two clock edges execute one `Ports.step`.

Each memory has a synchronous read: it reads at each clock edge, and the CPU receives the word on
the next cycle. As a result, each instruction takes two cycles:

* The fetch cycle (`phase = false`) only sets `phase`. The edge at its end reads `rom[pc]`,
  `stk[sp - 1]`, and the data word at address `t`.
* The execute cycle (`phase = true`) uses those three words. `cycle` has one line per instruction,
  and each line calls a helper for its stack change: `grow`, `keep`, or `shrink`.

The data memory has one subtlety. It reads at address `t` on every clock edge, but it holds only
1024 words. On the cycle after the read, `Computer.cycle` tests `t < 1024`. When `t` is 1024 or
greater, the CPU receives a port register or 0 instead. This test still sees the read address
because the fetch cycle does not modify `t`. After an execute-cycle edge, `t` can change while the
read data reflects the old `t`. That stale word has no effect because the fetch cycle ignores it.

The port registers have a similar subtlety. The external world updates the input register on an
execute-cycle edge, and no port register changes on a fetch-cycle edge. As a result, `lw` in the
execute cycle reads the port registers from before the instruction started.

The proof of `Computer.tick_tick` splits into one case per instruction. No case needs custom
reasoning: each case only applies the stack lemma for its kind. `grow_eq` and `shrink_eq`
describe the stack after instructions that change `sp`, and `read_data`, `write_data`, and
`data_world` simplify the data words. Then Lean reduces both sides of each case.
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

/-- A memory write at one clock edge: the memory contents after the edge. `some (w, v)` stores `v`
at address `w`, while `Computer.tick` performs the read. This function is part of the trusted
base. -/
def put {a : Nat} : Option (BitVec a × Word) → (BitVec a → Word) → BitVec a → Word
  | some (w, v), mem => fun x => if x = w then v else mem x
  | none, mem => mem

namespace Computer

/-- The result of one computer cycle: the next registers, the ROM read address, the memory control
signals, and the next port registers. The control signals drive the 256-word stack memory and the
1024-word data memory, and the ROM holds 2048 words. -/
structure Out where
  next : Regs
  rom : BitVec 11
  stk : Port 8
  ram : Port 10
  io : BitVec 2 → Word

/-- The ISA data words: 1024 words of data memory, then the four port registers, and 0 at all
other addresses. -/
def data (ram : BitVec 10 → Word) (io : BitVec 2 → Word) (a : DAddr) : Word :=
  if a.toNat < 1024 then ram (a.setWidth 10)
  else if 1024 ≤ a.toNat ∧ a.toNat < 1028 then io (a.setWidth 2) else 0

/-- One word-level cycle of the computer: the CPU cycle plus the memory-size and port logic. `io`
holds the four port registers, where port register `i` maps to data word `0x400 + i`. `x` is the
word on the input pins.

* The CPU reads `data` at address `t` and substitutes the fetched word `m` for data memory
  addresses. The data memory reads at address `t` during the fetch cycle. Because the fetch cycle
  does not change `t`, `m` holds the word at address `t` during the execute cycle.
* A data write targets data memory when the address is below 1024, and targets a port register
  when the address is from 1024 to 1027.
* On an execute-cycle clock edge, input register 3 loads `x` after any data write. On a
  fetch-cycle clock edge, no port register changes. -/
def cycle (r : Regs) (io : BitVec 2 → Word) (x ir c m : Word) : Out :=
  let o := Hw.cycle r ir c (data (fun _ => m) io r.t)
  { next := o.next
    rom := r.pc.setWidth 11
    stk := ⟨r.sp - 1, if o.stackWe then some (r.sp, r.n) else none⟩
    ram := ⟨r.t.setWidth 10, o.dataWrite.bind fun (a, v) =>
      if a.toNat < 1024 then some (a.setWidth 10, v) else none⟩
    io := fun i => if r.phase ∧ i = 3 then x else put (o.dataWrite.bind fun (a, v) =>
      if 1024 ≤ a.toNat ∧ a.toNat < 1028 then some (a.setWidth 2, v) else none) io i }

/-- The computer state: the registers, the read data from the three memories, the two writable
memories, and the four port registers. -/
structure State where
  regs : Regs
  ir : Word
  c : Word
  m : Word
  stk : BitVec 8 → Word
  ram : BitVec 10 → Word
  io : BitVec 2 → Word

/-- The start state of the `machine` module in `tools/Verilog/Machine.lean`: all registers, memory
words, and port registers are 0. The module leaves `ir`, `c`, and `m` uninitialized, but the first
cycle is a fetch cycle and ignores them. -/
def start : State :=
  ⟨⟨0, 0, 0, 0, false⟩, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- One clock edge with word `x` on the input pins. `f` is the combinational logic, either the
gate circuit or its word-level model. `tick` adds no logic of its own. It feeds the registers,
port registers, `x`, and read data into `f`. Then it routes the output of `f` to the flip-flops
and memories. The memories are read-before-write: `s.stk` and `s.ram` hold the pre-write contents.

Together with `put`, this function models the flip-flops and block RAMs. It is part of the trusted
base: no proof shows that the FPGA behaves as this function specifies. -/
def tick (f : Regs → (BitVec 2 → Word) → Word → Word → Word → Word → Out) (rom : BitVec 11 → Word)
    (x : Word) (s : State) : State :=
  let o := f s.regs s.io x s.ir s.c s.m
  ⟨o.next, rom o.rom, s.stk o.stk.read, s.ram o.ram.read, put o.stk.write s.stk,
    put o.ram.write s.ram, o.io⟩

/-- `k` clock edges from `s`. `x i` is the word on the input pins at edge `i`. As in `Isa.run`,
the recursion applies the first edge first. -/
def run (f : Regs → (BitVec 2 → Word) → Word → Word → Word → Word → Out) (rom : BitVec 11 → Word)
    (x : Nat → Word) (s : State) : Nat → State
  | 0 => s
  | k + 1 => run f rom (fun i => x (i + 1)) (tick f rom (x 0) s) k

/-- The ISA program backed by a 2048-word ROM. Bit 11 of `pc` has no effect on the fetched word. -/
def program (rom : BitVec 11 → Word) : PAddr → Word := fun pc => rom (pc.setWidth 11)

/-- The ISA state that the computer represents (the abstraction function). The ISA stack is the
first `sp` words of `t :: n :: stk[sp - 1] :: ... :: stk[0]`. As a result, the third stack word is
at address `sp - 1` of stack memory. When the stack has fewer than two words, `take` drops the
registers that hold no stack word. `data` provides the 1028 data words. -/
def State.abs (s : State) : Isa.State :=
  ⟨s.regs.pc, (s.regs.t :: s.regs.n :: below s.stk s.regs.sp.toNat).take s.regs.sp.toNat,
    data s.ram s.io⟩

/-- The hardware start state abstracts to the ISA start state: `pc` is 0, the stack is empty, and
every data word is 0. `simp only` unfolds `start` and `State.abs`. `congr` produces one goal per
field and closes `pc` and the stack by reduction. Because `sp` is 0, `take` produces the empty
stack. Only the data words remain. At every address `a`, each branch of `data` returns 0 because
all memory words and port registers hold 0. As a result, `simp` collapses the `if` (`ite_self`).
`Main.lean` uses this theorem to show that the computer begins in the ISA start state. -/
theorem start_abs : start.abs = ⟨0, [], fun _ => 0⟩ := by
  simp only [start, State.abs]
  -- Split the equality into fields (`pc`, `stack`, and `ram`), and `take 0` closes `stack`.
  congr
  -- Compare the data function at an arbitrary address `a` so `simp` reduces every branch to 0.
  funext a
  simp [data]

/-- `start` with arbitrary read data `ir`, `c`, and `m` represents the same ISA start state,
because `State.abs` ignores the read data. `Main.lean` uses this lemma so that `end_to_end` matches
the Verilog module `machine`, which leaves `ir`, `c`, and `m` uninitialized. -/
theorem start_abs_read (ir c m : Word) :
    ({ start with ir, c, m } : State).abs = ⟨0, [], fun _ => 0⟩ :=
  start_abs

end Computer

/-! ## The stack memory -/

/-- `below stk k` has `k` words. The proof is by induction on `k`. `length_stack` uses it. -/
theorem length_below (stk : BitVec 8 → Word) (k : Nat) : (below stk k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    -- Unfold `below` once to expose a `cons`. Then `ih` gives the length of the remaining `k` words.
    rw [below, List.length_cons, ih]

/-- The ISA stack of `Computer.State.abs` has `sp` words (here `k` stands for `sp`). The list
before `take` has `k + 2` words, so `take` keeps `k` words. `rw` rewrites the lengths, and `omega`
proves `min k (k + 1 + 1) = k`. Step 2 of `tick_tick` uses this lemma to simplify the stack
lengths in `hneeds` and `hdepth`. -/
theorem length_stack (t n : Word) (stk : BitVec 8 → Word) (k : Nat) :
    ((t :: n :: below stk k).take k).length = k := by
  -- Express the length as `min k (k + 1 + 1)` so `omega` reduces it to `k`.
  rw [List.length_take, List.length_cons, List.length_cons, length_below]
  omega

/-- The first word of `below stk (a.toNat + 1)` is the word at address `a`. Unfolding `below`
produces `BitVec.ofNat 8 a.toNat`, and two lemmas from Lean core simplify it to `a`. `grow_eq` and
`shrink_eq` use this lemma. -/
theorem below_succ (stk : BitVec 8 → Word) (a : BitVec 8) :
    below stk (a.toNat + 1) = stk a :: below stk a.toNat := by
  rw [below, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- If `k ≤ sp`, a write at address `sp` does not change `below stk k`. `grow_eq` uses this lemma.
The proof runs by induction on `k`. In the inductive step, `ih` removes the write from the words
below `k`. Then `BitVec.toNat_eq` rewrites `BitVec.ofNat 8 k = sp` to `k % 256 = sp.toNat`, and
`omega` rules this out from `k + 1 ≤ sp.toNat`. -/
theorem below_write {stk : BitVec 8 → Word} {sp : BitVec 8} {x : Word} {k : Nat}
    (hk : k ≤ sp.toNat) : below (fun a => if a = sp then x else stk a) k = below stk k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    -- Unfold `below` on both sides and apply `ih` to the words below `k`.
    rw [below, below, ih (by omega)]
    -- Only the word at address `k` remains. `BitVec.toNat_eq` rewrites `ofNat 8 k = sp` to
    -- `k % 256 = sp.toNat`, and `omega` rules this out from `hk : k + 1 ≤ sp.toNat`.
    simp [BitVec.toNat_eq]
    omega

/-! ## Stack operations that change `sp` -/

/-- The stack after a `grow` line: the new word `x` pushed onto the old stack. `tick_tick` uses
this lemma for the four `grow` instructions. The line writes `n` at address `sp`. Because the old
stack has fewer than 255 words (`hsp`), the 8-bit sum `sp + 1` does not wrap to 0. For example,
`sp = 254` gives `sp + 1 = 255`, but `sp = 255` wraps to `sp + 1 = 0`.

The proof has three steps:

1. `h1` proves `(sp + 1).toNat = sp.toNat + 1`. `simp` rewrites `(sp + 1).toNat` to
   `(sp.toNat + 1) % 256`, and `omega` removes `% 256` with `hsp`.
2. `rw [h1]` replaces `(sp + 1).toNat` before `simp` runs, so `simp` does not expand it back to
   `% 256`.
3. `below_succ` splits off the word at address `sp`, and `below_write` removes the write from the
   words below `sp`. Then `simp` simplifies the write at `sp` and the `take`. -/
theorem grow_eq {x t n : Word} {sp : BitVec 8} {stk : BitVec 8 → Word} (hsp : sp.toNat < 255) :
    (x :: t :: below (fun a => if a = sp then n else stk a) (sp + 1).toNat).take (sp + 1).toNat =
      x :: (t :: n :: below stk sp.toNat).take sp.toNat := by
  -- `simp` writes `(sp + 1).toNat` as `(sp.toNat + 1) % 256`, and `omega` removes `% 256` with `hsp`.
  have h1 : (sp + 1).toNat = sp.toNat + 1 := by simp; omega
  -- Replace `(sp + 1).toNat` before `simp`, so `simp` does not expand it back to `% 256`.
  rw [h1]
  -- `below_succ` splits off the word at `sp`, and `below_write` removes the write below `sp`.
  -- Then `simp` simplifies the write at `sp` and the `take`.
  simp [below_succ, below_write (Nat.le_refl _)]

/-- The stack after a `shrink` line: the new word `x` on the stack with the top two words removed.
`tick_tick` uses this lemma for the `shrink` instructions. The word `c = stk[sp - 1]` becomes `n`.
Because the old stack is nonempty (`hsp`), the 8-bit difference `sp - 1` does not wrap to 255. For
example, `sp = 0` wraps to `sp - 1 = 255`.

The proof has three steps:

1. `h1` proves `(sp - 1).toNat = sp.toNat - 1`. `simp` rewrites `(sp - 1).toNat` to
   `(255 + sp.toNat) % 256`, and `omega` simplifies it with `hsp`.
2. Rewriting `below_succ` from right to left folds `stk (sp - 1)` and the words below it into
   `below stk ((sp - 1).toNat + 1)`.
3. `h1` and `Nat.sub_add_cancel` with `hsp` simplify this list to `below stk sp.toNat`. -/
theorem shrink_eq {x : Word} {sp : BitVec 8} {stk : BitVec 8 → Word} (hsp : 0 < sp.toNat) :
    (x :: stk (sp - 1) :: below stk (sp - 1).toNat).take (sp - 1).toNat =
      (x :: below stk sp.toNat).take (sp.toNat - 1) := by
  -- `simp` writes `(sp - 1).toNat` as `(255 + sp.toNat) % 256`, and `omega` simplifies it with `hsp`.
  have h1 : (sp - 1).toNat = sp.toNat - 1 := by simp; omega
  -- `← below_succ` joins `stk (sp - 1)` and `below stk (sp - 1).toNat` into
  -- `below stk ((sp - 1).toNat + 1)`, and `h1` with `Nat.sub_add_cancel` gives `below stk sp.toNat`.
  rw [← below_succ, h1, Nat.sub_add_cancel hsp]

/-! ## The data memory -/

namespace Computer

/-- An ISA read from `data ram io` returns `data ram io a` directly because a second range test
has no effect. `by_cases` splits on the range test, and `simp` simplifies both sides. If `a` is
1028 or greater, it is also 1024 or greater. -/
theorem read_data (ram : BitVec 10 → Word) (io : BitVec 2 → Word) (a : DAddr) :
    read Ports.dataWords (data ram io) a = data ram io a := by
  by_cases h : a.toNat < Ports.dataWords
  -- The address is in range, so `Isa.read` returns `data ram io a`.
  · simp [Isa.read, h]
  -- The address is at least 1028, so it is not below 1024 and both sides return 0.
  · simp only [Ports.dataWords] at h ⊢
    simp [Isa.read, data, h, show ¬a.toNat < 1024 by omega]

/-- A conditional write under `c` evaluates to an `if` at each address `y`. `by_cases` splits on
`c`, and `simp` simplifies both sides. `write_data` and `eval_computer` use this lemma. -/
theorem put_ite {k : Nat} (w y : BitVec k) (c : Prop) [Decidable c] (v : Word)
    (mem : BitVec k → Word) :
    put (if c then some (w, v) else none) mem y = if c ∧ y = w then v else mem y := by
  by_cases h : c <;> simp [put, h]

/-- Writing the data memory and port registers with the range tests of `Computer.cycle` matches
an ISA write to the data words. `data_world` and `tick_tick` use this lemma.

The proof compares both sides at each address `y`. `apply_ite` moves the application to `y` inside
the `if` of `Isa.write`. Next, `simp only` unfolds `data` and rewrites each conditional `put` to
an `if` with `put_ite`. It also uses `BitVec.toNat_eq` and `BitVec.toNat_setWidth` to convert
every address equality into a `Nat` equality:

* `y = a` becomes `y.toNat = a.toNat`.
* The 10-bit addresses match when `y.toNat % 1024 = a.toNat % 1024`, and the 2-bit addresses match
  when `y.toNat % 4 = a.toNat % 4`.

Then `repeat' split` splits the nested `if` expressions into 15 cases.
`all_goals first | rfl | omega` tries `rfl` first on each case and falls back to `omega`. In every
case, either both sides hold the same word (`rfl`), or the range and modular conditions contradict
each other (`omega`). For example, if `y` and `a` are both below 1024 and equal modulo 1024, then
`y = a`. -/
theorem write_data (ram : BitVec 10 → Word) (io : BitVec 2 → Word) (a : DAddr) (v : Word) :
    data (put (if a.toNat < 1024 then some (a.setWidth 10, v) else none) ram)
      (put (if 1024 ≤ a.toNat ∧ a.toNat < 1028 then some (a.setWidth 2, v) else none) io) =
      write Ports.dataWords (data ram io) a v := by
  funext y
  -- Move the application to `y` inside the outer `if` of `Isa.write`.
  rw [Isa.write, apply_ite (fun f : DAddr → Word => f y)]
  -- Unfold `data`, rewrite each conditional `put` as an `if` with `put_ite`, and rewrite each
  -- 16-, 10-, or 2-bit address equality as a `Nat` equality (modulo 1024 or 4).
  simp only [data, Ports.dataWords, put_ite, BitVec.toNat_eq, BitVec.toNat_setWidth]
  -- Split all nested `if` branches: 15 cases. In each case, either the two sides are the same
  -- word (`rfl`), or the range and modular conditions contradict each other (`omega`).
  repeat' split
  all_goals first | rfl | omega

/-- External input write: storing `x` in port register 3 matches an ISA write of `x` at the input
address. This lemma instantiates `write_data` at `inAddr`. `simp` evaluates the address tests on
`inAddr`. The address is outside data memory, maps to a port, and has bits 1 to 0 equal to 3. -/
theorem data_world (ram : BitVec 10 → Word) (io : BitVec 2 → Word) (x : Word) :
    data ram (fun i => if i = 3 then x else io i) =
      fun a => if a = Ports.inAddr then x else data ram io a := by
  -- Instantiate `write_data` at `Ports.inAddr` (1027) so `simp` reduces the RAM and port tests.
  have h := write_data ram io Ports.inAddr x
  simp [Ports.inAddr, Ports.dataWords, put, Isa.write] at h
  exact h

/-! ## Two clock edges execute one instruction -/

/-- Each clock edge toggles `phase`: a fetch cycle becomes an execute cycle, and an execute cycle
becomes a fetch cycle. `Hw.run_io_odd` uses it to show that each even edge starts a fetch cycle.

The proof is a case split on `phase`. The fetch cycle sets `phase` to `true`. In the execute cycle,
each instruction uses `grow`, `keep`, or `shrink`, and each of these helpers sets `phase` to
`false`. -/
theorem tick_phase (rom : BitVec 11 → Word) (x : Word) (s : State) :
    (tick cycle rom x s).regs.phase = !s.regs.phase := by
  obtain ⟨⟨pc, t, a, sp, phase⟩, ir, c, m, stk, ram, io⟩ := s
  cases phase
  -- The fetch cycle sets `phase` to `true`.
  · rfl
  -- In the execute cycle, each instruction sets `phase` to `false`.
  · simp only [tick, cycle, Hw.cycle]
    cases decode ir with
    | alu op => cases op <;> rfl
    | _ => rfl

/-- A fetch-cycle clock edge does not change the four port registers. `Hw.run_io_odd` uses this
lemma to prove that the output pins stay unchanged on odd clock edges.

With `phase = false`, `Hw.cycle` performs no data write, and the input register does not load `x`.
As a result, every port register keeps its word. -/
theorem tick_fetch (rom : BitVec 11 → Word) (x : Word) (s : State)
    (hp : s.regs.phase = false) :
    (tick cycle rom x s).io = s.io := by
  obtain ⟨⟨pc, t, a, sp, phase⟩, ir, c, m, stk, ram, io⟩ := s
  cases hp
  rfl

/-- Two clock edges of the computer execute one `Ports.step` instruction when the stack premise
`StackOk 255` holds. The bound 255 comes from the 8-bit register `sp`, which counts at most 255
stack words. For example, a `push` on a 255-word stack wraps `sp + 1` to 0 and makes the
`State.abs` stack empty. The ISA program is the ROM (`program rom`), and the ISA has 1028 data
words. `x₁` and `x₂` are the words on the input pins at the two edges. The input register loads
`x₂` on the second edge, and `x₁` has no effect. The computer must start in a fetch cycle (`hp`),
while `ir`, `c`, and `m` can hold any values. After the two edges, the computer returns to a fetch
cycle. As a result, `hp` holds again for the next instruction.

The proof has four steps:

1. Split into one case per instruction and, for `alu`, one case per operation (20 cases in total).
   The unary operations `not` and `shr` require splitting on `op`. When `sp = 1`, `Isa.step` pops
   `0` as the second operand `a`, but the hardware passes the stale register `n`. With `op` known,
   `AluOp.eval` unfolds and shows that `not` and `shr` ignore their first argument.
2. `simp only` unfolds both clock edges and the ISA step. Because each case fixes the instruction,
   `simp only` reduces every `match` and `if` on the instruction. The premises become facts about
   the natural number `sp.toNat`. `hneeds` states `needs ≤ sp`, and `hdepth` bounds the new ISA
   stack to at most 255 words. `read_data` and `write_data` simplify the data words after `lw`,
   `swa`, and `sw`, and `data_world` handles the external input write. `simp only` also closes
   `nop` and `jmp` because they update only `pc` and both sides match directly.
3. Each remaining case applies the stack lemma for its kind. A `grow` case uses `grow_eq`, and a
   `shrink` case uses `shrink_eq`. `omega` proves their preconditions from `hneeds` and `hdepth`.
   A `keep` case needs no lemma because it does not change `sp` or the stack memory.
4. `hneeds` gives `sp = j + needs`. In this form, `take` and `pop` reduce directly. For example,
   the first two words of `take (j + 2) (t :: a :: l)` are `t` and `a`. As a result, `rfl` closes
   every remaining case.

`case'` selects goals by their tags and does not have to close them. -/
theorem tick_tick (rom : BitVec 11 → Word) (x₁ x₂ : Word) (s : State)
    (hp : s.regs.phase = false) (hok : StackOk 255 (program rom) Ports.dataWords s.abs) :
    (tick cycle rom x₂ (tick cycle rom x₁ s)).abs = Ports.step (program rom) x₂ s.abs ∧
      (tick cycle rom x₂ (tick cycle rom x₁ s)).regs.phase = false := by
  -- `obtain` destructures the state and names each field in the order of `State` and `Regs`.
  -- Register `n` gets the name `a` because it holds the operand `a` in `Isa.step`.
  obtain ⟨⟨pc, t, a, sp, phase⟩, ir, c, m, stk, ram, io⟩ := s
  -- `hp` states `phase = false`. `cases hp` substitutes `false` for `phase`, so Lean reduces the
  -- first edge as a fetch cycle.
  cases hp
  -- The two conjuncts of `StackOk`: the stack holds the operands of the instruction (`hneeds`),
  -- and the stack after it has at most 255 words (`hdepth`).
  obtain ⟨hneeds, hdepth⟩ := hok
  -- Step 1. `hi` is the equation `decode (rom (pc.setWidth 11)) = i` for the instruction `i` of
  -- the case. Step 2 uses it.
  cases hi : decode (rom (pc.setWidth 11))
  -- Split `alu` into its eight operations. For the unary `not` and `shr`, if `sp = 1`, `Isa.step`
  -- pops `0` as `a`, but the hardware passes the stale register `n`. With `op` known,
  -- `AluOp.eval` unfolds and shows that `not` and `shr` ignore their first argument.
  case' alu op => cases op
  -- Step 2. The left side is two edges of the computer, and the right side is `Ports.step`.
  -- * `tick`, `cycle`, `Hw.cycle`, `State.abs`, `Ports.step`, `Ports.dataWords`, `step`,
  --   `program`, and `pop` are the definitions for both sides. `Option.bind` reduces the write
  --   ports for data memory and port registers.
  -- * `put.eq_1` and `put.eq_2` are the equation lemmas of `put` for `some` and `none` writes.
  --   Including `put` itself makes `simp only` also unfold the data memory and port writes into
  --   `if` expressions, so `write_data` no longer matches.
  -- * `read_data`, `write_data`, and `data_world` simplify the data words.
  -- * `hi` identifies the instruction, so each `match` on it selects one branch.
  -- * `Instr.needs` and `AluOp.unary` are the tables that the premise and the `alu` branch read.
  -- * `length_stack`, `List.length_cons`, and `List.length_tail` simplify the stack lengths in
  --   `hneeds` and `hdepth`.
  -- * `Bool.false_eq_true`, `true_and`, `ite_true`, and `ite_false` reduce each `if` on a known
  --   `Bool` and the phase test for the input register.
  -- * `and_true` drops the `phase = false` conjunct from the goal after `simp only` proves it.
  all_goals simp only [tick, cycle, Hw.cycle, State.abs, Ports.step, step,
    program, pop, Option.bind, put.eq_1, put.eq_2, read_data, write_data, data_world,
    hi, Instr.needs, AluOp.unary, length_stack, List.length_cons, List.length_tail,
    Bool.false_eq_true, true_and, ite_true, ite_false, and_true] at hneeds hdepth ⊢
  -- Step 3. The cases `lw`, `not`, and `shr` are `keep` lines. They need no lemma.
  -- The `grow` cases increase `sp`: `hdepth` gives `sp.toNat < 255` so `grow_eq` applies.
  case' push | call | dup | dup2nd => rw [grow_eq (by omega)]
  -- The `shrink` cases decrease `sp`: `hneeds` gives `0 < sp.toNat` so `shrink_eq` applies.
  case' drop | jz | swa | sw | ret | add | sub | and | or | eq | ltu => rw [shrink_eq (by omega)]
  -- Step 4. Write `sp.toNat` as `j + needs` so `take` and `pop` reduce to concrete words.
  -- `rw [hj]` fails because of the `Decidable` instance for the `if` in `jz`, so `simp only`
  -- rewrites it instead.
  all_goals
    -- Obtain `j` with `sp.toNat = j + needs` from `hneeds`, so `take` can unfold the top words.
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hneeds
    -- Rewrite `sp.toNat` in the goal and in the `Decidable` instance for `jz`.
    simp only [hj]
    -- The two sides now reduce to the same state. For `not` and `shr`, `AluOp.eval` ignores `a`.
    rfl

end Computer

end Hw
