import IsaPorts

/-!
# The cycle model of the computer: a table of words

This file models the computer as functions on `BitVec`, without gates: the cycle model. It proves
that two clock edges do one `Ports.step`, if the stack premise `StackOk` holds.

The file has four parts:

* The cycle model of the CPU. `Regs` holds the registers `pc`, `t`, `n`, `sp`, and `phase`.
  `cycle` gives the result `Out` of one cycle: the next registers and the two write ports.
* The model of a block RAM. `Port` holds the control signals of a memory at one clock edge, and
  `put` gives the memory contents after the write at the edge.
* The computer. It has three memories: a ROM of 2048 words, a stack memory of 256 words, and a
  data memory of 1024 words. It also has four memory-mapped port registers: the data words 1024
  to 1027. `Computer.cycle` adds the logic for these sizes and for the ports to `cycle`.
  `Computer.State` holds the registers, the read data, the two memories that the CPU writes, and
  the port registers. `Computer.tick` is one clock edge, and `Computer.run` is `k` clock edges.
* The theorem `Computer.tick_tick`: two clock edges do one `Ports.step`.

Each memory has a synchronous read: it reads at each clock edge, and the CPU gets the word in the
cycle after the edge. Thus each instruction takes two cycles:

* The fetch cycle (`phase = false`) only sets `phase`. The edge at its end reads `rom[pc]`,
  `stk[sp - 1]`, and the data word at the address `t`.
* The execute cycle (`phase = true`) uses these three words. `cycle` has one line for each
  instruction. Each line uses a helper for its kind of stack change: `grow`, `keep`, or `shrink`.

The data memory has one subtlety. It reads at the address `t` at each clock edge, but it has only
1024 words. `Computer.cycle` checks `t < 1024` in the cycle after the read. If the check fails, the
CPU gets a port register or the data word 0. The check uses the read address, because the fetch
cycle does not change `t`. After the edge of an execute cycle, `t` can change, but the read data is
from the old `t`. This stale read data has no effect, because the fetch cycle does not use it.

The port registers have a similar subtlety. The world writes the input register at the edge of an
execute cycle, and no port register changes at the edge of a fetch cycle. Thus in the execute
cycle, `lw` reads the port registers of the state before the instruction.

The proof of `Computer.tick_tick` has one case for each instruction. A case has no proof steps of
its own: it only selects the lemma of its kind. `grow_eq` and `shrink_eq` give the stack after the
two kinds that change `sp`. `read_data`, `write_data`, and `data_world` give the data words. Then
Lean reduces the two sides of each case.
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

/-- The write of a memory at one clock edge: the memory contents after the edge. The write
`some (w, v)` stores `v` at the address `w`. `Computer.tick` does the read. This function is in the
trusted base. -/
def put {a : Nat} : Option (BitVec a × Word) → (BitVec a → Word) → BitVec a → Word
  | some (w, v), mem => fun x => if x = w then v else mem x
  | none, mem => mem

namespace Computer

/-- The result of one cycle of the computer: the next registers, the read address of the ROM, the
control signals of the stack memory and of the data memory, and the next port registers. The ROM
has 2048 words, the stack memory has 256 words, and the data memory has 1024 words. -/
structure Out where
  next : Regs
  rom : BitVec 11
  stk : Port 8
  ram : Port 10
  io : BitVec 2 → Word

/-- The data words of the ISA: the 1024 words of the data memory, then the four port registers,
and 0 at each other address. -/
def data (ram : BitVec 10 → Word) (io : BitVec 2 → Word) (a : DAddr) : Word :=
  if a.toNat < 1024 then ram (a.setWidth 10)
  else if 1024 ≤ a.toNat ∧ a.toNat < 1028 then io (a.setWidth 2) else 0

/-- One cycle of the computer at the word level: the cycle of the CPU, and the logic for the
memory sizes and for the ports. `io` holds the four port registers. The port register `i` holds
the data word `0x400 + i`. `x` is the word on the input pins.

* The CPU reads the data word `data` at the address `t`, with the read word `m` in place of each
  word of the data memory. The data memory reads at the address `t` in the fetch cycle. The fetch
  cycle does not change `t`, thus `m` is the word at the address `t` in the execute cycle.
* A data write goes to the data memory if the address is less than 1024, and to a port register
  if the address is from 1024 to 1027.
* At the clock edge of an execute cycle, after the write, the input register 3 loads `x`. At the
  clock edge of a fetch cycle, no port register changes. -/
def cycle (r : Regs) (io : BitVec 2 → Word) (x ir c m : Word) : Out :=
  let o := Hw.cycle r ir c (data (fun _ => m) io r.t)
  { next := o.next
    rom := r.pc.setWidth 11
    stk := ⟨r.sp - 1, if o.stackWe then some (r.sp, r.n) else none⟩
    ram := ⟨r.t.setWidth 10, o.dataWrite.bind fun (a, v) =>
      if a.toNat < 1024 then some (a.setWidth 10, v) else none⟩
    io := fun i => if r.phase ∧ i = 3 then x else put (o.dataWrite.bind fun (a, v) =>
      if 1024 ≤ a.toNat ∧ a.toNat < 1028 then some (a.setWidth 2, v) else none) io i }

/-- The computer: the registers, the read data of the three memories, the two memories that the
CPU writes, and the four port registers. -/
structure State where
  regs : Regs
  ir : Word
  c : Word
  m : Word
  stk : BitVec 8 → Word
  ram : BitVec 10 → Word
  io : BitVec 2 → Word

/-- The start state of the module `machine` of `tools/Verilog/Machine.lean`: all registers, all
words, and all port registers are 0. The module has no initial value for `ir`, `c`, and `m`, but
the first cycle is a fetch cycle, which does not use them. -/
def start : State :=
  ⟨⟨0, 0, 0, 0, false⟩, 0, 0, 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

/-- One clock edge with the word `x` on the input pins. `f` is the combinational logic: the
circuit, or its model. `tick` has no logic of its own. It passes the registers, the port
registers, `x`, and the read data to `f`, and it passes the result of `f` to the flip-flops and to
the memories. The memories are read-before-write: `s.stk` and `s.ram` are the memories before the
write.

With `put`, this function is the model of the flip-flops and of the block RAMs. It is in the
trusted base: no proof shows that the FPGA does what this function says. -/
def tick (f : Regs → (BitVec 2 → Word) → Word → Word → Word → Word → Out) (rom : BitVec 11 → Word)
    (x : Word) (s : State) : State :=
  let o := f s.regs s.io x s.ir s.c s.m
  ⟨o.next, rom o.rom, s.stk o.stk.read, s.ram o.ram.read, put o.stk.write s.stk,
    put o.ram.write s.ram, o.io⟩

/-- `k` clock edges from `s`. `x i` is the word on the input pins at the edge `i`. As in
`Isa.run`, the recursion applies the first edge first. -/
def run (f : Regs → (BitVec 2 → Word) → Word → Word → Word → Word → Out) (rom : BitVec 11 → Word)
    (x : Nat → Word) (s : State) : Nat → State
  | 0 => s
  | k + 1 => run f rom (fun i => x (i + 1)) (tick f rom (x 0) s) k

/-- The ISA program of a ROM of 2048 words. Bit 11 of `pc` has no effect on the word. -/
def program (rom : BitVec 11 → Word) : PAddr → Word := fun pc => rom (pc.setWidth 11)

/-- The ISA state that the computer represents (the abstraction function). The ISA stack is the
first `sp` words of `t :: n :: stk[sp - 1] :: ... :: stk[0]`. Thus the third stack word is at the
address `sp - 1` of the stack memory. If the stack has fewer than two words, then the `take`
removes the registers that hold no stack word. `data` gives the 1028 data words. -/
def State.abs (s : State) : Isa.State :=
  ⟨s.regs.pc, (s.regs.t :: s.regs.n :: below s.stk s.regs.sp.toNat).take s.regs.sp.toNat,
    data s.ram s.io⟩

/-- The start state represents the ISA start state: `pc` is 0, the stack is empty, and each data
word is 0. `simp only` unfolds `start` and `State.abs`. `congr` gives one goal for each field, and
it closes the goals of `pc` and of the stack by reduction: `sp` is 0, thus the `take` gives the
empty stack. Only the data words remain. At each address `a`, each branch of `data` gives 0,
because each memory and each port register holds 0. Thus `simp` removes the `if` (`ite_self`).
`Main.lean` uses this theorem: the run of the computer starts at the ISA start state. -/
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
    -- Unfold `below` once to expose a `cons`, then `ih` gives the length of the other `k` words.
    rw [below, List.length_cons, ih]

/-- The ISA stack of `Computer.State.abs` has `sp` words. Here `k` is `sp`. The list before the
`take` has `k + 2` words, thus the `take` gives `k` words. `rw` rewrites the lengths, and `omega`
proves `min k (k + 1 + 1) = k`. Step 2 of `tick_tick` uses it to simplify the stack lengths in
`hneeds` and `hdepth`. -/
theorem length_stack (t n : Word) (stk : BitVec 8 → Word) (k : Nat) :
    ((t :: n :: below stk k).take k).length = k := by
  -- Express the length as `min k (k + 1 + 1)` so `omega` reduces it to `k`.
  rw [List.length_take, List.length_cons, List.length_cons, length_below]
  omega

/-- The first word of `below stk (a.toNat + 1)` is the word at the address `a`. The definition of
`below` gives the address `BitVec.ofNat 8 a.toNat`. Two lemmas from Lean core show that this
address is `a`. `grow_eq` and `shrink_eq` use it. -/
theorem below_succ (stk : BitVec 8 → Word) (a : BitVec 8) :
    below stk (a.toNat + 1) = stk a :: below stk a.toNat := by
  rw [below, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- If `k ≤ sp`, a write at the address `sp` does not change `below stk k`. `grow_eq` uses it.
The proof is by induction on `k`. In the inductive step, `ih` removes the write from the words
below `k`. Then `BitVec.toNat_eq` writes `BitVec.ofNat 8 k = sp` as `k % 256 = sp.toNat`, and
`omega` shows from `k + 1 ≤ sp.toNat` that this is false. -/
theorem below_write {stk : BitVec 8 → Word} {sp : BitVec 8} {x : Word} {k : Nat}
    (hk : k ≤ sp.toNat) : below (fun a => if a = sp then x else stk a) k = below stk k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    -- Unfold `below` on the two sides and use `ih` on the words below `k`.
    rw [below, below, ih (by omega)]
    -- Now only the word at the address `k` stays. `BitVec.toNat_eq` writes `ofNat 8 k = sp`
    -- as `k % 256 = sp.toNat`, and `omega` shows from `hk : k + 1 ≤ sp.toNat` that this is false.
    simp [BitVec.toNat_eq]
    omega

/-! ## The two kinds that change `sp` -/

/-- The stack after a `grow` line: the new word `x` on the old stack. `tick_tick` uses it for the
four `grow` instructions. The line writes `n` at the address `sp`. The old stack has fewer than 255
words (`hsp`), thus the 8-bit sum `sp + 1` does not wrap around to 0. For example, `sp = 254` gives
`sp + 1 = 255`, but `sp = 255` gives `sp + 1 = 0`.

The proof:

1. `h1` says that `(sp + 1).toNat = sp.toNat + 1`. `simp` writes `(sp + 1).toNat` as
   `(sp.toNat + 1) % 256`, and `omega` removes `% 256` with `hsp`.
2. `rw [h1]` replaces `(sp + 1).toNat` before `simp` runs, so `simp` does not expand it back to
   `% 256`.
3. `below_succ` splits off the word at the address `sp`, `below_write` removes the write from the
   words below `sp`, and `simp` simplifies the write at `sp` and the `take`. -/
theorem grow_eq {x t n : Word} {sp : BitVec 8} {stk : BitVec 8 → Word} (hsp : sp.toNat < 255) :
    (x :: t :: below (fun a => if a = sp then n else stk a) (sp + 1).toNat).take (sp + 1).toNat =
      x :: (t :: n :: below stk sp.toNat).take sp.toNat := by
  -- `simp` writes `(sp + 1).toNat` as `(sp.toNat + 1) % 256`, and `omega` removes `% 256` with `hsp`.
  have h1 : (sp + 1).toNat = sp.toNat + 1 := by simp; omega
  -- Replace `(sp + 1).toNat` before `simp`, so `simp` does not expand it back to `% 256`.
  rw [h1]
  -- `below_succ` splits off the word at `sp`, `below_write` removes the write from the words
  -- below `sp`, and `simp` simplifies the write at `sp` and the `take`.
  simp [below_succ, below_write (Nat.le_refl _)]

/-- The stack after a `shrink` line: the new word `x` on the stack without the two top words.
`tick_tick` uses it for the `shrink` instructions. The word `c = stk[sp - 1]` becomes `n`. The old
stack has a word (`hsp`), thus the 8-bit difference `sp - 1` does not wrap around to 255. For
example, `sp = 0` gives `sp - 1 = 255`.

The proof:

1. `h1` says that `(sp - 1).toNat = sp.toNat - 1`. `simp` writes `(sp - 1).toNat` as
   `(255 + sp.toNat) % 256`, and `omega` simplifies it with `hsp`.
2. `below_succ`, rewritten right to left, folds `stk (sp - 1)` and the words below it into one
   list: `below stk ((sp - 1).toNat + 1)`.
3. `h1` and `Nat.sub_add_cancel` with `hsp` make this list `below stk sp.toNat`. -/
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

/-- An ISA read of the data words `data ram io` gives the word of `data ram io`: a second bounds
check has no effect. `by_cases` gives one goal for each outcome of the check, and `simp` simplifies
the two sides. If `a` is 1028 or more, it is also 1024 or more. -/
theorem read_data (ram : BitVec 10 → Word) (io : BitVec 2 → Word) (a : DAddr) :
    read Ports.dataWords (data ram io) a = data ram io a := by
  by_cases h : a.toNat < Ports.dataWords
  -- The address is in range, so `Isa.read` returns `data ram io a`.
  · simp [Isa.read, h]
  -- The address is 1028 or more, so it is also not below 1024 and both sides return 0.
  · simp only [Ports.dataWords] at h ⊢
    simp [Isa.read, data, h, show ¬a.toNat < 1024 by omega]

/-- A write under the condition `c` is an `if` at each address `y`. `by_cases` gives one goal for
each outcome of `c`, and `simp` simplifies the two sides.
`write_data` and `eval_computer` use it. -/
theorem put_ite {k : Nat} (w y : BitVec k) (c : Prop) [Decidable c] (v : Word)
    (mem : BitVec k → Word) :
    put (if c then some (w, v) else none) mem y = if c ∧ y = w then v else mem y := by
  by_cases h : c <;> simp [put, h]

/-- A write of the data memory and of the port registers with the bounds checks of
`Computer.cycle` is the ISA write of the data words. `data_world` and `tick_tick` use it.

The proof compares the two sides at each address `y`. `apply_ite` moves the application to `y`
into the `if` of `Isa.write`. Then `simp only` unfolds `data`, rewrites each conditional `put` as
an `if` with `put_ite`, and uses `BitVec.toNat_eq` and `BitVec.toNat_setWidth` to write each
address equality as a `Nat` equality:

* `y = a` becomes `y.toNat = a.toNat`.
* The 10-bit addresses are equal if `y.toNat % 1024 = a.toNat % 1024`, and the 2-bit addresses if
  `y.toNat % 4 = a.toNat % 4`.

Then `repeat' split` splits the nested `if`s into 15 cases. `all_goals first | rfl | omega` tries
`rfl` first on each case, then `omega`. In each case, the two sides are the same word (`rfl`), or
the range and modular conditions contradict each other (`omega`). For example, if `y` and `a` are
less than 1024 and equal modulo 1024, then `y = a`. -/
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

/-- The world write: the port register 3 with the word `x` is the ISA write of `x` at the input
address. It is `write_data` at the address `inAddr`. `simp` evaluates the tests on this address: it
is not in the data memory, it is a port, and its bits 1 and 0 are 3. -/
theorem data_world (ram : BitVec 10 → Word) (io : BitVec 2 → Word) (x : Word) :
    data ram (fun i => if i = 3 then x else io i) =
      fun a => if a = Ports.inAddr then x else data ram io a := by
  -- Instantiate `write_data` at `Ports.inAddr` (1027) so `simp` reduces the RAM and port tests.
  have h := write_data ram io Ports.inAddr x
  simp [Ports.inAddr, Ports.dataWords, put, Isa.write] at h
  exact h

/-! ## Two clock edges do one instruction -/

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

/-- The clock edge of a fetch cycle does not change the four port registers. `Hw.run_io_odd` uses
it to show that the output pins do not change on odd clock edges.

With `phase = false`, `Hw.cycle` makes no data write, and the input register does not load `x`.
Thus each port register keeps its word. -/
theorem tick_fetch (rom : BitVec 11 → Word) (x : Word) (s : State)
    (hp : s.regs.phase = false) :
    (tick cycle rom x s).io = s.io := by
  obtain ⟨⟨pc, t, a, sp, phase⟩, ir, c, m, stk, ram, io⟩ := s
  cases hp
  rfl

/-- Two clock edges of the computer do one instruction of the ISA with ports (`Ports.step`), if the
stack premise `StackOk 255` holds. The bound 255 comes from the 8-bit register `sp`, which counts
at most 255 stack words. For example, a `push` on a stack of 255 words wraps `sp + 1` around to 0,
and the stack of `State.abs` becomes empty. The ISA program is the ROM (`program rom`), and the ISA
has 1028 data words. `x₁` and `x₂` are the words on the input pins at the two edges. The input
register loads `x₂` at the second edge, and `x₁` has no effect. The computer must be at the start
of a fetch cycle (`hp`). The read data `ir`, `c`, and `m` can have any value. After the two edges,
the computer is again at the start of a fetch cycle. Thus the hypothesis `hp` holds again for the
next instruction.

The proof has four steps:

1. One case for each instruction, and for `alu`, one case for each operation: 20 cases. The case
   split on `op` is necessary for the unary operations `not` and `shr`. If `sp = 1`, `Isa.step`
   pops `0` as the second word `a`, but the hardware passes the stale register `n`. With `op`
   known, `AluOp.eval` unfolds and shows that `not` and `shr` ignore their first argument.
2. `simp only` unfolds the two edges and the ISA step. In each case, the instruction is known,
   thus `simp only` eliminates each `match` and each `if` on the instruction. The premises become
   facts about the natural number `sp.toNat`: `hneeds` says `needs ≤ sp`, and `hdepth` says that
   the new ISA stack has at most 255 words. `read_data` and `write_data` give the data words after
   `lw`, `swa`, and `sw`, and `data_world` gives the write of the world. `simp only` also closes
   the cases `nop` and `jmp`: they change only `pc`, thus the two sides are equal.
3. Each other case uses the lemma of its kind. A `grow` case uses `grow_eq`, and a `shrink` case
   uses `shrink_eq`. `omega` proves their hypotheses from `hneeds` and `hdepth`. A `keep` case
   needs no lemma, because it does not change `sp` or the stack memory.
4. `hneeds` gives `sp = j + needs`. With this form, `take` and `pop` reduce: for example, the
   first two words of `take (j + 2) (t :: a :: l)` are `t` and `a`. Thus `rfl` closes each case.

`case'` selects goals by their tags, and it does not have to close them. -/
theorem tick_tick (rom : BitVec 11 → Word) (x₁ x₂ : Word) (s : State)
    (hp : s.regs.phase = false) (hok : StackOk 255 (program rom) Ports.dataWords s.abs) :
    (tick cycle rom x₂ (tick cycle rom x₁ s)).abs = Ports.step (program rom) x₂ s.abs ∧
      (tick cycle rom x₂ (tick cycle rom x₁ s)).regs.phase = false := by
  -- `obtain` destructures the state and names each field, in the field order of `State` and
  -- `Regs`. The register `n` gets the name `a`, because it holds the word `a` of `Isa.step`.
  obtain ⟨⟨pc, t, a, sp, phase⟩, ir, c, m, stk, ram, io⟩ := s
  -- `hp` is `phase = false`. `cases hp` substitutes `false` for `phase`, thus Lean can reduce the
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
  --   `program`, and `pop` are the definitions of the two sides. `Option.bind` reduces the
  --   write ports of the data memory and of the port registers.
  -- * `put.eq_1` and `put.eq_2` are the equation lemmas of `put` for a write `some` and a write
  --   `none`. If the list has `put`, `simp only` also unfolds the writes of the data memory and
  --   of the port registers, which are `if`s. Then `write_data` no longer matches the goal.
  -- * `read_data`, `write_data`, and `data_world` give the data words.
  -- * `hi` gives the instruction, thus each `match` on the instruction selects one line.
  -- * `Instr.needs` and `AluOp.unary` are the two tables that the premise and the `alu` line read.
  -- * `length_stack`, `List.length_cons`, and `List.length_tail` simplify the stack lengths in
  --   `hneeds` and `hdepth`.
  -- * `Bool.false_eq_true`, `true_and`, `ite_true`, and `ite_false` remove each `if` on a known
  --   `Bool`, and also the phase check for the input register.
  -- * `and_true` removes the conjunct `phase = false` of the goal after `simp only` proves it.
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
  -- `rw [hj]` fails here, because of the `Decidable` instance of the `if` of `jz`.
  -- `simp only` can rewrite it.
  all_goals
    -- Obtain `j` with `sp.toNat = j + needs` from `hneeds`, so `take` can unfold the top words.
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hneeds
    -- Rewrite `sp.toNat` in the goal, and also in the `Decidable` instance of `jz`.
    simp only [hj]
    -- The two sides now reduce to the same state. For `not` and `shr`, `AluOp.eval` ignores `a`.
    rfl

end Computer

end Hw
