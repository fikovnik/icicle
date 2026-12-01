import Hw.Cpu

/-!
# The computer circuit

This file builds a single-cycle combinational NAND-gate circuit for the computer. It combines
`cpu`, the memory-size and port logic, and the four port registers. It proves that the circuit
computes `Computer.cycle` (`eval_computer`) and that the gate-level computer runs the ISA
(`run_computer`).

The memory-size and port logic has four parts:

* `range` tests whether a data address falls in data memory (below 1024) or in the ports (1024
  to 1027). It uses three zero tests on slices of the address.
* The CPU reads data memory, the port register that bits 1 and 0 of `t` select, or 0. Two
  multiplexers after a `select` over the port registers choose the word.
* An AND gate combines the write enable and range test so that data writes reach data memory only
  below address 1024. A write reaches port register `i` only at address `1024 + i`. In the
  execute cycle, input register 3 loads the input word `x`.
* One adder computes `sp - 1` for both the stack memory read address and the `spDown` input of
  the CPU.

The ROM read address is bits 10 to 0 of `pc`: wires only, with no gates.

The proof has three steps:

* `eval_computer`: the circuit computes `Computer.cycle`. The proof uses `eval_cpu` for the CPU
  and `eval_range` for both address tests.
* `Computer.fn_eq`: the value-level wrapper `Computer.fn` equals `Computer.cycle`.
* `run_computer`: `2 * k` clock edges of the gate-level computer execute `k` instructions of
  `Ports.run`. The proof uses induction on `k`, and each step applies `Computer.tick_tick`.
-/

namespace Hw
open Isa

/-- Wire-level counterpart of `Port`. A circuit cannot branch on a wire value to return `some` or
`none`. Instead, it carries a write enable, an address, and a data word. `PortB.toPort` converts
this form back to `Port`. -/
structure PortB (V : Type) (a : Nat) where
  read : Bus V a
  we : V
  addr : Bus V a
  word : Bus V 16

/-- Converts memory port wires to model values. The port writes only when its write enable is 1. -/
def PortB.toPort {a : Nat} (p : PortB Bool a) : Port a :=
  ⟨p.read.toBitVec, if p.we then some (p.addr.toBitVec, p.word.toBitVec) else none⟩

namespace Computer

/-- Wire-level counterpart of `Computer.Out`: the output of the `computer` circuit. -/
structure OutB (V : Type) where
  next : RegsB V
  rom : Bus V 11
  stk : PortB V 8
  ram : PortB V 10
  io : BitVec 2 → Bus V 16

/-- Converts the circuit outputs from wires to model values. `eval_computer` compares this
result with `Computer.cycle`. -/
def OutB.toOut (o : OutB Bool) : Out :=
  ⟨o.next.toRegs, o.rom.toBitVec, o.stk.toPort, o.ram.toPort, fun i => (o.io i).toBitVec⟩

end Computer

variable {V : Type}

/-- Decodes data address `a` into two range wires: data memory (`a < 1024`, bits 15 to 10 are 0)
and ports (`1024 ≤ a < 1028`, bits 15 to 11 are 0, bits 15 to 10 are nonzero, and bits 9 to 2 are
0). -/
def range (a : Bus V 16) : Circuit V (V × V) := do
  let ram ← Bus.isZero (Bus.drop 10 a)
  return (ram, ← and2 (← Bus.isZero (Bus.drop 11 a))
    (← and2 (← inv ram) (← Bus.isZero (Bus.drop 2 (Bus.take 10 a)))))

/-- Single-cycle computer circuit combining the CPU, memory-size and port logic, and the four
port registers `io`. `ir`, `c`, and `m` are the read words from the three memories, and `x` is
the input pin word. The stack memory writes `n` at address `sp` and reads at `sp - 1`. The CPU
also receives `sp - 1` from the same adder. Data memory reads at bits 9 to 0 of `t`.

The CPU reads data memory, the port register that bits 1 and 0 of `t` select (via `select`), or
0. A data write goes to data memory, or to port register `i` when bits 1 and 0 of the address
equal `i` (a zero test on a bitwise XOR). In the execute cycle, input register 3 loads `x` after
the write. -/
def computer (r : RegsB V) (io : BitVec 2 → Bus V 16) (x ir c m : Bus V 16) :
    Circuit V (Computer.OutB V) := do
  let zero ← const false
  let (ramT, ioT) ← range r.t
  let p ← select (Bus.take 2 r.t) fun i => pure (io i)
  let m ← Bus.mux2 ramT m (← Bus.mux2 ioT p (← Bus.const 0))
  let (_, spDown) ← adder r.sp (← Bus.const (-1)) zero
  let o ← cpu r spDown ir c m
  let (ramA, ioA) ← range o.dataAddr
  let ioWe ← and2 o.dataWe ioA
  let wr (i : BitVec 2) : Circuit V (Bus V 16) := do
    let hit ← Bus.isZero (← Bus.xor2 (← Bus.const i) (Bus.take 2 o.dataAddr))
    Bus.mux2 (← and2 ioWe hit) o.dataWord (io i)
  let p0 ← wr 0
  let p1 ← wr 1
  let p2 ← wr 2
  -- Port 3 is the input register. A fetch cycle does not write data (`dataWe = 0`), and an execute
  -- cycle loads `x`.
  let p3 ← Bus.mux2 r.phase x (io 3)
  return {
    next := o.next
    rom := Bus.take 11 r.pc
    stk := ⟨spDown, o.stackWe, r.sp, r.n⟩
    ram := ⟨Bus.take 10 r.t, ← and2 o.dataWe ramA, Bus.take 10 o.dataAddr, o.dataWord⟩
    io := fun | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 }

/-- Wraps `computer` as a function on values. `Computer.tick Computer.fn` is the gate-level
computer. The local helper `bus w` evaluates `Bus.const w` to produce a bus whose wires hold the
bits of `w`. -/
def Computer.fn (r : Regs) (io : BitVec 2 → Word) (x ir c m : Word) : Computer.Out :=
  let bus {n : Nat} (w : BitVec n) : Bus Bool n := (Bus.const w).eval
  (computer ⟨bus r.pc, bus r.t, bus r.n, bus r.sp, r.phase⟩ (fun i => bus (io i)) (bus x) (bus ir)
    (bus c) (bus m)).eval.toOut

/-! ## The circuit computes the model -/

/-- The `eval` lemma for `range`: the two output wires compute the two `Nat` range tests on `a`.
`refine Prod.ext ?_ ?_` applies `Prod.ext` and turns each `?_` into a separate goal, one for
each wire. `Bool.eq_iff_iff` converts each goal into an equivalence of propositions. `simp`
rewrites each zero test as a `Nat` division fact on `a`, for example `a / 2 ^ 10 % 2 ^ 6 = 0`.
Then `omega` proves both equivalences. -/
theorem eval_range (a : Bus Bool 16) : (range a).eval = (decide (a.toBitVec.toNat < 1024),
    decide (1024 ≤ a.toBitVec.toNat ∧ a.toBitVec.toNat < 1028)) := by
  -- Split the pair into two `Bool` goals and turn each into a `Prop` equivalence for `omega`.
  refine Prod.ext ?_ ?_ <;> rw [Bool.eq_iff_iff] <;>
    -- Rewrite the bit-slice zero tests as `Nat` division facts (`a / 2 ^ k % 2 ^ m = 0`). Then
    -- `omega` closes both goals.
    simp [range, BitVec.toNat_eq, Nat.shiftRight_eq_div_pow] <;> omega

/-- The circuit computes the model `Computer.cycle`. `OutB.toOut` converts the circuit outputs
from wires to model values.

The proof has five steps:

1. `simp only` distributes `eval` over the `do` block. `eval_range` rewrites both address range
   tests.
2. `M` is the multiplexed data word after the range tests, and `S` is the adder sum. `hs` proves
   `S = sp - 1`: `BitVec.sub_eq_add_neg` rewrites `sp - 1` as `sp + -1`, which matches the adder.
   `o` is the CPU output. `eval_cpu` with `hs` gives `hcpu`, which equates `o` to `Hw.cycle` on
   `M`. `generalize hM : e = M` replaces expression `e` with a fresh variable `M` and records the
   equation as `hM`.
3. `hm` equates the model read (`Computer.data` on `m`) with the circuit read. The proof splits
   the address into the three ranges of the memory map: data memory, port registers, and all
   other addresses. This split keeps the ranges explicit for the reader. Calling `simp` then
   `rfl` also closes the goal, but `rfl` must then unify the `Decidable` instances of the tests.
4. `rw` unfolds `Computer.cycle` and rewrites it in terms of `o`. `cases` splits on `dataWe`
   because `Option.bind` reduces only on a known `Bool`. `simp` then normalizes both sides with
   the component `eval` lemmas, and `hs` supplies the stack memory read address. Only the port
   registers stay open.
5. The port registers form a function of index `i`. `funext` and `match` create one goal for each
   of the four registers. If `dataWe` is 0, the model write is `none`, and `put.eq_2` keeps the
   existing register values. If `dataWe` is 1, `put_ite` rewrites the model write as an `if`. In
   the circuit, the test `0 ^^^ a = 0` simplifies to `a = 0`, so `eq_comm` flips the model
   condition `0 = a` to match. -/
theorem eval_computer (r : RegsB Bool) (io : BitVec 2 → Bus Bool 16) (x ir c m : Bus Bool 16) :
    (computer r io x ir c m).eval.toOut = Computer.cycle r.toRegs (fun i => (io i).toBitVec)
      x.toBitVec ir.toBitVec c.toBitVec m.toBitVec := by
  -- Step 1. Distribute `eval` over the `do` block and rewrite both `range` tests as `Nat` bounds.
  simp only [computer, Circuit.eval_bind, eval_range]
  -- Step 2. Name the multiplexed data input `M` so that `hm` can equate it to `Computer.data`
  -- without re-evaluating it.
  generalize hM : (Bus.mux2 _ m _).eval = M
  -- Name the adder output `S` and prove `S = sp - 1` as hypothesis `hs` for `eval_cpu`.
  generalize hS : (adder r.sp _ _).eval.snd = S
  have hs : S.toBitVec = r.sp.toBitVec - 1 := by simp [← hS, BitVec.sub_eq_add_neg]
  -- Apply `eval_cpu` and abstract the CPU output as `o` so that step 4 unfolds `o` only once.
  have hcpu := eval_cpu r S ir c M hs
  generalize (cpu r S ir c M).eval = o at hcpu ⊢
  -- Step 3. One goal for each branch of `data`.
  have hm : Computer.data (fun _ => m.toBitVec) (fun i => (io i).toBitVec) r.toRegs.t =
      M.toBitVec := by
    -- Restore the multiplexer expression for `M` and unfold `Computer.data` for the three ranges.
    simp only [← hM, RegsB.toRegs, Computer.data]
    by_cases h1 : r.t.toBitVec.toNat < 1024
    -- Data memory: both sides evaluate to `m`.
    · simp [h1]
    · by_cases h2 : 1024 ≤ r.t.toBitVec.toNat ∧ r.t.toBitVec.toNat < 1028
      -- Port register: both sides read the port register that bits 1 and 0 of `t` select.
      · simp [h1, h2]
      -- Every other address: both sides evaluate to 0.
      · simp [h1, h2]
  -- Step 4. Unfold `Computer.cycle`. Substitute the data read (`hm`) and the CPU output (`hcpu`).
  rw [Computer.cycle, hm, ← hcpu]
  -- Split on `o.dataWe` to reduce `Option.bind`. After `simp`, only the port registers stay open.
  cases hw : o.dataWe <;> simp [hw, hs, Computer.OutB.toOut, PortB.toPort, OutB.toOut,
    RegsB.toRegs]
  -- Step 5. Compare the `io` functions at `i`. Split `i` into `0 | 1 | 2 | 3`, as in `computer`.
  -- No data write: `put none` leaves the port registers unchanged.
  case false =>
    funext i
    match i with | 0 | 1 | 2 | 3 => simp [put.eq_2]
  -- Data write: `put_ite` rewrites the write as an `if`. `@eq_comm` turns the model condition
  -- `0 = a` into `a = 0`, which is the `simp` form of the circuit test `0 ^^^ a = 0`. For port 3,
  -- `o.dataWe = true` implies `r.phase = true` by `hcpu`. As a result, both sides load `x`.
  case true =>
    funext i
    match i with
    | 0 | 1 | 2 => simp [Computer.put_ite, @eq_comm _ 0#2]
    | 3 =>
      cases hp : r.phase
      · simp [hw, hp, Hw.cycle, OutB.toOut, RegsB.toRegs] at hcpu
      · simp

/-! ## The computer runs the ISA -/

/-- The value-level wrapper `Computer.fn` equals `Computer.cycle`. `dsimp only` unfolds
`Computer.fn` and its local helper `bus`. `eval_computer` rewrites the circuit to the model on
the bus values. Each constant bus `(Bus.const w).eval` evaluates to `w` (`Bus.eval_const`), and
the same holds for the port registers. Then `simp` closes the goal. -/
theorem Computer.fn_eq : Computer.fn = Computer.cycle := by
  funext r io x ir c m
  -- Unfold `Computer.fn` and its local function `bus` so that `eval_computer` matches the goal.
  dsimp only [Computer.fn]
  -- Replace the circuit evaluation with the word-level model `Computer.cycle`.
  rw [eval_computer]
  -- Simplify `(Bus.const w).eval.toBitVec` to `w` on every input bus.
  simp [RegsB.toRegs]

/-- From the start of a fetch cycle (`hp`), `2 * k` clock edges of the gate-level computer
execute `k` instructions of the port-equipped ISA. This holds when the stack precondition `hok`
holds before each instruction. The stream `x` supplies input word `x i` at edge `i`. Instruction
`i` receives the word from its second edge, `x (2 * i + 1)`.

`Computer.fn_eq` replaces the circuit with the model `Computer.cycle`. The proof then proceeds
by induction on `k`, generalized over the state `s` and the input stream `x`:

* `k = 0`: no edges and no instructions run. Both sides equal `s.abs`.
* `k + 1`: `Computer.tick_tick` gives the first instruction from the first two edges (`hstep`)
  and restores the fetch phase (`hphase`). `rw` rewrites `2 * (k + 1)` as `2 * k + 2` and
  unfolds the two edges and the first ISA step. `← hstep` replaces the next ISA state with the
  computer state after two edges. Applying `ih` to this state and the shifted stream closes the
  goal. Here `2 * (i + 1) + 1` and `2 * i + 1 + 2` are definitionally equal. -/
theorem run_computer (rom : BitVec 11 → Word) (x : Nat → Word) (s : Computer.State) (k : Nat)
    (hp : s.regs.phase = false)
    (hok : ∀ j, j < k → StackOk 255 (Computer.program rom) Ports.dataWords
      (Ports.run (Computer.program rom) (fun i => x (2 * i + 1)) s.abs j)) :
    (Computer.run Computer.fn rom x s (2 * k)).abs =
      Ports.run (Computer.program rom) (fun i => x (2 * i + 1)) s.abs k := by
  -- Replace the gate-level circuit `Computer.fn` with the word-level model `Computer.cycle`.
  rw [Computer.fn_eq]
  -- Generalize `s` and `x` because each step advances the state and shifts `x` by two edges.
  induction k generalizing s x with
  | zero => rfl
  | succ k ih =>
    -- `obtain` destructures the conjunction from `tick_tick` and names both parts.
    obtain ⟨hstep, hphase⟩ := Computer.tick_tick rom (x 0) (x 1) s hp (hok 0 (by omega))
    -- Unfold two edges on the left and one ISA step on the right. Then `← hstep` replaces the
    -- next ISA state with the computer state.
    rw [Nat.mul_succ, Computer.run, Computer.run, Ports.run, ← hstep]
    -- Apply `ih` from the new fetch state (`hphase`). Only the `StackOk` goal for the
    -- remaining `k` steps stays open.
    apply ih _ _ hphase
    -- After the two edges, the precondition for instruction `j` is `hok` at `j + 1`.
    intro j hj
    -- `rw [hstep]` replaces the computer state after two edges with the ISA state after one step.
    -- Then `hok (j + 1)` matches the goal by the definition of `Ports.run`. Without `rw`, Lean
    -- tries to reduce the two edges and times out.
    rw [hstep]
    exact hok (j + 1) (by omega)

/-- From the start of a fetch cycle (`hp`), each odd clock edge preserves the four port registers
from the preceding even edge. As a result, the output pins hold their values across both cycles
of each instruction and cannot glitch on a fetch edge. `Compiler.compile_computer` uses this
theorem to relate the hardware output pins at every clock edge to the source port writes.

`Computer.fn_eq` replaces the circuit with the model `Computer.cycle`. The proof then proceeds
by induction on `k`, generalized over the state `s` and the input stream `x`:

* `k = 0`: edge 1 is a single fetch edge from `s`, which preserves `s.io` (`Computer.tick_fetch`).
* `k + 1`: two clock edges flip `phase` twice (`Computer.tick_phase`) and return to a fetch
  cycle. Applying `ih` to the state after those two edges closes the goal. -/
theorem run_io_odd (rom : BitVec 11 → Word) (x : Nat → Word) (s : Computer.State) (k : Nat)
    (hp : s.regs.phase = false) :
    (Computer.run Computer.fn rom x s (2 * k + 1)).io =
      (Computer.run Computer.fn rom x s (2 * k)).io := by
  -- Replace the gate-level circuit `Computer.fn` with the word-level model `Computer.cycle`.
  rw [Computer.fn_eq]
  -- Generalize `s` and `x` because each step advances the state and shifts `x` by two edges.
  induction k generalizing s x with
  -- Edge 1 is a single fetch edge from `s`. By `tick_fetch`, it preserves all four port registers.
  | zero => exact Computer.tick_fetch rom (x 0) s hp
  | succ k ih =>
    -- Advance both sides by two clock edges. Flipping `phase` twice (`tick_phase`) returns to a
    -- fetch cycle.
    exact ih (fun i => x (i + 2))
      (Computer.tick Computer.cycle rom (x 1) (Computer.tick Computer.cycle rom (x 0) s))
      (by rw [Computer.tick_phase, Computer.tick_phase, hp]; rfl)

end Hw
