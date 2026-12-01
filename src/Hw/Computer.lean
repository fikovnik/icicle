import Hw.Cpu

/-!
# The computer circuit

The computer as a combinational circuit of NAND gates for one cycle: the circuit `cpu`, the logic
for the sizes of the memories, and the four port registers. This file proves that the circuit
computes the model `Computer.cycle` (`eval_computer`), and that the computer with the circuit runs
the ISA (`run_computer`).

The logic for the sizes and the ports has four parts:

* `range` tests if a data address is in the data memory (below 1024) or in the ports (1024 to
  1027). It uses three zero tests of bits of the address.
* The CPU reads the data word, the port register that bits 1 and 0 of `t` select, or 0: two
  multiplexers after a `select` over the port registers.
* A data write goes to the data memory only at an address below 1024: an AND gate of the write
  enable and the test of the address. A data write goes to the port register `i` only at the
  address `1024 + i`. In the execute cycle, the input register 3 loads the input word `x`.
* An adder computes `sp - 1`: the read address of the stack memory, and the input `spDown` of the
  CPU.

The read address of the ROM is bits 10 to 0 of `pc`: only wires, no gates.

The proof has three steps:

* `eval_computer`: the circuit computes `Computer.cycle`. The proof uses `eval_cpu` for the CPU,
  and `eval_range` for the two tests of an address.
* `Computer.fn_eq`: thus the circuit as a function on values, `Computer.fn`, is `Computer.cycle`.
* `run_computer`: `2 * k` clock edges of the computer with the circuit execute `k` instructions
  of `Ports.run`. The proof is an induction on `k`. Each induction step uses
  `Computer.tick_tick`.
-/

namespace Hw
open Isa

/-- `Port` with wires in place of values. The write is a write enable, an address, and a word,
because a circuit cannot inspect the value of a wire to choose `some` or `none`. `PortB.toPort`
maps one form to the other. -/
structure PortB (V : Type) (a : Nat) where
  read : Bus V a
  we : V
  addr : Bus V a
  word : Bus V 16

/-- The values of the port signals. The port does a write only if its write enable is 1. -/
def PortB.toPort {a : Nat} (p : PortB Bool a) : Port a :=
  ⟨p.read.toBitVec, if p.we then some (p.addr.toBitVec, p.word.toBitVec) else none⟩

namespace Computer

/-- `Computer.Out` with wires in place of values: the result of the circuit `computer`. -/
structure OutB (V : Type) where
  next : RegsB V
  rom : Bus V 11
  stk : PortB V 8
  ram : PortB V 10
  io : BitVec 2 → Bus V 16

/-- The result of the circuit in the form of the model. `eval_computer` compares it with
`Computer.cycle`. -/
def OutB.toOut (o : OutB Bool) : Out :=
  ⟨o.next.toRegs, o.rom.toBitVec, o.stk.toPort, o.ram.toPort, fun i => (o.io i).toBitVec⟩

end Computer

variable {V : Type}

/-- The two ranges of a data address `a`, as two wires: the data memory (`a < 1024`, bits 15 to 10
are 0) and the ports (`1024 ≤ a < 1028`, bits 15 to 11 are 0, bits 15 to 10 are not 0, and bits 9
to 2 are 0). -/
def range (a : Bus V 16) : Circuit V (V × V) := do
  let ram ← Bus.isZero (Bus.drop 10 a)
  return (ram, ← and2 (← Bus.isZero (Bus.drop 11 a))
    (← and2 (← inv ram) (← Bus.isZero (Bus.drop 2 (Bus.take 10 a)))))

/-- The computer circuit for one cycle: the CPU, the logic for the sizes of the memories, and the
four port registers `io`. `ir`, `c`, and `m` are the read data of the three memories, and `x` is
the word of the input pins. The stack memory writes `n` at the address `sp`, and it reads at the
address `sp - 1`. The CPU also gets `sp - 1` from the same adder. The data memory reads at bits 9
to 0 of `t`.

The CPU reads the data memory, the port register that bits 1 and 0 of `t` select (a `select`),
or 0. A data write goes to the data memory, or to the port register `i` if bits 1 and 0 of the
address are `i` (a zero test of a bitwise XOR). In the execute cycle, the input register 3 loads
`x` after the write. -/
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
  -- Port 3 is the input register. A fetch cycle does no data write (`dataWe = 0`), and an execute
  -- cycle loads `x`.
  let p3 ← Bus.mux2 r.phase x (io 3)
  return {
    next := o.next
    rom := Bus.take 11 r.pc
    stk := ⟨spDown, o.stackWe, r.sp, r.n⟩
    ram := ⟨Bus.take 10 r.t, ← and2 o.dataWe ramA, Bus.take 10 o.dataAddr, o.dataWord⟩
    io := fun | 0 => p0 | 1 => p1 | 2 => p2 | 3 => p3 }

/-- The circuit as a function on values. `Computer.tick Computer.fn` is the gate-level computer.
`bus w` is the evaluation of the circuit `Bus.const w`: the bus with the bits of `w` as its
wires. -/
def Computer.fn (r : Regs) (io : BitVec 2 → Word) (x ir c m : Word) : Computer.Out :=
  let bus {n : Nat} (w : BitVec n) : Bus Bool n := (Bus.const w).eval
  (computer ⟨bus r.pc, bus r.t, bus r.n, bus r.sp, r.phase⟩ (fun i => bus (io i)) (bus x) (bus ir)
    (bus c) (bus m)).eval.toOut

/-! ## The circuit computes the model -/

/-- The `eval` lemma of `range`: the two wires are the two tests on the `Nat` value of `a`.
`refine Prod.ext ?_ ?_` applies `Prod.ext`, and each `?_` becomes a new goal: one goal for each
wire. `Bool.eq_iff_iff` turns each goal into an equivalence of two propositions. `simp` rewrites
each zero test as a fact about the `Nat` value of `a`, for example `a / 2 ^ 10 % 2 ^ 6 = 0`. Then
`omega` proves that the two sides are equivalent. -/
theorem eval_range (a : Bus Bool 16) : (range a).eval = (decide (a.toBitVec.toNat < 1024),
    decide (1024 ≤ a.toBitVec.toNat ∧ a.toBitVec.toNat < 1028)) := by
  -- Split the pair into two `Bool` goals and turn each into a `Prop` equivalence for `omega`.
  refine Prod.ext ?_ ?_ <;> rw [Bool.eq_iff_iff] <;>
    -- Rewrite the zero tests of the bit slices as `Nat` division facts (`a / 2 ^ k % 2 ^ m = 0`).
    -- Then `omega` closes both goals.
    simp [range, BitVec.toNat_eq, Nat.shiftRight_eq_div_pow] <;> omega

/-- The circuit computes the model `Computer.cycle`. `OutB.toOut` gives the result of the circuit
as values, in the form of the model.

The proof has five steps:

1. `simp only` distributes `eval` over the `do` block. `eval_range` gives the two tests of each
   address.
2. `M` is the data word after the limit tests, and `S` is the sum of the adder. `hs` states that
   `S` is `sp - 1`: `BitVec.sub_eq_add_neg` rewrites `sp - 1` as `sp + -1`, the sum of the adder.
   `o` is the output of the CPU. `eval_cpu` with `hs` gives `hcpu`: the values of `o` are
   `Hw.cycle` on `M`. `generalize hM : e = M` replaces the expression `e` with the new variable
   `M`, and `hM` records the equation.
3. `hm`: the read of the model, `Computer.data` with the read word `m`, is the read of the
   circuit. The proof splits the address into the three ranges of the memory map: the data
   memory, a port register, and each other address. The split makes the ranges explicit for the
   reader. `simp` and then `rfl` also close the goal, but then `rfl` must prove that the
   `Decidable` instances of the tests are equal.
4. `rw` unfolds `Computer.cycle` and rewrites it in terms of `o`. `cases` gives one goal for each
   value of `dataWe`, because `Option.bind` in the model reduces only on a known value. Then
   `simp` normalizes the two sides with the `eval` lemmas of the parts. `hs` gives the read
   address of the stack memory. Only the port registers stay open.
5. The port registers are a function of the index `i`. `funext` and `match` give one goal for each
   of the four registers. If `dataWe` is 0, the write of the model is `none`, and `put.eq_2` keeps
   the words. If `dataWe` is 1, `put_ite` rewrites the write of the model as an `if`. In the
   circuit, the test `0 ^^^ a = 0` simplifies to `a = 0`, thus `eq_comm` turns `0 = a` of the
   model into the same form. -/
theorem eval_computer (r : RegsB Bool) (io : BitVec 2 → Bus Bool 16) (x ir c m : Bus Bool 16) :
    (computer r io x ir c m).eval.toOut = Computer.cycle r.toRegs (fun i => (io i).toBitVec)
      x.toBitVec ir.toBitVec c.toBitVec m.toBitVec := by
  -- Step 1. Distribute `eval` over the `do` block, and rewrite both `range` tests as `Nat` bounds.
  simp only [computer, Circuit.eval_bind, eval_range]
  -- Step 2. Name the multiplexed data input `M`, thus `hm` can equate it to `Computer.data` with no
  -- second evaluation.
  generalize hM : (Bus.mux2 _ m _).eval = M
  -- Name the adder output `S`, and prove `S = sp - 1` as the hypothesis `hs` of `eval_cpu`.
  generalize hS : (adder r.sp _ _).eval.snd = S
  have hs : S.toBitVec = r.sp.toBitVec - 1 := by simp [← hS, BitVec.sub_eq_add_neg]
  -- Apply `eval_cpu`, and abstract the CPU output as `o`, thus step 4 unfolds `o` only once.
  have hcpu := eval_cpu r S ir c M hs
  generalize (cpu r S ir c M).eval = o at hcpu ⊢
  -- Step 3. One goal for each branch of `data`.
  have hm : Computer.data (fun _ => m.toBitVec) (fun i => (io i).toBitVec) r.toRegs.t =
      M.toBitVec := by
    -- Restore the multiplexer circuit of `M`, and unfold `Computer.data` for the three ranges.
    simp only [← hM, RegsB.toRegs, Computer.data]
    by_cases h1 : r.t.toBitVec.toNat < 1024
    -- The data memory: the two sides are `m`.
    · simp [h1]
    · by_cases h2 : 1024 ≤ r.t.toBitVec.toNat ∧ r.t.toBitVec.toNat < 1028
      -- A port register: the two sides are the port register of bits 1 and 0 of `t`.
      · simp [h1, h2]
      -- Each other address: the two sides are 0.
      · simp [h1, h2]
  -- Step 4. Unfold `Computer.cycle`. Substitute the data read (`hm`) and the CPU output (`hcpu`).
  rw [Computer.cycle, hm, ← hcpu]
  -- Split on `o.dataWe` to reduce `Option.bind`. After `simp`, only the port registers stay open.
  cases hw : o.dataWe <;> simp [hw, hs, Computer.OutB.toOut, PortB.toPort, OutB.toOut,
    RegsB.toRegs]
  -- Step 5. Compare the `io` functions at `i`. Split `i` into `0 | 1 | 2 | 3`, as in `computer`.
  -- No data write: `put none` keeps the words of the port registers.
  case false =>
    funext i
    match i with | 0 | 1 | 2 | 3 => simp [put.eq_2]
  -- A data write: `put_ite` rewrites the write as an `if`. `@eq_comm` turns `0 = a` of the model
  -- into `a = 0`, the `simp` form of the circuit test `0 ^^^ a = 0`.
  -- For port 3, `o.dataWe = true` implies `r.phase = true` by `hcpu`, thus both sides load `x`.
  case true =>
    funext i
    match i with
    | 0 | 1 | 2 => simp [Computer.put_ite, @eq_comm _ 0#2]
    | 3 =>
      cases hp : r.phase
      · simp [hw, hp, Hw.cycle, OutB.toOut, RegsB.toRegs] at hcpu
      · simp

/-! ## The computer runs the ISA -/

/-- The circuit as a function on values is the model `Computer.cycle`. `dsimp only` unfolds
`Computer.fn` and the local function `bus`. `eval_computer` gives the model on the values of the
buses. The value of each bus `(Bus.const w).eval` is `w` (`Bus.eval_const`), also for the port
registers. Thus `simp` closes the goal. -/
theorem Computer.fn_eq : Computer.fn = Computer.cycle := by
  funext r io x ir c m
  -- Unfold `Computer.fn` and its local function `bus`, thus `eval_computer` matches the goal.
  dsimp only [Computer.fn]
  -- Replace the circuit evaluation with the word-level model `Computer.cycle`.
  rw [eval_computer]
  -- Simplify `(Bus.const w).eval.toBitVec` to `w` on every input bus.
  simp [RegsB.toRegs]

/-- From the start of a fetch cycle (`hp`), `2 * k` clock edges of the computer with the circuit
and the pin stream `x` execute `k` instructions of the ISA with ports, if the stack premise
holds before each instruction (`hok`). `x i` is the word of the input pins at the edge `i`. The
instruction `i` gets the word of its second edge, `x (2 * i + 1)`.

`Computer.fn_eq` replaces the circuit with the model `Computer.cycle`. Then the proof is an
induction on `k`, generalized over the state `s` and the stream `x`:

* `k = 0`: no edge and no instruction. The two sides are `s.abs`.
* `k + 1`: `Computer.tick_tick` gives the first instruction from the first two edges (`hstep`), and
  the next fetch cycle (`hphase`). `rw` rewrites `2 * (k + 1)` as `2 * k + 2`, and it unfolds the
  two edges and the first ISA step. `← hstep` replaces the ISA state after this step with the
  computer after the two edges. Then `ih` for this computer and the stream without its first two
  words closes the goal. `2 * (i + 1) + 1` and `2 * i + 1 + 2` are definitionally equal. -/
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
    -- `obtain` destructures the `∧` of `tick_tick` and names each part.
    obtain ⟨hstep, hphase⟩ := Computer.tick_tick rom (x 0) (x 1) s hp (hok 0 (by omega))
    -- Unfold two edges on the left and one ISA step on the right. Then `← hstep` replaces the
    -- next ISA state with the computer state.
    rw [Nat.mul_succ, Computer.run, Computer.run, Ports.run, ← hstep]
    -- Apply `ih` from the new fetch state (`hphase`). Only the `StackOk` goal for the last `k`
    -- steps stays open.
    apply ih _ _ hphase
    -- After the two edges, the precondition for the instruction `j` is `hok` for `j + 1`.
    intro j hj
    -- `rw [hstep]` replaces the computer after the two edges with the ISA state after one step.
    -- Then `hok (j + 1)` matches the goal by the definition of `Ports.run`. Without `rw`, Lean
    -- tries to reduce the two edges, and it times out.
    rw [hstep]
    exact hok (j + 1) (by omega)

/-- From the start of a fetch cycle (`hp`), each odd clock edge keeps the four port registers
from the even edge before it. Thus the output pins hold their values for the two cycles of each
instruction, and they cannot glitch on a fetch edge. `Compiler.compile_computer` uses this
theorem to relate the hardware output pins at each clock edge to the port writes of the source.

`Computer.fn_eq` replaces the circuit with the model `Computer.cycle`. Then the proof is an
induction on `k`, generalized over the state `s` and the stream `x`:

* `k = 0`: edge 1 is a single fetch edge from `s`, which keeps `s.io` (`Computer.tick_fetch`).
* `k + 1`: two clock edges flip `phase` two times (`Computer.tick_phase`) and return to a fetch
  cycle. Then `ih` on the state after the two edges closes the goal. -/
theorem run_io_odd (rom : BitVec 11 → Word) (x : Nat → Word) (s : Computer.State) (k : Nat)
    (hp : s.regs.phase = false) :
    (Computer.run Computer.fn rom x s (2 * k + 1)).io =
      (Computer.run Computer.fn rom x s (2 * k)).io := by
  -- Replace the gate-level circuit `Computer.fn` with the word-level model `Computer.cycle`.
  rw [Computer.fn_eq]
  -- Generalize `s` and `x` because each step advances the state and shifts `x` by two edges.
  induction k generalizing s x with
  -- Edge 1 is a single fetch edge from `s`, thus `tick_fetch` shows that it keeps all four port
  -- registers.
  | zero => exact Computer.tick_fetch rom (x 0) s hp
  | succ k ih =>
    -- Advance the two sides by two clock edges. Two flips of `phase` (`tick_phase`) return to a
    -- fetch cycle.
    exact ih (fun i => x (i + 2))
      (Computer.tick Computer.cycle rom (x 1) (Computer.tick Computer.cycle rom (x 0) s))
      (by rw [Computer.tick_phase, Computer.tick_phase, hp]; rfl)

end Hw
