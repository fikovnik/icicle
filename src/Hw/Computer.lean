import Hw.Cpu

/-!
# The computer circuit

The computer as a combinational circuit of NAND gates for one cycle: the CPU of step 9, and the
logic for the sizes of the memories. This file is step 10 of `docs/plan.md`. It proves two links of
the chain of proofs: the computer part of link 7 (`eval_computer`), and link 8 (`run_computer`).

The logic for the sizes has three parts:

* The CPU reads the data word 0 if `t` is 1024 or more: a zero test of bits 15 to 10 of `t`, and
  a multiplexer.
* A data write occurs only at an address below 1024: an AND gate of the write enable and a zero
  test of bits 15 to 10 of the address.
* An adder computes the read address `sp - 1` of the stack memory.

The read address of the ROM is bits 10 to 0 of `pc`: only wires, no gates.

The proof has three steps:

* `eval_computer`: the circuit computes `Computer.cycle`. The proof uses `eval_cpu` for the CPU,
  and `high_eq_zero` for the two zero tests.
* `Computer.fn_eq`: thus the circuit as a function on values, `Computer.fn`, is `Computer.cycle`.
* `run_computer`: `2 * k` clock edges of the computer with the circuit execute `k` instructions
  of `Isa.run`. The proof is an induction on `k`. Each induction step uses link 6
  (`Computer.tick_tick`).
-/

namespace Hw
open Isa

/-- The port signals of a memory as wires. -/
structure PortB (V : Type) (a : Nat) where
  read : Bus V a
  we : V
  addr : Bus V a
  word : Bus V 16

/-- The values of the port signals. The port does a write only if its write enable is 1. -/
def PortB.toPort {a : Nat} (p : PortB Bool a) : Port a :=
  ⟨p.read.toBitVec, if p.we then some (p.addr.toBitVec, p.word.toBitVec) else none⟩

/-- A bus with the bits of `x` as its wires. -/
def Bus.ofBitVec {n : Nat} (x : BitVec n) : Bus Bool n := .ofFn n fun i => x[i]

/-- The registers as wires: a bus for each `BitVec` field, and a wire for `phase`. -/
def RegsB.ofRegs (r : Regs) : RegsB Bool :=
  ⟨.ofBitVec r.pc, .ofBitVec r.t, .ofBitVec r.n, .ofBitVec r.sp, r.phase⟩

namespace Computer

/-- The result of the computer circuit as wires. -/
structure OutB (V : Type) where
  next : RegsB V
  rom : Bus V 11
  stk : PortB V 8
  ram : PortB V 10

/-- The values of the result. -/
def OutB.toOut (o : OutB Bool) : Out := ⟨o.next.toRegs, o.rom.toBitVec, o.stk.toPort, o.ram.toPort⟩

end Computer

variable {V : Type}

/-- The computer circuit for one cycle: the CPU, and the logic for the sizes of the memories. `ir`,
`c`, and `m` are the read data of the three memories. The stack memory writes `n` at the address
`sp`, and it reads at the address `sp - 1`. The data memory reads at bits 9 to 0 of `t`. -/
def computer (r : RegsB V) (ir c m : Bus V 16) : Circuit V (Computer.OutB V) := do
  let zero ← const false
  let m ← Bus.mux2 (← Bus.isZero (Bus.drop 10 r.t)) m (← Bus.const 0)
  let o ← cpu r ir c m
  let (_, sp1) ← adder r.sp (← Bus.const (-1)) zero
  let ramWe ← and2 o.dataWe (← Bus.isZero (Bus.drop 10 o.dataAddr))
  return {
    next := o.next
    rom := Bus.take 11 r.pc
    stk := ⟨sp1, o.stackWe, r.sp, r.n⟩
    ram := ⟨Bus.take 10 r.t, ramWe, Bus.take 10 o.dataAddr, o.dataWord⟩ }

/-- The circuit as a function on values. `Computer.tick Computer.fn` is the gate-level computer. -/
def Computer.fn (r : Regs) (ir c m : Word) : Computer.Out :=
  (computer (.ofRegs r) (.ofBitVec ir) (.ofBitVec c) (.ofBitVec m)).eval.toOut

/-- The NAND gates of the computer. Lean computes the number. -/
example : (computer ⟨Bus.ofFn 12 fun _ => (), Bus.ofFn 16 fun _ => (), Bus.ofFn 16 fun _ => (),
    Bus.ofFn 8 fun _ => (), ()⟩ (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ())).gateCount = 3588 := by
  decide +kernel

/-! ## Link 7 -/

/-- Bits 15 to 10 of a word are 0 if and only if the word is less than 1024. `simp` rewrites the
two sides as facts about the `Nat` value of `x`: `x / 2 ^ 10 % 2 ^ 6 = 0` and `x < 1024`. Then
`omega` proves that the two facts are equivalent. The constant is `0#6`, because `simp` gives the
0 of the `eval` lemma of `Bus.isZero` in this form. -/
theorem high_eq_zero (x : Word) : x.extractLsb' 10 6 = 0#6 ↔ x.toNat < 1024 := by
  simp [BitVec.toNat_eq, Nat.shiftRight_eq_div_pow]
  omega

/-- Link 7, the computer part: the circuit computes the model `Computer.cycle`. `OutB.toOut` gives
the result of the circuit as values, in the form of the model.

The proof has four steps:

1. `simp only` distributes `eval` over the `do` block.
2. `M` is the data word after the limit test, and `o` is the output of the CPU. `eval_cpu` gives
   `h`: the values of `o` are `Hw.cycle` on `M`.
3. `hm`: the test of the model (`t < 1024`) is the test of the circuit (bits 15 to 10 of `t` are
   0). `simp` rewrites the test of the model into the form of the circuit. In the other
   direction, the two `if` have different `Decidable` instances, and `simp` does not close the
   goal.
4. `rw` unfolds `Computer.cycle` and rewrites it in terms of `o`. `cases` gives one goal for each
   value of `dataWe`, because `Option.bind` in the model reduces only on a known value. Then
   `simp` normalizes the two sides with the `eval` lemmas of the parts and `high_eq_zero`.
   `BitVec.sub_eq_add_neg` rewrites `sp - 1` as `sp + -1`, the sum of the adder. -/
theorem eval_computer (r : RegsB Bool) (ir c m : Bus Bool 16) :
    (computer r ir c m).eval.toOut =
      Computer.cycle r.toRegs ir.toBitVec c.toBitVec m.toBitVec := by
  simp only [computer, Circuit.eval_bind, Circuit.eval_pure]
  generalize hM : (Bus.mux2 _ m _).eval = M
  have h := eval_cpu r ir c M
  generalize (cpu r ir c M).eval = o at h ⊢
  have hm : (if r.toRegs.t.toNat < 1024 then m.toBitVec else 0) = M.toBitVec := by
    simp [← hM, RegsB.toRegs, ← high_eq_zero]
  rw [Computer.cycle, hm, ← h]
  cases hw : o.dataWe <;> simp [hw, Computer.OutB.toOut, PortB.toPort, OutB.toOut, RegsB.toRegs,
    high_eq_zero, BitVec.sub_eq_add_neg]

/-! ## Link 8 -/

/-- The value of `Bus.ofBitVec x` is `x`. The proof uses extensionality on each bit `i`, the same
as the proof of `Bus.eval_const`. -/
theorem Bus.toBitVec_ofBitVec {n : Nat} (x : BitVec n) : (Bus.ofBitVec x).toBitVec = x := by
  ext i; simp [Bus.ofBitVec]

/-- The circuit as a function on values is the model `Computer.cycle`. `eval_computer` gives the
model on the values of the buses. The value of each bus `Bus.ofBitVec x` is `x`
(`Bus.toBitVec_ofBitVec`), thus `simp` closes the goal. -/
theorem Computer.fn_eq : Computer.fn = Computer.cycle := by
  funext r ir c m
  rw [Computer.fn, eval_computer]
  simp [RegsB.ofRegs, RegsB.toRegs, Bus.toBitVec_ofBitVec]

/-- Link 8: from the start of a fetch cycle (`hp`), `2 * k` clock edges of the computer with the
circuit execute `k` instructions of the ISA, if the stack premise holds before each
instruction (`hok`).

`Computer.fn_eq` replaces the circuit with the model `Computer.cycle`. Then the proof is an
induction on `k`, generalized over the state `s`:

* `k = 0`: no edge and no instruction. The two sides are `s.abs`.
* `k + 1`: link 6 gives the first instruction from the first two edges (`h1`), and the next fetch
  cycle (`h2`). `rw` rewrites `2 * (k + 1)` as `2 * k + 2`, and it unfolds the two edges and the
  first ISA step. `← h1` replaces the ISA state after this step with the computer after the two
  edges. Then `ih` for this computer closes the goal. -/
theorem run_computer (rom : BitVec 11 → Word) (s : Computer.State) (k : Nat)
    (hp : s.regs.phase = false)
    (hok : ∀ j, j < k →
      StackOk 255 (Computer.program rom) 1024 (run (Computer.program rom) 1024 s.abs j)) :
    (Computer.run Computer.fn rom s (2 * k)).abs = run (Computer.program rom) 1024 s.abs k := by
  rw [Computer.fn_eq]
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    obtain ⟨h1, h2⟩ := Computer.tick_tick rom s hp (hok 0 (by omega))
    rw [Nat.mul_succ, Computer.run, Computer.run, Isa.run, ← h1]
    apply ih _ h2
    -- After the two edges, the precondition for the instruction `j` is `hok` for `j + 1`.
    intro j hj
    rw [h1]
    exact hok (j + 1) (by omega)

end Hw
