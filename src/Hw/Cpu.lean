import Hw.Cycle
import Hw.Alu

/-!
# The CPU circuit

This file builds a single-cycle combinational NAND-gate circuit for the CPU and proves that
`cpu` computes the cycle model `Hw.cycle` (`eval_cpu`).

The circuit has two parts:

* The datapath computes the next-register candidates: `pc + 1`, `pc + o`, `sp + 1`, the ALU
  result, and the instruction fields. The candidate `sp - 1` arrives as an input. For each
  register, a `select` multiplexer picks one candidate.
* The decoder drives the select wires, and `Sel.ofInstr` defines the control signals for each
  instruction. Each decoder consists of two `select` trees with constant leaves that Lean
  computes from `decode` and `Sel.ofInstr`. As a result, instruction encodings live only in
  `decode`, and any encoding change in `decode` updates the decoder automatically.

The constant-leaf trees contain many NAND gates. Each decoder uses 30 bus multiplexers, and the
four decoders account for 1020 of the 3258 NAND gates. `yosys` removes these gates by constant
propagation. On the FPGA, the four decoders take only 21 `SB_LUT4` lookup tables (23 logic cells
after routing).

The proof has three steps:

* `sel_kind`: if bits 15 to 12 (the kind) of a word are nonzero, its control signals depend only
  on that kind.
* `eval_decoder`: the decoder outputs the control signals for `decode ir` across all 65536
  instruction words.
* `eval_cpu`: one case for each branch of `decode` and `Instr.ofOp`. In each case, `simp`
  normalizes both sides with the component `eval` lemmas.
-/

namespace Hw
open Isa

/-! ## The control signals -/

/-- Control signals for one instruction: the multiplexer source index for each part of the
datapath. Default values match `nop`.

| code | `t`           | `pc`                               | `stk`    | `dw`               |
| ---- | ------------- | ---------------------------------- | -------- | ------------------ |
| 0    | `t`           | `pc + 1`                           | `keep`   | no write           |
| 1    | `n`           | `pc + o`                           | `grow`   | write at the field |
| 2    | `m`           | `pc + o` if `t = 0`, else `pc + 1` | `shrink` |                    |
| 3    | the ALU       | the field                          |          | write at `n`       |
| 4    | `k` of `push` | `n`                                |          |                    |
| 5    | `pc + 1`      |                                    |          |                    |

Bit 0 of `stk` is the write enable for stack memory. Bit 0 of `dw` is the write enable for data
memory, and bit 1 of `dw` selects address `n`. -/
structure Sel where
  t : BitVec 3 := 0
  pc : BitVec 3 := 0
  stk : BitVec 2 := 0
  dw : BitVec 2 := 0

/-- Control signals for each instruction. Each match arm overrides only the signals that differ
from `nop`. The arms follow the same order as `cycle`, and the table ignores instruction fields. -/
def Sel.ofInstr : Instr → Sel
  | .push _ => { t := 4, stk := 1 }
  | .call _ => { t := 5, pc := 3, stk := 1 }
  | .dup    => { stk := 1 }
  | .dup2nd => { t := 1, stk := 1 }
  | .nop    => {}
  | .jmp _  => { pc := 1 }
  | .lw     => { t := 2 }
  | .alu op => { t := 3, stk := if op.unary then 0 else 2 }
  | .drop   => { t := 1, stk := 2 }
  | .jz _   => { t := 1, pc := 2, stk := 2 }
  | .ret    => { pc := 4, stk := 2 }
  | .swa _  => { t := 1, stk := 2, dw := 1 }
  | .sw     => { t := 1, stk := 2, dw := 3 }

/-! ## Facts about `decode` -/

/-- Bit 3 of the kind field of `w` equals bit 15 of `w`. `simp` rewrites both `msb` calls as bit
lookups into `w`, and both index the same bit. -/
theorem msb_kind (w : Word) : (w.extractLsb' 12 4).msb = w.msb := by
  simp [BitVec.msb_eq_getLsbD_last]

/-- If the kind `k` of word `w` is nonzero, `decode w` produces the same control signals as
`decode (k ++ 0#12)`. As a result, the control signals depend only on `k`.

The proof has three steps:

1. `hm` proves that both words share bit 15. `BitVec.msb_append` expresses bit 15 of `k ++ 0#12`
   as bit 3 of `k`, and `msb_kind` equates that bit with bit 15 of `w`. `BitVec.msb_append`
   produces an `if` that tests whether the width of `k` is 0. Because the width is 4, `rfl`
   reduces that `if`.
2. `rw` unfolds `decode` on both sides. With `hm` and `BitVec.extractLsb'_append_eq_left`, both
   sides run the same branch tests and differ only in their operand fields.
3. The first `split` branches on the `if`, and the second `split` branches on the `match`. In
   each nonzero case, both sides decode to the same instruction with different fields. Because
   `Sel.ofInstr` ignores those fields, `rfl` closes the goal. The kind-0 arm contradicts `hk`,
   and `simp_all` closes it. `first | rfl | simp_all` tries `rfl` first. When `rfl` fails,
   `simp_all` simplifies the goal and hypotheses together to find the contradiction between `hk`
   and kind 0. -/
theorem sel_kind (w : Word) (hk : w.extractLsb' 12 4 ≠ 0) :
    Sel.ofInstr (decode w) = .ofInstr (decode (w.extractLsb' 12 4 ++ 0#12)) := by
  -- Show that both words have the same bit 15 (`msb`). Then `decode` takes the same `push` branch.
  have hm : (w.extractLsb' 12 4 ++ 0#12).msb = w.msb := by
    rw [BitVec.msb_append, msb_kind]; rfl
  -- Unfold `decode` on both sides. `hm` aligns the `msb` tests, and `extractLsb'_append_eq_left`
  -- aligns the kind slices.
  rw [decode, decode, hm, BitVec.extractLsb'_append_eq_left]
  split
  -- Bit 15 is 1: both sides are `push`, and `Sel.ofInstr` ignores the field.
  · rfl
  -- Bit 15 is 0: split on the kind. For a nonzero kind, both sides match except for the ignored
  -- field. Kind 0 contradicts `hk`.
  · split <;> first | rfl | simp_all

/-! ## The decoder -/

variable {V : Type}

/-- Decoder for one column `f` of `Sel.ofInstr` (for example, `Sel.t`). It mirrors the structure
of `decode`. Table `op` has one row per operation `o` (bits 3 to 0) and holds column `f` of
`Instr.ofOp o`. The outer table has one row per kind `k` (bits 15 to 12). Row 0 takes the output
of `op`, and each nonzero row `k` holds column `f` for `k ++ 0#12`. Each leaf is a constant bus
whose value Lean computes from `decode` and `Sel.ofInstr`. -/
def decoder {m : Nat} (f : Sel → BitVec m) (ir : Bus V 16) : Circuit V (Bus V m) := do
  let op ← select (Bus.take 4 ir) fun o => Bus.const (f (.ofInstr (Instr.ofOp o)))
  select (Bus.drop 12 ir) fun k =>
    if k = 0 then pure op else Bus.const (f (.ofInstr (decode (k ++ 0#12))))

/-- For every instruction word `ir`, the decoder outputs column `f` of the control signals for
`decode ir`.

`eval_select` selects the row for kind `k` of `ir`. Then `split` separates the two branches of
the `if` in that row:

* `k = 0`: bit 15 of `ir` equals bit 3 of `k` (`msb_kind`), so it is 0. `decode ir` then applies
  `Instr.ofOp` to bits 3 to 0. `eval_select` picks the corresponding row in `op`, and `simp`
  normalizes both sides.
* `k ≠ 0`: row `k` holds column `f` for `k ++ 0#12`, and `sel_kind` proves that `ir` has the
  same control signals.

`split` names the two cases `isTrue` and `isFalse`, and `h` holds the branch condition. -/
theorem eval_decoder {m : Nat} (f : Sel → BitVec m) (ir : Bus Bool 16) :
    (decoder f ir).eval.toBitVec = f (.ofInstr (decode ir.toBitVec)) := by
  -- Evaluate the outer `select` on bits 15 to 12 to expose the `k = 0` branch test.
  simp only [decoder, Circuit.eval_bind, eval_select, Bus.toBitVec_drop]
  -- Separate the operation-table branch (`k = 0`) from the constant-kind branches (`k ≠ 0`).
  split
  -- `k = 0`: `msb_kind` shows that bit 15 is 0, so `decode` uses `Instr.ofOp`, which matches the
  -- inner `select`.
  case isTrue h => simp [decode, h, ← msb_kind]
  -- `k ≠ 0`: `eval_const` evaluates the constant leaf for `k ++ 0#12`, and `sel_kind` equates it
  -- with the control signals of `decode ir`.
  case isFalse h => rw [Bus.eval_const, sel_kind _ h]

/-! ## The CPU -/

/-- Wire-level counterpart of `Regs`: a bus for each `BitVec` field and a wire for the `Bool`
field. While `Regs` holds concrete values in the model, a circuit is polymorphic in the wire type
`V` and takes `RegsB V` as input. The `B` suffix stands for bus. -/
structure RegsB (V : Type) where
  pc : Bus V 12
  t : Bus V 16
  n : Bus V 16
  sp : Bus V 8
  phase : V

/-- Wire-level outputs for one cycle: the next registers, the write enable for stack memory, and
the write port for data memory. The write port carries a write enable, an address, and a word.
In `Out`, the write port is an `Option`, and `OutB.toOut` converts one form to the other. -/
structure OutB (V : Type) where
  next : RegsB V
  stackWe : V
  dataWe : V
  dataAddr : Bus V 16
  dataWord : Bus V 16

/-- Converts wire-level registers to model values. -/
def RegsB.toRegs (r : RegsB Bool) : Regs :=
  ⟨r.pc.toBitVec, r.t.toBitVec, r.n.toBitVec, r.sp.toBitVec, r.phase⟩

/-- Converts circuit outputs from wires to model values. The write port produces a data write
only when its write enable is 1. When the write enable is 0, the address and data word have no
effect. -/
def OutB.toOut (o : OutB Bool) : Out :=
  ⟨o.next.toRegs, o.stackWe,
    if o.dataWe then some (o.dataAddr.toBitVec, o.dataWord.toBitVec) else none⟩

/-- Single-cycle CPU circuit. `ir`, `c`, and `m` are the read words from the three memories.
`spDown` supplies `sp - 1` as an input because `computer` also uses `sp - 1` as the stack memory
read address. As a result, a single adder computes `sp - 1` for both circuits.

The datapath computes the next-register candidates. For each register, a `select` multiplexer
picks a candidate using select wires from the decoder for its column in `Sel.ofInstr`. Each
`select` table follows the row order of `Sel`. In the fetch cycle (`phase = 0`), the final
multiplexers keep the old registers, and both write enables are 0. Because a data write always
stores `t`, `dataWord` wires directly to `r.t` with no gates. -/
def cpu (r : RegsB V) (spDown : Bus V 8) (ir c m : Bus V 16) : Circuit V (OutB V) := do
  let zero ← const false
  let field := Bus.take 12 ir
  let (_, pc1) ← adder r.pc (← Bus.const 1) zero
  let (_, pcO) ← adder r.pc field zero
  let (_, spUp) ← adder r.sp (← Bus.const 1) zero
  let res ← alu (Bus.take 3 ir) r.n r.t
  let tz ← Bus.isZero r.t
  let t ← select (← decoder Sel.t ir) fun
    | 0 => pure r.t | 1 => pure r.n | 2 => pure m | 3 => pure res
    | 4 => pure (Bus.zeroExtend zero (Bus.take 15 ir)) | _ => pure (Bus.zeroExtend zero pc1)
  let pc ← select (← decoder Sel.pc ir) fun
    | 0 => pure pc1 | 1 => pure pcO | 2 => Bus.mux2 tz pcO pc1
    | 3 => pure field | _ => pure (Bus.take 12 r.n)
  let stk ← decoder Sel.stk ir
  let n ← select stk fun | 0 => pure r.n | 1 => pure r.t | _ => pure c
  let sp ← select stk fun | 0 => pure r.sp | 1 => pure spUp | _ => pure spDown
  let dw ← decoder Sel.dw ir
  let x := r.phase
  return {
    next := {
      pc := ← Bus.mux2 x pc r.pc, t := ← Bus.mux2 x t r.t, n := ← Bus.mux2 x n r.n
      sp := ← Bus.mux2 x sp r.sp, phase := ← inv x }
    stackWe := ← and2 x stk[0]
    dataWe := ← and2 x dw[0]
    dataAddr := ← Bus.mux2 dw[1] r.n (Bus.zeroExtend zero field)
    dataWord := r.t }

/-- The circuit computes the cycle model `Hw.cycle`. `OutB.toOut` converts the circuit outputs
from wires to model values.

The proof has two cases, one for each phase:

* Fetch cycle: `simp` normalizes both sides with the gate `eval` lemmas. Each phase multiplexer
  selects the old register.
* Execute cycle: `hd` is the equation lemma for `decode` on `ir`. The proof unfolds `Instr.ofOp`
  in `hd`, and `repeat' split at hd` splits all tests of `decode` and `Instr.ofOp` into 22
  cases. In each case, `hd` gives `decode ir` as one instruction with its fields as slices of
  `ir`. The proof then splits on `(AluOp.ofCode (ir.toBitVec.setWidth 3)).unary` so that
  `Sel.ofInstr` and `cycle` take the same branch (`keep` or `shrink`) in the `alu` cases.
  Finally, `simp` normalizes both sides with `hd`, `hu`, `hs`, `eval_decoder`, and
  `Sel.ofInstr`.

Calling `split` directly on the goal does not produce these cases. The first `split` targets the
write-port `if` in `OutB.toOut`. The second `split` targets the `match` on `decode ir` in
`cycle`, not the tests inside `decode`. Those cases introduce each field as a fresh variable
unrelated to the bits of `ir`. For this reason, the proof splits `hd` instead.

The proof prepares `hd` and the cases in four steps:

* `dsimp` unfolds `OutB.toOut` and `RegsB.toRegs`. As a result, `r.toRegs.t` becomes
  `t.toBitVec`, even inside the `Decidable` instance for the `jz` branch. This `dsimp` must run
  before the per-case `simp`. If the per-case `simp` unfolds them instead, both sides of the `jz`
  case end up with different `Decidable` instances. Then `simp` fails to close the goal.
* `simp only` unfolds `cpu` and `cycle`, and `Circuit.eval_bind` distributes `eval` over the `do`
  block.
* In `Instr.ofOp`, the ALU code is `(ir.setWidth 4).setWidth 3`, while `cpu` passes
  `ir.setWidth 3` to `alu`. The proof rewrites `(ir.toBitVec.setWidth 4).setWidth 3` to
  `ir.toBitVec.setWidth 3` in `hd` before `repeat' split at hd` replaces `ir.toBitVec.setWidth 4`
  with a 4-bit literal.
* `hs` gives the value of input `spDown` as `sp - 1`, which matches `cycle`. -/
theorem eval_cpu (r : RegsB Bool) (spDown : Bus Bool 8) (ir c m : Bus Bool 16)
    (hs : spDown.toBitVec = r.sp.toBitVec - 1) :
    (cpu r spDown ir c m).eval.toOut = cycle r.toRegs ir.toBitVec c.toBitVec m.toBitVec := by
  -- `obtain` destructures `r` and names each field. `x` names the phase wire, as in `cpu`.
  obtain ⟨pc, t, n, sp, x⟩ := r
  -- Unfold `OutB.toOut` and `RegsB.toRegs` first. Then `r.toRegs.t` becomes `t.toBitVec` before
  -- `simp` compares the `Decidable` instance of the `if` in `jz`.
  dsimp only [OutB.toOut, RegsB.toRegs]
  cases x
  -- Fetch cycle: each phase multiplexer keeps the old register, and both write enables are 0.
  · simp [cpu, cycle]
  -- Execute cycle: unfold `cpu` and `cycle` and distribute `eval` over the `do` block once before
  -- the case split.
  · simp only [cpu, cycle, Circuit.eval_bind]
    -- `hd` is the equation lemma for `decode` on `ir`. Unfold `Instr.ofOp` in `hd` to expose the
    -- operation table to `split`.
    have hd := decode.eq_1 ir.toBitVec
    unfold Instr.ofOp at hd
    -- In `Instr.ofOp`, the ALU code is `(ir.setWidth 4).setWidth 3`, but the circuit `cpu`
    -- passes `ir.setWidth 3` to `alu`. Rewrite `hd` to `ir.setWidth 3` before `split` replaces
    -- `ir.setWidth 4` with a 4-bit literal.
    rw [show (ir.toBitVec.setWidth 4).setWidth 3 = ir.toBitVec.setWidth 3 by simp] at hd
    -- Split all tests of `decode` and `Instr.ofOp` in `hd`: 22 cases.
    repeat' split at hd
    -- In each case, `hd` gives `decode ir` with its fields as slices of `ir`. The non-ALU cases
    -- close at once. The eight `alu` cases stay open, and a split on `unary` makes their `keep`
    -- and `shrink` branches agree.
    all_goals simp [hd, hs, eval_decoder, Sel.ofInstr]
    all_goals by_cases hu : (AluOp.ofCode (ir.toBitVec.setWidth 3)).unary = true <;> simp [hu, hs]

end Hw
