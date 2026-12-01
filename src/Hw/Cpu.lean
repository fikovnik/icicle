import Hw.Cycle
import Hw.Alu

/-!
# The CPU circuit

The CPU as a combinational circuit of NAND gates for one cycle. This file proves that the circuit
`cpu` computes the cycle model `Hw.cycle` (`eval_cpu`).

The circuit has two parts:

* The data path computes the candidates for the next registers: `pc + 1`, `pc + o`, `sp + 1`,
  the result of the ALU, and the fields of the instruction word. The candidate `sp - 1` is an
  input. For each register, a `select` selects one candidate.
* The decoder drives the select wires. The table `Sel.ofInstr` gives the control signals of each
  instruction. The decoder is two `select` trees with constant leaves. Lean computes the
  constants from `decode` and `Sel.ofInstr`. Thus the instruction encodings exist only in
  `decode`, and a change of an encoding in `decode` also changes the decoder.

The trees over the constant leaves have many NAND gates: each decoder has 30 bus multiplexers,
and the four decoders have 1020 of the 3258 NAND gates. But `yosys` removes these gates by
constant propagation. On the FPGA, the four decoders take only 22 logic cells (`SB_LUT4`).

The proof has three steps:

* `sel_kind`: if the kind of a word (bits 15 to 12) is not 0, the control signals of the word
  depend only on its kind.
* `eval_decoder`: the decoder outputs the control signals of `decode ir`, for each of the 65536
  words.
* `eval_cpu`: one case for each branch of `decode` and of `Instr.ofOp`. In each case, `simp`
  normalizes the two sides with the `eval` lemmas of the parts.
-/

namespace Hw
open Isa

/-! ## The control signals -/

/-- The control signals of one instruction: for each part of the data path, the index of its
source. The default values are the control signals of `nop`.

| code | `t`           | `pc`                               | `stk`    | `dw`               |
| ---- | ------------- | ---------------------------------- | -------- | ------------------ |
| 0    | `t`           | `pc + 1`                           | `keep`   | no write           |
| 1    | `n`           | `pc + o`                           | `grow`   | write at the field |
| 2    | `m`           | `pc + o` if `t = 0`, else `pc + 1` | `shrink` |                    |
| 3    | the ALU       | the field                          |          | write at `n`       |
| 4    | `k` of `push` | `n`                                |          |                    |
| 5    | `pc + 1`      |                                    |          |                    |

Bit 0 of `stk` is the write enable of the stack memory. Bit 0 of `dw` is the write enable of the
data memory, and bit 1 of `dw` selects the address `n`. -/
structure Sel where
  t : BitVec 3 := 0
  pc : BitVec 3 := 0
  stk : BitVec 2 := 0
  dw : BitVec 2 := 0

/-- The control signals of each instruction. A match arm gives only the signals that differ from
`nop`. The arms follow the order of the arms of `cycle`. The table ignores the fields. -/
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

/-- Bit 3 of the kind of a word is bit 15 of the word. `simp` rewrites each `msb` as a bit of the
word, and the two bits are the same bit. -/
theorem msb_kind (w : Word) : (w.extractLsb' 12 4).msb = w.msb := by
  simp [BitVec.msb_eq_getLsbD_last]

/-- If the kind `k` of the word `w` is not 0, then the control signals of `decode w` are the
control signals of the word `k ++ 0#12`. Thus they depend only on `k`.

The proof:

1. `hm`: the two words have the same bit 15. `BitVec.msb_append` gives bit 15 of `k ++ 0#12` as
   bit 3 of `k`, and `msb_kind` gives this bit as bit 15 of `w`. `BitVec.msb_append` gives an
   `if` that tests if the width of `k` is 0. The width is 4, and `rfl` reduces the `if`.
2. `rw` unfolds `decode` on the two sides. With `hm` and `BitVec.extractLsb'_append_eq_left`, the
   two sides have the same tests. Only their fields differ.
3. The first `split` gives one case for each branch of the `if`, and the second `split` gives one
   case for each arm of the `match`. In each case, the two sides are the same instruction with
   different fields. `Sel.ofInstr` ignores the fields, thus `rfl` closes the case. The arm of the
   kind 0 is impossible because of `hk`, and `simp_all` closes it. `first | rfl | simp_all` tries
   `rfl` first. `simp_all` simplifies the goal and the hypotheses with each other. Here it finds
   the contradiction between `hk` and the kind 0 of the case. -/
theorem sel_kind (w : Word) (hk : w.extractLsb' 12 4 ≠ 0) :
    Sel.ofInstr (decode w) = .ofInstr (decode (w.extractLsb' 12 4 ++ 0#12)) := by
  -- Show that both words have the same bit 15 (`msb`). Then `decode` takes the same `push` branch.
  have hm : (w.extractLsb' 12 4 ++ 0#12).msb = w.msb := by
    rw [BitVec.msb_append, msb_kind]; rfl
  -- Unfold `decode` on the two sides. `hm` makes the `msb` tests equal, and
  -- `extractLsb'_append_eq_left` makes the kind slices equal.
  rw [decode, decode, hm, BitVec.extractLsb'_append_eq_left]
  split
  -- Bit 15 is 1: both sides are `push`, and `Sel.ofInstr` ignores the field.
  · rfl
  -- Bit 15 is 0: split on the kind. For a nonzero kind, the two sides are equal up to the ignored
  -- field. The kind 0 contradicts `hk`.
  · split <;> first | rfl | simp_all

/-! ## The decoder -/

variable {V : Type}

/-- The decoder of one column `f` of the table `Sel.ofInstr`, for example `Sel.t`. It has the
structure of `decode`. The table `op` has one row for each operation `o` (bits 3 to 0): the column
`f` of `Instr.ofOp o`. The second table has one row for each kind `k` (bits 15 to 12). Its row 0
is the output of the table `op`. Its row `k` is the column `f` of the word `k ++ 0#12`. Each leaf
is a constant bus, and Lean computes its value from `decode` and `Sel.ofInstr`. -/
def decoder {m : Nat} (f : Sel → BitVec m) (ir : Bus V 16) : Circuit V (Bus V m) := do
  let op ← select (Bus.take 4 ir) fun o => Bus.const (f (.ofInstr (Instr.ofOp o)))
  select (Bus.drop 12 ir) fun k =>
    if k = 0 then pure op else Bus.const (f (.ofInstr (decode (k ++ 0#12))))

/-- The decoder outputs the column `f` of the control signals of `decode ir`, for each word `ir`.

`eval_select` gives the row of the kind `k` of `ir`. Then `split` gives the two branches of the
`if` in this row:

* `k = 0`: bit 15 of `ir` is bit 3 of `k` (`msb_kind`), thus it is 0, and `decode ir` is
  `Instr.ofOp` of bits 3 to 0. `eval_select` gives the row of these bits in the table `op`.
  `simp` normalizes the two sides.
* `k ≠ 0`: the row `k` is the column `f` of the word `k ++ 0#12`, and `sel_kind` gives the same
  control signals for `ir`.

`split` names the two cases `isTrue` and `isFalse`, and `h` is the condition of the case. -/
theorem eval_decoder {m : Nat} (f : Sel → BitVec m) (ir : Bus Bool 16) :
    (decoder f ir).eval.toBitVec = f (.ofInstr (decode ir.toBitVec)) := by
  -- Evaluate the outer `select` on bits 15 to 12 to expose the `k = 0` branch test.
  simp only [decoder, Circuit.eval_bind, eval_select, Bus.toBitVec_drop]
  -- Separate the operation-table branch (`k = 0`) from the constant-kind branches (`k ≠ 0`).
  split
  -- `k = 0`: `msb_kind` shows that bit 15 is 0. Thus `decode` uses `Instr.ofOp`, the same as the
  -- inner `select`.
  case isTrue h => simp [decode, h, ← msb_kind]
  -- `k ≠ 0`: `eval_const` evaluates the constant leaf for `k ++ 0#12`, and `sel_kind` equates it
  -- with the control signals of `decode ir`.
  case isFalse h => rw [Bus.eval_const, sel_kind _ h]

/-! ## The CPU -/

/-- The registers as wires: `Regs` with a bus for each `BitVec` and a wire for the `Bool`. The
model has `Regs`, which holds values. A circuit is polymorphic in the wire type `V`, thus `cpu`
gets the registers as wires. The `B` in the name is for bus. -/
structure RegsB (V : Type) where
  pc : Bus V 12
  t : Bus V 16
  n : Bus V 16
  sp : Bus V 8
  phase : V

/-- The result of one cycle as wires: the next registers, the write enable of the stack memory,
and the write port of the data memory. The write port is a write enable, an address, and a word.
In `Out`, the write port is an `Option`. `OutB.toOut` maps one form to the other. -/
structure OutB (V : Type) where
  next : RegsB V
  stackWe : V
  dataWe : V
  dataAddr : Bus V 16
  dataWord : Bus V 16

/-- The values of the registers. -/
def RegsB.toRegs (r : RegsB Bool) : Regs :=
  ⟨r.pc.toBitVec, r.t.toBitVec, r.n.toBitVec, r.sp.toBitVec, r.phase⟩

/-- The values of the result, in the form of the model. The write port gives a data write only if
its write enable is 1. If the write enable is 0, the address and the word have no effect. -/
def OutB.toOut (o : OutB Bool) : Out :=
  ⟨o.next.toRegs, o.stackWe,
    if o.dataWe then some (o.dataAddr.toBitVec, o.dataWord.toBitVec) else none⟩

/-- The CPU circuit for one cycle. `ir`, `c`, and `m` are the read data of the three memories.
`spDown` is `sp - 1`. It is an input because the circuit `computer` also uses `sp - 1` as the
read address of the stack memory. Thus one adder computes `sp - 1` for the two circuits.

The data path computes the candidates. Then for each register, a `select` over the candidates
gets its select wires from the decoder of its column of `Sel.ofInstr`. Each `select` table has
the row order of the table of `Sel`. In the fetch cycle (`phase = 0`), the final multiplexers
keep the old registers, and the two write enables are 0. The data word of a write is always `t`,
thus `dataWord` is the bus `r.t`, with no gates. -/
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

/-- The circuit computes the cycle model. `OutB.toOut` gives the result of the circuit as values,
in the form of the model.

The proof has two cases, one for each phase:

* The fetch cycle: `simp` normalizes the two sides with the `eval` lemmas of the gates. Each phase
  multiplexer selects the old register.
* The execute cycle: `hd` is the equation lemma of `decode` for `ir`. The proof unfolds
  `Instr.ofOp` in `hd`, and `repeat' split at hd` splits all tests of `decode` and `Instr.ofOp`
  into 22 cases. In each case, `hd` gives `decode ir` as one instruction with its fields as slices
  of `ir`. Then the proof splits on `(AluOp.ofCode (ir.toBitVec.setWidth 3)).unary`, thus
  `Sel.ofInstr` and `cycle` take the same branch (`keep` or `shrink`) in the `alu` cases. Finally,
  `simp` normalizes the two sides with `hd`, `hu`, `hs`, `eval_decoder`, and `Sel.ofInstr`.

`split` on the goal does not give these cases. The first `split` targets the `if` of the write
port in `OutB.toOut`. The second `split` targets the `match` on `decode ir` in `cycle`, not the
tests in `decode`. Its cases introduce each field as a fresh variable, with no relation to the
bits of `ir`. Thus the proof splits the equation `hd`.

The proof prepares `hd` and the cases:

* `dsimp` unfolds `OutB.toOut` and `RegsB.toRegs`. Thus `r.toRegs.t` becomes `t.toBitVec`, also in
  the `Decidable` instance of the `if` of `jz`. This `dsimp` must run before the `simp` of each
  case. If the `simp` of each case unfolds them, the two sides of the case `jz` differ only in the
  `Decidable` instance of the `if`, and `simp` does not close the goal.
* `simp only` unfolds `cpu` and `cycle`, and `Circuit.eval_bind` distributes `eval` over the `do`
  block.
* In `Instr.ofOp`, the ALU code is `(ir.setWidth 4).setWidth 3`, but the circuit `cpu` passes
  `ir.setWidth 3` to `alu`. The proof rewrites `(ir.toBitVec.setWidth 4).setWidth 3` to
  `ir.toBitVec.setWidth 3` in `hd` before `repeat' split at hd` replaces `ir.toBitVec.setWidth 4`
  with a 4-bit literal.
* `hs` gives the value of the input `spDown`: `sp - 1`, the same value as in `cycle`. -/
theorem eval_cpu (r : RegsB Bool) (spDown : Bus Bool 8) (ir c m : Bus Bool 16)
    (hs : spDown.toBitVec = r.sp.toBitVec - 1) :
    (cpu r spDown ir c m).eval.toOut = cycle r.toRegs ir.toBitVec c.toBitVec m.toBitVec := by
  -- `obtain` destructures `r` and names each field. `x` is the phase, the same name as in `cpu`.
  obtain ⟨pc, t, n, sp, x⟩ := r
  -- Unfold `OutB.toOut` and `RegsB.toRegs` first. Then `r.toRegs.t` becomes `t.toBitVec` before
  -- `simp` compares the `Decidable` instance of the `if` in `jz`.
  dsimp only [OutB.toOut, RegsB.toRegs]
  cases x
  -- The fetch cycle: each phase multiplexer selects the old register, and the write enables are 0.
  · simp [cpu, cycle]
  -- The execute cycle: unfold `cpu` and `cycle`, and distribute `eval` over the `do` block once,
  -- before the case split.
  · simp only [cpu, cycle, Circuit.eval_bind]
    -- `hd` is the equation lemma of `decode` for `ir`. Unfold `Instr.ofOp` in `hd` to expose the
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
