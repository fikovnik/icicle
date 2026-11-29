namespace Isa

abbrev Word := BitVec 16
/-- A program address: the ROM has at most 4096 words. -/
abbrev PAddr := BitVec 12
/-- A data address: 16 bits, the width of a stack word. The platform defines the valid addresses. -/
abbrev DAddr := BitVec 16

/-- The eight ALU operations. The instruction `alu op` executes the operation `op`. -/
inductive AluOp where
  /-- Pop `b`, pop `a`, push `a + b`. The sum wraps modulo 65536. -/
  | add
  /-- Pop `b`, pop `a`, push `a - b`. The difference wraps modulo 65536. -/
  | sub
  /-- Pop `b`, pop `a`, push the bitwise AND `a &&& b`. On 0 and 1, this is logical AND. -/
  | and
  /-- Pop `b`, pop `a`, push the bitwise OR `a ||| b`. On 0 and 1, this is logical OR. -/
  | or
  /-- Pop `b`, push the bitwise complement `~~~b`. This is not logical negation:
  `~~~1 = 0xFFFE`. -/
  | not
  /-- Pop `b`, push `b >>> 1`, the 1-bit logical right shift. The top bit of the result is 0:
  `0x8001 >>> 1 = 0x4000`. Eight `shr` instructions give the high byte of a word. No operation
  computes `-b` directly: `push 0`, then `b`, then `sub` produces the two's complement `-b`. -/
  | shr
  /-- Pop `b`, pop `a`, push 1 if `a = b`, else 0. -/
  | eq
  /-- Pop `b`, pop `a`, push 1 if `a < b` as unsigned numbers, else 0. -/
  | ltu
deriving Repr, DecidableEq

/-- Evaluate an ALU operation on the second word `a` and the top word `b`. The definition is
polymorphic over bit width `n` because the ALU circuit theorem quantifies over width. `not` and
`shr` ignore `a`. -/
def AluOp.eval {n : Nat} : AluOp → BitVec n → BitVec n → BitVec n
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .and, a, b => a &&& b
  | .or,  a, b => a ||| b
  | .not, _, b => ~~~b
  | .shr, _, b => b >>> 1
  | .eq,  a, b => if a = b then 1 else 0
  | .ltu, a, b => if a < b then 1 else 0

/-- `not` and `shr` are unary: they pop one word. The other six operations pop two words. -/
def AluOp.unary : AluOp → Bool
  | .not | .shr => true
  | _ => false

/-- Instruction set. Each instruction sets `pc := pc + 1`, except `jmp`, `jz`, `call`, and
`ret`. In the stack effects, `b` is the top word and `a` is the word below it. Popping an empty
stack returns 0. The first five constructors carry an immediate field. The other constructors
encode the 15 operations: words with kind `0000` and the operation in bits 3 to 0. The
constructor `alu op` encodes eight of them, one per `op`. `lw` and `sw` take the data address
from the stack, while `swa` holds it in its field. Each instruction shrinks the stack by at
most one word. As a result, the hardware reads only one word from stack memory per
instruction. -/
inductive Instr where
  /-- Push the constant `k`, zero-extended to 16 bits. To push a constant of 32768 or more, push
  its bitwise complement and run `not`. -/
  | push (k : BitVec 15)
  /-- `pc := pc + o`, modulo 4096. The offset is relative to the jump, so `jmp 0` is the halt loop. -/
  | jmp (o : BitVec 12)
  /-- Pop `v`. If `v = 0`, then `pc := pc + o`, else `pc := pc + 1`. -/
  | jz (o : BitVec 12)
  /-- Push `pc + 1` as a 16-bit word, then `pc := a`. The callee returns with `ret`. -/
  | call (a : PAddr)
  /-- Store a word at address `p`: pop the value `v`, then `ram[p] := v`. `swa` zero-extends `p`
  to 16 bits, so it writes only to addresses 0 to 4095.
  Writes at or above the number of data words have no effect. -/
  | swa (p : BitVec 12)
  /-- No effect. The all-zero word is `nop`, so empty ROM executes as `nop`. -/
  | nop
  /-- The operation `op`: pop `b`, pop `a` if `op.unary` is false, then push `op.eval a b`. -/
  | alu (op : AluOp)
  /-- Pop one word. -/
  | drop
  /-- Pop `b`, push `b`, push `b`: a copy of the top word. -/
  | dup
  /-- Pop `b`, pop `a`, push `a`, push `b`, push `a`: a copy of the second word.
  Forth calls it `over`. -/
  | dup2nd
  /-- Load a word: pop the address `p`, push `ram[p]`. All 16 bits of `p` form the address.
  An address at or above the number of data words reads as 0. -/
  | lw
  /-- Store a word at an address from the stack: pop the value `v`, then `ram[p] := v`. The
  address `p` sits below `v` and stays on the stack. As a result, `sw` pops only one word, and
  a program drops the address afterward with `drop`. Writes at or above the number of data
  words have no effect. -/
  | sw
  /-- Pop the result `v`, pop the return address `r`, push `v`, then `pc := r[11:0]`.
  The result stays on top: `call` pushed `r`, and the called code pushed `v` above it. -/
  | ret
deriving Repr, DecidableEq

/-! ## Encoding -/

/-- Map a 3-bit code to an ALU operation. The code is bits 2 to 0 of the operation word, and
the ALU circuit uses these three bits as its select wires. The operation word for `ltu` is 8,
so its code is 0. -/
def AluOp.ofCode : BitVec 3 → AluOp
  | 0 => .ltu | 1 => .add | 2 => .sub | 3 => .and | 4 => .or | 5 => .not | 6 => .shr | 7 => .eq

/-- Decode an operation word into an instruction. `o` is bits 3 to 0 of the word. Operations 1
to 8 are `alu` operations, and `AluOp.ofCode` decodes the operation from bits 2 to 0.
Operation 15 is reserved and decodes to `nop`. -/
def Instr.ofOp (o : BitVec 4) : Instr :=
  match o with
  | 0 => .nop | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => .alu (.ofCode (o.setWidth 3))
  | 9 => .drop | 10 => .dup | 11 => .dup2nd | 12 => .lw | 13 => .sw | 14 => .ret | _ => .nop

/-- Decode a word. Every word decodes to an instruction. Bit 15 selects `push`. Otherwise bits 15
to 12 give a 4-bit kind: `0` operation, `1` `jmp`, `2` `jz`, `3` `call`, `4` `swa`. For kind 0,
bits 3 to 0 select the operation through `Instr.ofOp`, and bits 11 to 4 have no effect. Kinds 5
to 7 are reserved and decode to `nop`. The all-zero word is `nop`. -/
def decode (w : Word) : Instr :=
  if w.msb then .push (w.setWidth 15) else
  match w.extractLsb' 12 4 with
  | 0 => .ofOp (w.setWidth 4)
  | 1 => .jmp (w.setWidth 12)
  | 2 => .jz (w.setWidth 12)
  | 3 => .call (w.setWidth 12)
  | 4 => .swa (w.setWidth 12)
  | _ => .nop

/-- Encode an instruction as a 4-bit kind followed by a 12-bit field. Exception: `push` sets
bit 15 and puts its 15-bit constant in bits 14 to 0. An operation word has kind `0000` and its
operation in bits 3 to 0. -/
def encode : Instr → Word
  | .push k => 1#1 ++ k
  | .jmp o  => 1#4 ++ o
  | .jz o   => 2#4 ++ o
  | .call a => 3#4 ++ a
  | .swa p  => 4#4 ++ p
  | .nop    => 0x0000
  | .alu .add => 0x0001
  | .alu .sub => 0x0002
  | .alu .and => 0x0003
  | .alu .or  => 0x0004
  | .alu .not => 0x0005
  | .alu .shr => 0x0006
  | .alu .eq  => 0x0007
  | .alu .ltu => 0x0008
  | .drop   => 0x0009
  | .dup    => 0x000A
  | .dup2nd => 0x000B
  | .lw     => 0x000C
  | .sw     => 0x000D
  | .ret    => 0x000E

/-- `decode` is a left inverse of `encode`.
An operation word is a closed term, so `decide` evaluates it. For `alu op`, `cases op` gives
eight closed words, and `decide` evaluates each one. A constructor with a field needs two or
three rewrites of an appended word: the most significant bit, the kind (not for `push`), and
the field.

One `case` line handles the four constructors with a 12-bit field, because their proofs are the
same. After the rewrites, `rfl` reduces the tests on the constant widths and kinds. Then
`all_goals decide` closes each of the seven remaining goals: the constructors with no field.
This is a `simp` lemma, so `simp [step]` decodes the words of a concrete program. -/
@[simp] theorem decode_encode (i : Instr) : decode (encode i) = i := by
  cases i
  case push k => rw [decode, encode, BitVec.msb_append, BitVec.setWidth_append_eq_right]; rfl
  case jmp f | jz f | call f | swa f =>
    rw [decode, encode, BitVec.msb_append, BitVec.extractLsb'_append_eq_left,
      BitVec.setWidth_append_eq_right]; rfl
  case alu op => cases op <;> decide
  all_goals decide

/-! ## Semantics -/

structure State where
  pc : PAddr
  /-- The stack, top first. -/
  stack : List Word
  ram : DAddr → Word

/-- Pop a word and return the top word with the remaining stack. An empty stack gives 0 and
stays empty. -/
@[simp] def pop (s : List Word) : Word × List Word := (s.headD 0, s.tail)

/-- Read a word from data memory. Addresses at or above `n` return 0. -/
def read (n : Nat) (ram : DAddr → Word) (a : DAddr) : Word :=
  if a.toNat < n then ram a else 0

/-- Write a word to data memory. Addresses at or above `n` have no effect. -/
def write (n : Nat) (ram : DAddr → Word) (a : DAddr) (v : Word) : DAddr → Word :=
  if a.toNat < n then fun x => if x = a then v else ram x else ram

/-- Execute one instruction. `rom` is the program, and `n` is the number of data words.
`b` is the top word, and `a` is the word below it. `s₁` is the stack without `b`, and `s₂` is
the stack without `a` and `b`. -/
def step (rom : PAddr → Word) (n : Nat) (s : State) : State :=
  let next := s.pc + 1
  let (b, s₁) := pop s.stack
  let (a, s₂) := pop s₁
  match decode (rom s.pc) with
  | .push k => { s with pc := next, stack := k.setWidth 16 :: s.stack }
  | .jmp o  => { s with pc := s.pc + o }
  | .jz o   => { s with pc := if b = 0 then s.pc + o else next, stack := s₁ }
  | .call t => { s with pc := t, stack := next.setWidth 16 :: s.stack }
  -- The value is on top. The address is the field.
  | .swa p  => { pc := next, stack := s₁, ram := write n s.ram (p.setWidth 16) b }
  | .nop    => { s with pc := next }
  | .alu op => { s with pc := next, stack := op.eval a b :: if op.unary then s₁ else s₂ }
  | .drop   => { s with pc := next, stack := s₁ }
  | .dup    => { s with pc := next, stack := b :: b :: s₁ }
  | .dup2nd => { s with pc := next, stack := a :: b :: a :: s₂ }
  | .lw     => { s with pc := next, stack := read n s.ram b :: s₁ }
  -- The value is on top, the address below it. The address stays: the new stack is `s₁`, not `s₂`.
  | .sw     => { pc := next, stack := s₁, ram := write n s.ram a b }
  -- The result is on top, the return address below it. The result stays.
  | .ret    => { s with pc := a.setWidth 12, stack := b :: s₂ }

/-- Execute `k` instructions from `s`. `run` applies `step` first: `run s (k + 1)` is
`run (step s) k`. -/
def run (rom : PAddr → Word) (n : Nat) (s : State) : Nat → State
  | 0 => s
  | k + 1 => run rom n (step rom n s) k

/-!
## The stack premise

`Isa.step` returns 0 when it pops an empty stack. The hardware reads a stale word instead of 0,
for example a word that an earlier instruction wrote to stack memory. As a result, the ISA and
the hardware can diverge. Suppose a hardware model returns the stale word `0xBEEF` on every
empty pop. Then:

* `alu add` on `[5]` gives `[5]` in the ISA and `[0xBEF4]` in the hardware.
* `sw` on `[9]` writes to address 0 in the ISA and to address `0xBEEF` in the hardware.

For this reason, the hardware proofs need a premise: the instruction does not underflow the
stack. The compiler proofs must prove this premise for compiled code.

This section has three parts:

* `Instr.needs`: the table of how many stack words each instruction reads.
* `StackOk`: the stack premise.
* `step_frame`: the single law about `Instr.needs`.

This section defines no per-instruction lemmas. Because `step` is a function, Lean evaluates
one instruction on a stack of known shape directly. The `example` at the end shows this.
-/

/-- The number of stack words that an instruction reads: 0, 1, or 2. `drop` also reads one word
because it pops that word, so the word must be present. `sw` reads two words (the value and the
address), but it pops only one. `alu op` reads one word when `op.unary` is true, and two words
otherwise. On a shorter stack, `step` reads 0 for each missing word. -/
def Instr.needs : Instr → Nat
  | .push _ | .jmp _ | .call _ | .nop => 0
  | .jz _ | .swa _ | .drop | .dup | .lw => 1
  | .alu op => if op.unary then 1 else 2
  | .dup2nd | .sw | .ret => 2

/-- The stack premise for the instruction at `s.pc`, for hardware with space for `depth` stack
words. It has two parts, and the hardware needs both:

* No underflow: the stack holds every word that the instruction reads. On a shorter stack,
  `step` reads 0, but the hardware reads a stale word.
* No overflow: the stack after the instruction has at most `depth` words. The hardware has no
  space for more words.

On a concrete state, `unfold StackOk; decide` evaluates the premise. -/
def StackOk (depth : Nat) (rom : PAddr → Word) (n : Nat) (s : State) : Prop :=
  (decode (rom s.pc)).needs ≤ s.stack.length ∧ (step rom n s).stack.length ≤ depth

/-- The framing property: an instruction reads and modifies only its top `needs` words. If the
stack `xs` has at least that many words, extra words `t` below `xs` stay unchanged. In
addition, `t` does not affect `pc`, the top of the resulting stack, or RAM.

This property tests the `needs` table. If an entry in `needs` is too small, the property is
false and the proof fails. Two examples:

* With `needs .drop = 0`, the property says that `drop` on `[] ++ [7]` gives `[7]`. But `step`
  gives `[]`.
* With `needs .sw = 1`, the property says that `sw` on `[9] ++ [0x10]` writes to address 0. But
  `step` writes to address `0x10`.

The property does not detect an entry that is too large, because a larger entry only makes the
premise `hneeds` stronger.

No other proof uses `step_frame`. It serves as a test of the `needs` table.

Proof steps:

* `unfold step` replaces `step` with its definition on both sides of the equation.
* `generalize decode (rom pc) = i at hneeds ⊢` abstracts the instruction as `i` in both the
  goal and `hneeds`. As a result, the case split on `i` also rewrites `hneeds`.
* `cases i` splits into one case per instruction. The proof groups the cases by how many words
  each instruction reads.
* `match xs, hneeds with | _ :: _, _ => rfl` matches `xs` against the pattern "one word or
  more". Because the `match` binds `xs` and `hneeds` together, the pattern for `xs` also
  specializes `hneeds`. The empty stack needs no arm, because Lean sees that `hneeds` becomes
  `1 ≤ 0`. The pattern `_ :: _ :: _` handles "two words or more" in the same way.
* `rfl` closes each case because both sides reduce to the same state. The reduction uses the
  definition of `++`: `(x :: xs) ++ t` equals `x :: (xs ++ t)`. -/
theorem step_frame (rom : PAddr → Word) (n : Nat) (pc : PAddr) (xs t : List Word)
    (ram : DAddr → Word) (hneeds : (decode (rom pc)).needs ≤ xs.length) :
    step rom n ⟨pc, xs ++ t, ram⟩ =
      { step rom n ⟨pc, xs, ram⟩ with stack := (step rom n ⟨pc, xs, ram⟩).stack ++ t } := by
  unfold step
  generalize decode (rom pc) = i at hneeds ⊢
  cases i with
  -- These instructions read no words.
  | push _ | jmp _ | call _ | nop => rfl
  -- These instructions read one word.
  | jz _ | swa _ | drop | dup | lw => match xs, hneeds with | _ :: _, _ => rfl
  | alu op =>
    cases op with
    -- `not` and `shr` read one word.
    | not | shr => match xs, hneeds with | _ :: _, _ => rfl
    -- The other six operations read two words.
    | add | sub | and | or | eq | ltu => match xs, hneeds with | _ :: _ :: _, _ => rfl
  -- These instructions read two words.
  | dup2nd | sw | ret => match xs, hneeds with | _ :: _ :: _, _ => rfl

/-- One instruction on a stack of known shape needs no lemma. Here `sw` runs on `v :: p :: s`,
with value `v` above address `p`. `rw [step, h, decode_encode]` unfolds `step`, rewrites
`rom pc` to `encode .sw`, and rewrites `decode (encode .sw)` to `.sw`. Then `rfl` reduces the
two pops and selects the `sw` arm of the `match`.

Instead of `rfl`, `simp only [pop, List.headD_cons, List.tail_cons]` normalizes the left side
to the next state and closes the goal. If the right side is wrong, the remaining goal shows the
next state on its left side. -/
example (rom : PAddr → Word) (n : Nat) (pc : PAddr) (v p : Word) (s : List Word)
    (ram : DAddr → Word) (h : rom pc = encode .sw) :
    step rom n ⟨pc, v :: p :: s, ram⟩ = ⟨pc + 1, p :: s, write n ram p v⟩ := by
  rw [step, h, decode_encode]
  rfl

end Isa
