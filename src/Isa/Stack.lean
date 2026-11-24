import Isa

/-!
# The stack premise

`Isa.step` gives 0 for a pop of the empty stack. The hardware reads a stale word in place of 0,
for example a word that an earlier instruction wrote into the stack memory. Thus the ISA and the
hardware can diverge. In a model of the hardware, each pop of the empty stack gives the stale word
`0xBEEF`. Then:

* `alu add` on the stack `[5]` gives `[5]` in the ISA and `[0xBEF4]` in the hardware.
* `sw` on the stack `[9]` writes at the address 0 in the ISA and at the address `0xBEEF` in the
  hardware.

Thus the proofs about the hardware (step 8 and later) need a premise: the instruction does not
underflow the stack. The proofs about the compiler (step 15) must prove this premise for compiled
code.

The file has three parts:

* `Instr.needs`, the table: the number of stack words that each instruction reads.
* `StackOk`, the premise.
* `step_frame`, the only law about the table.

The file has no lemma for each instruction. `step` is a function, thus Lean evaluates one
instruction on a stack of known shape. The `example` at the end shows this.

This file is step 7 of `docs/plan.md`: the stack premise. It gives the premise of link 6 of the
chain of proofs.
-/

namespace Isa

/-- The number of stack words that the instruction reads: 0, 1, or 2. `drop` also reads one word:
it pops the word, thus the word must be present. `sw` reads two words, the value and the address,
but it pops only one word. `alu op` reads one word if `op.unary`, else two words. On a shorter
stack, `step` reads 0 for each missing word. -/
def Instr.needs : Instr → Nat
  | .push _ | .jmp _ | .call _ | .nop => 0
  | .jz _ | .swa _ | .drop | .dup | .lw => 1
  | .alu op => if op.unary then 1 else 2
  | .dup2nd | .sw | .ret => 2

/-- The stack premise of the instruction at `s.pc`, for hardware with space for `depth` stack
words. It has two parts, and the hardware needs both:

* No underflow: the stack holds every word that the instruction reads. On a shorter stack, `step`
  reads 0, but the hardware reads a stale word.
* No overflow: the stack after the instruction has at most `depth` words. The hardware has no
  space for more words.

On a concrete state, `unfold StackOk; decide` evaluates the premise. -/
def StackOk (depth : Nat) (rom : PAddr → Word) (n : Nat) (s : State) : Prop :=
  (decode (rom s.pc)).needs ≤ s.stack.length ∧ (step rom n s).stack.length ≤ depth

/-- The frame property: an instruction reads and modifies only its top `needs` words. If the stack
`xs` has these words, then extra words `t` below `xs` stay unchanged. Also, `t` does not affect
`pc`, the top of the result, or the RAM.

The property checks the table. If an entry of `needs` is too small, the property is false, and the
proof fails. Two examples:

* With `needs .drop = 0`, the property says that `drop` on `[] ++ [7]` gives `[7]`. But `step` gives
  `[]`.
* With `needs .sw = 1`, the property says that `sw` on `[9] ++ [0x10]` writes at the address 0. But
  `step` writes at the address `0x10`.

The property does not detect an entry that is too large, because a larger entry only makes the
premise `h` stronger.

The proof:

* `unfold step` replaces `step` with its definition on both sides of the equation.
* `generalize decode (rom pc) = i at h ⊢` abstracts the instruction as the variable `i`, in the
  goal and in `h`. Thus the case split on `i` also rewrites `h`.
* `cases i` gives one case for each instruction. The proof groups the cases by the number of
  words that the instruction reads.
* `match xs, h with | _ :: _, _ => rfl` matches `xs` against the pattern "one word or more". The
  `match` is on `xs` and `h` together, thus the pattern for `xs` also specializes `h`. The empty
  stack needs no arm: Lean finds by itself that this case is impossible, because `h` is then
  `1 ≤ 0`. The pattern `_ :: _ :: _` gives "two words or more" in the same way.
* `rfl` closes each case: both sides reduce to the same state. The reduction uses the definition
  of `++`: `(x :: xs) ++ t` is `x :: (xs ++ t)`. -/
theorem step_frame (rom : PAddr → Word) (n : Nat) (pc : PAddr) (xs t : List Word)
    (ram : DAddr → Word) (h : (decode (rom pc)).needs ≤ xs.length) :
    step rom n ⟨pc, xs ++ t, ram⟩ =
      { step rom n ⟨pc, xs, ram⟩ with stack := (step rom n ⟨pc, xs, ram⟩).stack ++ t } := by
  unfold step
  generalize decode (rom pc) = i at h ⊢
  cases i with
  -- These instructions read no word.
  | push _ | jmp _ | call _ | nop => rfl
  -- These instructions read one word.
  | jz _ | swa _ | drop | dup | lw => match xs, h with | _ :: _, _ => rfl
  | alu op =>
    cases op with
    -- `not` and `neg` read one word.
    | not | neg => match xs, h with | _ :: _, _ => rfl
    -- The other six operations read two words.
    | add | sub | and | or | eq | ltu => match xs, h with | _ :: _ :: _, _ => rfl
  -- These instructions read two words.
  | dup2nd | sw | ret => match xs, h with | _ :: _ :: _, _ => rfl

/-- One instruction on a stack of known shape needs no lemma. Here, `sw` runs on the stack
`v :: p :: s`: the value `v` on top of the address `p`. `rw [step, h, decode_encode]` unfolds
`step`, then rewrites `rom pc` to `encode .sw`, then `decode (encode .sw)` to `.sw`. Then `rfl`
reduces the two pops and selects the `sw` arm of the `match`.

In place of `rfl`, `simp only [pop, List.headD_cons, List.tail_cons]` normalizes the left side to
the next state, and then it closes the goal. If the right side is wrong, the remaining goal shows
the next state on its left side. -/
example (rom : PAddr → Word) (n : Nat) (pc : PAddr) (v p : Word) (s : List Word)
    (ram : DAddr → Word) (h : rom pc = encode .sw) :
    step rom n ⟨pc, v :: p :: s, ram⟩ = ⟨pc + 1, p :: s, write n ram p v⟩ := by
  rw [step, h, decode_encode]
  rfl

end Isa
