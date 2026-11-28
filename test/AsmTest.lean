import Sw.Asm

/-!
# The tests of the assembler

Three test programs, each with a check of its final state. The rule for a constant: a literal
below 32768 is the instruction `.push k` in a list. Each other constant is the block `push k`, and
Lean checks it at the call. `load` and `store` take a word, thus they need no rule. A program with
no `call` needs no routines, thus `Program.ofCode` takes its instructions directly.
-/

namespace Asm
open Isa

/-- The state after `k` instructions of the program, from the initial state: `pc` is 0, the stack
is empty, and each of the `n` data words is 0. The ROM ignores bit 11 of `pc`, as in the
computer. -/
def Program.run (p : Program) (n k : Nat) : State :=
  Isa.run (fun pc => p.rom (pc.setWidth 11)) n ⟨0, [], fun _ => 0⟩ k

namespace Test

/-- Program 1. Push 3, then subtract 1 until the top word is 0. Then write the constant `0xFFE0`
to the data word 16, and halt. -/
def countdown : Except String Program :=
  Program.ofCode ([.push 3] ++ whileNonzero [.push 1, .alu .sub] ++ push 0xFFE0 ++
    [.swa 16, .jmp 0])

#guard match countdown with
  | .ok p => let s := p.run 64 40; s.stack == [0] && s.ram 16 == 65504
  | .error _ => false

/-- Program 2. The routine `double` changes the stack `[r, x]` to `[2x, x]`. The main code calls
it with 5 and with 7, and writes the two results to the data words 20 and 21. -/
def twice : Except String Program := assemble do
  let double ← routine "double" [.dup2nd, .dup, .alu .add, .ret]
  routine "main" [.push 5, .call double, .swa 20, .drop,
    .push 7, .call double, .swa 21, .drop, .jmp 0]

/--
info:   0000  1005  jmp  main
double:
  0001  000b  dup2nd
  0002  000a  dup
  0003  0001  add
  0004  000e  ret
main:
  0005  8005  push 0x0005
  0006  3001  call double
  0007  4014  swa  0x014
  0008  0009  drop
  0009  8007  push 0x0007
  000a  3001  call double
  000b  4015  swa  0x015
  000c  0009  drop
  000d  1000  jmp  000d
-/
#guard_msgs in
#eval do IO.print (← IO.ofExcept twice).listing

#guard match twice with
  | .ok p => let s := p.run 64 30; s.stack == [] && s.ram 20 == 10 && s.ram 21 == 14
  | .error _ => false

/-- Count from `n` down to 0. The stack stays as it was. `delay` passes `h` to `push`, thus Lean
checks `n < 65536` at each call of `delay`. -/
def delay (n : Nat) (h : n < 65536 := by decide) : List Instr := times (push n h) []

/-- Program 3. Write 1 to the data word 31, wait, write 0 to it, wait. Then, if the data word 30
is not 0, write 7 to the data word 32. Then halt. -/
def blink : Except String Program :=
  Program.ofCode (store 31 1 ++ delay 3 ++ store 31 0 ++ delay 2 ++ load 30 ++
    ifNonzero (store 32 7) ++ [.jmp 0])

-- The data word 30 is 0, thus the program halts at 0x17, and the data word 32 keeps its initial
-- value 9. An initial value of 0 masks a wrong jump to `swa 32`: a pop of the empty stack gives 0.
#guard match blink.map fun p => Isa.run (fun pc => p.rom (pc.setWidth 11)) 64
    ⟨0, [], fun a => if a = 32 then 9 else 0⟩ 50 with
  | .ok s => s.pc == 0x17 && s.stack == [] && s.ram 31 == 0 && s.ram 32 == 9
  | .error _ => false

-- If the data word 30 is 1 in the initial state, the program writes 7 to the data word 32.
#guard match blink with
  | .ok p => (Isa.run (fun pc => p.rom (pc.setWidth 11)) 64
      ⟨0, [], fun a => if a = 30 then 1 else 0⟩ 50).ram 32 == 7
  | .error _ => false

-- The limit of the ROM: 2048 instructions fit, and 2049 give the error.
#guard (Program.ofCode (List.replicate 2048 .nop)).isOk

/-- info: Except.error "the program has 2049 instructions, more than the 2048 words of the ROM" -/
#guard_msgs in
#eval (Program.ofCode (List.replicate 2049 .nop)).map (·.code.length)

-- A constant of 65536 or more in `push` is a compile-time error at the call.
/--
error: could not synthesize default value for parameter 'h' using tactics
---
error: Tactic `decide` proved that the proposition
  70000 < 65536
is false
-/
#guard_msgs in
example : List Instr := push 70000

end Test

end Asm
