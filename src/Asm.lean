import Isa

/-!
# The assembler

With this file, a person writes a ROM program in Lean and reads the program as a listing. A
program is a Lean value, and Lean is the macro language. No parser exists: the assembly text of
the listing is for humans only.

* `Program`: the instructions, the address names for the listing, and a proof that the program
  fits in the ROM. It is the only interface to the ROM and to the listing. The later compiler also
  emits a `Program`.
* `Program.rom`: the ROM image. `Program.decode_rom` is the only theorem of the file: the computer
  decodes the instructions of the program, and `nop` after them.
* `Program.run`: the program on `Isa.run`, from the initial state. The tests use it.
* `pushConst` and `push`: the instructions that push a 16-bit constant. `load` and `store`: read a
  data word, and write a constant to a data word.
* `Program.listing`: the text of the program.
* `whileNonzero`, `ifNonzero`, `times`, `Routines`, `routine`, and `assemble`: structured control
  flow for programs written by hand, with no labels.

The assembler is not a link of the chain of proofs. The tests at the end of the file check the
control-flow combinators, `assemble`, and the listing.
-/

namespace Asm
open Isa

/-- The ROM size of the computer, in words. -/
def romSize : Nat := 2048

/-- A program for the ROM. No `Program` has more than `romSize` instructions. `names` gives names
to addresses. Only the listing uses them. -/
structure Program where
  code : List Instr
  names : List (String × Nat) := []
  fits : code.length ≤ romSize

/-- The program of the instructions `code`, or an error if they do not fit in the ROM. -/
def Program.ofCode (code : List Instr) (names : List (String × Nat) := []) :
    Except String Program :=
  if h : code.length ≤ romSize then .ok ⟨code, names, h⟩
  else .error s!"the program has {code.length} instructions, more than the {romSize} words of \
    the ROM"

/-- The ROM image: the encoded instructions from the address 0, then the word 0. Each read encodes
all the code. Thus a long run first precomputes the words into an array. -/
def Program.rom (p : Program) (a : BitVec 11) : Word := (p.code.map encode).getD a.toNat 0

/-- An address of `Program.rom` has 11 bits, thus the ROM has `2 ^ 11` words. If `romSize`
differs, `decide` fails and stops the build here. -/
example : romSize = 2 ^ 11 := by decide

/-- The computer decodes the instructions of the program, and `nop` at each address after them.
Inside the program, the word at an address is `encode` of its instruction, and `decode_encode`
recovers the instruction. The word 0 decodes to `nop`. -/
theorem Program.decode_rom (p : Program) (a : BitVec 11) :
    decode (p.rom a) = p.code.getD a.toNat .nop := by
  rw [Program.rom, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p.code[a.toNat]? with
  | none => decide
  | some i => exact decode_encode i

/-- The state after `k` instructions of the program, from the initial state: `pc` is 0, the stack
is empty, and each of the `n` data words is 0. The ROM ignores bit 11 of `pc`, as in the
computer. -/
def Program.run (p : Program) (n k : Nat) : State :=
  Isa.run (fun pc => p.rom (pc.setWidth 11)) n ⟨0, [], fun _ => 0⟩ k

/-- The instructions that push the constant `k`. `push` has a 15-bit field. Thus a constant of
32768 or more becomes `push` of the complement, then `not`. -/
def pushConst (k : Word) : List Instr :=
  if k.msb then [.push ((~~~k).setWidth 15), .alu .not] else [.push (k.setWidth 15)]

/-- The instructions that push the constant `k`, with a range check. Lean proves `k < 65536` with
`decide` when it elaborates the call, thus `push 70000` is a compile-time error. The constructor
`.push k` has no check: its field has 15 bits, and `.push 40000` silently becomes `push 0x1c40`. -/
def push (k : Nat) (h : k < 65536 := by decide) : List Instr := pushConst (.ofNatLT k h)

/-- Push the data word at the address `a`. The ISA has a store with an address field, `swa`, but
no load with one. Thus `load` pushes the address for `lw`: 2 instructions, or 3 if `a` is 32768 or
more. -/
def load (a : DAddr) : List Instr := pushConst a ++ [.lw]

/-- Write the constant `v` to the data word at the address `a`: 2 instructions, or 3 if `v` is
32768 or more. The stack does not change. `a` has 12 bits, because it is the field of `swa`. -/
def store (a : BitVec 12) (v : Word) : List Instr := pushConst v ++ [.swa a]

/-- The mnemonic of an ALU operation. -/
def aluName : AluOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or"
  | .not => "not" | .neg => "neg" | .eq => "eq" | .ltu => "ltu"

/-- The listing of the program. Each instruction has one line: the address, the word, and the
mnemonic. Before the instruction at an address, each name of the address gets the line `name:`.
For `jmp`, `jz`, and `call`, the line gives the first name of the target address. If the target
has no name, the line gives the address. -/
def Program.listing (p : Program) : String :=
  let hex (n : Nat) : String := (BitVec.ofNat 16 n).toHex
  let names (a : Nat) : String :=
    String.join ((p.names.filter (·.2 == a)).map fun (n, _) => n ++ ":\n")
  let target (a : Nat) : String :=
    match p.names.find? (·.2 == a) with
    | some (n, _) => n
    | none => hex a
  let mnemonic (a : Nat) : Instr → String
    | .push k => s!"push 0x{k.toHex}"
    | .jmp o => s!"jmp  {target ((a + o.toNat) % 4096)}"
    | .jz o => s!"jz   {target ((a + o.toNat) % 4096)}"
    | .call t => s!"call {target t.toNat}"
    | .swa d => s!"swa  0x{d.toHex}"
    | .alu op => aluName op
    | .nop => "nop" | .drop => "drop" | .dup => "dup" | .dup2nd => "dup2nd"
    | .lw => "lw" | .sw => "sw" | .ret => "ret"
  let line (a : Nat) (i : Instr) : String :=
    names a ++ s!"  {hex a}  {(encode i).toHex}  {mnemonic a i}\n"
  String.join (p.code.mapIdx line) ++ names p.code.length

/-! ## Structured control flow in place of labels

A block of code is a `List Instr` with no names. The control-flow combinators compute the offsets
of `jmp` and `jz` from the lengths of the blocks. These offsets are relative, thus a block is
position-independent: it encodes to the same words at each address. Only `call` needs an absolute
address. The state monad `Routines` places the routines one after the other, and `routine`
returns the address of each one as a Lean value.

An offset or an address of 4096 or more wraps around modulo 4096. Then the program is larger than
the ROM, and `Program.ofCode` returns an error.
-/

/-- A while loop: while the top word is not 0, run `body`. Stack effect: `x → 0`. `body` must
change the top word and preserve the words below it. `jz` pops the word that it tests, thus `dup`
keeps `x` for `body`, and the 0 stays on the stack at the end. -/
def whileNonzero (body : List Instr) : List Instr :=
  let o := BitVec.ofNat 12 (body.length + 2)
  [.dup, .jz o] ++ body ++ [.jmp (-o)]

/-- Pop the top word `x`. If `x` is not 0, run `body`. Stack effect: `x →`, then the effect of
`body` if `x` is not 0. -/
def ifNonzero (body : List Instr) : List Instr :=
  .jz (.ofNat 12 (body.length + 1)) :: body

/-- A counted loop: run `body` `n` times, where `n` is the word that the block `count` pushes: 0 to
65535 times. The stack stays as it was. While `body` runs, the counter is the top word, thus `body`
must preserve the stack. Below the counter, `body` can read only one word, with `dup2nd`, unless it
keeps the counter in a data word. The loop adds 5 instructions to each iteration and 3 at the
end. -/
def times (count body : List Instr) : List Instr :=
  count ++ whileNonzero (body ++ [.push 1, .alu .sub]) ++ [.drop]

/-- The state monad of the routines. Its state is the code of the routines from the address 1, and
the name and address of each routine. The address 0 holds the jump to the main code. -/
abbrev Routines := StateM (List Instr × List (String × Nat))

/-- Append the routine `code` with the name `name` after the earlier routines. The result is the
address of the routine, for `call`. Thus a routine can call only the earlier routines. -/
def routine (name : String) (code : List Instr) : Routines PAddr :=
  modifyGet fun (rs, ns) =>
    (.ofNat 12 (rs.length + 1), rs ++ code, ns ++ [(name, rs.length + 1)])

/-- The program of the routines of `m`. The result of `m` is the address of the main code.
Execution starts at the address 0, thus the address 0 holds a jump to the main code. The offset
of this jump equals the address of the main code. -/
def assemble (m : Routines PAddr) : Except String Program :=
  let (main, rs, ns) := m.run ([], [])
  Program.ofCode (.jmp main :: rs) ns

/-! ## Tests

Three test programs, each with a check of its final state. The rule for a constant: a literal
below 32768 is the instruction `.push k` in a list. Each other constant is the block `push k`, and
Lean checks it at the call. `load` and `store` take a word, thus they need no rule. A program with
no `call` needs no routines, thus `Program.ofCode` takes its instructions directly.
-/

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
