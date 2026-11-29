import Isa

/-!
# The assembler

You can use this file to write a ROM program in Lean and read it as a listing. A program is a
Lean value, and Lean serves as the macro language. No parser exists: the assembly listing is for
humans only.

* `Program`: the instructions, address names for the listing, and a proof that the program fits
  in ROM. It is the only interface to the ROM and the listing. The later compiler also emits a
  `Program`.
* `Program.rom`: the ROM image. `Program.decode_rom` is the only theorem in this file: the
  computer decodes the program instructions and decodes `nop` after them.
* `pushConst` and `push`: instructions that push a 16-bit constant. `load` and `store`: read a
  data word, or write a constant to a data word.
* `Program.listing`: the text of the program.
* `whileNonzero`, `ifNonzero`, `times`, `Routines`, `routine`, and `assemble`: structured control
  flow for hand-written programs, without labels.

The assembler is not part of the proof chain. `test/AsmTest.lean` tests the control-flow
combinators, `assemble`, and the listing.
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

/-- Build a `Program` from `code`, or return an error if it does not fit in ROM. -/
def Program.ofCode (code : List Instr) (names : List (String × Nat) := []) :
    Except String Program :=
  if h : code.length ≤ romSize then .ok ⟨code, names, h⟩
  else .error s!"the program has {code.length} instructions, more than the {romSize} words of \
    the ROM"

/-- The ROM image: encoded instructions starting at address 0, with 0 words after them. Because
each read re-encodes the whole program, a long run first precomputes the words into an array. -/
def Program.rom (p : Program) (a : BitVec 11) : Word := (p.code.map encode).getD a.toNat 0

/-- A `Program.rom` address has 11 bits, so the ROM holds `2 ^ 11` words. If `romSize` differs,
`decide` fails and stops the build here. -/
example : romSize = 2 ^ 11 := by decide

/-- The computer decodes the instructions of the program, and `nop` at each address after them.
`At.program` in `Sw/CompilerCorrect.lean` uses it: the compiler proof reads its code from the ROM
through this theorem.

Inside the program, the word at an address is `encode` of its instruction, and `decode_encode`
recovers the instruction. The word 0 decodes to `nop`. -/
theorem Program.decode_rom (p : Program) (a : BitVec 11) :
    decode (p.rom a) = p.code.getD a.toNat .nop := by
  -- Rewrite both `getD` calls to `p.code[a.toNat]?` so `cases` splits on whether `a` is inside
  -- the code.
  rw [Program.rom, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases p.code[a.toNat]? with
  -- The address `a` is past the end of the code: the word `0` decodes to `.nop`.
  | none => decide
  -- The address `a` holds the instruction `i`: `decode (encode i)` gives `i` back.
  | some i => exact decode_encode i

/-- Emit the instructions that push the constant `k`. Because `push` has a 15-bit immediate
field, `pushConst` pushes the bitwise complement and runs `not` for constants of 32768 or
more. -/
def pushConst (k : Word) : List Instr :=
  if k.msb then [.push ((~~~k).setWidth 15), .alu .not] else [.push (k.setWidth 15)]

/-- Emit the instructions that push the 16-bit constant `k`. Lean proves `k < 65536` with
`decide` when it elaborates the call, so `push 70000` is a compile-time error. The constructor
`.push k` has no range guard: its field has 15 bits, and `.push 40000` silently wraps to
`push 0x1c40`. -/
def push (k : Nat) (h : k < 65536 := by decide) : List Instr := pushConst (.ofNatLT k h)

/-- Push the data word at address `a`. The ISA has an immediate-address store (`swa`), but no
matching load. As a result, `load` pushes the address for `lw`: 2 instructions, or 3 if `a` is
32768 or more. -/
def load (a : DAddr) : List Instr := pushConst a ++ [.lw]

/-- Write the constant `v` to data word `a`: 2 instructions, or 3 if `v` is 32768 or more. The
stack does not change. `a` has 12 bits because `swa` uses a 12-bit address field. -/
def store (a : BitVec 12) (v : Word) : List Instr := pushConst v ++ [.swa a]

/-- The mnemonic of an ALU operation. -/
def aluName : AluOp → String
  | .add => "add" | .sub => "sub" | .and => "and" | .or => "or"
  | .not => "not" | .shr => "shr" | .eq => "eq" | .ltu => "ltu"

/-- Format the program listing. Each instruction takes one line with its address, encoded word,
and mnemonic. Each name for an address appears as `name:` before that instruction. For `jmp`,
`jz`, and `call`, the line shows the first name for the target address. If the target has no
name, it shows the address. -/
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

A code block is a `List Instr` with no names. The control-flow combinators compute `jmp` and `jz`
offsets from the block lengths. Because these offsets are relative, a block is
position-independent and encodes to the same words at any address. Only `call` needs an absolute
address. The `Routines` state monad lays out routines back to back, and `routine` returns the
address of each routine as a Lean value.

An offset or address of 4096 or more wraps around modulo 4096. In that case, the program is
larger than the ROM, and `Program.ofCode` returns an error.
-/

/-- A while loop that runs `body` while the top word is not 0. Stack effect: `x → 0`. `body` must
update the top word and preserve the words below it. Because `jz` pops the word that it tests,
`dup` keeps `x` for `body`, and the final 0 stays on the stack. -/
def whileNonzero (body : List Instr) : List Instr :=
  let o := BitVec.ofNat 12 (body.length + 2)
  [.dup, .jz o] ++ body ++ [.jmp (-o)]

/-- Pop the top word `x`. If `x` is not 0, run `body`. Stack effect: `x →`, then the effect of
`body` if `x` is not 0. -/
def ifNonzero (body : List Instr) : List Instr :=
  .jz (.ofNat 12 (body.length + 1)) :: body

/-- A counted loop that runs `body` `n` times, where `count` pushes `n` (0 to 65535). The stack
is unchanged when the loop finishes. While `body` runs, the counter sits on top of the stack, so
`body` must preserve the stack. Below the counter, `body` can read only one word with `dup2nd`,
unless it saves the counter in a data word. The loop adds 5 instructions per iteration and 3 at
the end. -/
def times (count body : List Instr) : List Instr :=
  count ++ whileNonzero (body ++ [.push 1, .alu .sub]) ++ [.drop]

/-- State monad for laying out routines. Its state holds the routine code starting at address 1,
along with each routine name and address. Address 0 holds the jump to the main code. -/
abbrev Routines := StateM (List Instr × List (String × Nat))

/-- Append the routine `code` under `name` after all earlier routines, and return its address for
`call`. As a result, a routine can call only earlier routines. -/
def routine (name : String) (code : List Instr) : Routines PAddr :=
  modifyGet fun (rs, ns) =>
    (.ofNat 12 (rs.length + 1), rs ++ code, ns ++ [(name, rs.length + 1)])

/-- Assemble the routines from `m` into a `Program`. `m` returns the address of the main code.
Because execution starts at address 0, address 0 holds a jump to the main code. The jump offset
equals the main code address. -/
def assemble (m : Routines PAddr) : Except String Program :=
  let (main, rs, ns) := m.run ([], [])
  Program.ofCode (.jmp main :: rs) ns

end Asm
