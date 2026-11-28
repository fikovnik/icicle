import Compile
import Isa.Ports

/-! # Compiler tests

This file contains two small tests. The first compares procedure port writes on the source and
machine, and the second tests the 255-word stack limit. The language and Snake tests run larger
programs. -/

namespace Compile.Test
open Isa CoreLang

/-- Machine port writes from startup until `pc` reaches `stop`, oldest first. The input word is
0. -/
def machineOuts (P : Program) (stop fuel : Nat) : List (BitVec 12 × Word) := Id.run do
  let c := code P
  let rom : PAddr → Word := fun pc => encode (c.getD pc.toNat .nop)
  let mut s : State := ⟨0, [], fun _ => 0⟩
  let mut acc := []
  for _ in [0:fuel] do
    if s.pc.toNat = stop then break
    match decode (rom s.pc) with
    | .swa p => if p ≥ 0x400 then acc := acc ++ [(p, s.stack.headD 0)]
    | _ => pure ()
    s := Ports.step rom 0 s
  return acc

/-- The variable that holds the byte. -/
def b : Addr := 0

/-- Send the 8 bits of `b` to the display, bit 7 first. -/
def sendByte : Stmt :=
  .rep (.lit 8) (.seq (.out .mosi (.var b)) (.seq (.out .sck (.lit 1)) (.seq (.out .sck (.lit 0))
    (.set b (.shl (.var b))))))

def demo : Program :=
  { procs := [sendByte], setup := .seq (.out .ctl (.lit 5)) (.seq (.set b (.lit 0xA5)) (.call 0)),
    key := 1, loop := .skip }

-- The machine performs the same 25 port writes as the source, in the same order.
#guard ((demo.state (fun _ => 0) 0).out.reverse.map fun (p, v) => (p.addr, v)) ==
    machineOuts demo (loopAddr demo) 1000
#guard (machineOuts demo (loopAddr demo) 1000).length == 25

/-- `1 + (1 + (... + 0))` with `n` additions: its code needs `n + 1` stack words. -/
def deep (n : Nat) : Expr := Nat.repeat (fun e => .op .add (.lit 1) e) n (.lit 0)

-- The stack has 255 words: 254 additions compile, and 255 additions give an error.
#guard (compile { procs := [], setup := .set b (deep 254), key := 1, loop := .skip }).isOk
#guard !(compile { procs := [], setup := .set b (deep 255), key := 1, loop := .skip }).isOk

end Compile.Test
