import Sw.Compiler
import Harness

/-! # Compiler tests

This file runs two small tests. One compares procedure port writes between the source and the
machine (`Harness.check`), and the other tests the 255-word stack limit. The language and Snake
tests run larger programs. -/

namespace Compiler.Test
open Isa CoreLang

/-- The variable that holds the byte. -/
def b : Addr := 0

/-- Send the 8 bits of `b` to the display, bit 7 first. -/
def sendByte : Stmt :=
  .rep (.lit 8) (.seq (.out .mosi (.var b)) (.seq (.out .sck (.lit 1)) (.seq (.out .sck (.lit 0))
    (.set b (.shl (.var b))))))

def demo : Program :=
  { procs := [sendByte], setup := .seq (.out .ctl (.lit 5)) (.seq (.set b (.lit 0xA5)) (.call 0)),
    key := 1, loop := .skip }

-- The machine and the source make the same port writes in `setup`, and there are 25.
#guard (Harness.check demo (fun _ => 0) 0 [] fun _ => "").toBool
#guard (demo.state (fun _ => 0) 0).out.length == 25

/-- `1 + (1 + (... + 0))` with `n` additions: its code needs `n + 1` stack words. -/
def deep (n : Nat) : Expr := Nat.repeat (fun e => .op .add (.lit 1) e) n (.lit 0)

-- The stack has 255 words: 254 additions compile, and 255 additions give an error.
#guard (compile { procs := [], setup := .set b (deep 254), key := 1, loop := .skip }).isOk
-- The error is the stack limit, not the ROM limit.
#guard (match compile { procs := [], setup := .set b (deep 255), key := 1, loop := .skip } with
  | .error e => e == "the program can need more than 255 stack words"
  | .ok _ => false)

end Compiler.Test
