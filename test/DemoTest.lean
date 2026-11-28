import Harness
import Bench

/-!
# Board program test

This file runs the `Demo.sim` configuration on `Harness.Mach.step`, with one instruction per
input word from the button presses in `Demo.presses`. The `#guard` at the end tests the bytes
that the display reads, the LED, and the stack premise at each state. `Harness.bytes` takes
`dc` from the last bit of each byte. As a result, this test does not make sure that `dc` is the
same across all bits of a byte.
-/

namespace Demo
open Isa Asm

/-- Instance search does not unfold `StackOk`. This instance unfolds it to two comparisons of
numbers, which `decide` evaluates. -/
instance {d rom n s} : Decidable (StackOk d rom n s) := inferInstanceAs (Decidable (_ ∧ _))

/-- Run `p` on input words `xs`. Returns the final machine and whether every state before an
instruction satisfies the stack premise of `Hw.run_computer`. The ROM uses a precomputed array
because `Program.rom` re-encodes the entire program for every word lookup. Without that array,
this file takes 20 s. -/
def trace (p : Program) (xs : List Word) : Harness.Mach × Bool :=
  let a := Array.ofFn (n := 2048) fun i => p.rom (.ofNat 11 i)
  let rom := fun pc : PAddr => a.getD (pc.toNat % 2048) 0
  xs.foldl (fun (m, ok) x => (m.step rom x, ok && decide (StackOk 255 rom Ports.dataWords m.s)))
    ({}, true)

-- The test: the display reads `want`, LED1 is on at the end, and each state has the stack premise.
#guard match program sim with
  | .ok p =>
    let (m, ok) := trace p (presses.flatMap fun (_, w, n) => .replicate n (.ofNat 16 w))
    Harness.bytes m.out.reverse == want && (m.s.ram Ports.ctlAddr)[2] && ok
  | .error _ => false

end Demo
