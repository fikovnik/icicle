import Demo
import Bench

/-!
# Board program test

This file runs the `Demo.sim` configuration on `Ports.step` with the button presses in
`Demo.presses`. The `#guard` at the end tests the bytes that the display reads, the LED, and
the stack premise at each state.
-/

namespace Demo
open Isa Asm

structure Pins where
  sck : Bool
  mosi : Bool
  dc : Bool
  cs : Bool
  led1 : Bool
  led2 : Bool
deriving Repr, DecidableEq

/-- The output pins of a state: the only bits of the output words that the world reads. -/
def pins (s : State) : Pins :=
  ⟨(s.ram Ports.sckAddr)[0], (s.ram Ports.mosiAddr)[7], (s.ram Ports.ctlAddr)[0],
    (s.ram Ports.ctlAddr)[1], (s.ram Ports.ctlAddr)[2], (s.ram Ports.ctlAddr)[3]⟩

/-- The same state with data words 0 to 7 and the four port words stored in an association
list. All other data words are 0 and unused by the program. `Ports.step` wraps RAM in another
closure on each instruction, so reads traverse all of them. Without `flat`, this file takes
86 s instead of 1.6 s. -/
def flat (s : State) : State :=
  let ws := (List.range 8 ++ List.range' 0x400 4).map fun i =>
    (BitVec.ofNat 16 i, s.ram (.ofNat 16 i))
  { s with ram := fun a => (ws.lookup a).getD 0 }

/-- Instance search does not unfold `StackOk`. This instance unfolds it to two comparisons of
numbers, which `decide` evaluates. -/
instance {d rom n s} : Decidable (StackOk d rom n s) := inferInstanceAs (Decidable (_ ∧ _))

/-- Trace of `p` on `Ports.step`, with one instruction per input word in `xs`. Each entry
records the pins and whether the `Hw.run_computer` stack premise holds for the next
instruction. The ROM is a precomputed array because `Program.rom` re-encodes all the code on
every word lookup. Without the array, this file takes 20 s. -/
def trace (p : Program) (xs : List Word) : List (Pins × Bool) :=
  let a := Array.ofFn (n := 2048) fun i => p.rom (.ofNat 11 i)
  let rom := fun pc : PAddr => a.getD (pc.toNat % 2048) 0
  let ss := xs.scanl (fun s x => flat (Ports.step rom x s)) ⟨0, [], fun _ => 0⟩
  ss.map fun s => (pins s, decide (StackOk 255 rom 1028 s))

/-- The bits that the display samples from the pins `ps`: `dc` and `mosi` at each rising edge of
`sck`. The test is stricter than the display: `dc` must not change in a byte. -/
def edges (ps : List Pins) : List (Bool × Bool) :=
  (ps.zip ps.tail).filterMap fun (p, q) => if !p.sck && q.sck then some (q.dc, q.mosi) else none

/-- The bits of the bytes `bs`, bit 7 first, each with the `dc` level of its byte. -/
def bits (bs : List (Bool × Nat)) : List (Bool × Bool) :=
  bs.flatMap fun (dc, b) => (List.range 8).reverse.map fun i => (dc, b.testBit i)

-- The test: the display reads `want`, LED1 is on at the end, and each state has the stack premise.
#guard match program sim with
  | .ok p =>
    let t := trace p (presses.flatMap fun (_, w, n) => .replicate n (.ofNat 16 w))
    edges (t.map (·.1)) == bits want && t.getLast?.map (·.1.led1) == some true && t.all (·.2)
  | .error _ => false

end Demo
