import Sw.CompilerCorrect
import Hw.Computer

/-!
# The end-to-end theorem

The compiled program on the computer circuit behaves as the source program does. This file
composes the compiler proof (`Sw/`) with the hardware proof (`Hw/`). It is the only file that
imports both.
-/

namespace Compiler
open Isa Isa.Ports CoreLang

/-- Compiler correctness on the computer with its memories. The computer starts on a fetch
cycle in a state that abstracts to the ISA start state. Here `x e` is the input word at
clock edge `e`, and `M j` is the ISA state after `2 * j` clock edges. Then
`compile_correct` holds for `M` using the input words at the second edge of each
instruction, `x (2 * i + 1)`.

For the proof, `compile_correct` gives the stack premise before every instruction of the
ISA run. `Hw.run_computer` then shows that `M j` equals the ISA state after `j`
instructions for every `j`. -/
theorem compile_computer (P : Program) (p : Asm.Program) (hc : compile P = .ok p)
    (x : Nat → Word) (c : Hw.Computer.State) (hp : c.regs.phase = false)
    (hs : c.abs = ⟨0, [], fun _ => 0⟩) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M : Nat → State := fun j => (Hw.Computer.run Hw.Computer.fn p.rom x c (2 * j)).abs
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ (∀ j, StackOk 255 rom dataWords (M j)) ∧
      ∀ k, let s := P.state (fun i => x (2 * t i + 1)) k
        (M (t k)).pc = .ofNat 12 (loopAddr P) ∧
          (∀ a : Addr, (M (t k)).ram (a.setWidth 16) = s.mem a) ∧ log rom M (t k) = s.out := by
  intro rom M
  have h := compile_correct P p hc (fun i => x (2 * i + 1))
  have e : M = Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ := by
    obtain ⟨_, -, hok, -⟩ := h
    funext j
    rw [← hs]
    exact Hw.run_computer p.rom x c j hp fun i _ => by rw [hs]; exact hok i
  rw [e]
  exact h

/-- Compiler correctness on the computer from `Hw.Computer.start`, the initial state of
`machine` where every register and memory word is 0. This theorem specializes
`compile_computer` to that state, with the sole premise that `P` compiles to `p`.

The proof takes one line because `Hw.Computer.start` meets both start premises of
`compile_computer`. Its phase is `false`, so the first cycle is a fetch cycle (`rfl`).
`Hw.Computer.start_abs` gives the ISA start state. -/
theorem compile_start (P : Program) (p : Asm.Program) (hc : compile P = .ok p) (x : Nat → Word) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let M : Nat → State := fun j =>
      (Hw.Computer.run Hw.Computer.fn p.rom x Hw.Computer.start (2 * j)).abs
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ (∀ j, StackOk 255 rom dataWords (M j)) ∧
      ∀ k, let s := P.state (fun i => x (2 * t i + 1)) k
        (M (t k)).pc = .ofNat 12 (loopAddr P) ∧
          (∀ a : Addr, (M (t k)).ram (a.setWidth 16) = s.mem a) ∧ log rom M (t k) = s.out :=
  compile_computer P p hc x _ rfl Hw.Computer.start_abs

end Compiler
