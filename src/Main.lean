import Sw.CompilerCorrect
import Hw.Computer
import SnakeCorrect

/-!
# The end-to-end theorem

The compiled program on the computer circuit behaves as the source program does. This file
composes the compiler proof (`Sw/`) with the hardware proof (`Hw/`). It is the only file that
imports both. `snake_computer` adds the game proof (`app/SnakeCorrect.lean`): the game on the
computer circuit follows the rules of the game.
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
  -- `compile_correct` runs `P` on the ISA with the second-edge input words.
  have h := compile_correct P p hc (fun i => x (2 * i + 1))
  -- Relate the computer run `M` to the ISA run `Ports.run` from the ISA start state.
  have e : M = Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ := by
    -- `obtain` destructures `h` and names its parts, and `-` discards a part. Only the stack
    -- premise `hok` of `compile_correct` is necessary.
    obtain ⟨_, -, hok, -⟩ := h
    -- `funext j` proves two functions equal from their values at every argument `j`.
    funext j
    -- `run_computer` is about `c.abs`, the ISA state of `c`. `← hs` rewrites the start state of
    -- `compile_correct` to `c.abs`, and `hs` rewrites it back in the stack premise `hok`.
    rw [← hs]
    -- `Hw.run_computer` equates the hardware run after `2 * j` edges with `Ports.run` after `j`
    -- instructions. It needs the stack safety condition `hok`.
    exact Hw.run_computer p.rom x c j hp fun i _ => by rw [hs]; exact hok i
  -- Replace `M` with `Ports.run` so `h` closes the goal.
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

-- The premise of `snake_computer` is about the game program that `emit` writes to the ROM.
#guard (Snake.rom Snake.board).toOption.map (·.code) ==
  (compile Snake.Correct.prog).toOption.map (·.code)

/-- The game on the computer circuit follows the rules of the game (`app/SnakeSpec.lean`). `p` is
the compiled program of `Snake.Correct.prog`, the game program for `board`. `M j` is the ISA state
after `2 * j` clock edges from `Hw.Computer.start`, as in `compile_start`. Frame `i` reads the
input word `x (2 * t i + 1)`. At time `t k`, the food sits on a free cell, and the RAM grid shows
the spec game at frame `k`.

The proof composes `compile_start` and `Snake.Correct.follows`. `compile_start` gives the frame
times `t` and states that the RAM below `0x400` at time `t k` equals the source memory. `follows`
gives the food cells and shows that the source memory displays the game. -/
theorem snake_computer (p : Asm.Program) (hc : compile Snake.Correct.prog = .ok p) (x : Nat → Word) :
    let M : Nat → State := fun j =>
      (Hw.Computer.run Hw.Computer.fn p.rom x Hw.Computer.start (2 * j)).abs
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ ∃ foods : Nat → Snake.Spec.Cell, ∀ k,
      let g := Snake.Spec.run Snake.board (fun i => x (2 * t i + 1)) foods k
      g.FoodOk Snake.board ∧
        Snake.Spec.Shows Snake.board Snake.Correct.grid (fun a => (M (t k)).ram (a.setWidth 16)) g := by
  intro M
  -- The game theorem has no stack premise, so `-` discards it.
  obtain ⟨t, ht, -, h⟩ := compile_start _ p hc x
  -- `follows` gives the food cells and the game invariant for the source run with these inputs.
  obtain ⟨foods, hf⟩ := Snake.Correct.follows fun i => x (2 * t i + 1)
  -- `refine` is `exact` with holes `?_`. Each hole becomes a goal: here the claim for frame `k`.
  refine ⟨t, ht, foods, fun k => ?_⟩
  -- `(h k).2.1`: the hardware RAM below `0x400` at `t k` equals the source memory at frame `k`.
  have e : (fun a : Addr => (M (t k)).ram (a.setWidth 16)) =
      (Snake.Correct.prog.state (fun i => x (2 * t i + 1)) k).mem := funext (h k).2.1
  -- Rewrite the hardware RAM to the source memory so `hf k` closes the goal.
  rw [e]; exact hf k

end Compiler
