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

/-- The correctness of the compiler on the computer with its memories. The computer starts at a
fetch cycle, in a state that abstracts to the ISA start state, and `x e` is the input word of the
clock edge `e`. `M j` is the ISA state of the computer after `2 * j` clock edges. Then the
statement of `compile_correct` holds for `M` and for the input words at the second edge of each
instruction, `x (2 * i + 1)`.

The proof: `compile_correct` gives the stack premise before each instruction of the ISA run. Thus
`Hw.run_computer` shows that `M j` is the ISA state after `j` instructions, for each `j`. -/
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
  -- `compile_correct` runs `P` on the ISA with the input words of the second clock edges.
  have h := compile_correct P p hc (fun i => x (2 * i + 1))
  -- Relate the computer run `M` to the ISA run `Ports.run` from the ISA start state.
  have e : M = Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ := by
    -- `obtain` destructures `h` and names its parts, and `-` discards a part. Only the stack
    -- premise `hok` of `compile_correct` is necessary.
    obtain ⟨_, -, hok, -⟩ := h
    -- `funext j` proves the equality of two functions from their equality at each argument `j`.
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

/-- The correctness of the compiler on the computer from `Hw.Computer.start`, the start state of
the module `machine`: each register and each word is 0. The statement is the statement of
`compile_computer` for this state, and its only premise is that `P` compiles to `p`.

The proof is one line, because `Hw.Computer.start` satisfies the two start premises of
`compile_computer`. Its phase is `false`, thus the first cycle is a fetch cycle, and `rfl` proves
it. `Hw.Computer.start_abs` gives the ISA start state. -/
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
of the computer after `2 * j` clock edges from `Hw.Computer.start`, as in `compile_start`. Frame
`i` reads the input word `x (2 * t i + 1)`. At time `t k`, the food is on a free cell of the
field, and the grid in the RAM shows the game of the spec at frame `k`.

The proof composes `compile_start` and `Snake.Correct.follows`. `compile_start` gives the frame
times `t`, and at time `t k` the RAM below `0x400` equals the memory of the source run. `follows`
gives the food cells, and the memory of the source run shows the game. -/
theorem snake_computer (p : Asm.Program) (hc : compile Snake.Correct.prog = .ok p) (x : Nat → Word) :
    let M : Nat → State := fun j =>
      (Hw.Computer.run Hw.Computer.fn p.rom x Hw.Computer.start (2 * j)).abs
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ ∃ foods : Nat → Snake.Spec.Cell, ∀ k,
      let g := Snake.Spec.run Snake.board (fun i => x (2 * t i + 1)) foods k
      g.FoodOk Snake.board ∧
        Snake.Spec.Shows Snake.board Snake.Correct.grid (fun a => (M (t k)).ram (a.setWidth 16)) g := by
  intro M
  -- The claim of the game has no stack premise, thus `-` discards it.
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
