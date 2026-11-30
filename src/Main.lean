import Sw.CompilerCorrect
import Hw.Computer
import SnakeCorrect

/-!
# The end-to-end theorem

The compiled program on the computer circuit behaves as the source program does. This file
composes the compiler proof (`Sw/`) with the hardware proof (`Hw/`). It is the only file that
imports both. `snake_computer` adds the game proof (`app/SnakeCorrect.lean`). It shows that the
game on the computer circuit follows the rules of the game.
-/

namespace Compiler
open Isa Isa.Ports CoreLang

/-- The compiler is correct on the computer circuit with its memories. The computer starts at a
fetch cycle in a state `c` whose abstraction `c.abs` is the ISA start state. Here `x e` is the
input word of clock edge `e`. `M j` is the ISA state of the computer after `2 * j` clock edges.
Then `compile_correct` holds for `M` and for the second-edge input words `x (2 * i + 1)`.

Next in the proof chain, `compile_start` applies this theorem to the hardware start state.

The proof gets the stack premise before each ISA instruction from `compile_correct`. Then
`Hw.run_computer` equates `M j` with the ISA state after `j` instructions for every `j`. -/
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
  -- `have`, not `obtain`, destructures `h` to get the stack premise `hok` before each instruction.
  -- Thus `h` stays in the context, and `rwa` can close the goal after it rewrites `M`.
  have ⟨_, _, hok, _⟩ := h
  -- `rwa` rewrites the goal with an equality and closes it with a hypothesis of the context (`h`).
  -- `funext` proves two functions equal from their values at every step `j`.
  -- `Hw.run_computer` equates `M j` after `2 * j` clock edges with `Ports.run` after `j`
  -- instructions. `▸` transports a term along an equality. `hs.symm ▸ hok i` rewrites the start
  -- state in `hok i` to `c.abs` for the stack premise of `Hw.run_computer`. `hs ▸ ...` rewrites
  -- `c.abs` in the result back to `⟨0, [], fun _ => 0⟩`, thus `M` matches `h`.
  rwa [show M = Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ from
    funext fun j => hs ▸ Hw.run_computer p.rom x c j hp fun i _ => hs.symm ▸ hok i]

/-- The compiler is correct on the computer from `Hw.Computer.start`, the start state of the
hardware, in which each register and word is 0. Its only premise is that `P` compiles to `p`.

`snake_computer` uses this theorem to run the compiled game from `Hw.Computer.start`.

The proof is one line because `Hw.Computer.start` satisfies both start premises of
`compile_computer`. Its phase is `false`, thus the first cycle is a fetch cycle (`rfl`).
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

/-- The game on the computer circuit follows the rules of the game (`app/SnakeSpec.lean`). Here
`p` is the compiled program of `Snake.Correct.prog` on `board`. `M j` is the ISA state after
`2 * j` clock edges from `Hw.Computer.start`. Frame `i` reads the input word `x (2 * t i + 1)`.
At time `t k`, the food is on a free cell, and the RAM grid shows the spec game at frame `k`.

This is the final end-to-end theorem of the project.

The proof composes `compile_start` and `Snake.Correct.follows`. `compile_start` gives the frame
times `t` and states that the RAM below `0x400` at time `t k` equals the source memory at frame
`k`. `follows` gives the food cells and shows that the source memory displays the game. -/
theorem snake_computer (p : Asm.Program) (hc : compile Snake.Correct.prog = .ok p) (x : Nat → Word) :
    let M : Nat → State := fun j =>
      (Hw.Computer.run Hw.Computer.fn p.rom x Hw.Computer.start (2 * j)).abs
    ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧ ∃ foods : Nat → Snake.Spec.Cell, ∀ k,
      let g := Snake.Spec.run Snake.board (fun i => x (2 * t i + 1)) foods k
      g.FoodOk Snake.board ∧
        Snake.Spec.Shows Snake.board Snake.Correct.grid (fun a => (M (t k)).ram (a.setWidth 16)) g := by
  -- `obtain` destructures an existential or a conjunction into named parts, and `-` discards a
  -- part. `compile_start` gives the frame times `t` and the state agreement `h` at each frame `k`.
  -- The game statement has no stack bound, thus `-` discards the stack premise.
  obtain ⟨t, ht, -, h⟩ := compile_start _ p hc x
  -- `follows` takes the second-edge input words `fun i => x (2 * t i + 1)` sampled at the frame
  -- times `t`. It returns the food cells `foods` and the game invariant `hf` for the source run.
  obtain ⟨foods, hf⟩ := Snake.Correct.follows fun i => x (2 * t i + 1)
  -- `simpa [(h k).2.1] using hf k` simplifies the goal and `hf k` with `(h k).2.1`, then closes
  -- the goal with `hf k`. At each frame `k`, `(h k).2.1` states that the hardware RAM below
  -- `0x400` at time `t k` equals the source memory at frame `k`. Thus `(h k).2.1` rewrites the RAM
  -- lookup in `Shows` directly to the source memory, and `hf k` closes the goal.
  exact ⟨t, ht, foods, fun k => by simpa [(h k).2.1] using hf k⟩

end Compiler
