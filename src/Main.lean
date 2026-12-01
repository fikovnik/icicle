import Sw.CompilerCorrect
import Hw.Computer

/-!
# The end-to-end theorem

The compiled program on the computer circuit behaves as the source program does. This file
composes the compiler proof (`Sw/`) with the hardware proof (`Hw/`). It is the only file in `src/`
that imports both. Game-specific theorems (`app/SnakeCorrect.lean` and `app/PongCorrect.lean`)
import this file to lift their game proofs onto the computer circuit.
-/

namespace Compiler
open Isa Isa.Ports CoreLang

/-- The compiler is correct on the computer circuit with its memories. The computer starts at a
fetch cycle in a state `c` whose abstraction `c.abs` is the ISA start state. Here `x e` is the
input word of clock edge `e`, `C e` is the hardware state after `e` clock edges, and `M j` is the
ISA state after `2 * j` clock edges.

Then two properties hold:

* At every clock edge `e` (both even execute edges and odd fetch edges), each hardware output
  register `io` (`ctl`, `mosi`, `sck`) holds `portVal` of the port-write log `log rom M (e / 2)`.
  In particular, the output pins never glitch on odd fetch edges and always reflect the exact
  write log.
* `compile_correct` holds for `M` and for the second-edge input words `x (2 * i + 1)`.

Next in the proof chain, `end_to_end` applies this theorem to the hardware start state.

The proof gets the stack premise before each ISA instruction from `compile_correct`, equates `M j`
with `Ports.run` through `Hw.run_computer`, and combines `Hw.run_io_odd` (for odd edges) with
`ram_eq_portVal` (for even edges). -/
theorem compile_computer (P : Program) (p : Asm.Program) (hc : compile P = .ok p)
    (x : Nat → Word) (c : Hw.Computer.State) (hp : c.regs.phase = false)
    (hs : c.abs = ⟨0, [], fun _ => 0⟩) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let C : Nat → Hw.Computer.State := Hw.Computer.run Hw.Computer.fn p.rom x c
    let M : Nat → State := fun j => (C (2 * j)).abs
    (∀ e, ∀ q : Port, (C e).io (q.addr.setWidth 2) = portVal (log rom M (e / 2)) q) ∧
      ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧
        (∀ j, StackOk 255 rom dataWords (M j) ∧
          ((M j).pc = .ofNat 12 (loopAddr P) ↔ ∃ k, j = t k)) ∧
        ∀ k, let s := P.state (fun i => x (2 * t i + 1)) k
          (∀ a : Addr, (M (t k)).ram (a.setWidth 16) = s.mem a) ∧ log rom M (t k) = s.out := by
  intro rom C M
  -- `compile_correct` runs `P` on the ISA with the input words of the second clock edges.
  have h := compile_correct P p hc (fun i => x (2 * i + 1))
  -- `have` destructures `h` to get the per-instruction invariant `hinv`, but does not consume `h`.
  -- Thus `h` stays in the context, and `hM.symm ▸ h` can close the second goal directly.
  have ⟨_, _, hinv, _⟩ := h
  -- `funext` proves two functions equal from their values at every step `j`.
  -- `Hw.run_computer` equates `M j` after `2 * j` clock edges with `Ports.run` after `j`
  -- instructions. `▸` transports a term along an equality. `hs.symm ▸ (hinv i).1` rewrites the
  -- start state in `StackOk` to `c.abs` for `Hw.run_computer`. `hs ▸ ...` rewrites `c.abs` in the
  -- result back to `⟨0, [], fun _ => 0⟩`, thus `M` matches `h`.
  have hM : M = Ports.run rom (fun i => x (2 * i + 1)) ⟨0, [], fun _ => 0⟩ :=
    funext fun j => hs ▸ Hw.run_computer p.rom x c j hp fun i _ => hs.symm ▸ (hinv i).1
  -- `refine` is `exact` with a hole `?_` for the pin-register goal. `hM.symm ▸ h` closes the
  -- rest.
  refine ⟨fun e q => ?_, hM.symm ▸ h⟩
  -- Every clock edge `e` has the same port registers as the even edge `2 * (e / 2)`.
  -- `rcases` splits `e % 2 = 0 ∨ e % 2 = 1` into the even and odd cases.
  have hio : (C e).io = (C (2 * (e / 2))).io := by
    have hdiv := Nat.div_add_mod e 2
    rcases Nat.mod_two_eq_zero_or_one e with hm | hm
    -- Even clock edge (`e = 2 * (e / 2)`): both sides are the same edge.
    · exact congrArg (fun n => (C n).io) (by omega)
    -- Odd clock edge (`e = 2 * (e / 2) + 1`): `Hw.run_io_odd` keeps the port registers from the
    -- even edge.
    · rw [show (C e).io = (C (2 * (e / 2) + 1)).io from congrArg (fun n => (C n).io) (by omega)]
      exact Hw.run_io_odd p.rom x c (e / 2) hp
  -- Each output port `q` (`0x400..0x402`) reads directly from `io` in `State.abs.ram`.
  have hport : ∀ s : Hw.Computer.State, s.io (q.addr.setWidth 2) = s.abs.ram (q.addr.setWidth 16) :=
    fun s => by cases q <;> rfl
  -- Step from edge `e` to the even edge `2 * (e / 2)`, switch to `M` and `Ports.run`, and apply
  -- `ram_eq_portVal`.
  rw [hio, hport, show (C (2 * (e / 2))).abs = M (e / 2) from rfl, hM]
  exact ram_eq_portVal rom (fun i => x (2 * i + 1)) (e / 2) q

/-- The compiler is correct on the computer from `Hw.Computer.start` with arbitrary initial memory
read latches `ir`, `c`, and `m` (as in the Verilog module `machine`, which does not initialize
them). Its only premise is that `P` compiles to `p`.

Game proofs in `app/` (`Snake.Correct.snake_computer`, `Pong.Correct.pong_computer`) use this
theorem to run compiled games from hardware startup.

The proof is one line because `{ Hw.Computer.start with ir, c, m }` satisfies both start premises
of `compile_computer`. Its phase is `false` (`rfl`), and `Hw.Computer.start_abs_read` gives the
ISA start state. -/
theorem end_to_end (P : Program) (p : Asm.Program) (hc : compile P = .ok p) (x : Nat → Word)
    (ir c m : Word) :
    let rom : PAddr → Word := fun pc => p.rom (pc.setWidth 11)
    let C : Nat → Hw.Computer.State :=
      Hw.Computer.run Hw.Computer.fn p.rom x { Hw.Computer.start with ir, c, m }
    let M : Nat → State := fun j => (C (2 * j)).abs
    (∀ e, ∀ q : Port, (C e).io (q.addr.setWidth 2) = portVal (log rom M (e / 2)) q) ∧
      ∃ t : Nat → Nat, (∀ k, t k < t (k + 1)) ∧
        (∀ j, StackOk 255 rom dataWords (M j) ∧
          ((M j).pc = .ofNat 12 (loopAddr P) ↔ ∃ k, j = t k)) ∧
        ∀ k, let s := P.state (fun i => x (2 * t i + 1)) k
          (∀ a : Addr, (M (t k)).ram (a.setWidth 16) = s.mem a) ∧ log rom M (t k) = s.out :=
  compile_computer P p hc x { Hw.Computer.start with ir, c, m } rfl (Hw.Computer.start_abs_read ir c m)

-- The end-to-end theorem uses only the three permitted Lean axioms.
/-- info: 'Compiler.end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms end_to_end

end Compiler
