import Snake
import Harness

/-! # The measurements of Snake

This file measures the program of `Snake.board`: the number of ROM words, the instruction count of
a frame, the maximum stack depth, and the instruction count of `clear_screen`. The `#guard_msgs`
commands check the numbers.
-/

namespace Snake.Test
open Harness

/-! ## Measurements for `board`

A machine run of the board program is slow, because `init` waits 350 ms and `clear_screen` sends
76800 pixels. Thus the frames run with the game of `board`, but with a library for a screen of
1 x 1 pixels and 0 iterations of `wait`. `wait(10)` with `boardTurns` then adds exactly 125000
instructions to each frame. The instruction count of `clear_screen` is `K + h * (R + w * C)` for a
screen of `w` x `h` pixels: three small screens determine `K`, `R`, and `C`. -/

/-- The game of `board` with the library for 1 x 1 pixels, and a `setup` that puts a second food
in front of the head. Thus the first move eats it. This `setup` comes after the game, thus it
shadows the `setup` of the game. -/
def quick : Except String Lang.Program := Lang.parse (Lang.library 1 1 0) (game board ++ "
fun setup():
  random = 0xACE1
  start()
  grid[START + 3] = FOOD")

def waitOnly (t ms : Nat) : Except String Lang.Program :=
  Lang.parse (Lang.library 1 1 t) s!"fun setup():\n  skip\nfun loop(key):\n  wait({ms})"

def clearOnly (w h : Nat) : Except String Lang.Program :=
  Lang.parse (Lang.library w h 0) "fun setup():\n  clear_screen()\nfun loop(key):\n  skip"

/-- The instruction counts of `setup` and of each frame, and the maximum stack depth. -/
def run (p : Except String Lang.Program) (n : Nat) : List Nat × Nat :=
  match p >>= Lang.lower >>= fun P => frames P (fun _ => 0) n with
  | .ok r => (r.instrs, r.depth)
  | .error _ => ([], 0)

/-- `n` instructions, and their duration at 12.5 million instructions per second. -/
def ms (n : Nat) : String := let c := n / 125; s!"{n} ({c / 100}.{c % 100 / 10}{c % 10} ms)"

/-- The instruction count of `setup` with `clear_screen` on a screen of `w` x `h` pixels. -/
def clearRun (w h : Nat) : Nat := (run (clearOnly w h) 0).1.headD 0

/-- `K + h * (R + w * C)`, from the screens 1 x 1, 2 x 1, and 1 x 2. -/
def clearFormula (w h : Nat) : Nat :=
  clearRun 1 1 + (h - 1) * (clearRun 1 2 - clearRun 1 1) +
    (w - 1) * h * (clearRun 2 1 - clearRun 1 1)

-- The formula is exact on two more screens.
#guard [(3, 3), (16, 8)].all fun (w, h) => clearRun w h == clearFormula w h

/-- info: ROM words: 967
1 ms of wait: 12516 instructions
frame, no move: 125290 (10.02 ms)
frame, move: 248745 (19.89 ms)
frame, food: 250547 (20.04 ms)
maximum stack: 11
clear_screen: 17977808 (1438.22 ms) -/
#guard_msgs in
#eval do
  let rom := (rom board).map fun (p : Asm.Program) => p.code.length
  -- Frame 14 is the first move, and it eats the food. Frame 29 is a move without food.
  let (q, depth) := run quick 30
  let w (t ms : Nat) := (run (waitOnly t ms) 1).1.getD 1 0
  let extra := w boardTurns 10 - w 0 10
  IO.println s!"ROM words: {rom.toOption.getD 0}"
  IO.println s!"1 ms of wait: {w boardTurns 2 - w boardTurns 1} instructions"
  IO.println s!"frame, no move: {ms (((q.drop 1).filter (· < 1000)).foldl max 0 + extra)}"
  IO.println s!"frame, move: {ms (q.getD 30 0 + extra)}"
  IO.println s!"frame, food: {ms (q.getD 15 0 + extra)}"
  IO.println s!"maximum stack: {depth}"
  IO.println s!"clear_screen: {ms (clearFormula 320 240 - (run (waitOnly 0 0) 0).1.headD 0)}"

end Snake.Test
