import Snake
import Lang.Display
import Isa.Stack

/-!
# Snake tests

These tests run `Snake.sim` in two ways with the same input words:

* Source run: `Lang.step` on the core program. The display model in `Lang/Display.lean` samples
  the port variable pins after each step.
* Machine run: the compiled program on `Isa.Ports.step`. The display model samples the port
  word pins after each instruction.

The input maps each button read index to an input word, and both runs stop immediately before
the same read. A picture captures the screen at a read. It shows the status-row hearts and
score plus one character per field cell.
-/

namespace Snake.Test
open Isa Lang

/-! ## The screen -/

/-- The display model from `Lang/Display.lean`, paired with a pixel array of width `w`.
`Display.see` wraps `px` in another closure on every pixel write, so reads traverse all those
closures. To stay fast on long runs, reads use the array instead. -/
structure Screen where
  d : Display := {}
  px : Array Nat

/-- A black screen of `w` x `h` pixels. -/
def Screen.new (w h : Nat) : Screen := { px := Array.replicate (w * h) 0 }

/-- The display samples the pins `p`. If the display writes a pixel, the array stores the pixel,
and `px` of the display reads from the array. The display writes a pixel only in the command
`0x2C`, after the second byte of the pixel. A pixel outside the screen does not go into the
array. -/
def Screen.see (w : Nat) (s : Screen) (p : Pins) : Screen :=
  let d := s.d.see p
  if d.cmd == 0x2C && s.d.args.length == 1 && d.args.isEmpty && s.d.x < w then
    let a := s.px.setIfInBounds (s.d.y * w + s.d.x) (d.px s.d.x s.d.y)
    { d := { d with px := fun i j => if i < w then a.getD (j * w + i) 0 else 0 }, px := a }
  else { s with d }

/-! ## The runs -/

/-- The record of a run. The lists have the newest item first. -/
structure Run where
  /-- Number of source steps or machine instructions. -/
  steps : Nat := 0
  /-- The number of button reads. -/
  reads : Nat := 0
  /-- Each write of a data word: the data address in the compiler layout, and the machine word. -/
  writes : List (Nat × Word) := []
  scr : Screen
  /-- A snapshot of the display at each read that the test selects. -/
  shots : List (Nat × Display) := []
  /-- Why the run stopped: `read` (at the last read), `trap`, `wrong`, `end`, `halt`, or `fuel`. -/
  stop : String := "fuel"
  /-- The machine run only: `StackOk 255` was true before each instruction. -/
  ok : Bool := true
  /-- The machine run only: the instruction index of each read. -/
  readAt : List Nat := []
  /-- The machine run only: `dc` and `mosi` at each rising edge of `sck`. -/
  edges : List (Bool × Bool) := []

/-- Data address and word size of each variable, from the compiler memory layout. -/
abbrev Slots := List (Name × Nat × Nat)

def Slots.of (P : Lang.Program) : Slots := Compile.layout P.vars 0

/-- The data address and the size in words of `x`, or `(0, 0)` if the program has no `x`. -/
def Slots.get (ss : Slots) (x : Name) : Nat × Nat := (ss.lookup x).getD (0, 0)

/-- Store that reads each variable from `mem` using the compiler layout addresses. Port words
sit at addresses 1024 to 1026. -/
def storeOf (ss : Slots) (mem : Array Val) : Store := fun x i =>
  let (a, n) := ss.get x
  if i < n then mem.getD (a + i) .unit else .unit

/-- The machine word of a value. -/
def enc : Val → Word
  | .u16 w => w | .bool true => 1 | .bool false => 0 | .unit => 0

/-- The word that the step from `c` writes: the variable, the index, and the data address. Only
`set`, `setIdx`, `input`, and a return from a call write a word. -/
def target (P : Lang.Program) (ss : Slots) (c : Lang.Config) : Option (Name × Nat × Nat) :=
  match c.1 with
  | .run (.set x _) :: _ | .run (.input x) :: _ | .ret x _ :: _ => some (x, 0, (ss.get x).1)
  | .run (.setIdx x i _) :: _ => match i.eval P.ctx c.2 with
    | .ok (.u16 w) => some (x, w.toNat, (ss.get x).1 + w.toNat)
    | _ => none
  | _ => none

/-- Execute at most `k` source steps. Button read `n` receives `inp n`, and the run stops
immediately before read `last`. After each step, the runner copies the written word into `mem`.
A step writes at most one word, which `target` identifies. The display samples the pins only
after a port-word write, because sampling unchanged pins does not change the display. -/
def source (P : Lang.Program) (ss : Slots) (w : Nat) (inp : Nat → Word) (shot : Nat → Bool)
    (last : Nat) : Nat → List Item → Array Val → Run → Run
  | 0, _, _, r => r
  | _, [], _, r => { r with stop := "end" }
  | k + 1, l, mem, r =>
    let σ := storeOf ss mem
    let input := match l with | .run (.input _) :: _ => true | _ => false
    if input && r.reads == last then { r with stop := "read" } else
    let r := if input && shot r.reads then { r with shots := (r.reads, r.scr.d) :: r.shots } else r
    match step P (inp r.reads) (l, σ) with
    | .ok (l', σ') =>
      let (mem, ws) := match target P ss (l, σ) with
        | some (x, i, a) => let v := σ' x i; (mem.set! a v, [(a, enc v)])
        | none => (mem, [])
      let port := ws.any (·.1 ≥ 1024)
      source P ss w inp shot last k l' mem
        { r with steps := r.steps + 1, reads := if input then r.reads + 1 else r.reads,
                 writes := ws ++ r.writes,
                 scr := if port then r.scr.see w (pins (storeOf ss mem)) else r.scr }
    | .trap => { r with stop := "trap" }
    | .wrong => { r with stop := "wrong" }

/-- The source run of the game for `c`, for at most `k` steps. -/
def sourceRun (c : Config) (inp : Nat → Word) (shot : Nat → Bool) (last k : Nat) :
    Except String Run := do
  let P ← program c
  let ss := Slots.of P
  let mem := P.vars.foldl (fun m v =>
    (List.range v.size).foldl (fun m i => m.set! ((ss.get v.name).1 + i) v.ty.zero) m)
    (Array.replicate 1028 Val.unit)
  return source P ss c.width inp shot last k [.run P.main] mem { scr := .new c.width c.height }

/-- The stack premise of an instruction is a predicate on the states before and after
`Ports.step`. As a result, the machine run does not execute `Isa.step` a second time. The proof
is `Iff.rfl`: `Ports.step` is `Isa.step` with a new RAM, so both stacks are definitionally
equal. -/
theorem stackOk_iff (rom : PAddr → Word) (x : Word) (s : State) :
    StackOk 255 rom Ports.dataWords s ↔
      (decode (rom s.pc)).needs ≤ s.stack.length ∧ (Ports.step rom x s).stack.length ≤ 255 :=
  Iff.rfl

/-- Execute at most `k` instructions, where `dec` holds the decoded instruction for each ROM
word. Button read `n` is an `lw` at the input address and receives `inp n`. The world writes
that word after the preceding instruction. The run stops immediately before read `last` or at a
halt loop `jmp 0`. After each instruction, `mem` records updated data words. An instruction
writes at most one data word (from `swa` or `sw`), and the world writes the input word. `q`
holds the pins before the instruction, and `ok` tests `StackOk 255` via `stackOk_iff`. -/
def machine (rom : PAddr → Word) (dec : Array Instr) (w : Nat) (inp : Nat → Word)
    (shot : Nat → Bool) (last : Nat) : Nat → State → Array Word → Ports.Pins → Run → Run
  | 0, _, _, _, r => r
  | k + 1, s, mem, q, r =>
    let i := dec.getD (s.pc.setWidth 11).toNat .nop
    if i == .jmp 0 then { r with stop := "halt" } else
    let input := match i, s.stack with | .lw, a :: _ => a == Ports.inAddr | _, _ => false
    if input && r.reads == last then { r with stop := "read" } else
    let r := if input && shot r.reads then { r with shots := (r.reads, r.scr.d) :: r.shots } else r
    let reads := if input then r.reads + 1 else r.reads
    let s' := Ports.step rom (inp reads) s
    let wa := match i, s.stack with
      | .swa a, _ :: _ => [a.toNat] | .sw, _ :: a :: _ => [a.toNat] | _, _ => []
    let ws := (wa.filter (· < 1028)).map fun a => (a, s'.ram (.ofNat 16 a))
    let mem := (ws.foldl (fun m (a, v) => m.set! a v) mem).set! 0x403 (s'.ram Ports.inAddr)
    let s' := { s' with ram := fun a => mem.getD a.toNat 0 }
    let p := Ports.pins s'
    machine rom dec w inp shot last k s' mem p
      { r with steps := r.steps + 1, reads, writes := ws ++ r.writes
               scr := if p == q then r.scr else r.scr.see w ⟨p.dc, p.mosi, p.sck⟩
               ok := r.ok && i.needs ≤ s.stack.length && s'.stack.length ≤ 255
               readAt := if input then r.steps :: r.readAt else r.readAt
               edges := if p.sck && !q.sck then (p.dc, p.mosi) :: r.edges else r.edges }

/-- Machine run of the compiled game for `c`, limited to `k` instructions. The ROM uses an
array because `Asm.Program.rom` re-encodes the entire program on every ROM read. -/
def machineRun (c : Config) (inp : Nat → Word) (shot : Nat → Bool) (last k : Nat) :
    Except String Run := do
  let p ← rom c
  let a := (p.code.map encode).toArray
  let start : State := ⟨0, [], fun _ => 0⟩
  return machine (fun pc => a.getD (pc.setWidth 11).toNat 0) (a.map decode) c.width inp shot last
    k start (Array.replicate 1028 0) (Ports.pins start) { scr := .new c.width c.height }

/-! ## The pictures -/

/-- Character for a color: `.` black, `o` body, `@` head, and `r`, `y`, `c` for red, yellow,
and cyan food. `#` is dark red, `-` is gray, `W` is white, and `?` is any other color. A hit
paints the head red. -/
def colorChar : Nat → Char
  | 0x0000 => '.' | 0x03E0 => 'o' | 0x07E0 => '@' | 0xF800 => 'r' | 0xFFE0 => 'y'
  | 0x07FF => 'c' | 0x8000 => '#' | 0x4208 => '-' | 0xFFFF => 'W' | _ => '?'

/-- Character for field cell `(x, y)`: its pixel color, or `?` if its pixels differ in
color. -/
def cellChar (c : Config) (d : Display) (x y : Nat) : Char :=
  let n := 2 ^ c.shift
  let ks := (List.range n).flatMap fun i => (List.range n).map fun j =>
    d.px (x * n + i) (5 * c.unit + 1 + y * n + j)
  match ks with
  | k :: rest => if rest.all (· == k) then colorChar k else '?'
  | [] => '?'

/-- The digit at the left edge `x` of the status row, or `?`. The test samples one pixel of each
segment: the unit in the middle of the segment, which no other segment covers. -/
def digitChar (c : Config) (d : Display) (x : Nat) : Char :=
  let on (i j : Nat) : Bool := d.px (x + i * c.unit) (1 + j * c.unit) == 0xFFFF
  let m := [on 1 0, on 2 1, on 2 3, on 1 4, on 0 3, on 0 1, on 1 2].zipIdx.foldl
    (fun m (b, i) => if b then m + 2 ^ i else m) 0
  match [0x3F, 0x06, 0x5B, 0x4F, 0x66, 0x6D, 0x7D, 0x07, 0x7F, 0x6F].idxOf? m with
  | some k => Char.ofNat (48 + k)
  | none => '?'

/-- Heart `i`: `H` if red, `-` if gray, otherwise `?`. The test samples one pixel from the full
row of the heart. -/
def heartChar (c : Config) (d : Display) (i : Nat) : Char :=
  match d.px (c.unit + i * 6 * c.unit + 2 * c.unit) (2 * c.unit) with
  | 0xF800 => 'H' | 0x4208 => '-' | _ => '?'

/-- Screen picture: the three hearts and score, followed by one line per field row. -/
def picture (c : Config) (d : Display) : String :=
  let digits := (List.range 3).reverse.map fun k => digitChar c d (c.width - (k + 1) * 4 * c.unit)
  let status := String.ofList ((List.range 3).map (heartChar c d)) ++ " " ++ String.ofList digits
  "\n".intercalate (status :: (List.range c.rows).map fun y =>
    String.ofList ((List.range c.cols).map fun x => cellChar c d x y))

/-- The pixels of the status row, one character for each pixel. -/
def statusRow (c : Config) (d : Display) : String :=
  "\n".intercalate ((List.range (5 * c.unit + 1)).map fun y =>
    String.ofList ((List.range c.width).map fun x => colorChar (d.px x y)))

/-- Run pictures at the selected reads, in read order. -/
def Run.pictures (r : Run) (c : Config) : List (Nat × String) :=
  r.shots.reverse.map fun (k, d) => (k, picture c d)

/-! ## 1. Source-run scenario

The input word button bits are UP 4, RIGHT 8, DOWN 16, and LEFT 32. Each tap holds a button for
only one read. That also shows that the game remembers a short press until the move. A move
takes 20 reads, or 19 reads from score 10 onward. Food positions come from the shift register,
which steps on every read. As a result, the run determines every food cell and the taps steer
the snake to them.

* Read 20: LEFT points back into the neck and has no effect.
* Reads 220 to 700: the snake eats red (1 point), red, cyan (5 points), yellow (2 points), and
  red food. The score carries from 9 to 10, and the snake reaches the maximum 8-cell length of
  the `sim` ring buffer.
* Read 909: the snake eats yellow food but stays at 8 cells.
* Read 966: DOWN turns the head into its own body. The next life begins at read 985.
* Reads 985 to 1099: the snake eats yellow food and reaches 4 cells. At read 1099, DOWN turns
  the head into the tail cell. Because the tail vacates that cell on the same move, the move is
  legal. The next move hits the bottom wall, and the next life starts at read 1137.
* From read 1137: with no button pressed, the snake hits the right wall. This is the third hit,
  so the game is over starting at read 1384.
* Reads 1384 to 1386: RIGHT stays pressed when the game ends. The game waits until all buttons
  release, so the game-over screen stays visible at read 1388. The tap at read 1391 then starts
  a new game, with its first read at 1392. -/

def taps : List (Nat × Word) :=
  [(20, 32), (220, 16), (240, 32), (320, 16), (340, 8), (400, 4), (420, 32), (440, 4), (500, 32),
   (620, 16), (700, 8), (852, 4), (909, 8), (928, 4), (947, 32), (966, 16), (985, 16), (1023, 8),
   (1061, 4), (1080, 32), (1099, 16), (1384, 8), (1385, 8), (1386, 8), (1391, 8)]

/-- The input word of the button read `n`. -/
def tap (n : Nat) : Word := (taps.lookup n).getD 0

/-- The reads with a picture in the test. -/
def moments : List Nat :=
  [0, 40, 220, 400, 500, 700, 890, 909, 966, 985, 1099, 1118, 1137, 1384, 1388, 1392]

/-- The last read of the scenario. -/
def last : Nat := 1393

/-- Formatted pictures from a run, each preceded by its read number. -/
def Run.show (r : Run) : String :=
  "\n".intercalate ((r.pictures sim).map fun (k, p) => s!"read {k}:\n{p}\n")

/-! ## 2. The scenario on the machine

The machine run gets the same taps. It must stop at the same read, with the same writes in the
same order, with `StackOk 255` before each instruction, and with the same pictures. One `#eval`
does the two runs, because Lean evaluates a constant again at each use. -/

/-- Result of comparing source run `s` against machine run `m`. -/
def agree (s m : Run) : String :=
  if m.stop != "read" then s!"the machine run stops with {m.stop}"
  else if !m.ok then "StackOk 255 is false before an instruction"
  else if m.writes != s.writes then "the writes differ"
  else if m.pictures sim != s.pictures sim then "the pictures differ"
  else if m.shots.isEmpty then "machine: the same writes, and StackOk 255 before each instruction"
  else "machine: the same writes, StackOk 255 before each instruction, and the same pictures"

-- Source-run pictures at the `moments` reads, the initial status-row pixels, and the
-- comparison with the machine run.
/-- info: read 0:
HHH 000
................
................
.oo@..........r.
................
................

read 40:
HHH 000
................
................
...oo@........r.
................
................

read 220:
HHH 001
................
................
...........ooo@.
..........r.....
................

read 400:
HHH 007
............y...
................
................
..........oo....
..........ooo@..

read 500:
HHH 009
............@...
............o...
............o...
............oo..
......r.....oo..

read 700:
HHH 010
......oooo......
......o.......y.
......o.........
......o.........
......@.........

read 890:
HHH 010
................
..............y.
..............@.
..............o.
.........oooooo.

read 909:
HHH 012
...............r
..............@.
..............o.
..............o.
..........ooooo.

read 966:
HHH 013
..............@o
..............oo
..............o.
.............ro.
.............oo.

read 985:
HH- 013
................
................
.oo@............
................
.....y..........

read 1099:
HH- 015
...............r
................
................
....@o..........
....oo..........

read 1118:
HH- 015
...............r
................
................
....oo..........
....@o..........

read 1137:
H-- 015
................
.............c..
.oo@............
................
................

read 1384:
--- 015
################
################
################
################
################

read 1388:
--- 015
################
################
################
################
################

read 1392:
HHH 000
................
.........r......
.oo@............
................
................

................................
..r.r...r.r...r.r...WWW.WWW.WWW.
.rrrrr.rrrrr.rrrrr..W.W.W.W.W.W.
..rrr...rrr...rrr...W.W.W.W.W.W.
...r.....r.....r....W.W.W.W.W.W.
....................WWW.WWW.WWW.

machine: the same writes, StackOk 255 before each instruction, and the same pictures
-/
#guard_msgs in
#eval match sourceRun sim tap moments.contains last 2000000,
    machineRun sim tap moments.contains last 3000000 with
  | .ok s, .ok m =>
    let band := match s.shots.getLast? with | some (_, d) => statusRow sim d | none => ""
    IO.println (if s.stop == "read" then s!"{s.show}\n{band}\n\n{agree s m}" else s.stop)
  | .error e, _ | _, .error e => IO.println e

/-! ## 3. No trap

A run with pseudo-random button words must not trap, in the source and on the machine, and the
two runs must agree. The run here has 500 reads, because a run of 1000 reads takes 11 s. A longer
run is in `build/snake-options/`, which is not in git. -/

/-- Input word for read `n`: on one read in four, a pseudo-random subset of the six buttons,
otherwise no buttons. Uses Knuth multiplicative hashing. -/
def noise (n : Nat) : Word :=
  let h := (n * 2654435761 + 12345) % 4294967296
  if h / 16777216 % 4 == 0 then .ofNat 16 (h / 256 % 64) else 0

/-- Counts of games, hits, and moves in source run `r` of `sim`, derived from writes to
`hearts`, `len`, and `dir`. A new game writes 3 to `hearts`, and a hit writes a smaller number.
Each start of the snake writes 3 to `len`, and every move or start writes `dir`. -/
def counts (r : Run) : String :=
  match program sim with
  | .ok P =>
    let (h, l, d) := ((Compile.place P "hearts").1, (Compile.place P "len").1,
      (Compile.place P "dir").1)
    let n (f : Nat × Word → Bool) := (r.writes.filter f).length
    let starts := n fun (a, v) => a == l && v == 3
    s!"{n fun (a, v) => a == h && v == 3} games, {n fun (a, v) => a == h && v != 3} hits, \
      {n (·.1 == d) - starts} moves"
  | .error e => e

/-- info: read: 500 reads, 2 games, 3 hits, 24 moves
machine: the same writes, and StackOk 255 before each instruction
-/
#guard_msgs in
#eval match sourceRun sim noise (fun _ => false) 500 5000000,
    machineRun sim noise (fun _ => false) 500 5000000 with
  | .ok s, .ok m => IO.println s!"{s.stop}: {s.reads} reads, {counts s}\n{agree s m}"
  | .error e, _ | _, .error e => IO.println e

/-! ## 4. The limits of the board program

The compiler reports an error above a limit. These lines show the margin to the limits: 2048 ROM
words, 1024 data words, and 255 stack words. -/

#guard match program board, rom board with
  | .ok P, .ok p => (p.code.length, Compile.words P.vars, Compile.stackBound P) == (1894, 345, 35)
  | _, _ => false

/-! ## 5. Board test bench input

`Emit.lean` emits a test bench that runs the `sim` ROM on the Verilog module `board` with
`benchTaps` before read 60. The bench compares every byte on the SPI pins against the bytes
from the machine run here. The Verilog simulator runs roughly 6000 instructions per second, and
game startup takes 185000 instructions. Because of that, the bench covers only startup and
three moves: DOWN at read 20 and RIGHT at read 40. -/

def benchTaps : List (Nat × Word) := [(20, 16), (40, 8)]

/-- The bytes that the display receives from the rising edges `es` of `sck`, the oldest edge first:
8 bits for each byte, bit 7 first. Each byte has the `dc` level of its last bit, because the
display samples `dc` with the last bit. -/
def bytes : List (Bool × Bool) → List (Bool × Nat)
  | e0 :: e1 :: e2 :: e3 :: e4 :: e5 :: e6 :: e7 :: es =>
    let bs := [e0, e1, e2, e3, e4, e5, e6, e7]
    (e7.1, bs.foldl (fun v (_, b) => 2 * v + b.toNat) 0) :: bytes es
  | _ => []

/-- The button pin of a tap. -/
def pin : Word → String
  | 4 => "BTN_UP" | 8 => "BTN_RIGHT" | 16 => "BTN_DOWN" | 32 => "BTN_LEFT" | _ => ""

/-- Test bench stimulus for `taps`: a pin and an instruction duration per segment, in
`Hw.Board.bench` format. `ts` lists the instruction index of each read (oldest first), and
`stop` is the final instruction. A tap at read `n` holds its button from the midpoint of reads
`n - 1` and `n` to the midpoint of reads `n` and `n + 1`. The board synchronizers delay a
button by one instruction, and reads in the bench run are at least 173 instructions apart. -/
def presses (taps : List (Nat × Word)) (ts : List Nat) (stop : Nat) : List (String × Nat) :=
  let mid (n : Nat) := (ts.getD (n - 1) 0 + ts.getD n 0) / 2
  let (t, ps) := (taps.filter (·.1 + 1 < ts.length)).foldl (fun (t, ps) (n, w) =>
    let (a, b) := (mid n, mid (n + 1))
    (b, ps ++ [("", a - t), (pin w, b - a)])) (0, [])
  ps ++ [("", stop - t)]

/-- Expected display bytes and stimulus for the test bench, from running `sim` on the machine
with `benchTaps` before read 60. -/
def bench : Except String (List (Bool × Nat) × List (String × Nat)) := do
  let m ← machineRun sim (fun n => (benchTaps.lookup n).getD 0) (fun _ => false) 60 1000000
  if m.stop != "read" then throw s!"the machine run stops with {m.stop}"
  return (bytes m.edges.reverse, presses benchTaps m.readAt.reverse m.steps)

end Snake.Test
