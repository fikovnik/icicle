import Snake
import Lang.Display
import Isa.Stack

/-!
# The tests of Snake

The tests run the game `Snake.sim` in two ways, with the same input words:

* The source run: `Lang.step` on the core program. The display model of `Lang/Display.lean`
  samples the pins of the port variables after each step.
* The machine run: the compiled program on `Isa.Ports.step`. The display model samples the pins
  of the port words after each instruction.

The input maps the index of each button read to an input word. The two runs stop immediately
before the same read. A picture shows the screen at a read: the hearts and the score of the
status row, and one character for each cell of the field.
-/

namespace Snake.Test
open Isa Lang

/-! ## The screen -/

/-- The display model of `Lang/Display.lean`, and its pixels in an array with `w` pixels per row.
`Display.see` wraps `px` in one more closure for each pixel write, and a read goes through all the
closures. Thus a long run reads the pixels from the array. -/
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
  /-- The number of source steps or of instructions. -/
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

/-- The data address and the size in words of each variable, from the memory layout of the
compiler. -/
abbrev Slots := List (Name × Nat × Nat)

def Slots.of (P : Lang.Program) : Slots := Compile.layout P.vars 0

/-- The data address and the size in words of `x`, or `(0, 0)` if the program has no `x`. -/
def Slots.get (ss : Slots) (x : Name) : Nat × Nat := (ss.lookup x).getD (0, 0)

/-- The store that reads each variable from `mem`, at the data addresses of the compiler layout.
The port words are at the addresses 1024 to 1026. -/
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

/-- At most `k` source steps. The button read `n` gets the word `inp n`. The run stops immediately
before the read `last`. After each step, the run copies the written word into the array `mem`: a
step writes at most one word, and `target` identifies it. The display samples the pins only after
a write to a port word, because a second sample of the same pins does not change the display. -/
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

/-- The stack premise of an instruction is a check on the states before and after `Ports.step`.
Thus the machine run does not run `Isa.step` a second time. The proof is `Iff.rfl`: `Ports.step`
is `Isa.step` with a new RAM, thus the two stacks are definitionally equal. -/
theorem stackOk_iff (rom : PAddr → Word) (x : Word) (s : State) :
    StackOk 255 rom Ports.dataWords s ↔
      (decode (rom s.pc)).needs ≤ s.stack.length ∧ (Ports.step rom x s).stack.length ≤ 255 :=
  Iff.rfl

/-- At most `k` instructions. `dec` holds the decoded instruction of each ROM word. The button read
`n` is the instruction `lw` at the input address, and it gets the word `inp n`: the world
writes this word after the instruction before the read. The run stops immediately before the read
`last`, or at a halt loop `jmp 0`. After each instruction, the array `mem` gets the data words: an
instruction writes at most one data word, the word of `swa` or `sw`, and the world writes
the input word. `q` holds the pins before the instruction. The check for `ok` is `StackOk 255`, by
`stackOk_iff`. -/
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

/-- The machine run of the compiled game for `c`, for at most `k` instructions. The ROM is an
array, because `Asm.Program.rom` encodes all the code again at each ROM read. -/
def machineRun (c : Config) (inp : Nat → Word) (shot : Nat → Bool) (last k : Nat) :
    Except String Run := do
  let p ← rom c
  let a := (p.code.map encode).toArray
  let start : State := ⟨0, [], fun _ => 0⟩
  return machine (fun pc => a.getD (pc.setWidth 11).toNat 0) (a.map decode) c.width inp shot last
    k start (Array.replicate 1028 0) (Ports.pins start) { scr := .new c.width c.height }

/-! ## The pictures -/

/-- The character of a color: `.` black, `o` the body, `@` the head, `r` `y` `c` the food (red,
yellow, cyan), `#` dark red, `-` gray, `W` white, and `?` any other color. A hit paints the head
red. -/
def colorChar : Nat → Char
  | 0x0000 => '.' | 0x03E0 => 'o' | 0x07E0 => '@' | 0xF800 => 'r' | 0xFFE0 => 'y'
  | 0x07FF => 'c' | 0x8000 => '#' | 0x4208 => '-' | 0xFFFF => 'W' | _ => '?'

/-- The character of the cell `(x, y)` of the field: the color of its pixels, or `?` if the
pixels have different colors. -/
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

/-- The heart `i`: `H` if it is red, `-` if it is gray, else `?`. The test samples one pixel of the
full row of the heart. -/
def heartChar (c : Config) (d : Display) (i : Nat) : Char :=
  match d.px (c.unit + i * 6 * c.unit + 2 * c.unit) (2 * c.unit) with
  | 0xF800 => 'H' | 0x4208 => '-' | _ => '?'

/-- The picture of the screen: the three hearts and the score, then one line for each row of the
field. -/
def picture (c : Config) (d : Display) : String :=
  let digits := (List.range 3).reverse.map fun k => digitChar c d (c.width - (k + 1) * 4 * c.unit)
  let status := String.ofList ((List.range 3).map (heartChar c d)) ++ " " ++ String.ofList digits
  "\n".intercalate (status :: (List.range c.rows).map fun y =>
    String.ofList ((List.range c.cols).map fun x => cellChar c d x y))

/-- The pixels of the status row, one character for each pixel. -/
def statusRow (c : Config) (d : Display) : String :=
  "\n".intercalate ((List.range (5 * c.unit + 1)).map fun y =>
    String.ofList ((List.range c.width).map fun x => colorChar (d.px x y)))

/-- The pictures of the run at the selected reads, in the order of the reads. -/
def Run.pictures (r : Run) (c : Config) : List (Nat × String) :=
  r.shots.reverse.map fun (k, d) => (k, picture c d)

/-! ## 1. The scenario on the source run

The button bits of the input word: UP 4, RIGHT 8, DOWN 16, and LEFT 32. Each tap holds the button
for one read only. Thus each tap also shows that the game keeps a short push until the move. A
move takes 20 reads, and 19 from the score 10. The food comes from the shift register, and the
register steps at each read. Thus the run determines the food cells, and the taps steer the snake
to them.

* Read 20: LEFT, back into the neck, has no effect.
* Reads 220 to 700: the snake eats a red food (1 point), a red food, a cyan food (5 points), a
  yellow food (2 points), and a red food. The score goes from 9 to 10 with a carry, and the snake
  has the maximum length 8 of the ring buffer of `sim`.
* Read 909: the snake eats a yellow food, but it keeps 8 cells.
* Read 966: DOWN turns the head into its own body. The next life starts at the read 985.
* Reads 985 to 1099: the snake eats a yellow food and has 4 cells. At the read 1099, DOWN turns
  the head into the cell of the tail. The tail leaves the cell in the same move, thus the move is
  legal. The next move hits the bottom wall, and the next life starts at the read 1137.
* From 1137: no button, thus the snake hits the right wall. This is the third hit: the game is
  over from the read 1384.
* Reads 1384 to 1386: RIGHT stays pressed from the end of the game. The game first waits until
  all buttons are released, thus the end stays on the screen at the read 1388. Then the tap at
  1391 starts a new game, and its first read is 1392. -/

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

/-- The text of the pictures of a run, each after the number of its read. -/
def Run.show (r : Run) : String :=
  "\n".intercalate ((r.pictures sim).map fun (k, p) => s!"read {k}:\n{p}\n")

/-! ## 2. The scenario on the machine

The machine run gets the same taps. It must stop at the same read, with the same writes in the
same order, with `StackOk 255` before each instruction, and with the same pictures. One `#eval`
does the two runs, because Lean evaluates a constant again at each use. -/

/-- The result of the comparison of the source run `s` and the machine run `m`. -/
def agree (s m : Run) : String :=
  if m.stop != "read" then s!"the machine run stops with {m.stop}"
  else if !m.ok then "StackOk 255 is false before an instruction"
  else if m.writes != s.writes then "the writes differ"
  else if m.pictures sim != s.pictures sim then "the pictures differ"
  else if m.shots.isEmpty then "machine: the same writes, and StackOk 255 before each instruction"
  else "machine: the same writes, StackOk 255 before each instruction, and the same pictures"

-- The pictures of the source run at the reads of `moments`, the pixels of the status row at the
-- start, and the result of the comparison with the machine run.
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

/-- The input word of the read `n`: in one read of four, a pseudo-random subset of the six
buttons, else no button. The hash is the multiplicative hash of Knuth. -/
def noise (n : Nat) : Word :=
  let h := (n * 2654435761 + 12345) % 4294967296
  if h / 16777216 % 4 == 0 then .ofNat 16 (h / 256 % 64) else 0

/-- The counts of games, hits, and moves in the source run `r` of `sim`, from the writes to the
variables `hearts`, `len`, and `dir`. A new game writes 3 to `hearts`, and a hit writes a smaller
number. Each start of the snake writes 3 to `len`, and each move and each start writes `dir`. -/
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

/-! ## 5. The input of the test bench of the board

`Emit.lean` emits a test bench that runs the ROM of `sim` on the Verilog module `board`, with the
taps `benchTaps` before the read 60. The bench compares each byte on the SPI pins with the bytes
of the machine run here. The Verilog simulator executes approximately 6000 instructions per
second, and the start of the game takes 185000 instructions. Thus the bench covers only the start
and three moves: DOWN at the read 20 and RIGHT at the read 40. -/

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

/-- The stimulus of the test bench for the taps `taps`: a pin and a duration in instructions for
each segment, in the format of `Hw.Board.bench`. `ts` holds the instruction index of each read,
the first read first, and `stop` is the last instruction. A tap at the read `n` holds its button
from the midpoint between the reads `n - 1` and `n` to the midpoint between the reads `n` and
`n + 1`. The synchronizers of the board delay a button by one instruction, and in the bench run
two reads are at least 173 instructions apart. -/
def presses (taps : List (Nat × Word)) (ts : List Nat) (stop : Nat) : List (String × Nat) :=
  let mid (n : Nat) := (ts.getD (n - 1) 0 + ts.getD n 0) / 2
  let (t, ps) := (taps.filter (·.1 + 1 < ts.length)).foldl (fun (t, ps) (n, w) =>
    let (a, b) := (mid n, mid (n + 1))
    (b, ps ++ [("", a - t), (pin w, b - a)])) (0, [])
  ps ++ [("", stop - t)]

/-- The bytes and the stimulus of the test bench, from the machine run of `sim` with `benchTaps`
before the read 60. -/
def bench : Except String (List (Bool × Nat) × List (String × Nat)) := do
  let m ← machineRun sim (fun n => (benchTaps.lookup n).getD 0) (fun _ => false) 60 1000000
  if m.stop != "read" then throw s!"the machine run stops with {m.stop}"
  return (bytes m.edges.reverse, presses benchTaps m.readAt.reverse m.steps)

end Snake.Test
