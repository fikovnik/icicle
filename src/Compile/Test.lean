import Compile
import Isa.Stack
import Hw.Board
import Lang.Display
import Lang.ParserTest

/-! # Compiler differential test

Each source step that updates the store writes one word. Compiled code must perform the same
writes in the same order. The test runs the source program with `Lang.step` and the compiled
program with `Isa.Ports.step`. It compares the two `(address, word)` write lists. The machine run
also tests `StackOk 255` before every instruction. At each `input` statement, the source run
receives the word that the machine read at `0x403`. As a result, the machine can receive a
different input word after every instruction. -/

namespace Compile.Test
open Isa Lang

/-! ## The machine run -/

/-- Return the same state with data words `0` through `n - 1` and the four port words stored in
arrays. All other data words are 0. Each `Ports.step` wraps the RAM function in another closure,
so every read walks all prior closures. Without `flat`, long runs become very slow. -/
def flat (n : Nat) (s : State) : State :=
  let d := Array.ofFn (n := n) fun i => s.ram (.ofNat 16 i)
  let q := Array.ofFn (n := 4) fun i => s.ram (.ofNat 16 (0x400 + i))
  { s with ram := fun a => if a.toNat < n then d.getD a.toNat 0
                           else if 0x400 ≤ a.toNat then q.getD (a.toNat - 0x400) 0 else 0 }

/-- Typeclass resolution does not unfold `StackOk`. This instance unfolds it to two comparisons of
numbers. -/
instance {d rom n s} : Decidable (StackOk d rom n s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The record of a machine run. The lists have the newest item first. -/
structure Run where
  s : State := ⟨0, [], fun _ => 0⟩
  steps : Nat := 0
  /-- The writes of `swa` and `sw` to an address below 1028. -/
  writes : List (Nat × Word) := []
  /-- The words that `lw` read at the input address `0x403`. -/
  reads : List Word := []
  /-- `StackOk 255` was true before each instruction. -/
  ok : Bool := true
  /-- The maximum stack depth, in words. -/
  deep : Nat := 0
  /-- The display that reads the pins after each instruction. -/
  disp : Display := {}

/-- Run the machine for at most `k` instructions. The run stops at a halt loop `jmp 0`. `inp i` is
the input word after the instruction `i`. `n` is the number of data words that the program uses. -/
def machine (rom : PAddr → Word) (n : Nat) (inp : Nat → Word) : Nat → Run → Run
  | 0, r => r
  | k + 1, r =>
    let s := r.s
    let i := decode (rom s.pc)
    if i == .jmp 0 then r else
    let w := match i, s.stack with
      | .swa a, v :: _ => [(a.toNat, v)]
      | .sw, v :: a :: _ => [(a.toNat, v)]
      | _, _ => []
    let x := match i, s.stack with
      | .lw, a :: _ => if a = Ports.inAddr then [s.ram a] else []
      | _, _ => []
    let s' := flat n (Ports.step rom (inp r.steps) s)
    let p := Ports.pins s'
    machine rom n inp k
      { s := s'
        steps := r.steps + 1
        writes := w.filter (·.1 < 1028) ++ r.writes
        reads := x ++ r.reads
        ok := r.ok && decide (StackOk 255 rom Ports.dataWords s)
        deep := max r.deep s'.stack.length
        disp := r.disp.see ⟨p.dc, p.mosi, p.sck⟩ }

/-! ## The source run -/

/-- Encode a source value as a machine word. The test keeps its own copy so a bug in
`Compile.word` causes the writes to differ. -/
def enc : Val → Word
  | .u16 w => w | .bool true => 1 | .bool false => 0 | .unit => 0

/-- The write from one step at `c` with compiler data addresses. `σ` is the store
after the step. The `setIdx` index comes from the store before the step. -/
def written (P : Lang.Program) (adr : Name → Nat) (c : Config) (σ : Store) : List (Nat × Word) :=
  match c.1 with
  | .run (.set x _) :: _ | .run (.input x) :: _ | .ret x _ :: _ => [(adr x, enc (σ x 0))]
  | .run (.setIdx x i _) :: _ => match i.eval P.ctx c.2 with
    | .ok (.u16 w) => [(adr x + w.toNat, enc (σ x w.toNat))]
    | _ => []
  | _ => []

/-- Run at most `k` source steps from `c`. `ins` lists the words that the machine read at the
input address, in order. Each `input` step consumes the next word. The result is `end`, `trap`,
`wrong`, or `fuel`. If the `input` step count differs from the word count, it returns an error
message. Writes appear newest first. After each step, the words of each variable go into an
array so reads do not walk every earlier write. The arrays stay local values for the same reason
as in `Lang.LibraryTest.ofTable`. -/
def source (P : Lang.Program) (adr : Name → Nat) :
    Nat → List Word → Config → List (Nat × Word) → String × List (Nat × Word)
  | 0, _, _, ws => ("fuel", ws)
  | _, ins, ([], _), ws => (if ins.isEmpty then "end" else "the machine read more input words", ws)
  | k + 1, ins, c, ws =>
    let input := match c.1 with | .run (.input _) :: _ => true | _ => false
    if input && ins.isEmpty then ("the machine read fewer input words", ws) else
    match step P (ins.headD 0) c with
    | .ok (l, σ) =>
      let t := P.vars.map fun v => (v.name, ((List.range v.size).map (σ v.name)).toArray)
      let σ : Store := fun x i => ((t.lookup x).bind (·[i]?)).getD .unit
      source P adr k (if input then ins.tail else ins) (l, σ) (written P adr c σ ++ ws)
    | .trap => ("trap", ws)
    | .wrong => ("wrong", ws)

/-! ## The test -/

/-- The data address of each variable from the compiler layout. -/
def adr (P : Lang.Program) (x : Name) : Nat := ((Compile.layout P.vars 0).lookup x).getD (0, 0) |>.1

/-- Compile `P` and run the machine for at most `k` instructions. The runner stores ROM in an array
because `Asm.Program.rom` traverses the whole code on every read. The array must stay a local
value. A helper function that takes the address as an extra argument rebuilds the array on every
read. -/
def runOf (P : Lang.Program) (inp : Nat → Word) (k : Nat) : Except String (Asm.Program × Run) := do
  let p ← Compile.compile P
  let a := (p.code.map encode).toArray
  return (p, machine (fun pc => a.getD (pc.setWidth 11).toNat 0) (Compile.words P.vars) inp k {})

/-- Run the differential test. The result is `end` or `trap` if both runs finish with identical
writes and satisfy the stack premise. For `end`, the machine must stop at the `main` halt loop
with an empty stack. For `trap`, it must stop at another halt loop. Otherwise, the result names
the failure. -/
def diff (src : Except String Lang.Program) (inp : Nat → Word) (k : Nat) : String :=
  match src.bind fun P => (P, ·) <$> runOf P inp k with
  | .error e => e
  | .ok (P, p, r) =>
    let (res, vs) := source P (adr P) (10 * k) r.reads.reverse P.init []
    let ws := r.writes.reverse
    if r.steps == k then "the machine does not halt"
    else if !r.ok then "StackOk is false"
    else if ws != vs.reverse then
      s!"{res}: the writes differ at {(ws.zip vs.reverse).findIdx (fun (a, b) => a != b)}"
    else if (res == "end") != (r.s.pc.toNat + 1 == p.code.length && r.s.stack.isEmpty) then
      s!"{res}, halt at {r.s.pc} with {r.s.stack.length} stack words"
    else res

/-- The input word after the instruction `i`. Each of the first 65536 instructions gets a different
word. -/
def varying (i : Nat) : Word := .ofNat 16 (37 * i + 5)

/-- Load `src` into a core program with the `w` x `h` screen library, or return the `load` error.
`turns` sets the inner-loop count of `wait` per millisecond. -/
def prog (src : String) (w : Nat := 320) (h : Nat := 240) (turns : Nat := boardTurns) :
    Except String Lang.Program :=
  load src (library w h turns)

/-! ### Terminating programs from `Lang/ParserTest.lean` -/

#guard diff (prog ParserTest.snake) varying 100000 == "end"
#guard diff (prog ParserTest.features) varying 100000 == "end"
#guard diff (prog ParserTest.features) (fun _ => 0x25) 100000 == "end"
#guard diff (prog ParserTest.calls) varying 100000 == "end"
#guard diff (prog ParserTest.products) varying 100000 == "end"

#guard diff (prog "fun f(x: u16) : u16 = x + 1
fun h(x: u16) : u16 = f(x) + 1
fun k(x: u16) : u16 =
  val y : u16 = f(x)
  f(y) + h(y)
var r : u16
var s : u16
fun main() : unit =
  r = h(5)
  s = k(5)") varying 100000 == "end"

#guard diff (prog "fun f(x: u16) : u16 = x + 1
var a : u16 = f(1) + 1
var b : u16 = f(a)
fun main() : unit = sck = a + b") varying 100000 == "end"

#guard diff (prog "var n : u16
var r : u16
var s : u16
fun f(x: u16) : u16 =
  n = n + 1
  x
fun main() : unit =
  if f(1) > 0: r = f(5) + 1 else: r = 0
  if f(0) > 0: s = 1
  else:
    s = f(7) + f(8)") varying 100000 == "end"

#guard diff (prog "var n : u16
var k : u16
fun f(x: u16) : u16 =
  n = n + 1
  x
fun main() : unit =
  var i : u16 = 0
  while f(i) < 3: i = i + 1
  for j < f(2): k = k + 1") varying 100000 == "end"

#guard diff (prog "var nt : u16
var nf : u16
var a : bool
var b : bool
var c : bool
var d : bool
var r : u16
var s : u16
fun t(x: u16) : bool =
  nt = nt + 1
  x > 0
fun f(x: u16) : u16 =
  nf = nf + 1
  x
fun main() : unit =
  a = ctl == 1 && t(1)
  b = ctl == 0 && t(1)
  c = ctl == 0 || t(1)
  d = ctl == 1 || t(0)
  r = if ctl == 0: 5 else: f(9)
  s = if ctl == 1: 5 else: f(9)") varying 100000 == "end"

#guard diff (prog "const W : u16 = 20
const H : u16 = 15
const CELLS : u16 = W * H
var used : bool[W * H] = [true; CELLS]
fun main() : unit = sck = CELLS") varying 100000 == "end"

#guard diff (prog "const W : u16 = 4
const H : u16 = 3
const A : u16 = (W + 1) * H
var a : bool[(W + 1) * H] = [true; A]
fun main() : unit = sck = A") varying 100000 == "end"

#guard diff (prog "fun mul(a: u16, b: u16) : u16 = a + b
var x : u16 = 6
fun main() : unit =
  sck = mul(x, 7)
  mosi = x * 7") varying 100000 == "end"

/-! ### Every statement and expression form

`all` exercises every constructor of `Expr`, `Stmt`, `Op1`, `Op2`, and `Val`. It also includes a
constant of at least 32768 and a call to a `unit` function. The input word changes after every
instruction. -/

def all : String := "var a : u16[3]
var b : bool
var k : u16
var t : u16
var n : u16
fun note(x: u16) : unit =
  var z : unit = ()
  n = n + x
fun f(x: u16, y: bool) : u16 =
  note(x)
  if y: x << 3 else: x - 1
fun main() : unit =
  k = buttons()
  a[k & 1] = k + 0x8001
  b = !(k < 100) || a[1] == 5
  t = f(a[k & 1], b) & 7
  while t != 0:
    a[2] = a[2] | t
    t = t - 1
  if b: k = buttons() else: k = 1
  if k == 1: sck = 1
  n = (if b: n else: 0x8000) + k
"

#guard diff (prog all) varying 10000 == "end"
#guard diff (prog all) (fun _ => 0) 10000 == "end"
#guard diff (prog all) (fun _ => 0xFFFF) 10000 == "end"

/-! ### Shifts

`x >> k` compiles to `k` copies of `alu shr`. Word `x` has 1 bits at both ends, so shifting by
too many or too few bits produces a different word. -/

#guard diff (prog "var x : u16
var y : u16[2]
fun main() : unit =
  x = buttons() | 0x8001
  y[0] = x >> 15
  y[1] = (x >> 3) + (x << 2 >> 1)
  sck = x >> 8") varying 10000 == "end"

/-! ### Traps

An out-of-bounds index stops the machine in a halt loop. It writes nothing after the trap. -/

#guard diff (prog "var a : u16[4]
fun get(i: u16) : u16 = a[i]
fun main() : unit =
  a[1] = 5
  sck = get(1)
  ctl = get(4)
  mosi = 1") varying 10000 == "trap"

#guard diff (prog "var a : u16[4]
fun main() : unit =
  a[3] = 5
  a[buttons() | 4] = 1
  mosi = 1") varying 10000 == "trap"

/-! ### Compile errors -/

-- The library uses 23 data words, so 1001 more words fit and 1002 do not.
#guard ((prog "var a : u16[1001]\nfun main() : unit = sck = 1").bind Compile.compile).isOk
#guard match (prog "var a : u16[1002]\nfun main() : unit = sck = 1").bind Compile.compile with
  | .error e => e == "the variables need 1025 data words, more than 1024"
  | .ok _ => false

-- `shl 2000` emits 4000 instructions, which exceeds ROM size.
#guard match (prog "fun main() : unit = sck = 1").bind fun P =>
    Compile.compile { P with main := .set "sck" (.op1 (.shl 2000) (.var "sck")) } with
  | .error e => e.startsWith "the program has"
  | .ok _ => false

-- `1 + (1 + (1 + ...))` with 250 additions needs 251 words above the 11 return addresses.
#guard match (prog "fun main() : unit = sck = 1").bind fun P =>
    Compile.compile { P with main := .set "sck" ((List.replicate 250 ()).foldr
      (fun _ e => .op2 .add (.lit (.u16 1)) e) (.lit (.u16 1))) } with
  | .error e => e == "the stack can need 262 words, more than 255"
  | .ok _ => false

-- A port has one word. The type checker accepts a port with 2 words, but the compiler rejects it.
#guard match Compile.compile
    ⟨[⟨"ctl", .u16, 2⟩], [], .setIdx "ctl" (.lit (.u16 1)) (.lit (.u16 5))⟩ with
  | .error e => e == "a port has one word"
  | .ok _ => false

-- The compiler runs the type checker first.
#guard match Compile.compile ⟨[⟨"b", .bool, 1⟩], [], .set "b" (.lit (.u16 1))⟩ with
  | .error e => e == "the type checker rejects the program"
  | .ok _ => false

/-! ### Display picture

Runs the `Lang/Display.lean` program with `LibraryTest.lib` on an 8 x 4 pixel screen. One
millisecond uses 2 inner-loop iterations of `wait`. The display samples the machine pins after
every instruction and must render the same picture as the source test. -/

def picture : String := "fun main() : unit =
  init()
  set_color(0)
  clear_screen()
  set_color(1)
  draw_rect(2, 1, 4, 2)
  set_color(2)
  draw_rect(4, 2, 6, 3)"

#guard diff (prog picture 8 4 2) varying 200000 == "end"

#guard match (prog picture 8 4 2).bind (runOf · varying 200000) with
  | .ok (_, r) => LibraryTest.picture 8 4 r.disp == "........
..###...
..##ooo.
....ooo."
  | .error _ => false

/-! ### Delays

Display delays are lower bounds, so `wait(ms)` must take at least `ms` milliseconds on the board.
One instruction takes 2 clock cycles, so one millisecond equals `Hw.Board.kHz / 2` instructions. A
50 ms run is too slow for this test. Instead, the test runs `wait(0)`, `wait(1)`, and `wait(2)`
with the board library and extrapolates longer runs from them. -/

/-- Instruction count for `wait(ms)` with the board library, from startup to the `main` halt
loop. -/
def waitRun (ms : Nat) : Option Nat :=
  match (prog s!"fun main() : unit = wait({ms})").bind (runOf · varying 100000) with
  | .ok (p, r) => if r.s.pc.toNat + 1 == p.code.length then some r.steps else none
  | .error _ => none

-- One outer-loop iteration takes `w1 - w0` instructions, as `wait(2)` shows. As a result,
-- `wait(ms)` takes `w0 + ms * (w1 - w0)` instructions. `wait(1)`, `wait(2)`, and `wait(50)` take
-- at least `ms` milliseconds, and `wait(50)` exceeds 50 ms by at most 5%.
#guard match waitRun 0, waitRun 1, waitRun 2 with
  | some w0, some w1, some w2 =>
    let (turn, ms) := (w1 - w0, Hw.Board.kHz / 2)
    w2 - w1 == turn && [1, 2, 50].all (fun k => w0 + k * turn ≥ k * ms) &&
      100 * (w0 + 50 * turn) ≤ 105 * 50 * ms
  | _, _, _ => false

end Compile.Test
