import Compile
import Isa.Ports

/-! # The test harness

The harness runs a core language program in two ways on the same input stream:

* Source run: `CoreLang.Program.state`, frame by frame.
* Machine run: the compiled program on `Isa.Ports.step`. Each frame starts when `pc` reaches the
  frame loop (`Compile.loopAddr`).

At every frame start, the accumulated port writes and RAM below `0x400` must agree. The display
model consumes the port writes from the source run. The language and Snake tests use this
harness, and `Snake.bench` uses the machine run for the board test bench.
-/

namespace Harness
open Isa (Word PAddr)
open CoreLang (Port Addr)

/-! ## The display -/

/-- The pins that the display samples. The model has no `cs` pin, because the library holds it
at 0. -/
structure Pins where
  (dc mosi sck : Bool)

/-- Display state. It tracks the last sampled clock level, the partial byte bits, and the current
command with its data bytes (newest first). It also tracks the window, cursor, and pixels. -/
structure Display where
  sck : Bool := false
  bits : List Bool := []
  cmd : Nat := 0
  args : List Nat := []
  (x1 x2 y1 y2 x y : Nat := 0)
  px : Nat → Nat → Nat := fun _ _ => 0

/-- The display receives one byte. When `dc` is 0, the byte is a command. When `dc` is 1, it is
data: `0x2A` and `0x2B` set the window, and `0x2C` writes 2-byte pixels into the window in
row-major order. -/
def Display.read (d : Display) (dc : Bool) (b : Nat) : Display :=
  if !dc then { d with cmd := b, args := [], x := d.x1, y := d.y1 }
  else match d.cmd, d.args with
    | 0x2A, [l, m, k] => { d with x1 := 256 * k + m, x2 := 256 * l + b, args := [] }
    | 0x2B, [l, m, k] => { d with y1 := 256 * k + m, y2 := 256 * l + b, args := [] }
    | 0x2C, [k] =>
      let (x, y) := if d.x < d.x2 then (d.x + 1, d.y)
        else (d.x1, if d.y < d.y2 then d.y + 1 else d.y1)
      { d with px := fun i j => if i = d.x ∧ j = d.y then 256 * k + b else d.px i j,
               x := x, y := y, args := [] }
    | _, as => { d with args := b :: as }

/-- The value of the bits `bs`, with the first bit as bit 7. -/
def byteOf (bs : List Bool) : Nat := bs.foldl (fun v b => 2 * v + b.toNat) 0

/-- The display samples the pins. Only a rising edge of `sck` clocks in a bit. With the 8th bit of
a byte, the display also samples `dc`. -/
def Display.see (d : Display) (p : Pins) : Display :=
  if p.sck && !d.sck then
    let bs := d.bits ++ [p.mosi]
    if bs.length = 8 then { d with sck := true, bits := [] }.read p.dc (byteOf bs)
    else { d with sck := true, bits := bs }
  else { d with sck := p.sck }

/-- Render pixels 0 to `w - 1` across rows 0 to `h - 1`, with one character per pixel. -/
def picture (w h : Nat) (ch : Nat → Char) (d : Display) : String :=
  "\n".intercalate ((List.range h).map fun y =>
    String.ofList ((List.range w).map (ch <| d.px · y)))

/-- The display and the current word of each port. -/
structure Screen where
  d : Display := {}
  (ctl mosi sck : Word := 0)

/-- After each port write, the display samples the pins: `ctl` bit 0, `mosi` bit 7, and `sck`
bit 0, as in `Isa.Ports.pins`. -/
def Screen.write (s : Screen) : Port × Word → Screen
  | (p, v) =>
    let s := match p with
      | .ctl => { s with ctl := v } | .mosi => { s with mosi := v } | .sck => { s with sck := v }
    { s with d := s.d.see ⟨s.ctl[0], s.mosi[7], s.sck[0]⟩ }

/-- Decode the bytes that the display receives from port writes `ws` (oldest write first). Each
byte carries the `dc` level of its last bit, because the display samples `dc` with the last
bit. -/
def bytes (ws : List (Port × Word)) : List (Bool × Nat) :=
  let step := fun ((s, out) : Screen × List (Bool × Nat)) w =>
    let s' := s.write w
    let out := if s'.d.sck && !s.d.sck && s.d.bits.length = 7
      then (s'.ctl[0], byteOf (s.d.bits ++ [s'.mosi[7]])) :: out else out
    (s', out)
  (ws.foldl step ({}, [])).2.reverse

/-! ## The source run -/

/-- Copy the state with its memory backed by an array, because a chain of `CoreLang.upd` makes
each read slow. The return type is a structure, not a function. The compiler compiles a function
result `m x` as one two-argument call and rebuilds the array on every read. -/
def tab (s : CoreLang.St) : CoreLang.St :=
  let a := Array.ofFn (n := 1024) fun i => s.mem (.ofNat 10 i)
  { s with mem := fun x => a.getD x.toNat 0 }

/-- Compute frame 0 of `CoreLang.Program.state`, and step from frame `k` to frame `k + 1` with
input word `x`. The state keeps only the port writes from the last frame: `exec` prepends writes
to `out` and never reads `out`. -/
def start (P : CoreLang.Program) : CoreLang.St := tab (P.setup.exec P.env ⟨fun _ => 0, []⟩)

def next (P : CoreLang.Program) (x : Word) (s : CoreLang.St) : CoreLang.St :=
  tab (P.loop.exec P.env ⟨CoreLang.upd s.mem P.key x, []⟩)

/-! ## The machine run -/

/-- Machine state: CPU state, RAM array, port writes for the current frame (newest first),
instruction count, and maximum stack depth. -/
structure Mach where
  s : Isa.State := ⟨0, [], fun _ => 0⟩
  mem : Array Word := .replicate 1028 0
  out : List (Port × Word) := []
  steps : Nat := 0
  depth : Nat := 0

def portAt : Nat → Option Port
  | 0x400 => some .ctl | 0x401 => some .mosi | 0x402 => some .sck | _ => none

/-- Run one instruction, then let the environment write input word `x`. Each instruction writes
at most one data word: `swa` at its immediate address, and `sw` at the address in the second
stack word. -/
def Mach.step (rom : PAddr → Word) (x : Word) (m : Mach) : Mach :=
  let s := Isa.Ports.step rom x m.s
  let a := match Isa.decode (rom m.s.pc), m.s.stack with
    | .swa p, _ => p.toNat | .sw, _ :: a :: _ => a.toNat | _, _ => 1028
  let v := s.ram (.ofNat 16 a)
  let mem := (if a < 1028 then m.mem.set! a v else m.mem).set! 0x403 x
  { s := { s with ram := fun a => mem.getD a.toNat 0 }, mem, steps := m.steps + 1
    out := ((portAt a).map (·, v)).toList ++ m.out, depth := max m.depth s.stack.length }

/-- Run until `pc` is `stop` after at least one instruction, or for at most `fuel` instructions. -/
def Mach.run (rom : PAddr → Word) (stop : Nat) (x : Word) : Nat → Mach → Mach
  | 0, m => m
  | fuel + 1, m => let m := m.step rom x; if m.s.pc.toNat = stop then m else m.run rom stop x fuel

/-- The ROM of the compiled program, as an array. -/
def rom (P : CoreLang.Program) : Except String (PAddr → Word) := do
  let a := ((← Compile.compile P).code.map Isa.encode).toArray
  return fun pc => a.getD pc.toNat 0

/-! ## The comparison -/

/-- Result of a harness run: rendered pictures for the selected frames and the machine
instruction count per frame. -/
structure Result where
  pictures : List (Nat × String) := []
  instrs : List Nat := []
  depth : Nat := 0

/-- Run `P` for frames 0 to `n`. Frame `k` gets input word `keys k`. At each frame start, the
source run and machine run must agree. `pic` renders each frame in `shots`. `fuel` limits the
instruction count per frame. -/
def check (P : CoreLang.Program) (keys : Nat → Word) (n : Nat) (shots : List Nat)
    (pic : Display → String) (fuel := 10000000) : Except String Result := do
  let rom ← rom P
  let stop := Compile.loopAddr P
  let mut src := start P
  let mut m : Mach := Mach.run rom stop 0 fuel {}
  let mut scr : Screen := {}
  let mut r : Result := {}
  for k in [0:n + 1] do
    if m.s.pc.toNat ≠ stop then throw s!"frame {k}: the machine is not at the frame loop"
    if src.out != m.out then throw s!"frame {k}: the port writes are different"
    if (List.range 1024).any (fun a => src.mem (.ofNat 10 a) != m.mem.getD a 0) then
      throw s!"frame {k}: the RAM is different"
    scr := src.out.foldr (fun w s => s.write w) scr
    if shots.contains k then r := { r with pictures := r.pictures ++ [(k, pic scr.d)] }
    r := { r with instrs := r.instrs ++ [m.steps], depth := m.depth }
    if k < n then
      src := next P (keys k) src
      m := Mach.run rom stop (keys k) fuel { m with out := [], steps := 0 }
  return r

/-- Result of a machine run: instruction counts for `setup` and each frame, maximum stack depth,
and all port writes (oldest first). -/
structure Frames where
  instrs : List Nat
  depth : Nat
  writes : List (Port × Word)

/-- Run only the compiled machine for frames 0 to `n`. Execution stops at the start of frame
`n`. -/
def frames (P : CoreLang.Program) (keys : Nat → Word) (n : Nat) (fuel := 100000000) :
    Except String Frames := do
  let rom ← rom P
  let stop := Compile.loopAddr P
  let mut m := Mach.run rom stop 0 fuel {}
  let mut r : Frames := ⟨[m.steps], 0, m.out.reverse⟩
  for k in [0:n + 1] do
    if m.s.pc.toNat ≠ stop then throw s!"frame {k}: the machine is not at the frame loop"
    if k < n then
      m := Mach.run rom stop (keys k) fuel { m with out := [], steps := 0 }
      r := { r with instrs := r.instrs ++ [m.steps], writes := r.writes ++ m.out.reverse }
  return { r with depth := m.depth }

end Harness
