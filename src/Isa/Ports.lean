import Isa

/-!
# The ports

The ports are memory-mapped: each port is a data word. The data memory has the addresses 0 to
1023. The four port words follow it, at the addresses `0x400` to `0x403`. Thus the ISA with ports
is `Isa.step` with 1028 data words. The world reads the output words. After each instruction, the
world writes the input word.

The words: `0x400` control (`dc`, `cs`, LED1, and LED2 in bits 0 to 3), `0x401` MOSI (bit 7 is the
pin), `0x402` SCK (bit 0 is the pin), and `0x403` the input pins. A program bit-bangs each bit to
the display.
-/

namespace Isa.Ports

def ctlAddr : DAddr := 0x400
def mosiAddr : DAddr := 0x401
def sckAddr : DAddr := 0x402
def inAddr : DAddr := 0x403
def dataWords : Nat := 1028

structure Pins where
  sck : Bool
  mosi : Bool
  dc : Bool
  cs : Bool
  led1 : Bool
  led2 : Bool
deriving Repr, DecidableEq

/-- Execute one instruction, then the world writes the input word `x`. A program write to the input
word has no effect, because the world overwrites it. -/
def step (rom : PAddr → Word) (x : Word) (s : State) : State :=
  let s' := Isa.step rom dataWords s
  { s' with ram := fun a => if a = inAddr then x else s'.ram a }

/-- Execute `k` instructions. `x i` is the input word after the instruction `i`. -/
def run (rom : PAddr → Word) (x : Nat → Word) (s : State) : Nat → State
  | 0 => s
  | k + 1 => run rom (fun i => x (i + 1)) (step rom (x 0) s) k

/-- The output pins of a state: the only bits of the output words that the world reads. -/
def pins (s : State) : Pins :=
  ⟨(s.ram sckAddr)[0], (s.ram mosiAddr)[7], (s.ram ctlAddr)[0], (s.ram ctlAddr)[1],
    (s.ram ctlAddr)[2], (s.ram ctlAddr)[3]⟩

end Isa.Ports
