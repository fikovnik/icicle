import Hack.Alu

namespace Hack

structure Dest where
  a : Bool
  d : Bool
  m : Bool
deriving Repr, DecidableEq

structure Jump where
  lt : Bool
  eq : Bool
  gt : Bool
deriving Repr, DecidableEq

inductive Instr where
  | a (value : BitVec 15)
  | c (useM : Bool) (ctl : Control) (dest : Dest) (jump : Jump)
deriving Repr, DecidableEq

def decode (w : BitVec 16) : Instr :=
  if w.getLsbD 15 then
    .c (w.getLsbD 12)
      ⟨w.getLsbD 11, w.getLsbD 10, w.getLsbD 9, w.getLsbD 8, w.getLsbD 7, w.getLsbD 6⟩
      ⟨w.getLsbD 5, w.getLsbD 4, w.getLsbD 3⟩
      ⟨w.getLsbD 2, w.getLsbD 1, w.getLsbD 0⟩
  else
    .a (w.setWidth 15)

def bitAt (b : Bool) (i : Nat) : BitVec 16 := (BitVec.ofBool b).setWidth 16 <<< i

def encode : Instr → BitVec 16
  | .a v => v.setWidth 16
  | .c m k d j =>
    0xE000#16 ||| bitAt m 12 |||
      bitAt k.zx 11 ||| bitAt k.nx 10 ||| bitAt k.zy 9 ||| bitAt k.ny 8 ||| bitAt k.f 7 ||| bitAt k.no 6 |||
      bitAt d.a 5 ||| bitAt d.d 4 ||| bitAt d.m 3 |||
      bitAt j.lt 2 ||| bitAt j.eq 1 ||| bitAt j.gt 0

theorem decode_encode (i : Instr) : decode (encode i) = i := by
  cases i with
  | a v =>
    have h15 : (v.setWidth 16).getLsbD 15 = false := by simp
    simp only [encode, decode, h15]
    simp
  | c m k d j =>
    obtain ⟨zx, nx, zy, ny, f, no⟩ := k
    obtain ⟨da, dd, dm⟩ := d
    obtain ⟨lt, eq, gt⟩ := j
    simp [decode, encode, bitAt]

structure State where
  a : BitVec 16
  d : BitVec 16
  pc : BitVec 15
  ram : BitVec 15 → BitVec 16

def State.addr (s : State) : BitVec 15 := s.a.setWidth 15

def State.m (s : State) : BitVec 16 := s.ram s.addr

def write (ram : BitVec 15 → BitVec 16) (addr : BitVec 15) (v : BitVec 16) : BitVec 15 → BitVec 16 :=
  fun x => if x = addr then v else ram x

def jumps (j : Jump) (out : BitVec 16) : Bool :=
  (j.lt && out.msb) || (j.eq && out == 0) || (j.gt && !out.msb && out != 0)

def step (rom : BitVec 15 → BitVec 16) (s : State) : State :=
  match decode (rom s.pc) with
  | .a v => { s with a := v.setWidth 16, pc := s.pc + 1 }
  | .c useM k dst j =>
    let out := alu s.d (if useM then s.m else s.a) k
    { a := if dst.a then out else s.a
      d := if dst.d then out else s.d
      ram := if dst.m then write s.ram s.addr out else s.ram
      pc := if jumps j out then s.addr else s.pc + 1 }

def run (rom : BitVec 15 → BitVec 16) (s : State) : Nat → State
  | 0 => s
  | n + 1 => run rom (step rom s) n

theorem run_add (rom : BitVec 15 → BitVec 16) (s : State) (m n : Nat) :
    run rom s (m + n) = run rom (run rom s m) n := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add]
    exact ih (step rom s)

def romOf (prog : List (BitVec 16)) : BitVec 15 → BitVec 16 :=
  fun addr => prog.getD addr.toNat 0

theorem decode_ignores_unused (w : BitVec 16) (hc : w.getLsbD 15 = true) :
    decode (w ||| 0x6000#16) = decode w := by
  simp [decode, hc]

theorem decode_unused_counterexample : decode (0#16 ||| 0x6000#16) ≠ decode 0#16 := by
  decide

theorem am_inc (rom : BitVec 15 → BitVec 16) (s : State) (h : rom s.pc = 0xFDE8#16) :
    (step rom s).a = s.m + 1 ∧ (step rom s).ram s.addr = s.m + 1 := by
  simp [step, h, decode, alu, write, State.m]
  bv_omega

end Hack
