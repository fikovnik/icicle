namespace Hack

def halfAdd (a b : Bool) : Bool × Bool := (a ^^ b, a && b)

def fullAdd (a b c : Bool) : Bool × Bool :=
  let (s1, c1) := halfAdd a b
  let (s2, c2) := halfAdd s1 c
  (s2, c1 || c2)

theorem halfAdd_spec (a b : Bool) :
    (halfAdd a b).1.toNat + 2 * (halfAdd a b).2.toNat = a.toNat + b.toNat := by
  cases a <;> cases b <;> rfl

theorem fullAdd_spec (a b c : Bool) :
    (fullAdd a b c).1.toNat + 2 * (fullAdd a b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  cases a <;> cases b <;> cases c <;> rfl

def carryIn (x y : BitVec w) : Nat → Bool
  | 0 => false
  | i + 1 => (fullAdd (x.getLsbD i) (y.getLsbD i) (carryIn x y i)).2

def sumBit (x y : BitVec w) (i : Nat) : Bool :=
  (fullAdd (x.getLsbD i) (y.getLsbD i) (carryIn x y i)).1

theorem carryIn_eq (x y : BitVec w) (i : Nat) : carryIn x y i = BitVec.carry i x y false := by
  induction i with
  | zero => simp [carryIn, BitVec.carry, Nat.mod_one]
  | succ i ih =>
    rw [carryIn, BitVec.carry_succ, ← ih]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases carryIn x y i <;> rfl

theorem sumBit_eq (x y : BitVec w) (i : Nat) (h : i < w) : sumBit x y i = (x + y).getLsbD i := by
  rw [BitVec.getLsbD_add h, sumBit, carryIn_eq]
  cases x.getLsbD i <;> cases y.getLsbD i <;> cases BitVec.carry i x y false <;> rfl

theorem carryIn_out (x y : BitVec w) : carryIn x y w = decide (2 ^ w ≤ x.toNat + y.toNat) := by
  rw [carryIn_eq, BitVec.carry]
  simp [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]

def incCarry (q : BitVec w) : Nat → Bool
  | 0 => true
  | i + 1 => (halfAdd (q.getLsbD i) (incCarry q i)).2

def incBit (q : BitVec w) (i : Nat) : Bool := (halfAdd (q.getLsbD i) (incCarry q i)).1

theorem incCarry_eq (q : BitVec w) (i : Nat) (hw : 0 < w) :
    incCarry q i = ((1#w).getLsbD i ^^ BitVec.carry i q 1#w false) := by
  induction i with
  | zero => simp [incCarry, BitVec.carry, hw, Nat.mod_one]
  | succ i ih =>
    rw [incCarry, BitVec.carry_succ, ih]
    cases i with
    | zero => cases q.getLsbD 0 <;> simp [halfAdd, BitVec.carry, hw, Nat.mod_one]
    | succ j =>
      simp only [BitVec.getLsbD_one, halfAdd]
      cases q.getLsbD (j + 1) <;> cases BitVec.carry (j + 1) q 1#w false <;> simp

theorem incBit_eq (q : BitVec w) (i : Nat) (h : i < w) : incBit q i = (q + 1).getLsbD i := by
  have hw : 0 < w := by omega
  rw [BitVec.getLsbD_add h, incBit, incCarry_eq q i hw]
  cases q.getLsbD i <;> cases (1#w).getLsbD i <;> cases BitVec.carry i q 1#w false <;> rfl

end Hack
