namespace PocCounter.Spec

structure Inputs where
  reset  : Bool
  enable : Bool
deriving Repr, DecidableEq

def step (q : BitVec 8) (i : Inputs) : BitVec 8 :=
  if i.reset then 0
  else if i.enable then q + 1
  else q

def run (q : BitVec 8) : List Inputs → BitVec 8
  | [] => q
  | i :: is => run (step q i) is

def contract (n : Nat) (i : Inputs) : Nat :=
  if i.reset then 0
  else if i.enable then (n + 1) % 256
  else n

theorem step_contract (q : BitVec 8) (i : Inputs) :
    (step q i).toNat = contract q.toNat i := by
  unfold step contract
  cases i.reset <;> cases i.enable <;> simp [BitVec.toNat_add]

theorem step_reset (q : BitVec 8) (enable : Bool) : step q ⟨true, enable⟩ = 0 := by
  simp [step]

theorem step_hold (q : BitVec 8) : step q ⟨false, false⟩ = q := by
  simp [step]

theorem step_increment (q : BitVec 8) :
    (step q ⟨false, true⟩).toNat = (q.toNat + 1) % 256 := by
  simp [step_contract, contract]

theorem step_wrap : step 255 ⟨false, true⟩ = 0 := by
  decide

def enabledCount : List Inputs → Nat
  | [] => 0
  | i :: is => (if i.enable then 1 else 0) + enabledCount is

theorem run_append (q : BitVec 8) (as bs : List Inputs) :
    run q (as ++ bs) = run (run q as) bs := by
  induction as generalizing q with
  | nil => rfl
  | cons a as ih => exact ih (step q a)

theorem run_no_reset (q : BitVec 8) (is : List Inputs)
    (h : ∀ i ∈ is, i.reset = false) :
    (run q is).toNat = (q.toNat + enabledCount is) % 256 := by
  induction is generalizing q with
  | nil =>
    simp [run, enabledCount, Nat.mod_eq_of_lt q.isLt]
  | cons i is ih =>
    have hi : i.reset = false := h i (by simp)
    have hs : ∀ j ∈ is, j.reset = false := fun j hj => h j (by simp [hj])
    simp only [run, enabledCount]
    rw [ih (step q i) hs, step_contract]
    unfold contract
    cases he : i.enable <;> simp [hi] <;> omega

theorem run_after_reset (q : BitVec 8) (pre post : List Inputs) (enable : Bool)
    (h : ∀ i ∈ post, i.reset = false) :
    (run q (pre ++ ⟨true, enable⟩ :: post)).toNat = enabledCount post % 256 := by
  rw [run_append]
  simp only [run, step_reset]
  rw [run_no_reset 0 post h]
  simp

theorem run_hold (q : BitVec 8) (is : List Inputs)
    (h : ∀ i ∈ is, i = ⟨false, false⟩) : run q is = q := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have hi : i = ⟨false, false⟩ := h i (by simp)
    subst hi
    simp only [run, step_hold]
    exact ih (fun j hj => h j (by simp [hj]))

end PocCounter.Spec
