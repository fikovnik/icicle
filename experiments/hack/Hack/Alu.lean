namespace Hack

structure Control where
  zx : Bool
  nx : Bool
  zy : Bool
  ny : Bool
  f  : Bool
  no : Bool
deriving Repr, DecidableEq

def alu (x y : BitVec 16) (c : Control) : BitVec 16 :=
  let x := if c.zx then 0 else x
  let x := if c.nx then ~~~x else x
  let y := if c.zy then 0 else y
  let y := if c.ny then ~~~y else y
  let out := if c.f then x + y else x &&& y
  if c.no then ~~~out else out

def zr (out : BitVec 16) : Bool := out == 0

def ng (out : BitVec 16) : Bool := out.msb

def ctl (s : String) : Control :=
  match s.toList.map (· == '1') with
  | [a, b, c, d, e, f] => ⟨a, b, c, d, e, f⟩
  | _ => ⟨false, false, false, false, false, false⟩

private theorem ones : (65535#16 : BitVec 16) = BitVec.allOnes 16 := by decide

@[simp] theorem and_ones (x : BitVec 16) : x &&& 65535#16 = x := by
  rw [ones, BitVec.and_allOnes]

@[simp] theorem ones_and (x : BitVec 16) : 65535#16 &&& x = x := by
  rw [ones, BitVec.allOnes_and]

section Table
variable (x y : BitVec 16)

theorem alu_zero    : alu x y (ctl "101010") = 0 := by simp [alu, ctl]
theorem alu_one     : alu x y (ctl "111111") = 1 := by simp [alu, ctl]
theorem alu_neg_one : alu x y (ctl "111010") = -1 := by simp [alu, ctl]
theorem alu_x       : alu x y (ctl "001100") = x := by simp [alu, ctl]
theorem alu_y       : alu x y (ctl "110000") = y := by simp [alu, ctl]
theorem alu_not_x   : alu x y (ctl "001101") = ~~~x := by simp [alu, ctl]
theorem alu_not_y   : alu x y (ctl "110001") = ~~~y := by simp [alu, ctl]
theorem alu_neg_x   : alu x y (ctl "001111") = -x := by simp [alu, ctl]; bv_omega
theorem alu_neg_y   : alu x y (ctl "110011") = -y := by simp [alu, ctl]; bv_omega
theorem alu_x_inc   : alu x y (ctl "011111") = x + 1 := by simp [alu, ctl]; bv_omega
theorem alu_y_inc   : alu x y (ctl "110111") = y + 1 := by simp [alu, ctl]; bv_omega
theorem alu_x_dec   : alu x y (ctl "001110") = x - 1 := by simp [alu, ctl]; bv_omega
theorem alu_y_dec   : alu x y (ctl "110010") = y - 1 := by simp [alu, ctl]; bv_omega
theorem alu_add     : alu x y (ctl "000010") = x + y := by simp [alu, ctl]
theorem alu_x_sub_y : alu x y (ctl "010011") = x - y := by simp [alu, ctl]; bv_omega
theorem alu_y_sub_x : alu x y (ctl "000111") = y - x := by simp [alu, ctl]; bv_omega
theorem alu_and     : alu x y (ctl "000000") = x &&& y := by simp [alu, ctl]
theorem alu_or      : alu x y (ctl "010101") = x ||| y := by
  simp [alu, ctl]
  rw [← BitVec.not_or, BitVec.not_not]

theorem alu_nand    : alu x y (ctl "000001") = ~~~(x &&& y) := by simp [alu, ctl]

end Table

theorem zr_iff (out : BitVec 16) : zr out = true ↔ out = 0 := by simp [zr]

theorem ng_iff (out : BitVec 16) : ng out = true ↔ out.toInt < 0 := by
  simp [ng, BitVec.msb_eq_toInt]

end Hack
