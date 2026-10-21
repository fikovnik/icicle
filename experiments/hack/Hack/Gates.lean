namespace Hack

def nand (a b : Bool) : Bool := !(a && b)

def not' (a : Bool) : Bool := nand a a
def and' (a b : Bool) : Bool := not' (nand a b)
def or' (a b : Bool) : Bool := nand (not' a) (not' b)
def xor' (a b : Bool) : Bool := nand (nand a (nand a b)) (nand b (nand a b))
def mux (s a b : Bool) : Bool := or' (and' s a) (and' (not' s) b)

theorem not'_spec (a : Bool) : not' a = !a := by cases a <;> rfl
theorem and'_spec (a b : Bool) : and' a b = (a && b) := by cases a <;> cases b <;> rfl
theorem or'_spec (a b : Bool) : or' a b = (a || b) := by cases a <;> cases b <;> rfl
theorem xor'_spec (a b : Bool) : xor' a b = (a != b) := by cases a <;> cases b <;> rfl
theorem mux_spec (s a b : Bool) : mux s a b = (if s then a else b) := by
  cases s <;> cases a <;> cases b <;> rfl

end Hack
