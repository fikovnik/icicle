import Hw.Computer

/-!
# The tests of the circuits

Lean checks the proof of each `example` here when it builds this file. The first group counts the
NAND gates of each circuit with `Circuit.gateCount`. The second group simulates the ALU on concrete
values.
-/

namespace Hw

/-! ## Gate counts

Lean calculates the number of NAND gates of each circuit. -/

example : (inv ()).gateCount = 1 := by rfl
example : (and2 () ()).gateCount = 2 := by rfl
example : (or2 () ()).gateCount = 3 := by rfl
example : (xor2 () ()).gateCount = 4 := by rfl
example : (mux2 () () ()).gateCount = 4 := by rfl

example : (fullAdder () () ()).gateCount = 12 := by rfl

/-- The 16-bit adder has 16 full adders of 12 NAND gates each. Lean calculates the number of NAND
gates. -/
example : (adder (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ()) ()).gateCount = 192 := by rfl

/-- An 8-way selector of 16-bit buses has 7 bus multiplexers of 49 NAND gates each. The constant
leaves have no NAND gates. Lean calculates the number of NAND gates. For this circuit, `rfl`
reaches the maximum recursion depth of the elaborator. Thus `decide +kernel` does the evaluation
in the kernel. -/
example :
    (select (Bus.ofFn 3 fun _ => ()) fun _ => Bus.const (0 : BitVec 16)).gateCount = 343 := by
  decide +kernel

/-- The control wire has 2 NAND gates, the operand `y` of the adder 16 + 49, the adder 192, the
flags 1 + 48, `and` and `or` 32 + 48, and the selector 343. `shr` has no gate. Lean calculates the
number. -/
example : (alu (Bus.ofFn 3 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ())).gateCount = 731 := by
  decide +kernel

/-- The NAND gates of the CPU. Lean computes the number. -/
example : (cpu ⟨Bus.ofFn 12 fun _ => (), Bus.ofFn 16 fun _ => (), Bus.ofFn 16 fun _ => (),
    Bus.ofFn 8 fun _ => (), ()⟩ (Bus.ofFn 8 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ())).gateCount = 3258 := by
  decide +kernel

/-- The NAND gates of the computer. Lean computes the number. -/
example : (computer ⟨Bus.ofFn 12 fun _ => (), Bus.ofFn 16 fun _ => (), Bus.ofFn 16 fun _ => (),
    Bus.ofFn 8 fun _ => (), ()⟩ (fun _ => Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ())).gateCount =
    4036 := by
  decide +kernel

/-! ## The ALU on concrete values -/

/-- The eight operations on `a = 5` and `b = 3`, in the order of the codes: `ltu`, `add`, `sub`,
`and`, `or`, `not`, `shr`, and `eq`. Constant buses give the inputs. `decide +kernel` evaluates
the circuit with `eval` in the kernel. -/
example : [0, 1, 2, 3, 4, 5, 6, 7].map (fun o : BitVec 3 =>
      (do alu (← Bus.const o) (← Bus.const 5) (← Bus.const 3) :
        Circuit Bool (Bus Bool 16)).eval.toBitVec) =
    [0, 8, 2, 1, 7, 0xFFFC, 1, 0] := by
  decide +kernel

/-- `ltu` on `a = 3` and `b = 5`, and `eq` on `a = 5` and `b = 5`. -/
example : (do alu (← Bus.const 0) (← Bus.const 3) (← Bus.const 5) :
        Circuit Bool (Bus Bool 16)).eval.toBitVec = 1 ∧
    (do alu (← Bus.const 7) (← Bus.const 5) (← Bus.const 5) :
        Circuit Bool (Bus Bool 16)).eval.toBitVec = 1 := by
  decide +kernel

end Hw
