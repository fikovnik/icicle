import Hw.Computer

/-!
# Circuit tests

Lean runs each `example` proof when it builds this file. The first group counts the NAND gates
in each circuit with `Circuit.gateCount`. The second group simulates the ALU on concrete
values.
-/

namespace Hw

/-! ## Gate counts

Lean computes the NAND gate count for each circuit. -/

example : (inv ()).gateCount = 1 := by rfl
example : (and2 () ()).gateCount = 2 := by rfl
example : (or2 () ()).gateCount = 3 := by rfl
example : (xor2 () ()).gateCount = 4 := by rfl
example : (mux2 () () ()).gateCount = 4 := by rfl

example : (fullAdder () () ()).gateCount = 12 := by rfl

/-- The 16-bit adder has 16 full adders of 12 NAND gates each. Lean calculates the number of NAND
gates. -/
example : (adder (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ()) ()).gateCount = 192 := by rfl

/-- An 8-way selector over 16-bit buses uses 7 bus multiplexers of 49 NAND gates each, while the
constant leaves use no NAND gates. Because `rfl` hits the maximum recursion depth of the elaborator
on this circuit, `decide +kernel` computes the gate count in the kernel. -/
example :
    (select (Bus.ofFn 3 fun _ => ()) fun _ => Bus.const (0 : BitVec 16)).gateCount = 343 := by
  decide +kernel

/-- Gate count breakdown in NAND gates: 2 for the control wire, 16 + 49 for adder operand `y`, and
192 for the adder. The flags take 1 + 48, `and` and `or` take 32 + 48, and the selector takes 343.
`shr` uses no gates, and Lean computes the total. -/
example : (alu (Bus.ofFn 3 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ())).gateCount = 731 := by
  decide +kernel

/-- The NAND gate count of the CPU circuit. Lean computes the count. -/
example : (cpu ⟨Bus.ofFn 12 fun _ => (), Bus.ofFn 16 fun _ => (), Bus.ofFn 16 fun _ => (),
    Bus.ofFn 8 fun _ => (), ()⟩ (Bus.ofFn 8 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ())).gateCount = 3258 := by
  decide +kernel

/-- The NAND gate count of the computer circuit. Lean computes the count. -/
example : (computer ⟨Bus.ofFn 12 fun _ => (), Bus.ofFn 16 fun _ => (), Bus.ofFn 16 fun _ => (),
    Bus.ofFn 8 fun _ => (), ()⟩ (fun _ => Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ())
    (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ()) (Bus.ofFn 16 fun _ => ())).gateCount =
    3971 := by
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
