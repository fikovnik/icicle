import Isa

/-!
# The test of the ISA

The program `push 2; push 3; alu add` runs on `Isa.run`. After 3 instructions, `pc` is 3 and the
stack has the word 5.
-/

namespace Isa

example :
  (let init := State.mk 0 [] fun _ => 0;
   let rom : PAddr → Word
     | 0 => encode (.push 2)
     | 1 => encode (.push 3)
     | 2 => encode (.alu .add)
     | _ => encode .nop;

    (run rom 0 init 3).pc = 3 ∧
    (run rom 0 init 3).stack = [5]) := by
  decide

end Isa
