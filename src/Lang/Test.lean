import Lang.Typing

/-! Tests for the semantics in `Lang.lean` and the type checker in `Lang/Typing.lean`. -/

namespace Lang.Test
open Isa (Word)

def u (k : Nat) : Expr := .lit (.u16 (.ofNat 16 k))
def v (x : Name) : Expr := .var x

def seqs : List Stmt → Stmt
  | [] => .skip | [s] => s | s :: ss => .seq s (seqs ss)

/-- fun next(c: u16, d: u16): u16 = if d == 0: c - 20 else: c + 1 -/
def next : Fn where
  name := "next"
  params := ["next.c", "next.d"]
  body := .skip
  result := .ite (.op2 .eq (v "next.d") (u 0)) (.op2 .sub (v "next.c") (u 20))
    (.op2 .add (v "next.c") (u 1))
  ret := .u16

def vars : List Var :=
  [⟨"head", .u16, 1⟩, ⟨"dir", .u16, 1⟩, ⟨"over", .bool, 1⟩, ⟨"c", .u16, 1⟩, ⟨"btn", .u16, 1⟩,
   ⟨"body", .u16, 256⟩, ⟨"used", .bool, 300⟩, ⟨"next.c", .u16, 1⟩, ⟨"next.d", .u16, 1⟩]

def prog (tail : Stmt) : Program where
  vars := vars
  fns := [next]
  main := seqs [.setIdx "body" (u 0) (u 290), .set "dir" (u 1), .input "btn",
    .call "c" "next" [.idx "body" (v "head"), v "dir"], tail]

/-- Runs until the work list is empty. Returns the final result, the step count, and the maximum
number of open calls. -/
def toEnd (P : Program) (inp : Word) (fuel : Nat) : String := Id.run do
  let mut c := P.init
  let mut deep := 0
  for i in [0:fuel] do
    if c.1.isEmpty then
      return s!"end after {i} steps, c = {repr (c.2 "c" 0)}, btn = {repr (c.2 "btn" 0)}, \
        used[291] = {repr (c.2 "used" 291)}, open calls at most {deep}"
    match step P inp c with
    | .ok c' => c := c'; deep := max deep (rets c'.1)
    | .trap => return s!"trap after {i} steps"
    | .wrong => return s!"type error after {i} steps"
  return "no end"

/-- info: "end after 13 steps, c = Lang.Val.u16 0x0123#16, btn = Lang.Val.u16 0x0010#16, used[291] = Lang.Val.bool true, open calls at most 1" -/
#guard_msgs in #eval toEnd (prog (.setIdx "used" (v "c") (.lit (.bool true)))) 16 1000
-- An out-of-bounds index: `body[300]`.
/-- info: "trap after 12 steps" -/
#guard_msgs in #eval toEnd (prog (.set "c" (.idx "body" (u 300)))) 16 1000
-- A type error at run time: `if head: ...`.
/-- info: "type error after 12 steps" -/
#guard_msgs in #eval toEnd (prog (.ite (v "head") .skip .skip)) 16 1000
-- A call to a function that does not exist.
/-- info: "type error after 12 steps" -/
#guard_msgs in #eval toEnd (prog (.call "c" "prev" [])) 16 1000
-- `run` gives the same configuration as the loop: after 12 steps, `c` is 291, and the work list
-- has only the last `skip`.
/-- info: "work list length 1, c = Lang.Val.u16 0x0123#16" -/
#guard_msgs in #eval match run (prog .skip) (fun _ => 16) 12 with
  | .ok c => s!"work list length {c.1.length}, c = {repr (c.2 "c" 0)}"
  | .trap => "trap" | .wrong => "type error"

/-! ## The checker -/

/-- A copy of `next` with the name `f` and a body that calls `next`. -/
def callsNext (f : Name) : Fn := { next with name := f, body := .call "c" "next" [u 1, u 2] }

-- The checker accepts the program from the first run.
#guard (prog (.setIdx "used" (v "c") (.lit (.bool true)))).check
-- An out-of-bounds index is a trap at run time. It is not a type error.
#guard (prog (.set "c" (.idx "body" (u 300)))).check
-- `if head: ...` with `head : u16`.
#guard !(prog (.ite (v "head") .skip .skip)).check
-- A `bool` value written to a `u16` variable.
#guard !(prog (.set "c" (.lit (.bool true)))).check
-- A call to a function that does not exist.
#guard !(prog (.call "c" "prev" [])).check
-- A call with the wrong number of arguments.
#guard !(prog (.call "c" "next" [u 1])).check
-- `body` is an array of 256 words. It is not a scalar.
#guard !(prog (.set "c" (v "body"))).check
-- `c >> 8` with `c : u16`.
#guard (prog (.set "c" (.op1 (.shr 8) (v "c")))).check
-- `over >> 1` with `over : bool`.
#guard !(prog (.set "c" (.op1 (.shr 1) (v "over")))).check
-- A function can call an earlier function.
#guard { prog .skip with fns := [next, callsNext "f"] }.check
-- A function that calls itself.
#guard !{ prog .skip with fns := [callsNext "next"] }.check
-- A function that calls a later function.
#guard !{ prog .skip with fns := [callsNext "f", next] }.check

-- The result of the checker gives `ProgOk`, and then the theorems apply to the program.
example (inp : Nat → Word) (n : Nat) : run (prog .skip) inp n ≠ .wrong :=
  (run_ok inp n (check_sound (by decide +kernel))).1

end Lang.Test
