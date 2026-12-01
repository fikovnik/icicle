/-!
# Circuits

A circuit is a sequence of cells followed by a result. Each cell is either a NAND gate or a
constant wire. It produces one new wire that later cells can use as an input.

`Cell V` defines the hardware primitives, and `Circuit V α` is the free monad over `Cell V`. Here
`V` is the wire type and `α` is the result type. Because `Circuit V` is a monad, circuits can use
`do` notation: `let x ← nand a b` adds a NAND gate and binds its output wire to `x`.

A circuit is polymorphic in the wire type `V`. Interpreting the circuit with different types gives
different uses:

* `V := Bool`: a wire is its Boolean value, and `Circuit.eval` simulates the circuit.
* `V := Unit`: a wire carries no data, and `Circuit.gateCount` counts the NAND gates.
* `V := String` (in `tools/Verilog/Printer.lean`): a wire is its Verilog net name, and the printer
  emits the cells as Verilog.

Parametricity requires that a circuit never inspect its wires. A circuit must not take a typeclass
instance on `V` (like `[DecidableEq V]`) or a function from wires to data (like `V → V → Bool`).
Any such argument can cause the emitted Verilog to differ from the proved circuit.

All correctness proofs target `eval`. The `simp` lemmas in this file reduce the `eval` of a `do`
block to a `Bool` expression.
-/

namespace Hw

/-- A hardware primitive cell. Its inputs are wires of type `V`, and it produces one output wire. -/
inductive Cell (V : Type) : Type where
  /-- A wire with the constant value `b`. It is not a gate: the wire connects to ground or
  power. -/
  | const (b : Bool) : Cell V
  /-- A NAND gate with inputs `a` and `b`. -/
  | nand (a b : V) : Cell V

/-- Evaluates a cell from its Boolean input values. -/
def Cell.eval : Cell Bool → Bool
  | .const b => b
  | .nand a b => !(a && b)

/-- A circuit with wires of type `V` and result type `α`: a sequence of cells followed by a result. -/
inductive Circuit (V : Type) (α : Type) : Type where
  /-- Ends the circuit and returns `a`. -/
  | ret (a : α) : Circuit V α
  /-- Emits cell `c` and continues with `rest`, which receives the output wire of `c`. -/
  | cell (c : Cell V) (rest : V → Circuit V α) : Circuit V α

namespace Circuit

variable {V α β : Type}

/-- Sequences `m` followed by `f` applied to the result of `m`. -/
def bind : Circuit V α → (α → Circuit V β) → Circuit V β
  | ret a, f => f a
  | cell c rest, f => cell c (fun w => bind (rest w) f)

/-- Lets circuits use `do` notation. -/
instance : Monad (Circuit V) where
  pure := ret
  bind := Circuit.bind

/-- Simulates a circuit with `Bool` values on the wires, and returns its result. -/
def eval : Circuit Bool α → α
  | ret a => a
  | cell c rest => eval (rest c.eval)

/-- Counts the NAND gates in a circuit. Wires have type `Unit` because counting needs neither values
nor net names. The helper is tail-recursive with an accumulator, so large circuits do not overflow
the stack. -/
def gateCount (c : Circuit Unit α) : Nat := go 0 c
where
  go (acc : Nat) : Circuit Unit α → Nat
    | ret _ => acc
    | cell (.const _) rest => go acc (rest ())
    | cell (.nand _ _) rest => go (acc + 1) (rest ())

/-- Evaluating a circuit with no cells returns its result. -/
@[simp] theorem eval_pure (a : α) : (pure a : Circuit Bool α).eval = a := rfl

/-- Evaluating two sequenced circuits passes the result of `m` to `f`. The proof inducts on the
cells of `m`. In the `cell` branch, Lean unfolds `bind` and `eval` on both sides, and the goal
reduces to `ih` at the output value of the cell. -/
@[simp] theorem eval_bind (m : Circuit Bool α) (f : α → Circuit Bool β) :
    (m >>= f).eval = (f m.eval).eval := by
  induction m with
  -- With no cells, both sides reduce directly to `(f a).eval`.
  | ret a => rfl
  -- The two sides evaluate `c` and pass `c.eval` to `rest`. This is `ih` at `c.eval`.
  | cell c rest ih => exact ih c.eval

end Circuit

variable {V : Type}

/-- Adds a NAND gate and returns its output wire. -/
def nand (a b : V) : Circuit V V := .cell (.nand a b) .ret

/-- A wire with the constant value `b`. -/
def const (b : Bool) : Circuit V V := .cell (.const b) .ret

/-- The value of a NAND gate. -/
@[simp] theorem eval_nand (a b : Bool) : (nand a b).eval = !(a && b) := rfl

/-- The value of a constant wire. -/
@[simp] theorem eval_const (b : Bool) : (const b).eval = b := rfl

/-- `simp` rewrites the `eval` of a `do` block to a Bool expression, and then simplifies it. -/
example (a b : Bool) :
    (do
      let x ← nand a b
      nand x x).eval = (a && b) := by
  simp

end Hw
