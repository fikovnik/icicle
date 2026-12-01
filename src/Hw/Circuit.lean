/-!
# Circuits

A circuit is a sequence of cells, then a result. A cell is a NAND gate or a constant wire. Each
cell makes one new wire, and the cells after it can use this wire.

The type `Cell V` defines the cells. The type `Circuit V α` is the free monad over the cells. `V`
is the wire type, and `α` is the result type. Because it is a monad, a circuit can use `do`
notation: `let x ← nand a b` adds a NAND gate and binds its output wire to `x`.

A circuit is polymorphic in the wire type `V`. Each instantiation of `V` interprets the circuit
differently:

* `V := Bool`: a wire is its value. `Circuit.eval` simulates the circuit.
* `V := Unit`: a wire carries no data. `Circuit.gateCount` counts the NAND gates.
* `V := String` (in `tools/Verilog/Printer.lean`): a wire is its Verilog net name. The printer
  emits the cells as Verilog.

Parametricity: a circuit must not inspect its wires. Thus a circuit definition takes no instance
argument over `V`, for example `[DecidableEq V]`, and no function from wires to data, for example
`V → V → Bool`. Such an argument can make the emitted Verilog differ from the circuit that the
proofs are about.

The proofs are about `eval`. The `simp` lemmas in this file rewrite the `eval` of a `do` block to
a Bool expression.
-/

namespace Hw

/-- A cell: a hardware primitive. The inputs of a cell are wires of type `V`. Each cell makes one
new wire, its output. -/
inductive Cell (V : Type) : Type where
  /-- A wire with the constant value `b`. It is not a gate: the wire connects to ground or
  power. -/
  | const (b : Bool) : Cell V
  /-- A NAND gate with the inputs `a` and `b`. -/
  | nand (a b : V) : Cell V

/-- The value of the output wire of a cell, from the values of its inputs. -/
def Cell.eval : Cell Bool → Bool
  | .const b => b
  | .nand a b => !(a && b)

/-- A circuit with wires of type `V` and a result of type `α`: a sequence of cells, then a
result. -/
inductive Circuit (V : Type) (α : Type) : Type where
  /-- The circuit has no more cells, and its result is `a`. -/
  | ret (a : α) : Circuit V α
  /-- The cell `c`, then the cells of `rest`. The continuation `rest` takes the output wire of
  `c`. -/
  | cell (c : Cell V) (rest : V → Circuit V α) : Circuit V α

namespace Circuit

variable {V α β : Type}

/-- The cells of `m`, then the cells of `f` applied to the result of `m`. -/
def bind : Circuit V α → (α → Circuit V β) → Circuit V β
  | ret a, f => f a
  | cell c rest, f => cell c (fun w => bind (rest w) f)

/-- With this instance, a circuit can use `do` notation. -/
instance : Monad (Circuit V) where
  pure := ret
  bind := Circuit.bind

/-- Simulates a circuit with `Bool` values on the wires, and returns its result. -/
def eval : Circuit Bool α → α
  | ret a => a
  | cell c rest => eval (rest c.eval)

/-- The number of NAND gates of a circuit. A wire of type `Unit` has no value and no name,
because this function only counts. The function is tail-recursive with an accumulator, thus a
large circuit does not overflow the stack. -/
def gateCount (c : Circuit Unit α) : Nat := go 0 c
where
  go (acc : Nat) : Circuit Unit α → Nat
    | ret _ => acc
    | cell (.const _) rest => go acc (rest ())
    | cell (.nand _ _) rest => go (acc + 1) (rest ())

/-- A circuit with no cells gives its result. -/
@[simp] theorem eval_pure (a : α) : (pure a : Circuit Bool α).eval = a := rfl

/-- The result of two circuits in sequence: `f` gets the result of `m`. The proof is an induction
on the cells of `m`. In the case `cell`, Lean unfolds `bind` and `eval` on the two sides. Then the
goal is the induction hypothesis `ih` at the value of the new wire. -/
@[simp] theorem eval_bind (m : Circuit Bool α) (f : α → Circuit Bool β) :
    (m >>= f).eval = (f m.eval).eval := by
  induction m with
  -- With no cells, both sides reduce directly to `(f a).eval`.
  | ret a => rfl
  -- The two sides evaluate `c` and pass `c.eval` to `rest`. This is `ih` at `c.eval`.
  | cell c rest ih => exact ih c.eval

end Circuit

variable {V : Type}

/-- A NAND gate. The result is its output wire. -/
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
