import Lean
import Snake

/-! # Snake follows its rules

This file proves that the game of `app/Snake.lean` follows the rules of `app/SnakeSpec.lean` on
`board`. The statement observes the RAM: at the start of each frame, the grid shows the game of
the spec. The screen is not part of the statement.

The proof is about a literal term of the core language. The kernel cannot evaluate `Lang.parse`,
because it is `partial`. Thus an elaborator runs `Snake.core board` and returns the result as a
term, and a `#guard` compares the term with the program. This step trusts the front end: the
parser and `Lang.lower` have no proof.

The sections of the file:

* The statement: `Spec.content`, `Spec.Shows`, `Spec.Follows`, and `Claim`.
* The core lemmas: the meaning of a call (`env_get`), the frame property of a procedure
  (`frame_procs`), and the loop invariant rule of `rep` (`rep_inv`).
* The core term `prog`, and the names of its words and procedures.
* The cells: the code of `next` against `Spec.next`, by `decide` over the 300 cells of the field.
* The invariant `Inv` between the RAM and a game in play, and the three steps that change the grid:
  the tail step, the head step, and the food step.
* The per-frame invariant `Holds`, and the tactic `run_code`, which executes the body of a
  procedure symbolically with `simp`.
* The procedures: `free_cell_ok`, `place_food_ok`, `start_ok`, `move_ok`, `setup_ok`, and
  `loop_ok`. A loop with many iterations gets a loop invariant (`ScanInv`, `FillInv`, `DrawInv`)
  and `rep_inv`.
* The claim: `follows`. `src/Main.lean` lifts it to the computer circuit (`snake_computer`).

The proofs use these tactics and term forms. The tutorial chapter `0-lean.md` does not teach them.

* `obtain ⟨a, b⟩ := h` destructures the hypothesis `h` and names its components. `-` discards a
  component.
* `rcases h with h₁ | h₂` makes one goal for each disjunct of `h`. `rintro` is `intro` with the
  patterns of `rcases`. The pattern `rfl` replaces a variable with its value.
* `refine e` is `exact e` with holes `?_`. Each hole becomes a goal.
* `simpa [..] using h` simplifies the goal and `h` with the same simp set. Then `h` closes the goal.
* `simp_all` simplifies each hypothesis and the goal with all the other hypotheses.
* `by_cases h : P` makes two goals: one with `h : P`, and one with `h : ¬P`.
* `split` makes one goal for each branch of an `if` or a `match` in the goal.
* `try t` runs `t`, and it does nothing if `t` fails. `all_goals t` runs `t` on each goal.
* `generalize h : e = x` replaces the term `e` with a new variable `x`. `h` keeps the equation.
* `subst h` replaces a variable with its value from the equation `h`, everywhere.
* `replace h : P := e` replaces the hypothesis `h` with the new hypothesis `e : P`.
* `revert h` moves the hypothesis `h` back into the goal as a premise. `unfold f` replaces `f` with
  its definition.
* `h ▸ e` rewrites the type of `e` with the equation `h`. `h₁.trans h₂` chains `a = b` and
  `b = c` into `a = c`. `congrFun h x` turns `h : f = g` into `f x = g x`.
* `funext` proves that two functions are equal if they are equal at each argument.
* `Classical.byContradiction` proves `P` from a proof that `¬P` gives `False`.
* `induction k using Nat.strongRecOn` is a strong induction: the step can use the claim for each
  smaller number.
* A theorem with a match on a list (`Marks.congr`) is a proof by recursion on the list. Lean checks
  that each recursive call is on a shorter list.
* `where`, or `{ f := … }`, builds a structure value field by field.
-/

/-! ## The statement -/

namespace Snake.Spec
open Isa (Word)

variable (c : Config)

/-- What the grid word `w` shows: 0 is free, 6 is the food, and each other word is the snake. -/
def content (w : Word) : Content := if w = 0 then .free else if w = 6 then .food else .snake

/-- The grid in the RAM `m` shows the game `g`: the grid word of the cell `(x, y)` is at
`grid + 32 * y + x`. -/
def Shows (grid : Nat) (m : CoreLang.Addr → Word) (g : Game) : Prop :=
  ∀ x < c.cols, ∀ y < c.rows, content (m (.ofNat 10 (grid + 32 * y + x))) = g.at (x, y)

/-- The statement: for each input stream, the program chooses free cells for the food, and at
the start of each frame the grid shows the game of the spec. -/
def Follows (P : CoreLang.Program) (grid : Nat) : Prop :=
  ∀ keys : Nat → Word, ∃ foods : Nat → Cell, ∀ k,
    (run c keys foods k).FoodOk c ∧ Shows c grid (P.state keys k).mem (run c keys foods k)

end Snake.Spec

/-! ## The core lemmas

General lemmas about the core language. Procedure `k` sees only the procedures before it: its
meaning is the meaning of its body in the environment `env.take k` (`env_get`). A statement
that writes only the addresses of a set `A` leaves each other address unchanged (`frame_procs`).
`Stmt.only` is a syntactic check: `decide` evaluates it on the program. -/

namespace CoreLang

/-- `s` has no `store`, and each `set` of `s` writes an address of `A`. -/
def Stmt.only (A : Addr → Bool) : Stmt → Bool
  | .set a _ => A a
  | .store _ _ => false
  | .seq a b | .ite _ a b => a.only A && b.only A
  | .rep _ a => a.only A
  | _ => true

/-- `f` changes no address outside `A`. -/
def Frame (A : Addr → Bool) (f : St → St) : Prop := ∀ s a, A a = false → (f s).mem a = s.mem a

/-- `Program.env` appends the meaning of each procedure to the meanings `acc`: the
meanings of `acc` stay (`acc <+: r` says that `acc` is a prefix of `r`), and procedure `i` gets
the meaning of its body in the environment of the meanings before it.

The proof is an induction on the procedures. The step uses the claim for `acc` with one more
meaning: the first new meaning is in the prefix `acc ++ [p.exec acc]`. -/
theorem foldl_env (ps : List Stmt) (acc : List (St → St)) :
    let r := ps.foldl (fun env p => env ++ [p.exec env]) acc
    acc <+: r ∧ ∀ i (h : i < ps.length), r[acc.length + i]? = some (ps[i].exec (r.take (acc.length + i))) := by
  -- Induct on the procedures `ps`, and generalize the accumulator `acc`.
  induction ps generalizing acc with
  -- With no procedures left, `r` is `acc`. Thus the prefix claim holds, and the lookup claim is
  -- vacuous.
  | nil => simp
  | cons p ps ih =>
    -- Split the induction hypothesis for `acc ++ [p.exec acc]` into the suffix `u` and the lookups
    -- `h2`.
    obtain ⟨⟨u, hu⟩, h2⟩ := ih (acc ++ [p.exec acc])
    -- Unfold `foldl` on `p :: ps`. Simplify `(acc ++ [p.exec acc]).length` to `acc.length + 1`.
    simp only [List.foldl_cons, List.length_append, List.length_singleton] at hu h2 ⊢
    -- Give the prefix witness `[p.exec acc] ++ u` from `hu`. A goal for each index `i` of `p :: ps`
    -- remains.
    refine ⟨⟨[p.exec acc] ++ u, by simp [← hu]⟩, fun i hi => ?_⟩
    -- Split on whether `i` is the first procedure `p` or a later procedure in `ps`.
    cases i with
    -- Procedure 0 of `p :: ps` is `p`. Its meaning `p.exec acc` is at the index `acc.length`.
    | zero => simp [← hu]
    -- Procedure `i + 1` of `p :: ps` is procedure `i` of `ps`, and `h2` gives it. The index
    -- `acc.length + (i + 1)` is `(acc.length + 1) + i`.
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using h2 i (by simpa using hi)

/-- The meaning of procedure `k` is the meaning of its body in the environment of the
procedures before it. This is `foldl_env` with an empty `acc`. -/
theorem env_get (P : Program) (k : Nat) (h : k < P.procs.length) :
    P.env.getD k id = P.procs[k].exec (P.env.take k) := by
  -- Get the lookup at index `k` from `foldl_env` with the empty accumulator.
  have := (foldl_env P.procs []).2 k h
  -- Simplify the index `[].length + k` of the lookup to `k`.
  simp only [List.length_nil, Nat.zero_add] at this
  -- Rewrite `getD` with `getElem?`, and apply the lookup `this` to `Program.env`.
  simp [Program.env, List.getD_eq_getElem?_getD, this]

/-- The loop invariant rule of `rep`: if iteration `j` takes a state with `I j` to a state with
`I (j + 1)`, then the `k` iterations of `rep` give `I k`. The proof is an induction on `k`. -/
theorem rep_inv (env : List (St → St)) (n : Expr) (b : Stmt) (I : Nat → St → Prop) (st : St)
    (h : ∀ j < (n.eval st.mem).toNat, ∀ s, I j s → I (j + 1) (b.exec env s)) (h0 : I 0 st) :
    I (n.eval st.mem).toNat ((Stmt.rep n b).exec env st) := by
  -- Unfold `Stmt.exec` on `rep` to expose `Nat.repeat` on the count `(n.eval st.mem).toNat`.
  simp only [Stmt.exec]
  -- Replace the count expression with a variable `k : Nat`, for the induction.
  generalize (n.eval st.mem).toNat = k at h ⊢
  -- Induct on the iteration count `k`.
  induction k with
  -- After 0 iterations, `Nat.repeat` is the identity, thus `h0` gives `I 0 st`.
  | zero => exact h0
  -- For `k + 1` iterations, apply the step hypothesis `h` to `ih`, the invariant after `k`
  -- iterations.
  | succ k ih => exact h k (by omega) _ (ih fun j hj => h j (by omega))

/-- A `rep` with a small literal count, for `simp`: `Nat.repeat` then unfolds each iteration. The
bound 9 selects the loops that `run_code` unrolls: the 9 steps of `step_random` in a draw of
`free_cell`. With the bound 8, `free_cell_ok` fails. With the bound 64, `run_code` unrolls the 64
draws, and `free_cell_ok` fails. -/
theorem exec_rep_lit (env : List (St → St)) (k : BitVec 15) (b : Stmt) (st : St)
    (hk : k.toNat ≤ 9) : (Stmt.rep (.lit k) b).exec env st = Nat.repeat (b.exec env) k.toNat st := by
  simp [Stmt.exec, Expr.eval, Nat.mod_eq_of_lt (show k.toNat < 65536 by omega)]

/-- The frame property of a statement: if it writes only addresses of `A`, and each meaning in
`env` changes no address outside `A`, then the statement changes no address outside `A`.

The proof is an induction on the statement. `set` writes an address of `A`. `seq` and `ite` use
the induction hypotheses of their two sub-statements. `rep` uses `rep_inv`. A call uses the
premise `he`. -/
theorem frame_exec (A : Addr → Bool) (env : List (St → St)) (s : Stmt) (ho : s.only A)
    (he : ∀ j, Frame A (env.getD j id)) : Frame A (s.exec env) := by
  -- Induct on the syntax of the statement `s`.
  induction s with
  -- `skip` and `out` do not write the memory, thus each address keeps its word.
  | skip | out => intro st a _; rfl
  | set b e =>
    -- Introduce a state `st` and an address `a` outside `A`.
    intro st a ha
    -- Because `s.only A` holds, the address `b` of the write is in `A`. Thus `a ≠ b`.
    have : a ≠ b := by rintro rfl; simp [Stmt.only, ha] at ho
    -- The write at `b` does not change the word at `a`, because `a ≠ b`.
    simp [Stmt.exec, upd, this]
  -- `Stmt.only` is false for `store`, thus `ho` is a contradiction.
  | store => simp [Stmt.only] at ho
  | seq a b iha ihb | ite _ a b iha ihb =>
    -- Split `s.only A` into the checks for both sub-statements `a` and `b`.
    simp only [Stmt.only, Bool.and_eq_true] at ho
    -- `ite` has two branches, and `split` makes a goal for each. `seq` has no `if`, thus `split` is
    -- in a `try`. In each goal, the two parts keep the word at the address (`iha` and `ihb`).
    intro st x hx; simp only [Stmt.exec]; (try split) <;> simp only [ihb ho.2 _ x hx, iha ho.1 _ x hx]
  | rep n a ih =>
    -- Introduce a state `st` and an address `x` outside `A`.
    intro st x hx
    -- Use `rep_inv` with the loop invariant that the word at `x` is `st.mem x`.
    exact rep_inv env n a (fun _ s => s.mem x = st.mem x) st
      (fun _ _ s hs => (ih ho s x hx).trans hs) rfl
  -- A procedure call: the premise `he` on the environment gives the frame property directly.
  | call f => exact he f

/-- The frame property of the procedures `0` to `n - 1`, if each one passes `only A`. The proof is
a strong induction on the procedure index: `env_get` gives its body, and `frame_exec` needs the
frame property of each meaning in its environment. A procedure before it has the frame property
by induction, and a lookup past the prefix gives `id`. -/
theorem frame_procs (P : Program) (A : Addr → Bool) (n : Nat) (hn : n ≤ P.procs.length)
    (h : ∀ k (hk : k < n), (P.procs[k]'(by omega)).only A) :
    ∀ k < n, Frame A (P.env.getD k id) := by
  intro k hk
  -- Strong induction on the procedure number `k`: each procedure can use all earlier procedures.
  induction k using Nat.strongRecOn with
  | ind k ih =>
    -- Replace `P.env.getD k id` with `P.procs[k].exec (P.env.take k)`.
    rw [env_get P k (by omega)]
    -- Apply `frame_exec` to procedure `k`. The goal that remains is the frame property of each
    -- entry `j` of `P.env.take k`.
    refine frame_exec A _ _ (h k hk) fun j s a ha => ?_
    -- Split on whether `j` is an earlier procedure (`j < k`) or not (`j ≥ k`).
    by_cases hj : j < k
    -- For `j < k`, the induction hypothesis `ih` gives the frame property.
    · simpa [List.getD_eq_getElem?_getD, hj] using ih j hj (by omega) s a ha
    -- For `j ≥ k`, `(P.env.take k)[j]?` is `none`, thus `getD` returns `id`, which keeps `s.mem a`.
    · simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

end CoreLang

namespace Snake.Correct
open CoreLang Spec
open Isa (Word)

/-! ## The core term

`toExpr` needs a `ToExpr` instance for each type of the program. `snake_core%` runs the parser and
`Lang.lower` at elaboration time and returns the program as a literal term. The `#guard` runs the
front end again and compares the results. The definition adds no axiom. -/

deriving instance Lean.ToExpr for Isa.AluOp
deriving instance Lean.ToExpr for Port
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Program

open Lean Elab Term in
/-- The literal term of `Snake.core board`. -/
elab "snake_core%" : term => do
  match Snake.core Snake.board with
  | .ok P => return toExpr P
  | .error e => throwError e

/-- The program of the game on `board`, in the core language. -/
def prog : Program := snake_core%

#guard (Snake.core Snake.board).toOption == some prog

/-- The meanings of the procedures. Under a separate name, `simp` does not unfold `prog` here. -/
def env : List (St → St) := prog.env

/-- The body of procedure `k`. -/
def body (k : Nat) : Stmt := prog.procs.getD k .skip

/-! ### The names

The addresses of the words of the game, and the indices of the procedures that the proofs use. The
`#guard` commands check each name against the scope of `Lang.lower`. -/

/-- The base address of the grid: the cell `32 * y + x` is at `grid + 32 * y + x`. -/
def grid : Nat := 25
abbrev head : Addr := 537#10
abbrev tail : Addr := 538#10
abbrev dir : Addr := 539#10
abbrev turn : Addr := 540#10
abbrev tick : Addr := 541#10
abbrev won : Addr := 542#10
abbrev random : Addr := 543#10

abbrev Fn.next : Nat := 10
abbrev Fn.placeFood : Nat := 13
abbrev Fn.start : Nat := 14
abbrev Fn.move : Nat := 15

/-- The scope of `Lang.lower` after the declarations of the game on `board`. -/
def scope : Lang.Scope :=
  match program board >>= fun p => (p.foldlM Lang.decl { sc := Lang.ports }).run' 0 with
  | .ok o => o.sc
  | .error _ => []

/-- The address of the variable `x`. -/
def addrOf (x : String) : Option Nat :=
  match scope.lookup x with | some (.var a) => some a.toNat | _ => none

/-- The index, the parameter words, and the result word of the function `f`. -/
def fnOf (f : String) : Option (Nat × List Nat × Nat) :=
  match scope.lookup f with | some (.fn k ps r) => some (k, ps.map BitVec.toNat, r.toNat) | _ => none

#guard [("grid", grid), ("head", head.toNat), ("tail", tail.toNat), ("dir", dir.toNat),
  ("turn", turn.toNat), ("tick", tick.toNat), ("won", won.toNat), ("random", random.toNat)].all
  fun (x, a) => addrOf x == some a
#guard [("next", Fn.next), ("place_food", Fn.placeFood), ("start", Fn.start),
  ("move", Fn.move)].all fun (f, k) => (fnOf f).map (·.1) == some k
-- `next(c, d)` has `c` at 549, `d` at 550, and the result at 551.
#guard fnOf "next" == some (Fn.next, [549, 550], 551)
-- The words of `place_food` start at 561, after the words of the procedures before it.
#guard (fnOf "place_food").map (·.2.2) == some 561
#guard prog.procs.length == 18

/-- The claim: the game on `board` follows the spec. -/
def Claim : Prop := Follows board prog grid

/-! ## Calls and frames

This section gives the meaning of a call, the frame property of the procedures before
`place_food`, and the result of `next`. Its small lemmas are rewrite rules for `run_code`. -/

/-- A call of procedure `k` has the meaning of its body in the environment of the procedures
before `k`. This is `env_get`. In the body, `simp` rewrites a call of procedure `j < k` to
`env[j]?`. -/
theorem call_eq (k : Nat) (hk : k < 18) : env.getD k id = (body k).exec (env.take k) := by
  -- Use the length 18 of `prog.procs` to prove the bound of `env_get`.
  have h : k < prog.procs.length := by simpa [prog] using hk
  -- Unfold `env` and `body` in `env_get prog k h` to match the statement.
  simpa [env, body, List.getD_eq_getElem?_getD, h] using env_get prog k h

/-- The words that the procedures before `place_food` can write: the words of the library below
`grid`, and the words from `random` to the words of `place_food`. These procedures are the
library, `paint`, `next`, `step_random`, and `free_cell`. -/
def helperA (a : Addr) : Bool := a.toNat < grid || random.toNat ≤ a.toNat && a.toNat < 561

/-- The procedures before `place_food` change no word outside `helperA`. `decide` checks the
bodies of the 13 procedures, and `frame_procs` does the rest. The form `env[k]?.getD id s` is the
`simp` normal form. -/
theorem helper_mem (k : Nat) (hk : k < Fn.placeFood) (s : St) (a : Addr) (ha : helperA a = false) :
    (env[k]?.getD id s).mem a = s.mem a := by
  -- Apply `frame_procs` to the first 13 procedures. `decide` checks `Stmt.only helperA` on each.
  have : ∀ k < 13, Frame helperA (env.getD k id) := frame_procs prog helperA 13 (by decide) (by decide)
  -- Rewrite `getD` to `getElem?.getD`, and instantiate `this` at `k`, `s`, and `a`.
  simpa [List.getD_eq_getElem?_getD] using this k hk s a ha

/-- A read of `upd`. -/
theorem upd_apply (m : Addr → Word) (a b : Addr) (v : Word) :
    upd m a v b = if b = a then v else m b := rfl

/-- The result of the code of `next(c, d)`: the cell index next to `c` in the direction `d`,
modulo 512. -/
def stepW (c d : Word) : Word :=
  (if d = 3 then c - 1 else if d = 2 then c + 32 else if d = 0 then c - 32 else c + 1) &&& 511

/-- `& 511` is `% 512`. -/
theorem land511 (x : Nat) : x &&& 511 = x % 512 := Nat.and_two_pow_sub_one_eq_mod x 9

/-- The result of `next` is below 512, because of `& 511`. -/
theorem stepW_lt (c d : Word) : (stepW c d).toNat < 512 := by
  simp [stepW, land511]; omega

/-- `next(c, d)` writes `stepW c d` to its result word 551. The proof evaluates the body of `next`
with `simp` for each case of `d`. -/
theorem next_res (s : St) :
    (env[Fn.next]?.getD id s).mem 551#10 = stepW (s.mem 549#10) (s.mem 550#10) := by
  -- Rewrite the call of `Fn.next` to the execution of its body with `call_eq`.
  rw [← List.getD_eq_getElem?_getD, call_eq Fn.next (by decide)]
  -- The three tests of `d` give 8 cases. In each case, `simp` evaluates the statement with the
  -- values of the tests.
  by_cases h3 : s.mem 550#10 = 3#16 <;> by_cases h2 : s.mem 550#10 = 2#16 <;>
    by_cases h0 : s.mem 550#10 = 0#16 <;>
    simp [body, prog, Stmt.exec, Expr.eval, upd_apply, Isa.AluOp.eval, stepW, h3, h2, h0]

/-! ## Cells and addresses

The lemmas of this section are rewrite rules for `run_code` and for the `Inv` lemmas. -/

variable {p q : Cell} {i : Nat} {m m' : Addr → Word} {g : Play}

/-- The direction words of the code: `UP` 0, `RIGHT` 1, `DOWN` 2, and `LEFT` 3. -/
def _root_.Snake.Spec.Dir.code : Dir → Word
  | .up => 0#16 | .right => 1#16 | .down => 2#16 | .left => 3#16

/-- The cell index of `p` in the code: `32 * y + x`. -/
def idx (p : Cell) : Word := .ofNat 16 (32 * p.2 + p.1)

/-- `p` is a cell of the field. -/
def InField (p : Cell) : Prop := p.1 < board.cols ∧ p.2 < board.rows

instance : DecidablePred InField := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The cell index `i` is a wall: a word of the grid outside the field. -/
def wall (i : Nat) : Prop := i < 512 ∧ ¬ (i % 32 < board.cols ∧ i / 32 < board.rows)

instance : DecidablePred wall := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The code of `next` agrees with `Spec.next` at the cell `p` in the direction `d`: the index of
the next cell, which is a cell of the field, or a wall at the edge. -/
def stepOk (p : Cell) (d : Dir) : Bool := match next board p d with
  | some q => stepW (idx p) d.code == idx q && decide (InField q)
  | none => decide (wall (stepW (idx p) d.code).toNat)

/-- `stepOk` for each cell of the field and each direction: 1200 cases, by `decide`. -/
theorem step_ok : ∀ x < 20, ∀ y < 15, ∀ d ∈ [Dir.up, .right, .down, .left], stepOk (x, y) d := by
  decide

/-- The code of `next` agrees with `Spec.next`, from `step_ok`. A step in the field gives a cell of
the field. -/
theorem next_code (p : Cell) (hp : InField p) (d : Dir) :
    match next board p d with
    | some q => stepW (idx p) d.code = idx q ∧ InField q
    | none => wall (stepW (idx p) d.code).toNat := by
  obtain ⟨x, y⟩ := p
  have := step_ok x hp.1 y hp.2 d (by cases d <;> simp)
  -- `stepOk` is a `Bool` with a `match` on `next board p d`. With `this` in the goal, `split`
  -- makes one goal for each case of the two `match`es, and `simp` converts the `Bool` test into
  -- the proposition of the statement.
  revert this; unfold stepOk; split <;> simp

/-- The address of the grid word of the cell index `i`. -/
def gridA (i : Nat) : Addr := .ofNat 10 (grid + i)

/-- The address of the grid word of the cell `p`. -/
def loc (p : Cell) : Addr := gridA (32 * p.2 + p.1)

/-- The words of the game: the grid, `head`, `tail`, `dir`, `turn`, `tick`, and `won`. -/
def GameA (a : Addr) : Prop := 25 ≤ a.toNat ∧ a.toNat < 543

instance : DecidablePred GameA := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The cell index of a cell of the field is below 512. -/
theorem InField.lt (hp : InField p) : 32 * p.2 + p.1 < 512 := by simp only [InField, board] at hp; omega

/-- `InField.lt` for the cell index as a word. The code lemmas of `move` need it for `head` and
`tail`. -/
theorem InField.idx_lt (hp : InField p) : (idx p).toNat < 512 := by
  have := hp.lt; simp only [idx, BitVec.toNat_ofNat]; omega

/-- Two grid words are equal only for equal indices. -/
theorem gridA_inj {j : Nat} (hi : i < 512) (hj : j < 512) : gridA i = gridA j ↔ i = j :=
  ⟨fun h => by have := congrArg BitVec.toNat h; simp only [gridA, grid, BitVec.toNat_ofNat] at this; omega,
    fun h => h ▸ rfl⟩

/-- The address of a grid word is below `head`. The form `(… = …) = False` is a rewrite rule for
`simp`. The two parts cover the two orders of the equation. -/
theorem gridA_high (hi : i < 512) {a : Addr} (ha : 537 ≤ a.toNat) :
    (gridA i = a) = False ∧ (a = gridA i) = False := by
  have hne : gridA i ≠ a := fun h => by simp only [← h, gridA, grid, BitVec.toNat_ofNat] at ha; omega
  exact ⟨eq_false hne, eq_false hne.symm⟩

/-- A grid word is a word of the game. -/
theorem gridA_game (hi : i < 512) : GameA (gridA i) := by
  simp only [GameA, gridA, grid, BitVec.toNat_ofNat]; omega

/-- Two cells of the field have the same grid word only if they are equal. -/
theorem loc_inj (hp : InField p) (hq : InField q) : loc p = loc q ↔ p = q := by
  rw [loc, loc, gridA_inj hp.lt hq.lt]; simp only [InField, board] at hp hq
  obtain ⟨x, y⟩ := p; obtain ⟨x', y'⟩ := q; simp only [Prod.mk.injEq]; omega

/-- `gridA_high` for a cell of the field, in the same form. -/
theorem loc_high (hp : InField p) {a : Addr} (ha : 537 ≤ a.toNat) :
    (loc p = a) = False ∧ (a = loc p) = False := gridA_high hp.lt ha

/-- `gridA_game` for a cell of the field. -/
theorem loc_game (hp : InField p) : GameA (loc p) := gridA_game hp.lt

/-- A wall is not a cell of the field. The form `(… = …) = False` is a rewrite rule for `simp`, as
in `gridA_high`. -/
theorem wall_ne (hw : wall i) (hp : InField p) : (gridA i = loc p) = False := by
  rw [loc, gridA_inj hw.1 hp.lt, eq_iff_iff, iff_false]; simp only [wall, InField, board] at hw hp; omega

/-- A word of the game is not a word of the library or of a procedure. The form
`(… = …) = False` is a rewrite rule for `simp`, as in `gridA_high`. -/
theorem game_ne {a b : Addr} (ha : GameA a) (hb : b.toNat < 25 ∨ 543 ≤ b.toNat) : (a = b) = False := by
  simp only [GameA] at ha; simp only [eq_iff_iff, iff_false]; rintro rfl; omega

/-- The procedures before `place_food` keep each word of the game. -/
theorem helper_game (k : Nat) (hk : k < Fn.placeFood) (s : St) (a : Addr) (ha : GameA a) :
    (env[k]?.getD id s).mem a = s.mem a :=
  -- Apply `helper_mem`, and prove that no game address is in `helperA`.
  helper_mem k hk s a (by
    -- Unfold `GameA` (`25 ≤ a < 543`) and `helperA` (`a < 25 ∨ 543 ≤ a < 561`).
    simp only [GameA] at ha; simp [helperA, grid]
    -- Show that both disjuncts of `helperA a` are false by arithmetic.
    exact ⟨decide_eq_false (by omega), by omega⟩)

/-- The code reads `grid[c]` at `25 + c` modulo 1024: `gridA` of the index. -/
theorem grid_addr (w : Word) : BitVec.setWidth 10 (25#16 + w) = gridA w.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [gridA, grid, BitVec.toNat_setWidth, BitVec.toNat_add]

/-- The grid word of the index of a cell is `loc` of the cell. The index wraps around modulo 65536,
and the address wraps around modulo 1024. -/
theorem gridA_idx (p : Cell) : gridA (idx p).toNat = loc p := by
  apply BitVec.eq_of_toNat_eq; simp [gridA, loc, idx, grid]; omega

/-- The loop counter goes up by one. -/
theorem ofNat_succ (j : Nat) : BitVec.ofNat 16 j + 1#16 = BitVec.ofNat 16 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

-- The recursion depth of `decide` grows with the bound of the `∀`. For the bound 512, it is above
-- the default `maxRecDepth`.
set_option maxRecDepth 4000 in
/-- The wall test of `start`, `i & 31 >= COLS || i >> 5 >= ROWS`, in `simp` normal form: the cell
index `j` is a wall. `decide` checks the 512 indices. -/
theorem wall_code : ∀ j < 512,
    ((BitVec.ofNat 16 j &&& 31#16 < 20#16 → 15#16 ≤ BitVec.ofNat 16 j >>> 5) ↔ wall j) := by
  decide

/-- The names of the words of the game, for `simp`. `simp` does not unfold an `abbrev` such as
`head`. Thus it cannot decide `dir = head`. `names` gives the literal addresses, and `simp` decides
`539#10 = 537#10` with its rules for literals. -/
theorem names : head = 537#10 ∧ tail = 538#10 ∧ dir = 539#10 ∧ turn = 540#10 ∧ tick = 541#10 ∧
    won = 542#10 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The invariant -/

/-- The marks of the snake `s`: each cell after the head has the mark `d + 1`, where `d` is the
direction to the cell before it. -/
def Marks (m : Addr → Word) : List Cell → Prop
  | a :: b :: s => (∃ d, next board b d = some a ∧ m (loc b) = d.code + 1) ∧ Marks m (b :: s)
  | _ => True

/-- `Marks` reads only the marks of the cells after the head. -/
theorem Marks.congr : ∀ {s : List Cell}, Marks m s → (∀ b ∈ s.tail, m' (loc b) = m (loc b)) →
    Marks m' s
  -- `simp_all` shows `c ∈ b :: s` from `hc : c ∈ s`.
  | a :: b :: s, ⟨⟨d, hd, hm⟩, hr⟩, he =>
    ⟨⟨d, hd, by rw [he b (by simp), hm]⟩, Marks.congr hr fun c hc => he c (by simp_all)⟩
  | [], _, _ | [_], _, _ => trivial

/-- `Marks` holds for a snake without its last cell. -/
theorem Marks.dropLast {t : Cell} : ∀ {l : List Cell}, Marks m (l ++ [t]) → Marks m l
  | [], _ | [_], _ => trivial
  | _ :: b :: l, ⟨h, hr⟩ => ⟨h, Marks.dropLast (l := b :: l) hr⟩

/-- The mark of the last cell `t` encodes the direction to the cell `a` before it. -/
theorem Marks.last {a t : Cell} :
    ∀ {l : List Cell}, Marks m (l ++ [a, t]) → ∃ d, next board t d = some a ∧ m (loc t) = d.code + 1
  | [], ⟨h, _⟩ => h
  | [_], ⟨_, hr⟩ => Marks.last (l := []) hr
  | _ :: b :: l, ⟨_, hr⟩ => Marks.last (l := b :: l) hr

/-- The grid in `m` shows the game `G`: `Shows` with the address `loc p` of each cell `p`. -/
def Pic (m : Addr → Word) (G : Game) : Prop := ∀ p, InField p → content (m (loc p)) = G.at p

/-- The three cases of `content`: 0 is free, 6 is the food, and each other word is the snake. -/
theorem content_eq {w : Word} {c : Content} :
    content w = c ↔ c = .free ∧ w = 0#16 ∨ c = .food ∧ w = 6#16 ∨ c = .snake ∧ w ≠ 0#16 ∧ w ≠ 6#16 := by
  -- The 3 branches of `content` and the 3 cases of `c` give 9 goals. `simp_all` closes each goal
  -- with the conditions of its branch.
  unfold content; split <;> (try split) <;> cases c <;> simp_all

/-- The RAM `m` holds the game `g` in play. -/
structure Inv (m : Addr → Word) (g : Play) : Prop where
  /-- The cells of the snake are distinct cells of the field. -/
  nodup : g.snake.Nodup
  field : ∀ p ∈ g.snake, InField p
  /-- `head` and `tail` have the cell indices of the head and of the tail. -/
  atHead : ∀ h ∈ g.snake.head?, m head = idx h
  atTail : ∀ t ∈ g.snake.getLast?, m tail = idx t
  marks : Marks m g.snake
  /-- The grid shows the game. Thus a cell of the snake has a word that is not 0 and not 6. -/
  shows : Pic m (.play g)
  /-- Each word of the grid outside the field is a wall: 5. -/
  walls : ∀ i, wall i → m (gridA i) = 5#16
  words : m dir = g.dir.code ∧ m turn = g.turn.code ∧ m tick = .ofNat 16 g.tick ∧ m won = 0#16
  tickOk : 1 ≤ g.tick ∧ g.tick ≤ board.speed

/-- In a cell `q` of the field, the grid word is 0 for a free cell and 6 for the food outside
the snake. -/
theorem Inv.mem_loc (hi : Inv m g) (hq : InField q) :
    (m (loc q) = 0#16 ↔ q ∉ g.snake ∧ q ≠ g.food) ∧
      (m (loc q) = 6#16 ↔ q ∉ g.snake ∧ q = g.food) := by
  -- `hi.shows` links the grid word at `q` to the content of `g` at `q`.
  have := hi.shows q hq
  -- Split on whether `q` is in the snake and whether `q` is the food. `content_eq` closes each
  -- case.
  by_cases h1 : q ∈ g.snake <;> by_cases h2 : q = g.food <;> simp_all [Game.at, content_eq]

/-- `Inv` holds after a change of `dir`, `turn`, and `tick`, if the other words of the game do not
change. Each other field of `Inv` reads an unchanged word: a grid word, `head`, `tail`, or `won`.
The words below 539 are the grid (25 to 536), `head` (537), and `tail` (538). -/
theorem Inv.change {d t : Dir} {k : Nat} (hi : Inv m g)
    (he : ∀ a, GameA a → a.toNat < 539 ∨ a = won → m' a = m a)
    (hwords : m' dir = d.code ∧ m' turn = t.code ∧ m' tick = .ofNat 16 k)
    (hk : 1 ≤ k ∧ k ≤ board.speed) :
    Inv m' { g with dir := d, turn := t, tick := k } := by
  -- Each grid word is below 539, thus it does not change.
  have hl : ∀ i < 512, m' (gridA i) = m (gridA i) := fun i hi =>
    he _ (gridA_game hi) (.inl (by simp only [gridA, grid, BitVec.toNat_ofNat]; omega))
  exact {
    -- The snake list does not change, thus `nodup` and `field` come from `hi`.
    nodup := hi.nodup
    field := hi.field
    -- `head` (537) and `tail` (538) are below 539, thus `he` keeps their values.
    atHead h hh := (he head (by decide) (by decide)).trans (hi.atHead h hh)
    atTail t ht := (he tail (by decide) (by decide)).trans (hi.atTail t ht)
    -- A mark is the grid word of a cell of the snake, thus of a cell of the field.
    marks := hi.marks.congr fun b hb => hl _ (hi.field b (List.mem_of_mem_tail hb)).lt
    -- `shows` and `walls` read only grid words, and `hl` keeps these words.
    shows p hp := (congrArg content (hl _ hp.lt)).trans (hi.shows p hp)
    walls i hw := (hl i hw.1).trans (hi.walls i hw)
    -- The three new words come from `hwords`, and `won` stays.
    words := ⟨hwords.1, hwords.2.1, hwords.2.2, (he won (by decide) (by decide)).trans hi.words.2.2.2⟩
    tickOk := hk }

/-- `Inv` reads only the words of the game. This is `Inv.change` with the same `dir`, `turn`, and
`tick`. -/
theorem Inv.congr (hi : Inv m g) (he : ∀ a, GameA a → m' a = m a) : Inv m' g :=
  hi.change (fun a ha _ => he a ha) ⟨(he dir (by decide)).trans hi.words.1,
    (he turn (by decide)).trans hi.words.2.1, (he tick (by decide)).trans hi.words.2.2.1⟩ hi.tickOk

/-! ## The three steps of the grid

`move` changes the grid in two steps. The tail step frees the tail cell, and the head step moves
the head into the next cell. `place_food` places a new food: the food step. Each step is a lemma
about `upd`. The lemmas of the procedures show that the code writes the same words. -/

/-- If `l ++ [t]` has no duplicates, then `l` has no duplicates and `t` is not in `l`. -/
theorem nodup_concat {α : Type} {l : List α} {t : α} (h : (l ++ [t]).Nodup) :
    l.Nodup ∧ t ∉ l := by
  -- `List.nodup_append` splits `(l ++ [t]).Nodup` into `l.Nodup`, `[t].Nodup`, and the
  -- disjointness of `l` and `[t]`.
  rw [List.nodup_append] at h
  -- Take `l.Nodup`, and instantiate the disjointness at `t`.
  exact ⟨h.1, fun ht => h.2.2 t ht t (by simp) rfl⟩

/-- The tail step: the tail cell `t` becomes free, and `tail` gets the index of the cell `a`
before it.

The new snake is the old snake without `t`. Each field of `Inv` reads the new words at `t` and at
`tail`, or it reads an unchanged word. -/
theorem Inv.tail_step {l : List Cell} {a t : Cell} (hi : Inv m g) (hs : g.snake = l ++ [a, t])
    (hf : g.food ≠ t) :
    Inv (upd (upd m (loc t) 0#16) tail (idx a)) { g with snake := l ++ [a] } := by
  -- Reassociate `l ++ [a, t]` as `(l ++ [a]) ++ [t]`, the form of `nodup_concat` and
  -- `Marks.dropLast`.
  have hs' : g.snake = (l ++ [a]) ++ [t] := by simp [hs]
  -- Get `(l ++ [a]).Nodup` and `t ∉ l ++ [a]`.
  obtain ⟨hnd, hne⟩ := nodup_concat (hs' ▸ hi.nodup)
  -- Every cell of `l ++ [a]` belongs to the old snake.
  have hmem : l ++ [a] ⊆ g.snake := by rw [hs']; exact List.subset_append_left _ _
  -- The old tail `t` is in the old snake, thus it is in the field.
  have ht : InField t := hi.field t (by rw [hs']; simp)
  exact {
    nodup := hnd
    field p hp := hi.field p (hmem hp)
    -- The head stays. The two writes are at `loc t` and `tail`, not at `head`.
    atHead h hh := by
      -- Because `l ++ [a]` is nonempty, its head equals the head of `l ++ [a, t]`.
      have hh' : h ∈ g.snake.head? := by rw [hs]; simpa [List.head?_append] using hh
      simpa [upd_apply, names, loc_high ht] using hi.atHead h hh'
    -- The new tail is `a`, and `tail` gets the index of `a`.
    atTail t' ht' := by
      -- `(l ++ [a]).getLast? = some a` gives `t' = a`.
      simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ht'
      simp [upd_apply, names, ← ht']
    -- The marks of the new snake are old marks: the write at `loc t` is not at a cell of
    -- `l ++ [a]`.
    marks := (Marks.dropLast (hs' ▸ hi.marks)).congr fun b hb => by
      -- Each cell `b` after the head of `l ++ [a]` is in the field, and it is not `t` (`hne`).
      have hb' := List.mem_of_mem_tail hb; have hbf := hi.field b (hmem hb')
      simp [upd_apply, names, loc_inj hbf ht, loc_high hbf, show b ≠ t by rintro rfl; exact hne hb']
    shows p hp := by
      -- Compare the old content of `p` with the new grid and snake.
      have := hi.shows p hp
      by_cases hpt : p = t
      -- The old tail cell is free now: it has the word 0, and it is not the food (`hf`).
      · subst hpt; simp_all [upd_apply, names, loc_high hp, Game.at, content, Ne.symm hf]
      -- Each other cell keeps its word and its content.
      · simpa [upd_apply, names, loc_inj hp ht, hpt, loc_high hp, Game.at, hs'] using this
    -- A wall is not `loc t` and not `tail`.
    walls i hw := by simpa [upd_apply, names, wall_ne hw ht, gridA_high hw.1] using hi.walls i hw
    words := by simpa [upd_apply, names, loc_high ht] using hi.words
    tickOk := hi.tickOk }

/-- The head step: the head moves from `h` to the cell `n` in the direction `g.dir`. `n` is not in
the snake: it is a free cell or the food. `move_ok` uses both cases. The old head cell gets the
mark `g.dir + 1`, `head` gets the index of `n`, and `n` gets 7.

The new snake is the old snake with `n` in front. The new mark encodes the direction from `h` to
`n`. The other fields read unchanged words, because `n` is not in the snake. -/
theorem Inv.head_step {r : List Cell} {h n : Cell} (hi : Inv m g) (hs : g.snake = h :: r)
    (hn : next board h g.dir = some n) (hns : n ∉ g.snake) :
    Inv (upd (upd (upd m (loc h) (g.dir.code + 1#16)) head (idx n)) (loc n) 7#16)
      { g with snake := n :: g.snake } := by
  -- `h` is in the field by `hi.field`, and `next_code` puts the next cell `n` in the field.
  have hh : InField h := hi.field h (by simp [hs])
  have hnf : InField n := by have := next_code h hh g.dir; rw [hn] at this; exact this.2
  -- Because `n` is outside `g.snake` and `h` is in it, `h` and `n` are distinct.
  have hhn : h ≠ n := fun e => hns (e ▸ by simp [hs])
  -- The new mark is not 0 and not 6, thus the old head cell shows the snake.
  have hd : (g.dir.code + 1#16 = 0#16) = False ∧ (g.dir.code + 1#16 = 6#16) = False := by
    cases g.dir <;> decide
  -- The three writes keep the word of each other cell of the field.
  have hrl : ∀ p, InField p → p ≠ h → p ≠ n →
      upd (upd (upd m (loc h) (g.dir.code + 1#16)) head (idx n)) (loc n) 7#16 (loc p) = m (loc p) :=
    fun p hp h1 h2 => by simp [upd_apply, names, loc_inj hp hh, loc_inj hp hnf, h1, h2, loc_high hp]
  exact {
    -- `n :: g.snake` has no duplicates, because `n ∉ g.snake`.
    nodup := List.nodup_cons.2 ⟨hns, hi.nodup⟩
    -- Either `p` is the new head `n` in the field, or `p` is in the old snake.
    field p hp := (List.mem_cons.1 hp).elim (· ▸ hnf) (hi.field p)
    -- The new head is `n`, and `head` gets the index of `n`.
    atHead x hx := by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx
      simp [upd_apply, names, loc_high hnf]
    -- The tail stays. The writes are at `loc h`, `head`, and `loc n`.
    atTail t ht := by
      -- `g.snake` is `h :: r`, thus `(n :: g.snake).getLast?` equals `g.snake.getLast?`.
      have : t ∈ g.snake.getLast? := by rw [hs] at ht ⊢; simpa [List.getLast?_cons_cons] using ht
      simpa [upd_apply, names, loc_high hh, loc_high hnf] using hi.atTail t this
    -- The first mark is the new mark of `h`: the step `g.dir` from `h` to `n`. The other marks are
    -- the old marks of the cells after `h`, and `hrl` keeps them.
    marks := by
      show Marks _ (n :: g.snake); rw [hs]
      -- Give the new mark at `h`. The marks of `h :: r` remain as a goal.
      refine ⟨⟨g.dir, hn, by simp [upd_apply, names, loc_inj hh hnf, hhn, loc_high hh]⟩, ?_⟩
      -- Show that each cell `b` of `r` is in the field, and that it is not `h` and not `n`.
      have hnd := hi.nodup; rw [hs] at hnd
      have hr : ∀ b ∈ r, b ∈ g.snake := fun b hb => by rw [hs]; exact List.mem_cons_of_mem _ hb
      exact (hs ▸ hi.marks).congr fun b hb => hrl b (hi.field b (hr b hb))
        (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hb)) (fun e => hns (e ▸ hr b hb))
    shows p hp := by
      -- Split on whether `p` is the new head `n`, the old head `h`, or another cell.
      have := hi.shows p hp
      by_cases e1 : p = n
      -- The new head cell has 7: the snake.
      · subst e1; simp [upd_apply, names, Game.at, content]
      by_cases e2 : p = h
      -- The old head cell has the new mark, which is not 0 and not 6 (`hd`).
      · subst e2; simp [upd_apply, names, loc_inj hp hnf, e1, loc_high hp, Game.at, content, hd, hs]
      -- Each other cell keeps its word and its content.
      · rw [hrl p hp e2 e1]; simpa [Game.at, e1] using this
    -- A wall is not `loc h`, not `head`, and not `loc n`.
    walls i hw := by
      simpa [upd_apply, names, wall_ne hw hh, wall_ne hw hnf, gridA_high hw.1] using hi.walls i hw
    words := by simpa [upd_apply, names, loc_high hh, loc_high hnf] using hi.words
    tickOk := hi.tickOk }

/-- The food step: the free cell `p` gets the food. The snake has eaten the old food, thus the old
food is in the snake, and no other cell of the field has the word 6. -/
theorem Inv.place (hi : Inv m g) (hf : g.food ∈ g.snake) (hp : InField p) (hn : p ∉ g.snake) :
    Inv (upd m (loc p) 6#16) { g with food := p } := by
  -- The write keeps the word of each other cell of the field.
  have hrl : ∀ q, InField q → q ≠ p → upd m (loc p) 6#16 (loc q) = m (loc q) := fun q hq e => by
    simp [upd_apply, loc_inj hq hp, e]
  exact {
    nodup := hi.nodup
    field := hi.field
    -- The write at `loc p` is not at `head` and not at `tail`.
    atHead h hh := by simpa [upd_apply, names, loc_high hp] using hi.atHead h hh
    atTail t ht := by simpa [upd_apply, names, loc_high hp] using hi.atTail t ht
    -- `p` is not in the snake, thus each mark stays.
    marks := hi.marks.congr fun b hb => by
      have hb' := List.mem_of_mem_tail hb
      exact hrl b (hi.field b hb') fun e => hn (e ▸ hb')
    shows q hq := by
      by_cases e : q = p
      -- The new food cell has 6, and it is not in the snake.
      · subst e; simp [upd_apply, Game.at, content, hn]
      -- Each other cell keeps its word. A cell outside the snake is not the old food, because the
      -- old food is in the snake (`hf`).
      · rw [hrl q hq e, hi.shows q hq]
        by_cases hq' : q ∈ g.snake <;>
          simp_all [Game.at, show q ∉ g.snake → q ≠ g.food from fun hn e' => hn (e' ▸ hf)]
    -- A wall is not `loc p`, and the game words `dir`, `turn`, `tick`, and `won` are above `loc p`.
    walls i hw := by simpa [upd_apply, wall_ne hw hp] using hi.walls i hw
    words := by simpa [upd_apply, names, loc_high hp] using hi.words
    tickOk := hi.tickOk }

/-! ## The per-frame invariant -/

/-- The invariant at the start of a frame: `Inv`, a snake of at least two cells, and the food on a
free cell of the field. A won game has `won` set, and each cell of the field shows the snake. -/
def Holds (m : Addr → Word) : Game → Prop
  | .play g => Inv m g ∧ 2 ≤ g.snake.length ∧ (Game.play g).FoodOk board
  | .won => m won ≠ 0#16 ∧ Pic m .won

/-- The cells of the field in row-major order: the cell `(i % cols, i / cols)` for each `i`. -/
def cells : List Cell :=
  (List.range (board.cols * board.rows)).map fun i => (i % board.cols, i / board.cols)

/-- `cells` has exactly the cells of the field: the cell `(x, y)` comes from `i = 20 * y + x`. -/
theorem mem_cells : p ∈ cells ↔ InField p := by
  obtain ⟨x, y⟩ := p
  simp only [cells, InField, board, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨i, hi, h1, h2⟩ => by omega, fun h => ⟨20 * y + x, by omega, by omega, by omega⟩⟩

/-- Each cell occurs once in `cells`, because `(i % cols, i / cols)` determines `i`. -/
theorem cells_nodup : cells.Nodup :=
  List.nodup_range.map _ fun a b h e => h (by simp only [board, Prod.mk.injEq] at e; omega)

/-- The food cell of the grid in `m`: the first cell of the field with the word 6. The proof uses
the food cells of the program as the food cells of the statement. -/
def foodOf (m : Addr → Word) : Cell := (cells.find? fun p => m (loc p) == 6#16).getD (0, 0)

/-- A button bit of the input word: `k &&& n` is 0 exactly when bit `i` of `k` is 0, for
`n = 2 ^ i`. The premise is in the form that `decide` proves for `n = 4, 8, 16, 32`. -/
theorem key_bit (k : Word) (i n : Nat) (h : BitVec.ofNat 16 n = .twoPow 16 i ∧ BitVec.twoPow 16 i ≠ 0#16) :
    (k &&& BitVec.ofNat 16 n = 0#16) = (k.getLsbD i = false) := by
  rw [h.1, BitVec.and_twoPow]; cases k.getLsbD i <;> simp [h.2]

/-- `run_code` executes the body of a procedure symbolically with `simp`. The lemmas unfold the
body, evaluate its expressions, read the memory through each write, and use the frame properties
of the procedures before `place_food`. `run_code` uses each hypothesis in the context as a rewrite
rule (`*`): the hypotheses give the words of the state.

The simp set has each equation lemma of `Stmt.exec` except `eq_7`, the equation of `rep`. Thus
`simp` does not unroll a loop. `exec_rep_lit` unrolls a loop of at most 9 iterations: the 9 steps
of `step_random` in a draw of `free_cell`. A loop of 64 or 512 iterations stays one term, and a
proof names it with `generalize`. -/
macro "run_code" : tactic => `(tactic| simp [body, prog, Stmt.exec.eq_1, Stmt.exec.eq_2,
  Stmt.exec.eq_3, Stmt.exec.eq_4, Stmt.exec.eq_5, Stmt.exec.eq_6, Stmt.exec.eq_8, exec_rep_lit,
  Nat.repeat, Expr.eval, Isa.AluOp.eval, upd_apply, names, Fn.placeFood, Fn.start, Fn.move, helper_mem, helperA, grid,
  helper_game, loc_game, gridA_game, next_res, game_ne, grid_addr, gridA_idx, land511, loc_inj,
  loc_high, gridA_high, gridA_inj, ofNat_succ, wall_code, BitVec.add_sub_cancel, *])

/-! ## The procedure `free_cell` -/

/-- The loop invariant of the scan in `free_cell` after `j` steps from the cell index `c1`. Word
557 is the variable `c` of `free_cell`. `c` is a cell index, and the words of the game do not
change. The word of `c` is 0, or `c` is `(c1 + j) % 512` and the `j` words before it are not 0. -/
def ScanInv (m : Addr → Word) (c1 j : Nat) (st : St) : Prop :=
  (st.mem 557#10).toNat < 512 ∧ (∀ a, GameA a → st.mem a = m a) ∧
    (m (gridA (st.mem 557#10).toNat) = 0#16 ∨
      ((st.mem 557#10).toNat = (c1 + j) % 512 ∧ ∀ i < j, m (gridA ((c1 + i) % 512)) ≠ 0#16))

/-- `free_cell` returns a cell index below 512 in its result word 556. If some grid word is 0, then
the grid word of the result is 0. `place_food_code` and `place_food_ok` use it.

The draws keep `c` below 512, because `c` is `random & 511`. The scan steps from the last draw
`c1` and stops at a word 0 (`ScanInv`). The 512 steps cover each word. -/
theorem free_cell_ok (s : St) :
    ((env[12]?.getD id s).mem 556#10).toNat < 512 ∧
      ((∃ i < 512, s.mem (gridA i) = 0#16) →
        s.mem (gridA ((env[12]?.getD id s).mem 556#10).toNat) = 0#16) := by
  -- `free_cell` has the meaning of its body in the environment of the 12 procedures before it.
  rw [← List.getD_eq_getElem?_getD, call_eq 12 (by decide)]
  -- Run the statement. `run_code` does not unroll the loops of 64 and 512 iterations.
  run_code
  -- The draws: `c` stays below 512, and the words of the game do not change. `s1` is the state
  -- after the 64 iterations, as in `start_code`.
  generalize hr1 : Stmt.exec _ (Stmt.rep (Expr.lit 64#15) _) _ = s1
  have h1 : (s1.mem 557#10).toNat < 512 ∧ ∀ a, GameA a → s1.mem a = s.mem a := by
    -- `rep_inv` applies to the loop term, thus put the loop term back in place of `s1`.
    rw [← hr1]
    -- Before the first iteration, `c` is `random & 511`, thus below 512.
    refine rep_inv _ _ _ (fun _ st => (st.mem 557#10).toNat < 512 ∧ ∀ a, GameA a → st.mem a = s.mem a)
      _ (fun j _ st ⟨hc, hgame⟩ => ?_) ⟨by simp [upd_apply, land511]; omega, fun a ha => by run_code⟩
    -- An iteration draws a new `c` only if the word of `c` is not 0. Each case gives `simp` the
    -- branch of the `if`. In the branch with the draw, `run_code` unrolls the 9 steps of
    -- `step_random`, and `omega` bounds the masked result below 512.
    by_cases hz : s.mem (gridA (st.mem 557#10).toNat) = 0#16 <;>
      exact ⟨by run_code; try omega, fun a ha => by run_code⟩
  -- Unpack the bound on `c` and the frame of the game words after the 64 draws.
  obtain ⟨hc1, hgame1⟩ := h1
  -- The test after the draws reads the word of `c` in `s1`. `hgame1` gives it as the word in
  -- `s`, the form of `hz`.
  rw [hgame1 _ (gridA_game hc1)]
  -- The word of the last draw is 0: the scan does not run, and `free_cell` gives this cell.
  by_cases hz : s.mem (gridA (s1.mem 557#10).toNat) = 0#16
  · rw [ite_eq_left hz]; exact ⟨hc1, fun _ _ _ => hz⟩
  -- Else the test is false, and the code enters the linear scan of 512 steps.
  rw [ite_eq_right hz]
  -- The scan. `s2` is the state after the 512 iterations.
  generalize hr2 : Stmt.exec _ (Stmt.rep (Expr.lit 512#15) _) _ = s2
  have h2 : ScanInv s.mem (s1.mem 557#10).toNat 512 s2 := by
    -- Put the scan loop term back in place of `s2`. Then `rep_inv` applies.
    rw [← hr2]
    -- Before the first iteration, `c` is `c1`, the step 0.
    refine rep_inv _ _ _ (ScanInv s.mem (s1.mem 557#10).toNat) _
      (fun j hj st ⟨hc, hgame, hp⟩ => ?_)
      ⟨by run_code, fun a ha => by run_code, .inr ⟨by run_code; omega, by simp⟩⟩
    -- An iteration advances `c` only if the word of `c` is not 0. Each case gives `simp` the branch
    -- of the `if`.
    by_cases hz' : s.mem (gridA (st.mem 557#10).toNat) = 0#16
    -- The word of `c` is 0: `c` stays.
    · exact ⟨by run_code, fun a ha => by run_code, .inl (by run_code)⟩
    · obtain hp | ⟨hp, hall⟩ := hp
      -- The first part of `hp` says that the word of `c` is 0, but `hz'` says that it is not.
      · exact absurd hp hz'
      -- The word of `c` is not 0, and `c` is `(c1 + j) % 512`. In this form, `run_code` and
      -- `omega` calculate the next `c`.
      rw [hp] at hz' hc
      refine ⟨by run_code; omega, fun a ha => by run_code, .inr ⟨by run_code; omega, fun i hi => ?_⟩⟩
      -- The word of the step `j` is not 0 (`hz'`), and `hall` gives the words before it.
      by_cases e : i = j
      · subst e; exact hz'
      · exact hall i (by omega)
  -- The claim reads the grid words of `s`, thus it does not need the words of the game of `s2`.
  obtain ⟨hc2, -, hp2⟩ := h2
  -- The bound `hc2` closes the first part. It remains to handle a zero word at index `i`.
  refine ⟨hc2, fun i hi hi0 => ?_⟩
  -- Split on whether the scan stopped at a zero word or checked all 512 indices.
  rcases hp2 with hp2 | hp2
  -- The scan stopped at a word 0.
  · exact hp2
  -- The scan made 512 steps, and each word that it saw is not 0. But the word of `i` is 0, and
  -- `i` is the step `(i + 512 - c1) % 512`.
  · have := hp2.2 ((i + 512 - (s1.mem 557#10).toNat) % 512) (by omega)
    rw [show ((s1.mem 557#10).toNat + (i + 512 - (s1.mem 557#10).toNat) % 512) % 512 = i by omega]
      at this
    exact absurd hi0 this

/-! ## The procedure `place_food` -/

/-- The snake fills the field exactly when it has `cols * rows` cells: its cells are distinct
cells of the field, and `cells` has each cell of the field one time. -/
theorem Inv.full (hi : Inv m g) :
    g.snake.length = board.cols * board.rows ↔ ∀ p, InField p → p ∈ g.snake := by
  -- Every cell of the snake is in the field, thus the snake is a subset of `cells`.
  have hsub : g.snake ⊆ cells := fun p hp => mem_cells.2 (hi.field p hp)
  -- Replace `board.cols * board.rows` with `cells.length` (both equal 300).
  rw [show board.cols * board.rows = cells.length by simp [cells]]
  -- Prove both directions with the length bounds of `Nodup` lists.
  refine ⟨fun h p hp => Classical.byContradiction fun hn => ?_, fun h => Nat.le_antisymm
    (hi.nodup.length_le_of_subset hsub) (cells_nodup.length_le_of_subset fun p hp => h p (mem_cells.1 hp))⟩
  -- If `p` is not in the snake, the snake is a subset of `cells.erase p`, thus it is too short.
  have := hi.nodup.length_le_of_subset fun q hq =>
    (List.mem_erase_of_ne fun (e : q = p) => hn (e ▸ hq)).2 (hsub hq)
  -- `cells.erase p` has the length `cells.length - 1`. This contradicts
  -- `h : g.snake.length = cells.length`.
  have hpos := List.length_pos_of_mem (mem_cells.2 hp)
  rw [List.length_erase_of_mem (mem_cells.2 hp)] at this; omega

/-- The food cell of a RAM that holds a game in play is the food of the game: the food is the only
cell of the field with the word 6, because the grid shows the game. -/
theorem Inv.food_eq (hi : Inv m g) (hf : (Game.play g).FoodOk board) : foodOf m = g.food := by
  -- Unpack the food coordinates and the fact that `g.food` is not in `g.snake`.
  obtain ⟨hx, hy, hs⟩ := hf
  -- `hi.mem_loc` and `hs` show that `g.food` is the only field cell that holds 6.
  have h6 : ∀ q, InField q → (m (loc q) = 6#16 ↔ q = g.food) := fun q hq => by
    simpa [hi.mem_loc hq] using fun e => e ▸ hs
  -- Unfold `foodOf`, and split on whether `cells.find?` finds a cell that holds 6.
  unfold foodOf
  cases e : cells.find? fun q => m (loc q) == 6#16 with
  -- `none` is impossible, because `g.food` is in `cells` and holds 6 (`h6`).
  | none => simpa [h6 _ ⟨hx, hy⟩] using List.find?_eq_none.1 e g.food (mem_cells.2 ⟨hx, hy⟩)
  -- `some q`: `q` is in `cells` and holds 6, thus `h6` gives `q = g.food`.
  | some q => simpa [h6 q (mem_cells.1 (List.mem_of_find?_eq_some e))] using List.find?_some e

/-- The effect of `place_food` on the words of the game. `r` is the cell index that `free_cell`
(procedure 12) returns. If the word of `r` is 0, it gets the food word 6. Else `won` gets 1.

`place_food_ok` uses this lemma, thus `place_food_ok` does not run code. The proof runs the
statement with `run_code`, one time for each branch of the `if`. -/
theorem place_food_code (s : St) {r : Nat} (hr0 : ((env[12]?.getD id s).mem 556#10).toNat = r)
    (a : Addr) (ha : GameA a) :
    (env.getD Fn.placeFood id s).mem a =
      if s.mem (gridA r) = 0#16 then upd s.mem (gridA r) 6#16 a else upd s.mem won 1#16 a := by
  -- `gridA_high` and `gridA_game` need the index of the write below 512.
  have hr := (free_cell_ok s).1
  rw [hr0] at hr
  -- Unfold the call of `place_food` to its statement body.
  rw [call_eq Fn.placeFood (by decide)]
  -- `run_code` cannot select a branch of the `if` without the value of the test. Each case gives
  -- the value. The context is small: `hr0`, `hr`, `ha`, and the case.
  by_cases hz : s.mem (gridA r) = 0#16 <;> run_code

/-- `place_food` follows the spec, for each memory `M` that agrees with the memory after
`place_food` on the words of the game. The snake has eaten the food, thus the food is in the snake.
If the snake fills the field, the game is won. Else `place_food` puts a new food on a free cell,
and `foodOf` finds it. `start_ok` and `move_ok` use it.

`free_cell_ok` gives a cell index `r`. If the snake fills the field, no grid word is 0 (`Inv.full`),
thus the word of `r` is not 0, and `won` becomes 1. Else a free cell has the word 0, thus the word
of `r` is 0: `r` is a cell of the field outside the snake, and it gets the food (`Inv.place`).
`place_food_code` gives the words after `place_food`. -/
theorem place_food_ok (s : St) (g : Play) (hi : Inv s.mem g) (hlen : 2 ≤ g.snake.length)
    (hf : g.food ∈ g.snake) (M : Addr → Word)
    (hM : ∀ a, GameA a → M a = (env.getD Fn.placeFood id s).mem a) :
    Holds M (if g.snake.length = board.cols * board.rows then .won
      else .play { g with food := foodOf M }) := by
  -- Run `free_cell` for the candidate index `r < 512`, and for its guarantee: if a grid word is 0,
  -- the word of `r` is 0.
  obtain ⟨hr, hfree⟩ := free_cell_ok s
  generalize hr0 : ((env[12]?.getD id s).mem 556#10).toNat = r at hr hfree
  -- A field cell holds 0 if and only if it is outside `g.snake`, because `g.food` is in `g.snake`.
  have h0 : ∀ q, InField q → (s.mem (loc q) = 0#16 ↔ q ∉ g.snake) := fun q hq => by
    simpa [hi.mem_loc hq] using fun hns e => hns (e ▸ hf)
  -- The words of the game in `M`, with the `if` of the code. Each case below selects a branch.
  have hcode := fun a ha => (hM a ha).trans (place_food_code s hr0 a ha)
  -- `r` is below 512 (`hr`). If `r` is not a wall, it is the index of the cell `(r % 32, r / 32)`
  -- of the field.
  have hfield : ¬ wall r → InField (r % 32, r / 32) ∧ gridA r = loc (r % 32, r / 32) := fun hw => by
    simp only [wall, board] at hw
    exact ⟨by simp only [InField, board]; omega,
      by show gridA r = gridA (32 * (r / 32) + r % 32); rw [Nat.div_add_mod]⟩
  by_cases hfull : g.snake.length = board.cols * board.rows
  · -- The snake fills the field: no grid word is 0, and `won` becomes 1.
    rw [ite_eq_left hfull]
    -- Every field cell belongs to the snake by `Inv.full`.
    have hall := hi.full.1 hfull
    -- Show that the word at `gridA r` is not 0 in both cases: `r` is a wall, or a field cell.
    have hnz : s.mem (gridA r) ≠ 0#16 := by
      by_cases hw : wall r
      -- Walls hold 5, which is not 0.
      · rw [hi.walls r hw]; decide
      -- Every field cell is in the snake (`hall`), thus by `h0` none holds 0.
      · obtain ⟨hp, he⟩ := hfield hw
        simpa [he, h0 _ hp] using hall _ hp
    -- The test of the code is false, thus the code writes only `won`.
    simp only [hnz, ite_false] at hcode
    -- Prove `won ≠ 0` from the write `won := 1`. Then prove `Pic M .won` for each field cell.
    refine ⟨by rw [hcode won (by decide)]; simp [upd_apply], fun p hp => ?_⟩
    rw [hcode _ (loc_game hp)]
    simpa [upd_apply, names, loc_high hp, Game.at, hall p hp] using hi.shows p hp
  · -- A cell of the field is free, thus the word of `r` is 0, and `r` gets the food.
    rw [ite_eq_right hfull]
    -- Because the snake does not fill the field, some field cell `p` is outside the snake.
    obtain ⟨p, hp, hn⟩ : ∃ p, InField p ∧ p ∉ g.snake := by simpa using mt hi.full.2 hfull
    -- By `h0` and `hfree`, the grid word at `r` must be 0.
    have hz : s.mem (gridA r) = 0#16 := hfree ⟨_, hp.lt, (h0 p hp).2 hn⟩
    -- Walls hold 5, thus `r` is not a wall, and it is the index of a field cell outside the snake.
    have hw : ¬ wall r := fun hw => absurd (hi.walls r hw ▸ hz) (by decide)
    obtain ⟨hq, he⟩ := hfield hw
    have hz' : s.mem (loc (r % 32, r / 32)) = 0#16 := he ▸ hz
    have hqn : (r % 32, r / 32) ∉ g.snake := (h0 _ hq).1 hz'
    -- The test of the code is true, thus the code writes the food word 6 at the cell.
    simp only [he, hz', ite_true] at hcode
    -- Get `Inv` for `M` through `Inv.place` and `hcode`. Then prove `FoodOk` for the new food cell.
    have hi' := (hi.place hf hq hqn).congr hcode
    have hfo : (Game.play { g with food := (r % 32, r / 32) }).FoodOk board := ⟨hq.1, hq.2, hqn⟩
    -- `Inv.food_eq` gives `foodOf M = (r % 32, r / 32)`. Then build `Holds`.
    rw [hi'.food_eq hfo]
    exact ⟨hi', hlen, hfo⟩

/-! ## The procedure `start` -/

/-- The loop invariant of the loop of `start` that fills the grid, after `j` iterations. The loop
counter (word 564) is `j`, and `won` stays. Each cell index `i < j` has the word 5 if it is a wall,
else 0.

The invariant does not include `head`, `tail`, `dir`, `turn`, and `tick`, because `start` writes
them after the loops. It must keep `won`, because `start` does not write `won`, and `Inv` needs
`won = 0`. -/
def FillInv (m : Addr → Word) (j : Nat) (st : St) : Prop :=
  st.mem 564#10 = .ofNat 16 j ∧ st.mem won = m won ∧
    ∀ i < j, st.mem (gridA i) = if wall i then 5#16 else 0#16

/-- The invariant of the `start` loop that draws the snake, after `j` iterations. `m` is the memory
before the loop. The loop counter (word 565) is `j`, and `won` does not change. The cell indices
225 to `224 + j` have the mark `RIGHT + 1`, which is 2, and each other grid word does not change.
Each iteration also calls `paint`, which keeps the words of the game (`helper_game`). -/
def DrawInv (m : Addr → Word) (j : Nat) (st : St) : Prop :=
  st.mem 565#10 = .ofNat 16 j ∧ st.mem won = m won ∧
    ∀ i < 512, st.mem (gridA i) = if 225 ≤ i ∧ i < 225 + j then 2#16 else m (gridA i)

/-- The grid words after `start`, before `place_food`, for the cell index `i < 512`. The grid has
16 rows of 32 words, and the cell `(x, y)` has the index `32 * y + x`. The snake is in row 7: its
tail `(1, 7)` has the index 225 = 32 * 7 + 1, and its head `(3, 7)` has the index 227.

The head has the word 7 (`HEAD`). The cells 225 and 226 have the mark `RIGHT + 1`, which is 2. Each
wall has 5, and each other cell has 0. No cell has the food word 6. -/
def startGrid (i : Nat) : Word :=
  if i = 227 then 7#16 else if 225 ≤ i ∧ i < 228 then 2#16 else if wall i then 5#16 else 0#16

/-- The run of `start` up to the call of `place_food`: the memory after `start` is the memory after
`place_food` on a state `Y`. The grid of `Y` is `startGrid`, and `head`, `tail`, `dir`, `turn`,
`tick`, and `won` have the values of the start game. `won` is 0 only because of `hw0`: `start`
does not write `won`.

`run_code` runs the statement. Each of the two loops gets a loop invariant and `rep_inv`. The loop
of 512 iterations writes the walls and the free cells (`FillInv`). The loop of 3 iterations writes
the mark `RIGHT + 1` to the cells 225 to 227 (`DrawInv`). Then the head cell 227 gets 7, and the
other words get their values. -/
theorem start_code (s : St) (hw0 : s.mem won = 0#16) :
    ∃ Y : St, (env.getD Fn.start id s).mem = (env.getD Fn.placeFood id Y).mem ∧
      (∀ i < 512, Y.mem (gridA i) = startGrid i) ∧ Y.mem head = 227#16 ∧ Y.mem tail = 225#16 ∧
      (Y.mem dir = 1#16 ∧ Y.mem turn = 1#16 ∧ Y.mem tick = 15#16 ∧ Y.mem won = 0#16) := by
  -- `start` has the meaning of its body in the environment of the 14 procedures before it.
  rw [call_eq Fn.start (by decide)]
  -- Get the literal statement of procedure 14 from `prog`. `Stmt.exec.eq_5` splits the execution
  -- of each `seq` into two executions. Then each loop is a subterm `Stmt.exec _ (Stmt.rep _ _) _`,
  -- and `generalize` can find it. Without `eq_5`, `generalize` finds no loop.
  simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero, Stmt.exec.eq_5]
  -- The loop that fills the grid. `s1` is the state after the 512 iterations. With this name, `h1`
  -- can state facts about the words of `s1`, and the last `run_code` reads `s1` through `h1`.
  -- Thus `run_code` does not unfold the loop.
  generalize hr1 : Stmt.exec _ (Stmt.rep (Expr.lit 512#15) _) _ = s1
  have h1 : FillInv s.mem 512 s1 := by
    -- `rep_inv` applies to the loop term, thus put the loop term back in place of `s1`.
    rw [← hr1]
    -- Before the first iteration, `set 564 0` sets the counter to 0, `won` is the word of `s`, and
    -- no cell index is below 0. The goal that remains is one iteration, from `j` to `j + 1`.
    refine rep_inv _ _ _ (FillInv s.mem) _ (fun j hj st ⟨hc, hw, hg⟩ => ?_)
      ⟨by run_code, by run_code, by simp⟩
    -- `hj` states the iteration count as the expression `(Expr.lit 512#15).eval _`. `omega` needs
    -- the literal 512.
    replace hj : j < 512 := by simpa [Expr.eval] using hj
    -- The counter is a 16-bit word, thus `run_code` rewrites the address `25 + i` of the write to
    -- `gridA (j % 65536)`. `hj'` rewrites it to `gridA j`. Then `gridA_high` and `gridA_inj` can
    -- use `hj : j < 512`, and `simp` sees that the write does not change 564 or `won`.
    have hj' : j % 65536 = j := Nat.mod_eq_of_lt (by omega)
    -- `run_code` rewrites the wall test of the code to `wall j` (`wall_code`). But it cannot select
    -- a branch of the `if` without the value of `wall j`. Each case gives the value.
    by_cases hwj : wall j <;>
    -- The counter becomes `j + 1`, `won` stays, and each cell index below `j + 1` is correct.
    · refine ⟨by run_code, by run_code, fun i hi => ?_⟩
      -- For `i ≠ j`, `simp` must show that `gridA i` is not `gridA j` and not 564. `gridA_inj`
      -- and `gridA_high` need `i < 512` for this, and `simp` cannot get it from `hi : i < j + 1`.
      have hi' : i < 512 := by omega
      -- The word of `j` is the word that this iteration writes.
      by_cases e : i = j
      · run_code
      -- The word of an index `i < j` stays, and `hg` gives it. `simp` cannot show the premise
      -- `i < j` of `hg`, thus `omega` shows it.
      · have := hg i (by omega); run_code
  -- The loop that draws the snake. `s2` is the state after the 3 iterations, for the same reason
  -- as `s1`.
  generalize hr2 : Stmt.exec _ (Stmt.rep (Expr.lit 3#15) _) _ = s2
  have h2 : DrawInv s1.mem 3 s2 := by
    -- Put the draw loop term back in place of `s2`. Then `rep_inv` applies.
    rw [← hr2]
    -- Before the first iteration, `set_color` and `clear_screen` keep the words of the game, and
    -- `set 565 0` sets the counter to 0. In the grid part, `run_code` leaves the case
    -- `225 ≤ i ∧ i < 225`, and `omega` shows that this case is impossible.
    refine rep_inv _ _ _ (DrawInv s1.mem) _ (fun j hj st ⟨hc, hw, hg⟩ => ?_)
      ⟨by run_code, by run_code, fun i hi => by run_code; omega⟩
    -- Convert the loop bound expression into `j < 3` for `omega`.
    replace hj : j < 3 := by simpa [Expr.eval] using hj
    -- The address of the write is `25 + (225 + j)`. `run_code` rewrites it to
    -- `gridA ((225 + j) % 65536)`, and `hj2` rewrites that to `gridA (225 + j)`.
    have hj2 : (225 + j) % 65536 = 225 + j := Nat.mod_eq_of_lt (by omega)
    -- `gridA_inj` and `gridA_high` need `225 + j < 512` to compare `gridA (225 + j)` with the
    -- other addresses. `simp` cannot get it from `hj : j < 3`.
    have hj3 : 225 + j < 512 := by omega
    -- The counter becomes `j + 1`, `won` stays, and the marks extend by one cell. `run_code` reads
    -- the words of `st` through `hg`, with the premise `hi`.
    refine ⟨by run_code, by run_code, fun i hi => ?_⟩
    -- Split on whether `i` is the cell `225 + j` that this iteration writes, or another cell.
    by_cases e : i = 225 + j
    -- The word that this iteration writes: `simp` rewrites `i` to `225 + j` with `e`.
    · run_code
    -- A word that stays: its mark condition is the same after this iteration. `simp` cannot see
    -- this, thus `omega` shows it.
    · have : (225 ≤ i ∧ i < 225 + (j + 1)) ↔ (225 ≤ i ∧ i < 225 + j) := by omega
      run_code
  -- The loop counters are not words of the game, and the proof does not use them again.
  obtain ⟨-, hw1, hg1⟩ := h1
  obtain ⟨-, hw2, hg2⟩ := h2
  -- `Lang.lower` folds the address `25 + 227` of `grid[START + 2] = HEAD` into the constant 252.
  -- Thus the write of `HEAD` is at `252#10`, not at a `gridA` address, and `gridA_inj` does not
  -- apply. `h252` tells `simp` that `gridA i` is 252 only for the index 227.
  have h252 : ∀ i < 512, (gridA i = 252#10) = (i = 227) := fun i hi => by
    rw [show (252#10 : Addr) = gridA 227 from rfl, gridA_inj hi (by omega)]
  -- Run the writes after the loops: `HEAD`, `tail`, `head`, `turn`, `dir`, and `tick`. The goal
  -- is then `∃ Y` with the state before the call of `place_food`.
  run_code
  -- `Y` is that state, thus the first part is `rfl`. The writes give the six words, and `won`
  -- comes from `hw2`, `hw1`, and `hw0`.
  refine ⟨_, rfl, fun i hi => ?_, by run_code⟩
  -- A grid word: the write of `HEAD` (`h252`), then the marks (`hg2`), then the walls and the
  -- free cells (`hg1`). `unfold startGrid` shows `simp` the same `if` on the right side.
  unfold startGrid; run_code

/-- A memory with the grid `startGrid` and the start words holds the start game with the food on
the head `(3, 7)`.

The food must be in the snake. No grid word is 6, and `Game.at` shows a cell of the snake as the
snake, not as the food. Thus with a food outside the snake, `shows` is false. `place_food_ok` also
needs a food in the snake. -/
theorem start_inv {m : Addr → Word} (hg : ∀ i < 512, m (gridA i) = startGrid i)
    (hh : m head = 227#16) (ht : m tail = 225#16)
    (hw : m dir = 1#16 ∧ m turn = 1#16 ∧ m tick = 15#16 ∧ m won = 0#16) :
    Inv m (start board (3, 7)) where
  -- The snake is `[(3, 7), (2, 7), (1, 7)]`. `decide` checks its three cells.
  nodup := by decide
  field := by decide
  -- `cases` makes the cell the head `(3, 7)`, which has the index 227.
  atHead _ h := by cases h; exact hh
  -- `cases` makes the cell the tail `(1, 7)`, which has the index 225.
  atTail _ h := by cases h; exact ht
  -- The cells 226 and 225 have the mark `RIGHT + 1`, and the step `RIGHT` goes from each of them
  -- to the cell before it. The last cell has no mark (`trivial`).
  marks := ⟨⟨.right, rfl, (hg 226 (by decide)).trans (by decide)⟩,
    ⟨.right, rfl, (hg 225 (by decide)).trans (by decide)⟩, trivial⟩
  -- The grid word of `p` is `startGrid` of its index (`hg`). `decide` checks the content of
  -- `startGrid` for the 300 cells of the field.
  shows p hp := by
    have hs : ∀ x < 20, ∀ y < 15,
        content (startGrid (32 * y + x)) = (Game.play (start board (3, 7))).at (x, y) := by decide
    exact (congrArg content (hg _ hp.lt)).trans (hs p.1 hp.1 p.2 hp.2)
  -- `decide` checks that `startGrid` has 5 for each wall. The recursion depth of `decide` grows
  -- with the bound of the `∀`. For the bound 512, it is above the default `maxRecDepth` (the
  -- bound 200 also fails). `hs` has two small bounds, 20 and 15, thus it does not need the option.
  walls i hi := by
    have h5 : ∀ i < 512, wall i → startGrid i = 5#16 := by set_option maxRecDepth 4000 in decide
    exact (hg i hi.1).trans (h5 i hi.1 hi)
  words := hw
  tickOk := by decide

/-- `start` starts the game of the spec, for each memory `M` that has the words of the game after
`start`. The premise `hw0` is necessary, because `start` does not write `won`, and `Inv` needs
`won = 0`. The callers give it: `loop` runs `move` only if `won` is 0, and the memory starts at 0
before `setup` calls `start`.

`start_code` gives the state `Y` at the call of `place_food`, and `start_inv` gives `Inv` for `Y`
and the start game with the food on the head. `place_food_ok` then puts the food on a free cell. -/
theorem start_ok (s : St) (hw0 : s.mem won = 0#16) (M : Addr → Word)
    (hM : ∀ a, GameA a → M a = (env.getD Fn.start id s).mem a) :
    Holds M (.play (start board (foodOf M))) := by
  -- Run `start` up to `place_food` to get the intermediate state `Y` and its game words.
  obtain ⟨Y, e, hg, hh, ht, hw⟩ := start_code s hw0
  -- `place_food_ok` needs `Inv`, a snake of at least 2 cells, and a food in the snake. `hM` and
  -- `e` give the words of the game after `place_food` on `Y`.
  have := place_food_ok Y _ (start_inv hg hh ht hw) (by decide) (by decide) M
    fun a ha => (hM a ha).trans (congrFun e a)
  -- The snake of 3 cells does not fill the 300 cells, thus `simp` removes the `if` of the
  -- result. What stays is the start game with the food `foodOf M`.
  simpa [start, board] using this

/-! ## The procedure `move`

Three code lemmas run the statement of `move`: one for each outcome of the code. The outcomes are
the crash, the food, and the step. Their premises are words of the memory, thus each statement
tells what the code reads. `move_ok` rewrites these words in terms of the spec, and applies the
`Inv` lemmas. -/

/-- A snake of at least two cells has a tail `t`, a cell `a` before it, and a head `h`. The three
forms give the cell before the tail (`l ++ [a, t]`), the snake without its tail (`l ++ [a]`), and
the head (`h :: …`). Example: for `[h, a, t]`, `l = [h]` and `r = [a]`. `move_ok` uses each form. -/
theorem two_cells {s : List Cell} (hlen : 2 ≤ s.length) :
    ∃ l a t h r, s = l ++ [a, t] ∧ l ++ [a] = h :: r ∧ s = h :: (r ++ [t]) := by
  -- Write `s` as `l1 ++ [t]`. An empty `s` contradicts `2 ≤ s.length`.
  rcases List.eq_nil_or_concat s with e | ⟨l1, t, e⟩
  · simp [e] at hlen
  -- Write `l1` as `l ++ [a]`. An empty `l1` contradicts `2 ≤ s.length`.
  · rcases List.eq_nil_or_concat l1 with e1 | ⟨l, a, e1⟩
    · simp [e, e1] at hlen
    -- `l ++ [a]` is not empty, thus write it as `h :: r`. Then prove the three equations.
    · obtain ⟨h, r, hr⟩ := List.exists_cons_of_length_pos (by simp : 0 < (l ++ [a]).length)
      exact ⟨l, a, t, h, r, by simp [e, e1], hr, by rw [← List.cons_append, ← hr]; simp [e, e1]⟩

/-- The crash case of the code. The next cell is `stepW` of `head` and `turn`. If its word is not 0
and not 6, and it is not the tail cell, then `move` runs `start` on a state `X` with `won = 0`.

`move_ok` uses it for a wall and for the body. The tail step does not change the word of the next
cell (`hnt`), thus the second test of the code reads the same word. `move` does not write `won`
(`hwon`). `run_code` runs the statement. -/
theorem move_crash (s : St) (htl : (s.mem tail).toNat < 512) (hwon : s.mem won = 0#16)
    (h0 : s.mem (gridA (stepW (s.mem head) (s.mem turn)).toNat) ≠ 0#16)
    (h6 : s.mem (gridA (stepW (s.mem head) (s.mem turn)).toNat) ≠ 6#16)
    (hnt : gridA (stepW (s.mem head) (s.mem turn)).toNat ≠ gridA (s.mem tail).toNat) :
    ∃ X : St, X.mem won = 0#16 ∧ (env.getD Fn.move id s).mem = (env.getD Fn.start id X).mem := by
  -- `gridA_high` and `gridA_game` need the index of each grid word below 512: `htl` for the tail
  -- and `this` for the next cell. Without a bound, `run_code` stops at the recursion limit.
  have := stepW_lt (s.mem head) (s.mem turn)
  -- Unfold the call of `move` to its statement body.
  rw [call_eq Fn.move (by decide)]
  -- Execute `move` symbolically. `h0`, `h6`, and `hnt` select the crash branch, which calls
  -- `start`.
  run_code
  -- `X` is the state before the call of `start`.
  exact ⟨_, by run_code, rfl⟩

/-- The food case of the code. If the word of the next cell `n` is 6, then `move` writes four
words: `dir`, the mark of the old head, `head`, and the head word 7 of `n`. Then it runs
`place_food` on a state `Y` with these words of the game.

`move_ok` uses it for the food. The code does no tail step, because the word of `n` is 6.
`run_code` runs the statement. -/
theorem move_eat (s : St) {n : Nat} (hn : (stepW (s.mem head) (s.mem turn)).toNat = n)
    (hhd : (s.mem head).toNat < 512) (h6 : s.mem (gridA n) = 6#16) :
    ∃ Y : St, (∀ b, GameA b → Y.mem b = upd (upd (upd (upd s.mem dir (s.mem turn))
        (gridA (s.mem head).toNat) (s.mem turn + 1#16)) head (stepW (s.mem head) (s.mem turn)))
        (gridA n) 7#16 b) ∧ (env.getD Fn.move id s).mem = (env.getD Fn.placeFood id Y).mem := by
  -- `gridA_high` and `gridA_game` need the index of each grid word below 512: `hhd` for the head
  -- and `this` for `n`. Without a bound, `run_code` stops at the recursion limit.
  have := stepW_lt (s.mem head) (s.mem turn)
  rw [hn] at this
  -- Unfold the call of `move` and run the food branch (`h6`) up to `place_food`.
  rw [call_eq Fn.move (by decide)]
  run_code
  -- `Y` is the state before the call of `place_food`, and `run_code` gives each word of the game.
  exact ⟨_, fun b hb => by run_code, rfl⟩

/-- The step case of the code. The word of the next cell `n` is not 6, and it is 0 or `n` is the
tail cell `tl`. Then `move` frees the tail cell, and it moves `tail` in the direction of its mark.
Then it moves the head into `n`.

`move_ok` uses it for a free cell and for the cell that the tail leaves. The code reads the word of
`n` two times: before the tail step, and after it. For `n = tl`, the first word is the mark of the
tail, and the second word is 0. `run_code` runs the statement in each case. -/
theorem move_step (s : St) {n tl : Nat} (hn : (stepW (s.mem head) (s.mem turn)).toNat = n)
    (htl : (s.mem tail).toNat = tl) (htl5 : tl < 512) (hhd : (s.mem head).toNat < 512)
    (h6 : s.mem (gridA n) ≠ 6#16) (h0 : s.mem (gridA n) = 0#16 ∨ n = tl) :
    ∀ b, GameA b → (env.getD Fn.move id s).mem b = upd (upd (upd (upd (upd (upd s.mem dir
      (s.mem turn)) (gridA tl) 0#16) tail (stepW (s.mem tail) (s.mem (gridA tl) - 1)))
      (gridA (s.mem head).toNat) (s.mem turn + 1#16)) head (stepW (s.mem head) (s.mem turn)))
      (gridA n) 7#16 b := by
  intro b hb
  -- `gridA_high` and `gridA_game` need the index of each grid word below 512: `htl5`, `hhd`, and
  -- `this` for `n`.
  have := stepW_lt (s.mem head) (s.mem turn)
  rw [hn] at this
  -- Unfold the call of `move` to its statement body.
  rw [call_eq Fn.move (by decide)]
  -- The second test of the code reads the word of `n` after the tail step. Each case gives `simp`
  -- this word: 0 from `h0`, or the 0 that the tail step writes at `n = tl`.
  rcases h0 with h0 | rfl <;> run_code

/-- `move` follows `Spec.move`, for each memory `M` that agrees with the memory after `move` on the
words of the game. If the invariant holds before `move`, it holds for `M` and the game of the spec,
with the food cell of `M`. `loop_ok` uses it.

The proof follows the cases of the spec. In each case, a code lemma gives the words after `move`,
and `simp only` rewrites them in terms of the spec. `hH`, `hT`, `hturn`, `hmt`, and `hwt` give the
words that the code reads. `gridA_idx` rewrites each grid word to `loc` of a cell.

* The head goes into a wall, or into the body: the tail steps, and `start` runs (`move_crash`,
  `start_ok`). The word of the next cell is not 0 and not 6, and the tail step does not change it.
* The head goes into the food: the head step (`move_eat`, `Inv.head_step`), then `place_food` runs
  (`place_food_ok`).
* The head goes into a free cell, or into the cell that the tail leaves: the tail step
  (`move_step`, `Inv.tail_step`), then the head step. The tail steps first, thus the tail cell is
  free. -/
theorem move_ok (s : St) (g : Play) (hhold : Holds s.mem (.play g)) (M : Addr → Word)
    (hM : ∀ a, GameA a → M a = (env.getD Fn.move id s).mem a) :
    Holds M (move board g (foodOf M)) := by
  -- Unpack `Inv`, the snake length, and `FoodOk` (the food cell is in the field and not in the
  -- snake).
  obtain ⟨hi, hlen, hfx, hfy, hfs⟩ := hhold
  -- `move` writes `dir` before it reads it, and it does not read `tick`. Thus the old values are
  -- not necessary.
  obtain ⟨-, hturn, -, hwon⟩ := hi.words
  -- The tail `t` with the cell `a` before it, and the head `h`.
  obtain ⟨l, a, t, h, r, hlt, hr, hs⟩ := two_cells hlen
  -- The words that the code reads: `head`, `tail`, and the mark of the tail. The mark is the step
  -- `dt` from `t` to `a`, thus `tail` gets the index of `a`.
  have hH := hi.atHead h (by simp [hs])
  have hh : InField h := hi.field h (by simp [hs])
  have hT := hi.atTail t (by simp [hlt])
  have ht : InField t := hi.field t (by simp [hlt])
  obtain ⟨dt, hdt, hmt⟩ := Marks.last (hlt ▸ hi.marks)
  -- `next_code` turns `dt` on `t` into the index calculation `stepW (idx t) dt.code = idx a`.
  have hwt : stepW (idx t) dt.code = idx a := by have := next_code t ht dt; rw [hdt] at this; exact this.1
  -- The indices in `head` and `tail` are below 512, for `move_crash`, `move_eat`, and `move_step`.
  have hhd : (s.mem head).toNat < 512 := by rw [hH]; exact hh.idx_lt
  have htl : (s.mem tail).toNat < 512 := by rw [hT]; exact ht.idx_lt
  -- The tail is not in the rest of the snake, because the cells are distinct.
  have hne : t ∉ l ++ [a] := (nodup_concat (by simpa [hlt] using hi.nodup)).2
  -- `move_crash` in terms of the spec: the next cell is `stepW (idx h) g.turn.code`, and the
  -- tail cell is `loc t`. The two cases of the crash below give its three premises.
  have crash := move_crash s htl hwon
  simp only [hH, hT, hturn, gridA_idx] at crash
  -- `move` first writes `turn` to `dir`. `dir` is 539: it is not below 539, and it is not `won`.
  -- Thus `Inv.change` keeps the other fields.
  have hi1 : Inv (upd s.mem dir g.turn.code) { g with dir := g.turn } :=
    hi.change (fun b _ hb => by simp only [upd_apply]; rw [ite_eq_right]; rintro rfl; revert hb; decide)
      ⟨by simp [upd_apply], by simpa [upd_apply, names] using hturn,
        by simpa [upd_apply, names] using hi.words.2.2.1⟩ hi.tickOk
  -- Relate `Spec.next board h g.turn` to `stepW (idx h) g.turn.code`. Then unfold `Spec.move`.
  have hnext := next_code h hh g.turn
  simp only [Spec.move, hs, List.head?_cons, Option.bind_some]
  -- Split on whether the head steps off the board (`none`) or to a field cell `n` (`some n`).
  cases hn : next board h g.turn with
  | none =>
    -- The head goes into a wall. The wall word 5 is not 0 and not 6, and a wall is not `loc t`.
    simp only [hn] at hnext ⊢
    obtain ⟨X, hX, e⟩ := crash (by rw [hi.walls _ hnext]; decide) (by rw [hi.walls _ hnext]; decide)
      (of_eq_false (wall_ne hnext ht))
    exact start_ok X hX M fun a ha => (hM a ha).trans (congrFun e a)
  | some n =>
    simp only [hn] at hnext ⊢
    have hnf : InField n := hnext.2
    -- `hloc` characterizes when `loc n` holds 0 or 6 in terms of `g.snake` and `g.food`.
    have hloc := hi.mem_loc hnf
    -- The next cell is `n`, thus its grid word is `loc n`.
    simp only [hnext.1, gridA_idx] at crash
    by_cases hf : n = g.food
    · -- The head goes into the food: the head step, then `place_food` runs.
      rw [ite_eq_left hf]
      have hns : n ∉ g.snake := hf ▸ hfs
      -- `move_eat` with the index of `n`. `hloc.2` gives `s.mem (loc n) = 6#16`. Then `simp only`
      -- rewrites the words of `Y` in terms of the spec, the form of `Inv.head_step`.
      obtain ⟨Y, hY, e⟩ := move_eat s (by rw [hH, hturn, hnext.1]) hhd
        (by rw [gridA_idx]; exact hloc.2.2 ⟨hns, hf⟩)
      simp only [hH, hturn, hnext.1, gridA_idx] at hY
      -- `Inv.head_step` gives `Inv` for `Y`. Then `place_food_ok` places the new food.
      have hi2 := (Inv.head_step (g := { g with dir := g.turn }) hi1 hs hn hns).congr hY
      have := place_food_ok Y _ hi2 (by simp [hs]) (by simp [hf]) M
        fun a ha => (hM a ha).trans (congrFun e a)
      simpa [hs] using this
    rw [ite_eq_right hf]
    -- `g.snake.dropLast` equals `l ++ [a]` by `hr : l ++ [a] = h :: r`.
    have hdl : (h :: (r ++ [t])).dropLast = l ++ [a] := by rw [hr, ← List.cons_append, List.dropLast_concat]
    by_cases hb : n ∈ (h :: (r ++ [t])).dropLast
    · -- The head goes into the body: the word of `n` is a mark, and `n` is not the tail cell.
      rw [ite_eq_left hb]
      -- `n` is in `g.snake`, thus by `hloc` its grid word is not 0 and not 6, and `crash` applies.
      have hns : n ∈ g.snake := hs ▸ (List.dropLast_sublist _).subset hb
      obtain ⟨X, hX, e⟩ := crash (by simp [hloc.1, hns]) (by simp [hloc.2, hns])
        fun e => hne ((loc_inj hnf ht).1 e ▸ hdl ▸ hb)
      exact start_ok X hX M fun a ha => (hM a ha).trans (congrFun e a)
    · -- The head goes into a free cell, or into the cell that the tail leaves: the tail step,
      -- then the head step.
      rw [ite_eq_right hb]
      have hna : n ∉ l ++ [a] := hdl ▸ hb
      -- The word of `n` is 0, or `n` is the tail cell. A cell outside the snake shows nothing.
      have h0 : s.mem (loc n) = 0#16 ∨ n = t := by
        by_cases hnt : n = t
        · exact .inr hnt
        · exact .inl (hloc.1.2 ⟨by simpa [hlt, hnt] using hna, hf⟩)
      -- `move_step` with the indices of `n` and `t`. `hloc.2` excludes the word 6, because
      -- `n ≠ g.food`. `h0.imp_right` changes the part `n = t` of `h0` into the equation of the
      -- indices.
      have hcode := move_step s (by rw [hH, hturn, hnext.1]) (by rw [hT]) ht.idx_lt hhd
        (by rw [gridA_idx]; simp [hloc.2, hf])
        (by rw [gridA_idx]; exact h0.imp_right fun e => by rw [e])
      -- The words after `move` in terms of the spec. The new `tail` is the step from `t` in the
      -- direction of its mark: `dt.code + 1 - 1` is `dt.code`, and `hwt` gives `idx a`.
      simp only [hH, hT, hturn, hnext.1, gridA_idx, hmt, BitVec.add_sub_cancel, hwt] at hcode
      -- The tail step, then the head step on the snake `l ++ [a]`, which is `h :: r`.
      have hft : g.food ≠ t := fun e => hfs (e ▸ by simp [hlt])
      have hi2 := Inv.tail_step (g := { g with dir := g.turn }) hi1 hlt hft
      have hi3 := (Inv.head_step hi2 hr hn hna).congr fun b hb => (hM b hb).trans (hcode b hb)
      -- The new snake `n :: (l ++ [a])` has at least two cells. The food is not `n` (`hf`), and it
      -- is not in the old snake (`hfs`).
      refine ⟨by simpa [hdl] using hi3, by simp, ⟨hfx, hfy, ?_⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hf e.symm, fun e => hfs (hs ▸ (List.dropLast_sublist _).subset e)⟩

/-! ## The procedures `setup` and `loop` -/

/-- A conditional write is a write of a conditional value. In this form, the four button tests of
`loop` give one value of `turn`, not four nested `if`s on the state. -/
theorem exec_cond_set (env : List (St → St)) (c e : Expr) (a : Addr) (s : St) :
    (Stmt.ite c (.seq (.set a e) .skip) .skip).exec env s =
      { s with mem := upd s.mem a (if c.eval s.mem ≠ 0 then e.eval s.mem else s.mem a) } := by
  -- Unfold `Stmt.exec` on `ite` and split on whether `c.eval s.mem ≠ 0` holds.
  simp only [Stmt.exec]; split
  -- In the true branch, both sides update `a` to `e.eval s.mem`.
  · rfl
  -- A write of the old word changes nothing. `split` makes one goal for each branch of the `if`
  -- of `upd`, and `simp_all` closes each with the condition of the branch.
  · rw [show upd s.mem a (s.mem a) = s.mem from funext fun b => by simp only [upd_apply]; split <;> simp_all]

/-- `loop` follows `Spec.frame`, and a won game stays won. The input word `key` is at address 571.

`X` is the state after the button tests and `step_random`: `turn` is `steer`, and the other words
of the game stay. If the tick ends, `move` runs on `X` with `tick` 15 (`move_ok`), and `wait` keeps
the words of the game. Else only `tick` decreases. In a won game, `won` is not 0, thus `move` does
not run. `follows` uses it.

`hhold` depends on `G`. Without `generalizing := false`, the `match` also generalizes `hhold`.
Then the term is not the `match` of `Spec.run`, and `follows` cannot use `loop_ok`. -/
theorem loop_ok (s : St) (G : Game) (key : Word) (hhold : Holds s.mem G) :
    Holds (env.getD 17 id { s with mem := upd s.mem 571#10 key }).mem
      (match (generalizing := false) G with
       | .play g => frame board g key (foodOf (env.getD 17 id { s with mem := upd s.mem 571#10 key }).mem)
       | .won => .won) := by
  -- Unfold procedure 17 (`loop`). `exec_cond_set` changes each of the four button tests into a
  -- write of a conditional value.
  rw [call_eq 17 (by decide)]
  simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero, Stmt.exec.eq_5, exec_cond_set]
  -- `X` is the state after the button tests and `step_random`, and `R` is the state after `wait`.
  generalize hX : Stmt.exec _ (Stmt.call 11) _ = X
  generalize hR : Stmt.exec _ (Stmt.call 4) _ = R
  -- Up to `X`, the code writes only `turn` and words outside the game. Thus each other game word
  -- is the same as in `s`.
  have hX1 : ∀ a, GameA a → a ≠ turn → X.mem a = s.mem a := fun a ha h => by rw [← hX]; run_code
  -- `simp` cannot prove the premise `GameA a` of `hX1`. Thus give `run_code` the words `tick` and
  -- `won` of `X` as facts.
  have hXk := hX1 tick (by decide) (by decide); have hXw := hX1 won (by decide) (by decide)
  -- Split on whether the game is won or in play.
  cases G with
  | won =>
    -- `won` is not 0, thus `move` does not run, and only `turn` and `tick` change. The claim has
    -- two parts: `won` is not 0, and the grid shows the snake. In each part, `rw [← hR]` puts the
    -- call of `wait` back in place of `R`. The split on the new tick (word 541) gives `simp` the
    -- branch of `if tick == 0`. In the two goals of the grid, `hXp` and `hgp` give the word of
    -- `p` in `X` and in `s`. The two goals of `won` have no `p`, thus `try` skips these lines.
    obtain ⟨hwon, hgrid⟩ := hhold
    refine ⟨?_, fun p hp => ?_⟩ <;> rw [← hR] <;> by_cases ht : s.mem 541#10 - 1#16 = 0#16
    all_goals try have hXp := hX1 _ (loc_game hp) (of_eq_false (loc_high hp (by decide)).1)
    all_goals try have hgp := hgrid p hp
    all_goals run_code
  | play g =>
    -- Unpack `Inv`, the snake length, `FoodOk`, the game words, and the tick bounds before the
    -- frame step.
    obtain ⟨hi, hlen, hf⟩ := hhold
    obtain ⟨hd, htu, hk, hw0⟩ := hi.words
    obtain ⟨ht1, ht2⟩ := hi.tickOk
    -- The four button tests give `steer`: a case split on the four bits and on the direction. This
    -- gives 64 cases (16 bit patterns, 4 directions), and `simp` evaluates both sides of each.
    -- Example: for `dir = UP` with the RIGHT and DOWN bits set, the result is RIGHT.
    have hXt : X.mem turn = (steer g key).code := by
      rw [← hX]; run_code
      simp only [key_bit key 2 4 (by decide), key_bit key 3 8 (by decide), key_bit key 4 16 (by decide),
        key_bit key 5 32 (by decide), steer, List.foldl, Dir.bit]
      by_cases b2 : key[2] <;> by_cases b3 : key[3] <;> by_cases b4 : key[4] <;>
        by_cases b5 : key[5] <;> rcases g.dir with _ | _ | _ | _ <;> simp [b2, b3, b4, b5, Dir.code, Dir.back]
    -- Show that the words below 539 and `won` are not `tick`, and that `X` keeps them from `s`.
    have hXo : ∀ a, GameA a → a.toNat < 539 ∨ a = won → a ≠ tick ∧ X.mem a = s.mem a := fun a ha h =>
      ⟨by rintro rfl; revert h; decide, hX1 a ha (by rintro rfl; revert h; decide)⟩
    -- `Inv.change` needs `dir` of the new state. `X` keeps `dir`, and `hd` gives its value.
    have hXd : X.mem dir = g.dir.code := (hX1 _ (by decide) (by decide)).trans hd
    -- Unfold `Spec.frame` to expose the `if g.tick = 1` branch.
    simp only [frame]
    by_cases h1 : g.tick = 1
    · -- The tick ends, thus `move` runs on the state with `tick` 15.
      simp only [h1, ite_true]
      -- Update `Inv` for `turn := steer g key` and `tick := board.speed`, before the call of
      -- `move`.
      have hS : Inv (upd (upd X.mem tick 0#16) tick 15#16)
          { g with turn := steer g key, tick := board.speed } :=
        hi.change (fun a ha h => by have := hXo a ha h; run_code)
          ⟨by run_code, by run_code, by simp [upd_apply, board]⟩ ⟨by decide, by decide⟩
      -- Apply `move_ok` to the updated state with `R.mem` as the memory after `wait`.
      exact move_ok ⟨upd (upd X.mem tick 0#16) tick 15#16, X.out⟩ _ ⟨hS, hlen, hf⟩ R.mem
        fun a ha => by rw [← hR]; run_code
    · -- The tick goes down by one.
      simp only [h1, ite_false]
      -- The code writes `tick - 1` as a 16-bit word. `hsub` gives this word as `g.tick - 1`, and
      -- `hnz` shows that it is not 0. Thus `run_code` selects the branch without `move`.
      have hsub : BitVec.ofNat 16 g.tick - 1#16 = BitVec.ofNat 16 (g.tick - 1) := by
        apply BitVec.eq_of_toNat_eq; simp [board] at ht2 ⊢; omega
      have hnz : BitVec.ofNat 16 (g.tick - 1) ≠ 0#16 := by
        intro h; have := congrArg BitVec.toNat h; simp [board] at this ht2; omega
      -- Update `Inv` with `turn := steer g key` and `tick := g.tick - 1`. The length and the food
      -- stay.
      refine ⟨hi.change (fun a ha h => by have := hXo a ha h; rw [← hR]; run_code)
        ⟨by rw [← hR]; run_code, by rw [← hR]; run_code, by rw [← hR]; run_code⟩ ⟨by omega, by omega⟩,
        hlen, hf⟩

/-! ## The claim -/

/-- `setup` starts the game: `init` keeps the words of the game, thus `won` is 0 for `start`.
`follows` uses it. -/
theorem setup_ok (keys : Nat → Word) :
    Holds (prog.state keys 0).mem (.play (start board (foodOf (prog.state keys 0).mem))) := by
  -- Run `setup` from the zero memory up to its tail call of `start`. `won` stays 0.
  obtain ⟨X, hX, e⟩ : ∃ X : St, X.mem won = 0#16 ∧ prog.state keys 0 = env.getD Fn.start id X := by
    -- `prog.state keys 0` equals `env.getD 16 id ⟨fun _ => 0, []⟩` because procedure 16 is `setup`.
    show ∃ X : St, _ ∧ env.getD 16 id ⟨fun _ => 0, []⟩ = _
    -- Unfold procedure 16 and execute `setup` up to its call to `start`.
    rw [call_eq 16 (by decide)]
    run_code
    -- `X` is the state before `call start`. `init` and the write of `random` keep `won`, thus
    -- `won` is still 0 from the zero memory.
    exact ⟨_, by run_code, rfl⟩
  -- Apply `start_ok` to `X`, and rewrite `prog.state keys 0` with `e`.
  exact start_ok X hX _ fun a _ => by rw [e]

/-- The invariant gives the two parts of the claim: the food is on a free cell of the field, and the
grid shows the game. `Pic` is `Shows` with the address `loc p`. -/
theorem Holds.claim {G : Game} (h : Holds m G) : G.FoodOk board ∧ Shows board grid m G := by
  -- Convert `Pic m G` (indexed by `loc (x, y)`) into `Shows board grid m G` (indexed by
  -- `grid + 32 * y + x`).
  have pic : Pic m G → Shows board grid m G := fun hp x hx y hy => by
    simpa [loc, gridA, Nat.add_assoc] using hp (x, y) ⟨hx, hy⟩
  -- Split on whether the game is in play or won to extract `FoodOk` and `Pic`.
  cases G with
  | play g => exact ⟨h.2.2, pic h.1.shows⟩
  | won => exact ⟨trivial, pic h.2⟩

/-- The game on `board` follows the spec. The food of frame `k` is the food cell of the grid of
frame `k`. The proof is an induction on the frames: `setup_ok` gives `Holds` at frame 0, and
`loop_ok` takes it from frame `k` to frame `k + 1`. -/
theorem follows : Claim := by
  intro keys
  -- Choose `foodOf` at each frame `k` as the food sequence of the spec, then reduce to `Holds`.
  refine ⟨fun k => foodOf (prog.state keys k).mem, fun k => Holds.claim ?_⟩
  -- Induct on the frame number `k`.
  induction k with
  -- Frame 0 comes from `setup_ok`.
  | zero => exact setup_ok keys
  -- `loop_ok` gives frame `k + 1` from frame `k`.
  | succ k ih => exact loop_ok _ _ (keys k) ih

end Snake.Correct
