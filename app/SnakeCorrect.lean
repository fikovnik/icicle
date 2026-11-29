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
* The core lemmas: the meaning of a call, and the frame property of a statement and of `rep`.
* The core term `prog`, and the names of its words and procedures.
* The cells: the code of `next` against `Spec.next`, by `decide` over the 300 cells of the field.
* The invariant `Inv` between the RAM and a game in play, and `Inv.shows`.
* The per-frame invariant `Holds`, and the tactic `run_code`, which executes the body of a
  procedure symbolically with `simp`.
* The procedures: `free_cell_ok`, `place_food_ok`, `start_ok`, `move_ok`, `setup_ok`, and
  `loop_ok`. A loop with many iterations gets a loop invariant (`ScanInv`, `FillInv`, `DrawInv`)
  and `rep_inv`.
* The claim: `follows`. `src/Main.lean` lifts it to the computer circuit (`snake_computer`).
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

General lemmas about the core language. A procedure sees only the procedures before it, thus a
call has the same meaning as the procedure body (`exec_call`). A statement that writes only the
addresses of a set `A` leaves each other address unchanged (`frame_procs`). `Stmt.before` and
`Stmt.only` are syntactic checks: `decide` evaluates them on the program. -/

namespace CoreLang

/-- `s` calls only procedures before `k`. -/
def Stmt.before (k : Nat) : Stmt → Bool
  | .seq a b | .ite _ a b => a.before k && b.before k
  | .rep _ a => a.before k
  | .call f => f < k
  | _ => true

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
meanings of `acc` stay, and procedure `i` gets the meaning of its body in the environment of
the meanings before it.

The proof is an induction on the procedures. The step uses the claim for `acc` with one more
meaning: `take` of the longer prefix gives the shorter prefix. -/
theorem foldl_env (ps : List Stmt) (acc : List (St → St)) :
    let r := ps.foldl (fun env p => env ++ [p.exec env]) acc
    r.take acc.length = acc ∧
      ∀ i (h : i < ps.length), r[acc.length + i]? = some (ps[i].exec (r.take (acc.length + i))) := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h1, h2⟩ := ih (acc ++ [p.exec acc])
    simp only [List.foldl_cons, List.length_append, List.length_singleton] at h1 h2 ⊢
    have t := congrArg (List.take acc.length) h1
    rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)] at t
    simp only [List.take_left'] at t
    refine ⟨t, fun i hi => ?_⟩
    cases i with
    | zero =>
      have e := congrArg (·[acc.length]?) h1
      simp only [List.getElem?_take, Nat.lt_succ_self, ite_true] at e
      simp [e, t]
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using h2 i (by simpa using hi)

/-- The meaning of procedure `k` is the meaning of its body in the environment of the
procedures before it. This is `foldl_env` with an empty `acc`. -/
theorem env_get (P : Program) (k : Nat) (h : k < P.procs.length) :
    P.env.getD k id = P.procs[k].exec (P.env.take k) := by
  have := (foldl_env P.procs []).2 k h
  simp only [List.length_nil, Nat.zero_add] at this
  simp [Program.env, List.getD_eq_getElem?_getD, this]

/-- `take k` keeps the meanings of the procedures before `k`. -/
theorem getD_take (env : List (St → St)) (j k : Nat) (h : j < k) :
    (env.take k).getD j id = env.getD j id := by
  simp [List.getD_eq_getElem?_getD, h]

/-- A statement that calls only procedures before `k` has the same meaning in `env.take k` and
in `env`. The proof is an induction on the statement. A call uses `getD_take`. -/
theorem exec_take (env : List (St → St)) (k : Nat) (s : Stmt) (h : s.before k) :
    s.exec (env.take k) = s.exec env := by
  induction s with
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Stmt.before, Bool.and_eq_true] at h
    funext st; simp [Stmt.exec, iha h.1, ihb h.2]
  | rep n a ih => funext st; simp [Stmt.exec, ih h]
  | call f =>
    simp only [Stmt.before, decide_eq_true_eq] at h
    funext st; simp only [Stmt.exec, getD_take env f k h]
  | _ => rfl

/-- A call has the same meaning as the procedure body, if the body calls only the procedures
before it. This follows from `env_get` and `exec_take`. -/
theorem exec_call (P : Program) (k : Nat) (h : k < P.procs.length) (hb : P.procs[k].before k)
    (st : St) : (Stmt.call k).exec P.env st = P.procs[k].exec P.env st := by
  simp only [Stmt.exec, env_get P k h, exec_take P.env k _ hb]

/-- The loop invariant rule of `rep`: if iteration `j` takes a state with `I j` to a state with
`I (j + 1)`, then the `k` iterations of `rep` give `I k`. The proof is an induction on `k`. -/
theorem rep_inv (env : List (St → St)) (n : Expr) (b : Stmt) (I : Nat → St → Prop) (st : St)
    (h : ∀ j < (n.eval st.mem).toNat, ∀ s, I j s → I (j + 1) (b.exec env s)) (h0 : I 0 st) :
    I (n.eval st.mem).toNat ((Stmt.rep n b).exec env st) := by
  simp only [Stmt.exec]
  generalize (n.eval st.mem).toNat = k at h ⊢
  induction k with
  | zero => exact h0
  | succ k ih => exact h k (by omega) _ (ih fun j hj => h j (by omega))

/-- A `rep` with a small literal count, for `simp`: `Nat.repeat` then unrolls each iteration. -/
theorem exec_rep_lit (env : List (St → St)) (k : BitVec 15) (b : Stmt) (st : St)
    (hk : k.toNat ≤ 9) : (Stmt.rep (.lit k) b).exec env st = Nat.repeat (b.exec env) k.toNat st := by
  simp [Stmt.exec, Expr.eval, Nat.mod_eq_of_lt (show k.toNat < 65536 by omega)]

/-- The frame property of a statement: if it writes only addresses of `A`, and it calls only
procedures that write only addresses of `A`, then it changes no address outside `A`.

The proof is an induction on the statement. `set` writes an address of `A`. `rep` uses
`rep_inv`. A call uses the premise `he`. -/
theorem frame_exec (A : Addr → Bool) (env : List (St → St)) (k : Nat) (s : Stmt)
    (ho : s.only A) (hb : s.before k) (he : ∀ j < k, Frame A (env.getD j id)) :
    Frame A (s.exec env) := by
  induction s with
  | skip | out => intro st a _; rfl
  | set b e =>
    intro st a ha
    have : a ≠ b := by rintro rfl; simp [Stmt.only, ha] at ho
    simp [Stmt.exec, upd, this]
  | store => simp [Stmt.only] at ho
  | seq a b iha ihb =>
    simp only [Stmt.only, Stmt.before, Bool.and_eq_true] at ho hb
    intro st x hx; simp [Stmt.exec, ihb ho.2 hb.2 _ x hx, iha ho.1 hb.1 _ x hx]
  | ite c a b iha ihb =>
    simp only [Stmt.only, Stmt.before, Bool.and_eq_true] at ho hb
    intro st x hx; simp only [Stmt.exec]; split
    · exact iha ho.1 hb.1 _ x hx
    · exact ihb ho.2 hb.2 _ x hx
  | rep n a ih =>
    intro st x hx
    exact rep_inv env n a (fun _ s => s.mem x = st.mem x) st
      (fun _ _ s hs => (ih ho hb s x hx).trans hs) rfl
  | call f =>
    simp only [Stmt.before, decide_eq_true_eq] at hb
    exact he f hb

/-- The frame property of the procedures `0` to `n - 1`, if each one passes the two checks. The
proof is a strong induction on the procedure index: `env_get` gives its body, and `frame_exec`
needs the frame property of the procedures before it. -/
theorem frame_procs (P : Program) (A : Addr → Bool) (n : Nat) (hn : n ≤ P.procs.length)
    (h : ∀ k (hk : k < n), (P.procs[k]'(by omega)).only A ∧ (P.procs[k]'(by omega)).before k) :
    ∀ k < n, Frame A (P.env.getD k id) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [env_get P k (by omega)]
    exact frame_exec A _ k _ (h k hk).1 (h k hk).2 fun j hj => by
      rw [getD_take _ _ _ hj]; exact ih j hj (by omega)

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

abbrev Fn.paint : Nat := 9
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
#guard [("paint", Fn.paint), ("next", Fn.next), ("place_food", Fn.placeFood), ("start", Fn.start),
  ("move", Fn.move)].all fun (f, k) => (fnOf f).map (·.1) == some k
-- `next(c, d)` has `c` at 549, `d` at 550, and the result at 551.
#guard fnOf "next" == some (Fn.next, [549, 550], 551)
-- The words of `place_food` start at 561, after the words of the procedures before it.
#guard (fnOf "place_food").map (·.2.2) == some 561
#guard prog.procs.length == 18

/-- The claim: the game on `board` follows the spec. -/
def Claim : Prop := Follows board prog grid

/-! ## Calls and frames -/

/-- Each procedure calls only the procedures before it. `decide` checks the term. -/
theorem before_all : ∀ k (h : k < 18), (prog.procs[k]'(by simpa [prog] using h)).before k := by
  decide

/-- A call of procedure `k` has the same meaning as its body: `exec_call` with `before_all`. -/
theorem call_eq (k : Nat) (hk : k < 18) : env.getD k id = (body k).exec env := by
  funext s
  have := exec_call prog k (by simpa [prog] using hk) (before_all k hk) s
  simpa [body, env, Stmt.exec, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem,
    show k < prog.procs.length by simpa [prog] using hk] using this

/-- The words that the procedures before `place_food` can write: the words of the library below
`grid`, and the words from `random` to the words of `place_food`. These procedures are the
library, `paint`, `next`, `step_random`, and `free_cell`. -/
def helperA (a : Addr) : Bool := a.toNat < grid || random.toNat ≤ a.toNat && a.toNat < 561

/-- The frame property of the procedures before `place_food`, for all of them at one time.
`decide` checks the bodies of the 13 procedures, and `frame_procs` does the rest. -/
theorem frame_helpers : ∀ k < Fn.placeFood, Frame helperA (env.getD k id) :=
  frame_procs prog helperA 13 (by decide) (by decide)

/-- The frame property of `frame_helpers` in `simp` normal form: `simp` rewrites `env.getD k id s`
to `env[k]?.getD id s`. -/
theorem helper_mem (k : Nat) (hk : k < Fn.placeFood) (s : St) (a : Addr) (ha : helperA a = false) :
    (env[k]?.getD id s).mem a = s.mem a := by
  have := frame_helpers k hk s a ha; simpa [List.getD_eq_getElem?_getD] using this

/-- A read of `upd`. -/
theorem upd_apply (m : Addr → Word) (a b : Addr) (v : Word) :
    upd m a v b = if b = a then v else m b := rfl

/-- The result of the code of `next(c, d)`: the cell index next to `c` in the direction `d`,
modulo 512. -/
def stepW (c d : Word) : Word :=
  (if d = 3 then c - 1 else if d = 2 then c + 32 else if d = 0 then c - 32 else c + 1) &&& 511

/-- `next(c, d)` writes `stepW c d` to its result word 551. The proof evaluates the body of `next`
with `simp` for each case of `d`. -/
theorem next_res (s : St) :
    (env[Fn.next]?.getD id s).mem 551#10 = stepW (s.mem 549#10) (s.mem 550#10) := by
  have e := congrFun (call_eq Fn.next (by decide)) s
  simp only [List.getD_eq_getElem?_getD] at e; rw [e]
  by_cases h3 : s.mem 550#10 = 3#16 <;> by_cases h2 : s.mem 550#10 = 2#16 <;>
    by_cases h0 : s.mem 550#10 = 0#16 <;>
    simp [body, prog, Stmt.exec, Expr.eval, upd_apply, Isa.AluOp.eval, stepW, *]

/-! ## Cells and addresses -/

variable {p q : Cell} {i : Nat} {m m' : Addr → Word} {g : Play}

/-- The direction words of the code: `UP` 0, `RIGHT` 1, `DOWN` 2, and `LEFT` 3. -/
def _root_.Snake.Spec.Dir.code : Dir → Word
  | .up => 0#16 | .right => 1#16 | .down => 2#16 | .left => 3#16

/-- The cell index of `p` in the code: `32 * y + x`. -/
def idx (p : Cell) : Word := .ofNat 16 (32 * p.2 + p.1)

/-- `p` is a cell of the field. -/
def InField (p : Cell) : Prop := p.1 < board.cols ∧ p.2 < board.rows

/-- The cell index `i` is a wall: a word of the grid outside the field. -/
def wall (i : Nat) : Prop := i < 512 ∧ ¬ (i % 32 < board.cols ∧ i / 32 < board.rows)

instance : DecidablePred wall := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The code of `next` agrees with `Spec.next` at the cell `p` in the direction `d`: the index of
the next cell, or a wall at the edge. -/
def stepOk (p : Cell) (d : Dir) : Bool := match next board p d with
  | some q => stepW (idx p) d.code == idx q
  | none => decide (wall (stepW (idx p) d.code).toNat)

/-- `stepOk` for each cell of the field and each direction: 1200 cases, by `decide`. -/
theorem step_ok : ∀ x < 20, ∀ y < 15, ∀ d ∈ [Dir.up, .right, .down, .left], stepOk (x, y) d := by
  decide

/-- The code of `next` agrees with `Spec.next`, from `step_ok`. -/
theorem next_code (p : Cell) (hp : InField p) (d : Dir) :
    match next board p d with
    | some q => stepW (idx p) d.code = idx q
    | none => wall (stepW (idx p) d.code).toNat := by
  obtain ⟨x, y⟩ := p
  have := step_ok x hp.1 y hp.2 d (by cases d <;> simp)
  revert this; unfold stepOk; split <;> simp

/-- A step in the field gives a cell of the field. -/
theorem next_field {d : Dir} (hp : InField p) (h : next board p d = some q) : InField q := by
  obtain ⟨x, y⟩ := p
  cases d <;> simp only [next] at h <;> split at h <;>
    simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp only [InField, board] at * <;> omega

/-- The address of the grid word of the cell `p`. -/
def loc (p : Cell) : Addr := .ofNat 10 (grid + 32 * p.2 + p.1)

/-- The address of the grid word of the cell index `i`. -/
def wallA (i : Nat) : Addr := .ofNat 10 (grid + i)

/-- The words of the game: the grid, `head`, `tail`, `dir`, `turn`, `tick`, and `won`. -/
def GameA (a : Addr) : Prop := 25 ≤ a.toNat ∧ a.toNat < 543

instance : DecidablePred GameA := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The grid word of a cell of the field is at `25 + 32 * y + x`, below 1024. -/
theorem loc_toNat (hp : InField p) : (loc p).toNat = 25 + 32 * p.2 + p.1 := by
  simp only [InField, board] at hp
  simp only [loc, grid, BitVec.toNat_ofNat]; omega

/-- Two cells of the field have the same grid word only if they are equal. -/
theorem loc_inj (hp : InField p) (hq : InField q) : loc p = loc q ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h
  rw [loc_toNat hp, loc_toNat hq] at this
  simp only [InField, board] at hp hq
  obtain ⟨x, y⟩ := p; obtain ⟨x', y'⟩ := q
  simp only at this hp hq ⊢; ext <;> simp <;> omega

/-- A grid word of the field is below `head`. -/
theorem loc_eq_high (hp : InField p) {a : Addr} (ha : 537 ≤ a.toNat) :
    (loc p = a) = False ∧ (a = loc p) = False := by
  have h := loc_toNat hp; simp only [InField, board] at hp
  have hne : loc p ≠ a := fun e => by rw [e] at h; omega
  exact ⟨eq_false hne, eq_false (Ne.symm hne)⟩

/-- A wall is not a cell of the field. -/
theorem wallA_eq (hw : wall i) (hp : InField p) : (wallA i = loc p) = False := by
  simp only [eq_iff_iff, iff_false]; intro h; have := congrArg BitVec.toNat h
  rw [loc_toNat hp] at this
  simp only [wall, InField, board] at hw hp
  simp only [wallA, grid, BitVec.toNat_ofNat] at this
  omega

/-- A grid word is below `head`. -/
theorem wallA_eq_high (hi : i < 512) {a : Addr} (ha : 537 ≤ a.toNat) :
    (wallA i = a) = False ∧ (a = wallA i) = False := by
  have hne : wallA i ≠ a := fun h => by
    have := congrArg BitVec.toNat h; simp only [wallA, grid, BitVec.toNat_ofNat] at this; omega
  exact ⟨eq_false hne, eq_false (Ne.symm hne)⟩

/-- A grid word of the field is a word of the game. -/
theorem loc_game (hp : InField p) : GameA (loc p) := by
  simp only [GameA, loc_toNat hp]; simp only [InField, board] at hp; omega

/-- A grid word is a word of the game. -/
theorem wallA_game (hi : i < 512) : GameA (wallA i) := by
  simp only [GameA, wallA, grid, BitVec.toNat_ofNat]; omega

/-- A word of the game is not a word of the library or of a procedure. -/
theorem game_ne {a b : Addr} (ha : GameA a) (hb : b.toNat < 25 ∨ 543 ≤ b.toNat) : (a = b) = False := by
  simp only [GameA] at ha; simp only [eq_iff_iff, iff_false]; rintro rfl; omega

/-- The procedures before `place_food` keep each word of the game. -/
theorem helper_game (k : Nat) (hk : k < Fn.placeFood) (s : St) (a : Addr) (ha : GameA a) :
    (env[k]?.getD id s).mem a = s.mem a :=
  helper_mem k hk s a (by
    have h1 : random.toNat = 543 := rfl
    simp only [GameA] at ha
    simp only [helperA, grid, h1, Bool.or_eq_false_iff, Bool.and_eq_false_iff]
    exact ⟨decide_eq_false (by omega), .inl (decide_eq_false (by omega))⟩)

/-- The code reads `grid[c]` at `25 + c` modulo 1024. For the index of a cell, this is `loc`. -/
theorem ga_idx (p : Cell) : BitVec.setWidth 10 (25#16 + idx p) = loc p := by
  apply BitVec.eq_of_toNat_eq
  simp [idx, loc, grid, BitVec.toNat_setWidth, BitVec.toNat_add]
  omega

/-- The code reads `grid[c]` at `25 + c` modulo 1024: `wallA` of the index. -/
theorem ga_wall (w : Word) : BitVec.setWidth 10 (25#16 + w) = wallA w.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [wallA, grid, BitVec.toNat_setWidth, BitVec.toNat_add]

/-- The grid word of the index of a cell of the field is `loc` of the cell. -/
theorem wallA_idx (hp : InField p) : wallA (idx p).toNat = loc p := by
  simp only [InField, board] at hp
  simp only [wallA, loc, idx, grid, BitVec.toNat_ofNat, Nat.add_assoc]
  rw [Nat.mod_eq_of_lt (by omega)]

/-- `& 511` is `% 512`. -/
theorem land511 (x : Nat) : x &&& 511 = x % 512 := Nat.and_two_pow_sub_one_eq_mod x 9

/-- Two grid words are equal only for equal indices. -/
theorem wallA_inj {j : Nat} (hi : i < 512) (hj : j < 512) : wallA i = wallA j ↔ i = j := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg BitVec.toNat h; simp only [wallA, grid, BitVec.toNat_ofNat] at this; omega

/-- The loop counter goes up by one. -/
theorem ofNat_succ (j : Nat) : BitVec.ofNat 16 j + 1#16 = BitVec.ofNat 16 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

set_option maxRecDepth 4000 in
/-- The wall test of `start`, `i & 31 >= COLS || i >> 5 >= ROWS`, in `simp` normal form: the cell
index `j` is a wall. `decide` checks the 512 indices. -/
theorem wall_code : ∀ j < 512,
    ((BitVec.ofNat 16 j &&& 31#16 < 20#16 → 15#16 ≤ BitVec.ofNat 16 j >>> 5) ↔ wall j) := by
  decide

/-- The addresses of the named words of the game, for `simp`. -/
theorem names : head = 537#10 ∧ tail = 538#10 ∧ dir = 539#10 ∧ turn = 540#10 ∧ tick = 541#10 ∧
    won = 542#10 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The invariant -/

/-- The marks of the snake `s`: each cell after the head has the mark `d + 1`, where `d` is the
direction to the cell before it. -/
def Marks (m : Addr → Word) : List Cell → Prop
  | a :: b :: s => (∃ d, next board b d = some a ∧ m (loc b) = d.code + 1) ∧ Marks m (b :: s)
  | _ => True

/-- The RAM `m` holds the game `g` in play. -/
structure Inv (m : Addr → Word) (g : Play) : Prop where
  /-- The cells of the snake are distinct. -/
  nodup : g.snake.Nodup
  field : ∀ p ∈ g.snake, InField p
  /-- `head` has the index of the head, and the head cell has the word 7. -/
  atHead : ∀ h ∈ g.snake.head?, m head = idx h ∧ m (loc h) = 7#16
  atTail : ∀ t ∈ g.snake.getLast?, m tail = idx t
  marks : Marks m g.snake
  /-- A cell of the field outside the snake has 6 if it is the food, else 0. -/
  free : ∀ p, InField p → p ∉ g.snake → m (loc p) = if p = g.food then 6#16 else 0#16
  /-- Each word of the grid outside the field is a wall: 5. -/
  walls : ∀ i, wall i → m (wallA i) = 5#16
  atDir : m dir = g.dir.code
  atTurn : m turn = g.turn.code
  atTick : m tick = .ofNat 16 g.tick ∧ 1 ≤ g.tick ∧ g.tick ≤ board.speed
  atWon : m won = 0#16

/-- `Marks` reads only the marks of the cells after the head. -/
theorem Marks.congr : ∀ {s : List Cell}, Marks m s → (∀ b ∈ s.tail, m' (loc b) = m (loc b)) →
    Marks m' s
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

/-- Each cell after the head has a mark. -/
theorem Marks.mem {b : Cell} :
    ∀ {a : Cell} {s : List Cell}, Marks m (a :: s) → b ∈ s → ∃ d : Dir, m (loc b) = d.code + 1
  | _, c :: s, ⟨⟨d, _, hd⟩, hr⟩, hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨d, hd⟩
    · exact Marks.mem hr hb

/-- `Inv` holds after a change of `dir`, `turn`, and `tick`, if the other words of the game do not
change. Each other field of `Inv` reads an unchanged word: a grid word, `head`, `tail`, or `won`. -/
theorem Inv.words {d t : Dir} {k : Nat} (hi : Inv m g)
    (he : ∀ a, GameA a → a.toNat < 539 ∨ a = won → m' a = m a)
    (hd : m' dir = d.code) (ht : m' turn = t.code) (hk : m' tick = .ofNat 16 k)
    (hk' : 1 ≤ k ∧ k ≤ board.speed) : Inv m' { g with dir := d, turn := t, tick := k } := by
  have hl : ∀ p, InField p → m' (loc p) = m (loc p) := fun p hp =>
    he _ (loc_game hp) (.inl (by rw [loc_toNat hp]; simp only [InField, board] at hp; omega))
  refine ⟨hi.nodup, hi.field, fun h hh => ?_, fun t ht => ?_, hi.marks.congr fun b hb => ?_,
    fun p hp hn => ?_, fun i hw => ?_, hd, ht, ⟨hk, hk'⟩, ?_⟩
  · have hf := hi.field h (List.mem_of_mem_head? hh)
    rw [he head (by decide) (by decide), hl h hf]; exact hi.atHead h hh
  · rw [he tail (by decide) (by decide)]; exact hi.atTail t ht
  · exact hl b (hi.field b (List.mem_of_mem_tail hb))
  · rw [hl p hp]; exact hi.free p hp hn
  · have := hw.1; have : (wallA i).toNat = 25 + i := by simp [wallA, grid]; omega
    rw [he _ (wallA_game hw.1) (.inl (by omega))]; exact hi.walls i hw
  · rw [he won (by decide) (by decide)]; exact hi.atWon

/-- `Inv` reads only the words of the game. This is `Inv.words` with the same `dir`, `turn`, and
`tick`. -/
theorem Inv.congr (hi : Inv m g) (he : ∀ a, GameA a → m' a = m a) : Inv m' g :=
  hi.words (fun a ha _ => he a ha) ((he dir (by decide)).trans hi.atDir)
    ((he turn (by decide)).trans hi.atTurn) ((he tick (by decide)).trans hi.atTick.1) hi.atTick.2

/-- A cell of the snake has the word 7 (the head) or a mark `d + 1`: not 0 and not 6. -/
theorem Inv.mem_snake (hi : Inv m g) (hp : p ∈ g.snake) : m (loc p) ≠ 0#16 ∧ m (loc p) ≠ 6#16 := by
  obtain ⟨h, r, he⟩ : ∃ h r, g.snake = h :: r := by
    cases e : g.snake with
    | nil => simp [e] at hp
    | cons h r => exact ⟨h, r, rfl⟩
  rw [he] at hp
  rcases List.mem_cons.1 hp with rfl | hr
  · rw [(hi.atHead p (by simp [he])).2]; decide
  · obtain ⟨d, hd⟩ := Marks.mem (he ▸ hi.marks) hr
    rw [hd]; cases d <;> decide

/-- The grid of a RAM that holds a game in play shows the game. A cell of the snake has 7 or a
mark (`Inv.mem_snake`), and the field `free` gives the other cells. -/
theorem Inv.shows (hi : Inv m g) : Shows board grid m (.play g) := by
  intro x hx y hy
  change content (m (loc (x, y))) = _
  simp only [Game.at]
  by_cases hs : (x, y) ∈ g.snake
  · have := hi.mem_snake hs; simp [content, hs, this.1, this.2]
  · rw [ite_eq_right hs, hi.free _ ⟨hx, hy⟩ hs]
    by_cases hf : (x, y) = g.food <;> simp [content, hf]

/-! ## The two steps of a move

`move` changes the grid in two steps. The tail step frees the tail cell, and the head step moves
the head into the next cell. Each step is a lemma about `upd`. The lemma for `move` shows that the
code writes the same words. -/

/-- The tail step: the tail cell `t` becomes free, and `tail` gets the index of the cell `a`
before it.

The new snake is the old snake without `t`. Each field of `Inv` reads the new words at `t` and at
`tail`, or it reads an unchanged word. -/
theorem Inv.tail_step {l : List Cell} {a t : Cell} (hi : Inv m g) (hs : g.snake = l ++ [a, t])
    (hf : g.food ≠ t) :
    Inv (upd (upd m (loc t) 0#16) tail (idx a)) { g with snake := l ++ [a] } := by
  have hs' : g.snake = (l ++ [a]) ++ [t] := by simp [hs]
  have hnd := hi.nodup; rw [hs'] at hnd
  have hne : ∀ p ∈ l ++ [a], p ≠ t := fun p hp => (List.nodup_append.1 hnd).2.2 p hp t (by simp)
  have hmem : ∀ p ∈ l ++ [a], p ∈ g.snake := fun p hp => by
    rw [hs']; exact List.mem_append_left _ hp
  have ht : InField t := hi.field t (by rw [hs']; simp)
  have rl : ∀ p ∈ l ++ [a], upd (upd m (loc t) 0#16) tail (idx a) (loc p) = m (loc p) :=
    fun p hp => by
      have := hi.field p (hmem p hp)
      simp [upd_apply, names, loc_inj this ht, hne p hp, loc_eq_high this]
  refine ⟨(List.nodup_append.1 hnd).1, fun p hp => hi.field p (hmem p hp), fun h hh => ?_,
    fun t' ht' => ?_, (Marks.dropLast (hs' ▸ hi.marks)).congr fun b hb => rl b (List.mem_of_mem_tail hb),
    fun p hp hn => ?_, fun i hw => ?_, ?_, ?_, ?_, ?_⟩
  · have hh' : h ∈ g.snake.head? := by rw [hs]; simpa [List.head?_append] using hh
    rw [rl h (List.mem_of_mem_head? hh)]
    simpa [upd_apply, names, loc_eq_high ht] using hi.atHead h hh'
  · simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ht'
    simp [upd_apply, names, ← ht']
  · by_cases hpt : p = t
    · subst hpt; simp [upd_apply, names, Ne.symm hf, loc_eq_high hp]
    · have : p ∉ g.snake := by rw [hs']; simp_all
      simpa [upd_apply, names, loc_inj hp ht, hpt, loc_eq_high hp] using hi.free p hp this
  · simpa [upd_apply, names, wallA_eq hw ht, wallA_eq_high hw.1] using hi.walls i hw
  · simpa [upd_apply, names, loc_eq_high ht] using hi.atDir
  · simpa [upd_apply, names, loc_eq_high ht] using hi.atTurn
  · simpa [upd_apply, names, loc_eq_high ht] using hi.atTick
  · simpa [upd_apply, names, loc_eq_high ht] using hi.atWon

/-- The head step: the head moves from `h` to the cell `n` outside the snake, in the direction
`g.dir`. The old head cell gets the mark `g.dir + 1`, `head` gets the index of `n`, and `n` gets 7.

The new snake is the old snake with `n` in front. The new mark encodes the direction from `h` to
`n`. The other fields read unchanged words, because `n` is not in the snake. -/
theorem Inv.head_step {r : List Cell} {h n : Cell} (hi : Inv m g) (hs : g.snake = h :: r)
    (hn : next board h g.dir = some n) (hfree : n ∉ g.snake) :
    Inv (upd (upd (upd m (loc h) (g.dir.code + 1#16)) head (idx n)) (loc n) 7#16)
      { g with snake := n :: g.snake } := by
  have hh : InField h := hi.field h (by simp [hs])
  have hnf : InField n := next_field hh hn
  have hhn : h ≠ n := fun e => hfree (e ▸ by simp [hs])
  have rl : ∀ p, InField p → p ≠ h → p ≠ n →
      upd (upd (upd m (loc h) (g.dir.code + 1#16)) head (idx n)) (loc n) 7#16 (loc p) = m (loc p) :=
    fun p hp h1 h2 => by simp [upd_apply, names, loc_inj hp hh, loc_inj hp hnf, h1, h2, loc_eq_high hp]
  have hnd := hi.nodup; rw [hs] at hnd
  refine ⟨List.nodup_cons.2 ⟨hfree, hi.nodup⟩, fun p hp => ?_, fun x hx => ?_, fun t ht => ?_, ?_,
    fun p hp hp' => ?_, fun i hw => ?_, ?_, ?_, ?_, ?_⟩
  · rcases List.mem_cons.1 hp with rfl | hp
    · exact hnf
    · exact hi.field p hp
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx
    simp [upd_apply, names, loc_eq_high hnf]
  · have : t ∈ g.snake.getLast? := by rw [hs] at ht ⊢; simpa [List.getLast?_cons_cons] using ht
    simpa [upd_apply, names, loc_eq_high hh, loc_eq_high hnf] using hi.atTail t this
  · show Marks _ (n :: g.snake); rw [hs]
    refine ⟨⟨g.dir, hn, by simp [upd_apply, names, loc_inj hh hnf, hhn, loc_eq_high hh]⟩, ?_⟩
    have hr : ∀ b ∈ r, b ∈ g.snake := fun b hb => by rw [hs]; exact List.mem_cons_of_mem _ hb
    exact (hs ▸ hi.marks).congr fun b hb => rl b (hi.field b (hr b hb))
      (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hb)) (fun e => hfree (e ▸ hr b hb))
  · have h1 : p ∉ g.snake := fun e => hp' (List.mem_cons_of_mem _ e)
    have h2 : p ≠ n := fun e => hp' (e ▸ List.mem_cons_self)
    rw [rl p hp (fun e => h1 (e ▸ by simp [hs])) h2]; exact hi.free p hp h1
  · simpa [upd_apply, names, wallA_eq hw hh, wallA_eq hw hnf, wallA_eq_high hw.1] using hi.walls i hw
  · simpa [upd_apply, names, loc_eq_high hh, loc_eq_high hnf] using hi.atDir
  · simpa [upd_apply, names, loc_eq_high hh, loc_eq_high hnf] using hi.atTurn
  · simpa [upd_apply, names, loc_eq_high hh, loc_eq_high hnf] using hi.atTick
  · simpa [upd_apply, names, loc_eq_high hh, loc_eq_high hnf] using hi.atWon

/-! ## The per-frame invariant -/

/-- A won game: `won` is set, and each cell of the field shows the snake. -/
def Won (m : Addr → Word) : Prop :=
  m won ≠ 0#16 ∧ ∀ p, InField p → m (loc p) ≠ 0#16 ∧ m (loc p) ≠ 6#16

/-- The invariant at the start of a frame: `Inv`, a snake of at least two cells, and the food on a
free cell of the field. A won game has `Won`. -/
def Holds (m : Addr → Word) : Game → Prop
  | .play g => Inv m g ∧ 2 ≤ g.snake.length ∧ (Game.play g).FoodOk board
  | .won => Won m

/-- The cells of the field in row-major order: the cell `(i % cols, i / cols)` for each `i`. -/
def cells : List Cell :=
  (List.range (board.cols * board.rows)).map fun i => (i % board.cols, i / board.cols)

theorem mem_cells : p ∈ cells ↔ InField p := by
  obtain ⟨x, y⟩ := p
  simp only [cells, InField, board, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩; omega
  · intro h; exact ⟨20 * y + x, by omega, by omega, by omega⟩

/-- Each cell occurs once in `cells`, because `(i % cols, i / cols)` determines `i`. -/
theorem cells_nodup : cells.Nodup :=
  List.nodup_range.map _ fun a b h e => h (by simp only [board, Prod.mk.injEq] at e; omega)

/-- The food cell of the grid in `m`: the first cell of the field with the word 6. The proof uses
the food cells of the program as the food cells of the statement. -/
def foodOf (m : Addr → Word) : Cell := (cells.find? fun p => m (loc p) == 6#16).getD (0, 0)

/-- A button bit of the input word: `k &&& 2 ^ i` is 0 if bit `i` is 0. -/
theorem key_bit (k : Word) (i : Nat) (h : BitVec.twoPow 16 i ≠ 0#16) :
    (k &&& BitVec.twoPow 16 i = 0#16) = (k.getLsbD i = false) := by
  rw [BitVec.and_twoPow]; cases k.getLsbD i <;> simp [h]

/-- The value of `turn` after the four button tests of `loop`, in `simp` normal form, is
`Spec.steer`. The proof checks each direction and each of the 16 values of the four button bits. -/
theorem steer_code (key : Word) (g : Play) :
    (if ((if key &&& 32#16 = 0#16 then 0#16 else 1#16) &&&
          if g.dir.code = 1#16 then 0#16 else 1#16) = 0#16 then
      if ((if key &&& 16#16 = 0#16 then 0#16 else 1#16) &&&
            if g.dir.code = 0#16 then 0#16 else 1#16) = 0#16 then
        if ((if key &&& 8#16 = 0#16 then 0#16 else 1#16) &&&
              if g.dir.code = 3#16 then 0#16 else 1#16) = 0#16 then
          if ((if key &&& 4#16 = 0#16 then 0#16 else 1#16) &&&
                if g.dir.code = 2#16 then 0#16 else 1#16) = 0#16 then g.turn.code else 0#16
        else 1#16
      else 2#16
    else 3#16) = (steer g key).code := by
  rw [show (4#16 : Word) = BitVec.twoPow 16 2 by decide, show (8#16 : Word) = BitVec.twoPow 16 3 by decide,
    show (16#16 : Word) = BitVec.twoPow 16 4 by decide, show (32#16 : Word) = BitVec.twoPow 16 5 by decide]
  simp only [key_bit _ _ (by decide : BitVec.twoPow 16 2 ≠ 0#16),
    key_bit _ _ (by decide : BitVec.twoPow 16 3 ≠ 0#16), key_bit _ _ (by decide : BitVec.twoPow 16 4 ≠ 0#16),
    key_bit _ _ (by decide : BitVec.twoPow 16 5 ≠ 0#16), steer, List.foldl, Dir.bit]
  by_cases b2 : key[2] <;> by_cases b3 : key[3] <;> by_cases b4 : key[4] <;> by_cases b5 : key[5] <;> rcases hd : g.dir with _ | _ | _ | _ <;>
    simp [b2, b3, b4, b5, Dir.code, Dir.back]
/-- `run_code` executes the body of a procedure symbolically with `simp`. The lemmas unfold the
body, evaluate its expressions, read the memory through each write, and use the frame properties
of the procedures before `place_food`. The hypotheses in the context give the words of the state. -/
macro "run_code" : tactic => `(tactic| simp [body, prog, Stmt.exec.eq_1, Stmt.exec.eq_2,
  Stmt.exec.eq_3, Stmt.exec.eq_4, Stmt.exec.eq_5, Stmt.exec.eq_6, Stmt.exec.eq_8, exec_rep_lit,
  Nat.repeat, Expr.eval, Isa.AluOp.eval,
  upd_apply, names, Fn.placeFood, helper_mem, helperA, grid, helper_game, loc_game, wallA_game, next_res, game_ne,
  ga_idx, ga_wall, wallA_idx, land511, loc_inj, loc_eq_high, wallA_eq, wallA_eq_high, wallA_inj,
  ofNat_succ, wall_code, BitVec.add_sub_cancel, steer_code, *])


/-! ## The procedure `free_cell` -/

/-- The loop invariant of the scan in `free_cell` after `j` steps from the cell index `c1`: `c` is
a cell index, the words of the game do not change, and the word of `c` is 0, or `c` is
`(c1 + j) % 512` and the `j` words before it are not 0. -/
def ScanInv (m : Addr → Word) (c1 j : Nat) (st : St) : Prop :=
  (st.mem 557#10).toNat < 512 ∧ (∀ a, GameA a → st.mem a = m a) ∧
    (m (wallA (st.mem 557#10).toNat) = 0#16 ∨
      ((st.mem 557#10).toNat = (c1 + j) % 512 ∧ ∀ i < j, m (wallA ((c1 + i) % 512)) ≠ 0#16))

/-- `free_cell` returns a cell index below 512 in its result word 556. If some grid word is 0, then
the grid word of the result is 0.

The draws keep `c` below 512, because `c` is `random & 511`. The scan steps from the last draw
`c1` and stops at a word 0 (`ScanInv`). The 512 steps cover each word. -/
theorem free_cell_ok (s : St) :
    ((env[12]?.getD id s).mem 556#10).toNat < 512 ∧
      ((∃ i < 512, s.mem (wallA i) = 0#16) →
        s.mem (wallA ((env[12]?.getD id s).mem 556#10).toNat) = 0#16) := by
  have e := congrFun (call_eq 12 (by decide)) s
  simp only [List.getD_eq_getElem?_getD] at e; rw [e]
  run_code
  -- The draws: `c` stays below 512, and the words of the game do not change.
  generalize hr1 : Stmt.exec env (Stmt.rep (Expr.lit 64#15) _) _ = s1
  have h1 : (s1.mem 557#10).toNat < 512 ∧ ∀ a, GameA a → s1.mem a = s.mem a := by
    rw [← hr1]
    refine rep_inv env _ _ (fun _ st => (st.mem 557#10).toNat < 512 ∧ ∀ a, GameA a → st.mem a = s.mem a)
      _ (fun j _ st ⟨hc, hg⟩ => ?_) ⟨by simp [upd_apply, land511]; omega, fun a ha => by run_code⟩
    have hg' := hg _ (wallA_game hc)
    by_cases hz : s.mem (wallA (st.mem 557#10).toNat) = 0#16
    · exact ⟨by run_code, fun a ha => by run_code⟩
    · exact ⟨by run_code; omega, fun a ha => by run_code⟩
  obtain ⟨hc1, hg1⟩ := h1
  rw [hg1 _ (wallA_game hc1)]
  by_cases hz : s.mem (wallA (s1.mem 557#10).toNat) = 0#16
  · rw [ite_eq_left hz]; exact ⟨hc1, fun _ _ _ => hz⟩
  rw [ite_eq_right hz]
  -- The scan.
  generalize hr2 : Stmt.exec env (Stmt.rep (Expr.lit 512#15) _) _ = s2
  have h2 : ScanInv s.mem (s1.mem 557#10).toNat 512 s2 := by
    rw [← hr2]
    refine rep_inv env _ _ (ScanInv s.mem (s1.mem 557#10).toNat) _
      (fun j hj st ⟨hc, hg, hp⟩ => ?_)
      ⟨by run_code, fun a ha => by run_code, .inr ⟨by run_code; omega, by simp⟩⟩
    replace hj : j < 512 := by simpa [Expr.eval] using hj
    have hg' := hg _ (wallA_game hc)
    by_cases hz' : s.mem (wallA (st.mem 557#10).toNat) = 0#16
    · exact ⟨by run_code, fun a ha => by run_code, .inl (by run_code)⟩
    · obtain hp | ⟨hp, hall⟩ := hp
      · exact absurd hp hz'
      rw [hp] at hz' hg' hc
      refine ⟨by run_code; omega, fun a ha => by run_code, .inr ⟨by run_code; omega, fun i hi => ?_⟩⟩
      by_cases e : i = j
      · subst e; exact hz'
      · exact hall i (by omega)
  obtain ⟨hc2, -, hp2⟩ := h2
  refine ⟨hc2, fun i hi hi0 => ?_⟩
  rcases hp2 with hp2 | hp2
  · exact hp2
  · have := hp2.2 ((i + 512 - (s1.mem 557#10).toNat) % 512) (by omega)
    rw [show ((s1.mem 557#10).toNat + (i + 512 - (s1.mem 557#10).toNat) % 512) % 512 = i by omega]
      at this
    exact absurd hi0 this

/-! ## The procedure `place_food` -/

/-- The snake fills the field exactly when it has `cols * rows` cells: its cells are distinct
cells of the field, and `cells` has each cell of the field one time. -/
theorem Inv.full (hi : Inv m g) :
    g.snake.length = board.cols * board.rows ↔ ∀ p, InField p → p ∈ g.snake := by
  have hsub : g.snake ⊆ cells := fun p hp => mem_cells.2 (hi.field p hp)
  have hlen : cells.length = board.cols * board.rows := by simp [cells]
  constructor
  · intro h p hp
    by_cases hn : p ∈ g.snake
    · exact hn
    have := hi.nodup.length_le_of_subset fun q hq =>
      (List.mem_erase_of_ne fun (e : q = p) => hn (e ▸ hq)).2 (hsub hq)
    rw [List.length_erase_of_mem (mem_cells.2 hp), hlen] at this
    simp only [board] at this h; omega
  · intro h
    have h1 := hi.nodup.length_le_of_subset hsub
    have h2 := cells_nodup.length_le_of_subset fun p hp => h p (mem_cells.1 hp)
    omega

/-- The food cell of a RAM that holds a game in play is the food of the game: the food is the only
cell of the field with the word 6, because a cell of the snake has 7 or a mark. -/
theorem Inv.food_eq (hi : Inv m g) (hf : (Game.play g).FoodOk board) : foodOf m = g.food := by
  obtain ⟨hx, hy, hs⟩ := hf
  unfold foodOf
  match e : cells.find? fun q => m (loc q) == 6#16 with
  | none =>
    have := List.find?_eq_none.1 e g.food (mem_cells.2 ⟨hx, hy⟩)
    simp [hi.free _ ⟨hx, hy⟩ hs] at this
  | some q =>
    have hq := mem_cells.1 (List.mem_of_find?_eq_some e)
    have h6 : m (loc q) = 6#16 := by simpa using List.find?_some e
    show q = g.food
    by_cases hq' : q ∈ g.snake
    · exact absurd h6 (hi.mem_snake hq').2
    · rw [hi.free q hq hq'] at h6; by_cases e' : q = g.food
      · exact e'
      · simp [e'] at h6

/-- The food step: the free cell `p` gets the food. The snake has eaten the old food, thus the old
food is in the snake, and no other cell of the field has the word 6. -/
theorem Inv.place (hi : Inv m g) (hf : g.food ∈ g.snake) (hp : InField p) (hn : p ∉ g.snake) :
    Inv (upd m (loc p) 6#16) { g with food := p } := by
  have rl : ∀ q ∈ g.snake, upd m (loc p) 6#16 (loc q) = m (loc q) := fun q hq => by
    have := hi.field q hq
    simp [upd_apply, loc_inj this hp, show q ≠ p from fun e => hn (e ▸ hq)]
  refine ⟨hi.nodup, hi.field, fun h hh => ?_, fun t ht => ?_,
    hi.marks.congr fun b hb => rl b (List.mem_of_mem_tail hb), fun q hq hq' => ?_, fun i hw => ?_,
    ?_, ?_, ?_, ?_⟩
  · rw [rl h (List.mem_of_mem_head? hh)]; simpa [upd_apply, names, loc_eq_high hp] using hi.atHead h hh
  · simpa [upd_apply, names, loc_eq_high hp] using hi.atTail t ht
  · by_cases e : q = p
    · subst e; simp [upd_apply]
    · have : q ≠ g.food := fun e' => hq' (e' ▸ hf)
      simpa [upd_apply, loc_inj hq hp, e, this] using hi.free q hq hq'
  · simpa [upd_apply, wallA_eq hw hp] using hi.walls i hw
  · simpa [upd_apply, names, loc_eq_high hp] using hi.atDir
  · simpa [upd_apply, names, loc_eq_high hp] using hi.atTurn
  · simpa [upd_apply, names, loc_eq_high hp] using hi.atTick
  · simpa [upd_apply, names, loc_eq_high hp] using hi.atWon

/-- `place_food` follows the spec. The snake has eaten the food, thus the food is in the snake. If
the snake fills the field, the game is won. Else `place_food` puts a new food on a free cell, and
`foodOf` finds it.

`free_cell_ok` gives a cell index `r`. If the snake fills the field, no grid word is 0 (`Inv.full`),
thus the word of `r` is not 0, and `won` becomes 1. Else a free cell has the word 0, thus the word
of `r` is 0: `r` is a cell of the field outside the snake, and it gets the food (`Inv.place`). -/
theorem place_food_ok (s : St) (g : Play) (hi : Inv s.mem g) (hlen : 2 ≤ g.snake.length)
    (hf : g.food ∈ g.snake) :
    Holds (env.getD Fn.placeFood id s).mem (if g.snake.length = board.cols * board.rows then .won
      else .play { g with food := foodOf (env.getD Fn.placeFood id s).mem }) := by
  generalize hM : (env.getD Fn.placeFood id s).mem = M
  obtain ⟨hr, hfree⟩ := free_cell_ok s
  generalize hr0 : ((env[12]?.getD id s).mem 556#10).toNat = r at hr hfree
  -- A cell index that is not a wall is a cell of the field.
  have hfield : ¬ wall r → InField (r % 32, r / 32) ∧ wallA r = loc (r % 32, r / 32) := fun hw => by
    simp only [wall, board] at hw
    refine ⟨by simp only [InField, board]; omega, ?_⟩
    simp only [wallA, loc]; rw [show grid + 32 * (r / 32) + r % 32 = grid + r by omega]
  by_cases hfull : g.snake.length = board.cols * board.rows
  · -- The snake fills the field: no grid word is 0, and `won` becomes 1.
    rw [ite_eq_left hfull]
    have hall := hi.full.1 hfull
    have hnz : s.mem (wallA r) ≠ 0#16 := by
      by_cases hw : wall r
      · rw [hi.walls r hw]; decide
      · obtain ⟨hp, he⟩ := hfield hw; rw [he]; exact (hi.mem_snake (hall _ hp)).1
    have key : ∀ a, GameA a → M a = upd s.mem won 1#16 a := by
      intro a ha; rw [← hM, call_eq Fn.placeFood (by decide)]; clear hM hfree hall hfield hi hf
      run_code
    refine ⟨by rw [key won (by decide)]; simp [upd_apply], fun p hp => ?_⟩
    rw [key _ (loc_game hp)]
    simpa [upd_apply, names, loc_eq_high hp] using hi.mem_snake (hall p hp)
  · -- A cell of the field is free, thus the word of `r` is 0, and `r` gets the food.
    rw [ite_eq_right hfull]
    obtain ⟨p, hp, hn⟩ : ∃ p, InField p ∧ p ∉ g.snake := by
      have := mt hi.full.2 hfull
      simp only [Classical.not_forall] at this
      exact let ⟨p, hp, hn⟩ := this; ⟨p, hp, hn⟩
    have hz : s.mem (wallA r) = 0#16 := hfree ⟨32 * p.2 + p.1, by simp only [InField, board] at hp; omega,
      by rw [show wallA (32 * p.2 + p.1) = loc p by simp [wallA, loc, Nat.add_assoc]]
         simpa [show p ≠ g.food from fun e => hn (e ▸ hf)] using hi.free p hp hn⟩
    have hw : ¬ wall r := fun hw => absurd (hi.walls r hw ▸ hz) (by decide)
    obtain ⟨hq, he⟩ := hfield hw
    have hqn : (r % 32, r / 32) ∉ g.snake := fun h => (hi.mem_snake h).1 (he ▸ hz)
    have hz' : s.mem (loc (r % 32, r / 32)) = 0#16 := he ▸ hz
    have key : ∀ a, GameA a → M a = upd s.mem (loc (r % 32, r / 32)) 6#16 a := by
      intro a ha; rw [← hM, call_eq Fn.placeFood (by decide)]
      clear hM hfree hfield hi hf hn hp
      run_code
    have hi' := (hi.place hf hq hqn).congr key
    have hfo : (Game.play { g with food := (r % 32, r / 32) }).FoodOk board := ⟨hq.1, hq.2, hqn⟩
    rw [hi'.food_eq hfo]
    exact ⟨hi', hlen, hfo⟩

/-! ## The procedure `start` -/

/-- The invariant of the `start` loop that fills the grid, after `j` iterations. -/
def FillInv (m : Addr → Word) (j : Nat) (st : St) : Prop :=
  st.mem 564#10 = .ofNat 16 j ∧ st.mem won = m won ∧
    ∀ i < j, st.mem (wallA i) = if wall i then 5#16 else 0#16

/-- The invariant of the `start` loop that draws the snake, after `j` iterations: the cell indices
225 to `224 + j` have the mark `RIGHT + 1`, and the other words of the game do not change. -/
def DrawInv (m : Addr → Word) (j : Nat) (st : St) : Prop :=
  st.mem 565#10 = .ofNat 16 j ∧ st.mem won = m won ∧
    ∀ i < 512, st.mem (wallA i) = if 225 ≤ i ∧ i < 225 + j then 2#16 else m (wallA i)

/-- The grid word of a cell is the grid word of its index. -/
theorem loc_wallA (p : Cell) : loc p = wallA (32 * p.2 + p.1) := by simp [loc, wallA, Nat.add_assoc]

/-- `start` starts the game of the spec, with the food cell of its grid. The loop of 512 iterations
fills the grid with walls and free cells (`FillInv`). The loop of 3 iterations draws the body
(`DrawInv`). Then the head gets 7, and the words of the game get the values of `Spec.start`. The
grid then holds the start game with the food on the head, and `place_food_ok` puts the food. -/
theorem start_ok (s : St) (hw0 : s.mem won = 0#16) :
    Holds (env.getD Fn.start id s).mem (.play (start board (foodOf (env.getD Fn.start id s).mem))) := by
  generalize hM : (env.getD Fn.start id s).mem = M
  obtain ⟨Y, hY, hYw, e⟩ : ∃ Y : St, (∀ i < 512, Y.mem (wallA i) =
        if i = 227 then 7#16 else if 225 ≤ i ∧ i < 227 then 2#16 else if wall i then 5#16 else 0#16) ∧
      (Y.mem head = 227#16 ∧ Y.mem tail = 225#16 ∧ Y.mem dir = 1#16 ∧ Y.mem turn = 1#16 ∧
        Y.mem tick = 15#16 ∧ Y.mem won = 0#16) ∧ M = (env.getD Fn.placeFood id Y).mem := by
    rw [← hM, call_eq Fn.start (by decide)]; clear hM
    simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero, Stmt.exec.eq_5]
    -- The loop that fills the grid.
    generalize hr1 : Stmt.exec env (Stmt.rep (Expr.lit 512#15) _) _ = s1
    have h1 : FillInv s.mem 512 s1 := by
      rw [← hr1]
      refine rep_inv env _ _ (FillInv s.mem) _ (fun j hj st ⟨hc, hw, hg⟩ => ?_)
        ⟨by run_code, by run_code, by simp⟩
      replace hj : j < 512 := by simpa [Expr.eval] using hj
      have hj' : j % 65536 = j := Nat.mod_eq_of_lt (by omega)
      by_cases hwj : wall j <;>
      · refine ⟨by run_code, by run_code, fun i hi => ?_⟩
        have hi' : i < 512 := by omega
        by_cases e : i = j
        · subst e; run_code
        · have := hg i (by omega); run_code
    -- The loop that draws the snake.
    generalize hr2 : Stmt.exec env (Stmt.rep (Expr.lit 3#15) _) _ = s2
    have h2 : DrawInv s1.mem 3 s2 := by
      rw [← hr2]
      refine rep_inv env _ _ (DrawInv s1.mem) _ (fun j hj st ⟨hc, hw, hg⟩ => ?_)
        ⟨by run_code, by run_code, fun i hi => by run_code <;> omega⟩
      replace hj : j < 3 := by simpa [Expr.eval] using hj
      have hj' : j % 65536 = j := Nat.mod_eq_of_lt (by omega)
      have hj2 : (225 + j) % 65536 = 225 + j := Nat.mod_eq_of_lt (by omega)
      have hj3 : 225 + j < 512 := by omega
      refine ⟨by run_code, by run_code, fun i hi => ?_⟩
      have := hg i hi
      by_cases e : i = 225 + j
      · have : 225 ≤ i ∧ i < 225 + (j + 1) := by omega
        run_code
      · have : (225 ≤ i ∧ i < 225 + (j + 1)) ↔ (225 ≤ i ∧ i < 225 + j) := by omega
        run_code
    obtain ⟨-, hw1, hg1⟩ := h1
    obtain ⟨-, hw2, hg2⟩ := h2
    have h252 : ∀ i < 512, (wallA i = 252#10) = (i = 227) := fun i hi => by
      rw [show (252#10 : Addr) = wallA 227 from rfl, wallA_inj hi (by omega)]
    run_code
    refine ⟨_, fun i hi => ?_, by run_code, rfl⟩
    have := hg2 i hi; have := hg1 i hi
    by_cases e1 : i = 227
    · subst e1; run_code
    · by_cases e2 : 225 ≤ i ∧ i < 227
      · have : 225 ≤ i ∧ i < 225 + 3 := by omega
        run_code
      · have : ¬ (225 ≤ i ∧ i < 225 + 3) := by omega
        run_code
  -- The grid of `Y` holds the start game with the food on the head, before `place_food`.
  have hc : ∀ x y, x < 20 → y < 15 → Y.mem (loc (x, y)) =
      if 32 * y + x = 227 then 7#16 else if 225 ≤ 32 * y + x ∧ 32 * y + x < 227 then 2#16 else 0#16 :=
    fun x y hx hy => by
      rw [loc_wallA, hY _ (by simp; omega)]
      have : ¬ wall (32 * (x, y).2 + (x, y).1) := by simp only [wall, board]; omega
      simp [this]
  have i0 : Inv Y.mem (start board (3, 7)) := by
    refine ⟨by decide, fun p hp => ?_, fun h hh => ?_, fun t ht => ?_, ?_, fun p hp hn => ?_,
      fun i hw => ?_, hYw.2.2.1, hYw.2.2.2.1, ⟨hYw.2.2.2.2.1, by decide⟩, hYw.2.2.2.2.2⟩
    · simp [start, board] at hp
      rcases hp with rfl | rfl | rfl <;> simp [InField, board]
    · simp only [start, board, List.head?_cons, Option.mem_def, Option.some.injEq] at hh; subst hh
      exact ⟨hYw.1, by rw [hc 3 7 (by decide) (by decide)]; decide⟩
    · simp only [start, board, List.getLast?_cons_cons, List.getLast?_singleton, Option.mem_def,
        Option.some.injEq] at ht; subst ht
      exact hYw.2.1
    · refine ⟨⟨.right, rfl, ?_⟩, ⟨.right, rfl, ?_⟩, trivial⟩ <;>
        rw [hc _ _ (by decide) (by decide)] <;> decide
    · obtain ⟨x, y⟩ := p
      simp only [InField, board] at hp
      simp only [start, board, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
        not_or] at hn
      rw [hc x y hp.1 hp.2]
      simp only [start, board, Prod.mk.injEq]
      have h1 : ¬ 32 * y + x = 227 := by omega
      have h2 : ¬ (225 ≤ 32 * y + x ∧ 32 * y + x < 227) := by omega
      simp [h1, h2]; omega
    · rw [hY i hw.1]
      have := hw; simp only [wall, board] at this
      have h1 : ¬ i = 227 := by omega
      have h2 : ¬ (225 ≤ i ∧ i < 227) := by omega
      simp [h1, h2, hw]
  have := place_food_ok Y _ i0 (by decide) (by simp [start, board])
  rw [e]; simpa [start, board] using this
/-! ## The procedure `move` -/

/-- `move` follows `Spec.move`. If the invariant holds before `move`, it holds after `move` for the
game of the spec, with the food cell of the new grid.

The proof follows the cases of the spec. In each case, `run_code` executes the body of `move`
symbolically and gives the words of the game after it.

* The head goes into a wall, or into the body: the tail steps, and `start` runs (`start_ok`).
* The head goes into the food: the head step (`Inv.head_step`), then `place_food` runs
  (`place_food_ok`).
* The head goes into a free cell, or into the cell that the tail leaves: the tail step
  (`Inv.tail_step`), then the head step. The tail steps first, thus the tail cell is free. -/
theorem move_ok (s : St) (g : Play) (hg : Holds s.mem (.play g)) :
    Holds (env.getD Fn.move id s).mem (move board g (foodOf (env.getD Fn.move id s).mem)) := by
  generalize hM : (env.getD Fn.move id s).mem = M
  obtain ⟨hi, hlen, hfx, hfy, hfs⟩ := hg
  -- The head `h`, and the tail `t` with the cell `a` before it.
  obtain ⟨h, r, hs⟩ : ∃ h r, g.snake = h :: r := by
    cases e : g.snake with
    | nil => simp [e] at hlen
    | cons h r => exact ⟨h, r, rfl⟩
  obtain ⟨l, a, t, hlt⟩ : ∃ l a t, g.snake = l ++ [a, t] := by
    rcases List.eq_nil_or_concat g.snake with e | ⟨l1, t, e⟩
    · simp [e] at hlen
    · rcases List.eq_nil_or_concat l1 with e1 | ⟨l, a, e1⟩
      · simp [e, e1] at hlen
      · exact ⟨l, a, t, by simp [e, e1]⟩
  obtain ⟨hH, h7⟩ := hi.atHead h (by simp [hs])
  have hh : InField h := hi.field h (by simp [hs])
  have hT := hi.atTail t (by simp [hlt])
  have ht : InField t := hi.field t (by simp [hlt])
  obtain ⟨dt, hdt, hmt⟩ := Marks.last (hlt ▸ hi.marks)
  have hwt : stepW (idx t) dt.code = idx a := by have := next_code t ht dt; rwa [hdt] at this
  have hturn := hi.atTurn
  have hwon := hi.atWon
  have hw := next_code h hh g.turn
  simp only [Spec.move, hs, List.head?_cons, Option.bind_some]
  cases hn : next board h g.turn with
  | none =>
    -- The head goes into a wall: the tail steps, and `start` runs.
    simp only [hn] at hw ⊢
    have hgw := ga_wall (stepW (idx h) g.turn.code)
    have hw5 := hw.1
    have h5 := hi.walls _ hw
    obtain ⟨X, hX, e⟩ : ∃ X : St, X.mem won = 0#16 ∧ M = (env.getD Fn.start id X).mem := by
      rw [← hM, call_eq Fn.move (by decide)]; clear hM
      run_code
      refine ⟨_, ?_, rfl⟩
      run_code
    rw [e]; exact start_ok X hX
  | some n =>
    simp only [hn] at hw ⊢
    have hnf : InField n := next_field hh hn
    -- The invariant after the write `dir = turn`.
    have i1 : Inv (upd s.mem dir g.turn.code) { g with dir := g.turn } :=
      hi.words (fun b _ hb => by simp only [upd_apply]; rw [ite_eq_right]; rintro rfl; revert hb; decide)
        (by simp [upd_apply]) (by simpa [upd_apply, names] using hturn)
        (by simpa [upd_apply, names] using hi.atTick.1) hi.atTick.2
    by_cases hf : n = g.food
    · -- The head goes into the food: the head step, then `place_food` runs.
      rw [ite_eq_left hf]
      have hns : n ∉ g.snake := hf ▸ hfs
      have h6 : s.mem (loc n) = 6#16 := by simpa [hf] using hi.free n hnf hns
      have hnh : n ≠ h := fun e => hns (e ▸ by simp [hs])
      obtain ⟨Y, hY, e⟩ : ∃ Y : St, (∀ b, GameA b → Y.mem b =
          upd (upd (upd (upd s.mem dir g.turn.code) (loc h) (g.turn.code + 1#16)) head (idx n))
            (loc n) 7#16 b) ∧ M = (env.getD Fn.placeFood id Y).mem := by
        rw [← hM, call_eq Fn.move (by decide)]; clear hM hf
        run_code
        refine ⟨_, fun b hb => ?_, rfl⟩
        run_code
      have i2 := (Inv.head_step (g := { g with dir := g.turn }) i1 hs hn hns).congr hY
      have := place_food_ok Y _ i2 (by simp [hs]) (by simp [hf])
      rw [e]; simpa [hs] using this
    rw [ite_eq_right hf]
    have hdl : (h :: r).dropLast = l ++ [a] := by
      rw [← hs, hlt, show l ++ [a, t] = (l ++ [a]) ++ [t] by simp, List.dropLast_concat]
    have hne : ∀ p ∈ l ++ [a], p ≠ t := by
      have hnd := hi.nodup; rw [hlt, show l ++ [a, t] = (l ++ [a]) ++ [t] by simp] at hnd
      exact fun p hp => (List.nodup_append.1 hnd).2.2 p hp t (by simp)
    by_cases hb : n ∈ (h :: r).dropLast
    · -- The head goes into the body: the tail steps, and `start` runs.
      rw [ite_eq_left hb]
      have hc := hi.mem_snake (hs ▸ (List.dropLast_sublist _).subset hb)
      have hnt : n ≠ t := hne n (hdl ▸ hb)
      obtain ⟨X, hX, e⟩ : ∃ X : St, X.mem won = 0#16 ∧ M = (env.getD Fn.start id X).mem := by
        rw [← hM, call_eq Fn.move (by decide)]; clear hM hf hb
        run_code
        refine ⟨_, ?_, rfl⟩
        run_code
      rw [e]; exact start_ok X hX
    · -- The head goes into a free cell, or into the cell that the tail leaves: the tail step,
      -- then the head step.
      rw [ite_eq_right hb]
      have hna : n ∉ l ++ [a] := hdl ▸ hb
      obtain ⟨r', hr'⟩ : ∃ r', l ++ [a] = h :: r' := ⟨r.dropLast, by
        rw [← hdl]; cases r with
        | nil => simp [hs] at hlen
        | cons _ _ => simp⟩
      have h0 : n ≠ t → s.mem (loc n) = 0#16 := fun hnt => by
        have : n ∉ g.snake := by rw [hlt, show l ++ [a, t] = (l ++ [a]) ++ [t] by simp]; simp_all
        simpa [hf] using hi.free n hnf this
      have key : ∀ b, GameA b → M b = upd (upd (upd (upd (upd (upd s.mem dir g.turn.code)
          (loc t) 0#16) tail (idx a)) (loc h) (g.turn.code + 1#16)) head (idx n)) (loc n) 7#16 b := by
        intro b hb'
        rw [← hM, call_eq Fn.move (by decide)]; clear hM hf hb
        by_cases hnt : n = t
        · subst hnt; clear h0
          have : (dt.code + 1#16 = 6#16) = False := by cases dt <;> decide
          run_code
        · replace h0 := h0 hnt
          run_code
      have hft : g.food ≠ t := fun e => hfs (e ▸ by simp [hlt])
      have i2 := Inv.tail_step (g := { g with dir := g.turn }) i1 hlt hft
      have i3 := (Inv.head_step i2 hr' hn hna).congr key
      refine ⟨by simpa [hdl] using i3, by simp [hs] at hlen ⊢; omega, hfx, hfy, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hf e.symm, fun e => hfs (hs ▸ (List.dropLast_sublist _).subset e)⟩

/-! ## The procedures `setup` and `loop` -/

/-- A conditional write is a write of a conditional value. In this form, the four button tests of
`loop` give one value of `turn`, not four nested `if`s on the state. -/
theorem exec_cond_set (env : List (St → St)) (c e : Expr) (a : Addr) (s : St) :
    (Stmt.ite c (.seq (.set a e) .skip) .skip).exec env s =
      { s with mem := upd s.mem a (if c.eval s.mem ≠ 0 then e.eval s.mem else s.mem a) } := by
  simp only [Stmt.exec]
  split
  · rfl
  · have : upd s.mem a (s.mem a) = s.mem := funext fun b => by
      simp only [upd_apply]; split <;> simp_all
    rw [this]

/-- `Holds` reads only the words of the game. -/
theorem Holds.congr {G : Game} (h : Holds m G) (he : ∀ a, GameA a → m' a = m a) : Holds m' G := by
  cases G with
  | play g => exact ⟨h.1.congr he, h.2⟩
  | won => exact ⟨by rw [he won (by decide)]; exact h.1, fun p hp => by rw [he _ (loc_game hp)]; exact h.2 p hp⟩

/-- `foodOf` reads only the grid words of the field. -/
theorem foodOf_congr (he : ∀ a, GameA a → m' a = m a) : foodOf m' = foodOf m := by
  have : ∀ l : List Cell, (∀ p ∈ l, InField p) →
      l.find? (fun p => m' (loc p) == 6#16) = l.find? (fun p => m (loc p) == 6#16) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.find?_cons, he _ (loc_game (hl p (by simp))),
        ih fun q hq => hl q (by simp [hq])]
  simp only [foodOf, this cells fun p hp => mem_cells.1 hp]

/-- `loop` follows `Spec.frame`, and a won game stays won. The input word `key` is at address 571.

`X` is the state after the button tests and `step_random`: `turn` is `steer` (`steer_code`), and
the other words of the game stay. If the tick ends, `move` runs on `X` with `tick` 15 (`move_ok`),
and `wait` keeps the words of the game. Else only `tick` decreases. In a won game, `won` is not 0,
thus `move` does not run. -/
theorem loop_ok (s : St) (G : Game) (key : Word) (hg : Holds s.mem G) :
    Holds (env.getD 17 id { s with mem := upd s.mem 571#10 key }).mem
      (match (generalizing := false) G with
       | .play g => frame board g key (foodOf (env.getD 17 id { s with mem := upd s.mem 571#10 key }).mem)
       | .won => .won) := by
  rw [call_eq 17 (by decide)]
  simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero, Stmt.exec.eq_5, exec_cond_set]
  -- `X` is the state after the button tests and `step_random`.
  generalize hX : Stmt.exec env (Stmt.call 11) _ = X
  have hX1 : ∀ a, GameA a → a ≠ turn → X.mem a = s.mem a := fun a ha h => by rw [← hX]; run_code
  have hXk : X.mem tick = s.mem tick := hX1 _ (by decide) (by decide)
  have hXw : X.mem won = s.mem won := hX1 _ (by decide) (by decide)
  cases G with
  | won =>
    -- `won` is not 0, thus `move` does not run, and only `turn` and `tick` change.
    obtain ⟨hw, hgrid⟩ := hg
    refine ⟨?_, fun p hp => ?_⟩ <;> by_cases ht : s.mem 541#10 - 1#16 = 0#16
    all_goals try have hXp := hX1 _ (loc_game hp) (of_eq_false (loc_eq_high hp (by decide)).1)
    all_goals try have hgp := hgrid p hp
    all_goals run_code
  | play g =>
    obtain ⟨hi, hlen, hf⟩ := hg
    obtain ⟨htk, ht1, ht2⟩ := hi.atTick
    have hXt : X.mem turn = (steer g key).code := by
      rw [← hX]; have := hi.atDir; have := hi.atTurn; run_code
    have hXk' : X.mem tick = BitVec.ofNat 16 g.tick := hXk.trans htk
    have hXw' : X.mem won = 0#16 := hXw.trans hi.atWon
    have hXo : ∀ a, GameA a → a.toNat < 539 ∨ a = won → X.mem a = s.mem a := fun a ha h =>
      hX1 a ha (by rintro rfl; revert h; decide)
    have hXd : X.mem dir = g.dir.code := (hX1 _ (by decide) (by decide)).trans hi.atDir
    simp only [frame]
    generalize hR : Stmt.exec env (Stmt.call 4) _ = R
    simp only [Stmt.exec.eq_1]
    have hw0 := hi.atWon
    by_cases ht : g.tick = 1
    · -- The tick ends, thus `move` runs on the state `S` with `tick` 15.
      simp only [ht, ite_true]
      rw [ht] at hXk'
      have he : ∀ a, GameA a → R.mem a =
          (env.getD Fn.move id ⟨upd (upd X.mem tick 0#16) tick 15#16, X.out⟩).mem a :=
        fun a ha => by rw [← hR]; clear hR; run_code
      have hS : Inv (upd (upd X.mem tick 0#16) tick 15#16) { g with turn := steer g key, tick := board.speed } :=
        hi.words (fun a ha h => by
            have := hXo a ha h; have : a ≠ tick := by rintro rfl; revert h; decide
            run_code)
          (by run_code) (by run_code) (by simp [upd_apply, board]) ⟨by decide, by decide⟩
      rw [foodOf_congr he]
      exact (move_ok _ { g with turn := steer g key, tick := board.speed } ⟨hS, hlen, hf⟩).congr he
    · -- The tick goes down by one.
      simp only [ht, ite_false]
      have hsub : BitVec.ofNat 16 g.tick - 1#16 = BitVec.ofNat 16 (g.tick - 1) := by
        apply BitVec.eq_of_toNat_eq; simp [board] at ht2 ⊢; omega
      have hnz : BitVec.ofNat 16 (g.tick - 1) ≠ 0#16 := by
        intro h; have := congrArg BitVec.toNat h; simp [board] at this ht2; omega
      refine ⟨hi.words (fun a ha h => by
          have := hXo a ha h; have : a ≠ tick := by rintro rfl; revert h; decide
          rw [← hR]; clear hR; run_code)
        (by rw [← hR]; clear hR; run_code) (by rw [← hR]; clear hR; run_code)
        (by rw [← hR]; clear hR; run_code) ⟨by omega, by omega⟩, hlen, hf⟩
/-! ## The claim -/

/-- `setup` starts the game: `init` keeps the words of the game, thus `won` is 0 for `start`. -/
theorem setup_ok (keys : Nat → Word) :
    Holds (prog.state keys 0).mem (.play (start board (foodOf (prog.state keys 0).mem))) := by
  obtain ⟨X, hX, e⟩ : ∃ X : St, X.mem won = 0#16 ∧ prog.state keys 0 = env.getD Fn.start id X := by
    show ∃ X : St, _ ∧ (Stmt.seq .skip (.call 16)).exec env ⟨fun _ => 0, []⟩ = _
    rw [Stmt.exec.eq_5, Stmt.exec.eq_1, Stmt.exec.eq_8, call_eq 16 (by decide)]
    run_code
    exact ⟨_, by run_code, rfl⟩
  rw [e]; exact start_ok X hX

/-- The invariant gives the two parts of the claim: the food is on a free cell of the field, and the
grid shows the game. A won game shows the snake in each cell. -/
theorem Holds.claim {G : Game} {m : Addr → Word} (h : Holds m G) :
    G.FoodOk board ∧ Shows board grid m G := by
  cases G with
  | play g => exact ⟨h.2.2, h.1.shows⟩
  | won =>
    refine ⟨trivial, fun x hx y hy => ?_⟩
    have := h.2 (x, y) ⟨hx, hy⟩
    change content (m (loc (x, y))) = _
    simp [content, this.1, this.2, Game.at]

/-- The game on `board` follows the spec. The food of frame `k` is the food cell of the grid of
frame `k`. The proof is an induction on the frames: `setup_ok` gives `Holds` at frame 0, and
`loop_ok` takes it from frame `k` to frame `k + 1`. -/
theorem follows : Claim := by
  intro keys
  refine ⟨fun k => foodOf (prog.state keys k).mem, fun k => Holds.claim ?_⟩
  induction k with
  | zero => exact setup_ok keys
  | succ k ih => exact loop_ok _ _ (keys k) ih

end Snake.Correct
