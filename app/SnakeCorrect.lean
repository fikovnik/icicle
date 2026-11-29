import Lean
import Snake

/-! # Snake follows its rules

This file proves that the game in `app/Snake.lean` follows the rules in `app/SnakeSpec.lean` on
`board`. The statement observes RAM: at the start of each frame, the grid shows the spec game
state. The screen is not part of the statement.

The proof targets a literal core-language term. The Lean kernel cannot evaluate `Lang.parse`
because it is `partial`. Instead, an elaborator runs `Snake.core board` and emits the result as a
literal term, and a `#guard` compares that term against the program. This step trusts the front
end: the parser and `Lang.lower` have no proof.

The sections of this file:

* The statement: `Spec.content`, `Spec.Shows`, `Spec.Follows`, and `Claim`.
* Core lemmas: the meaning of a call (`env_get`), procedure framing (`frame_procs`), and the loop
  invariant rule for `rep` (`rep_inv`).
* The core term `prog` and the names of its memory words and procedures.
* Cells: the code for `next` against `Spec.next`, proved by `decide` over the 300 field cells.
* The invariant `Inv` linking RAM to a game in play, plus the three grid steps: tail, head, and
  food.
* The per-frame invariant `Holds` and the tactic `run_code`, which symbolically executes procedure
  bodies with `simp`.
* Procedures: `free_cell_ok`, `place_food_ok`, `start_ok`, `move_ok`, `setup_ok`, and `loop_ok`.
  Long loops use a loop invariant (`ScanInv`, `FillInv`, `DrawInv`) with `rep_inv`.
* The claim: `follows`. `src/Main.lean` lifts it to the computer circuit (`snake_computer`).
-/

/-! ## The statement -/

namespace Snake.Spec
open Isa (Word)

variable (c : Config)

/-- Interpret grid word `w`: 0 is free, 6 is food, and any other word is the snake. -/
def content (w : Word) : Content := if w = 0 then .free else if w = 6 then .food else .snake

/-- The grid in RAM `m` displays game `g`, with the word for cell `(x, y)` at
`grid + 32 * y + x`. -/
def Shows (grid : Nat) (m : CoreLang.Addr → Word) (g : Game) : Prop :=
  ∀ x < c.cols, ∀ y < c.rows, content (m (.ofNat 10 (grid + 32 * y + x))) = g.at (x, y)

/-- Main correctness statement. For every input stream, the program places food on free cells, and
the grid at each frame start matches the specification game. -/
def Follows (P : CoreLang.Program) (grid : Nat) : Prop :=
  ∀ keys : Nat → Word, ∃ foods : Nat → Cell, ∀ k,
    (run c keys foods k).FoodOk c ∧ Shows c grid (P.state keys k).mem (run c keys foods k)

end Snake.Spec

/-! ## Core lemmas

General lemmas about the core language. Procedure `k` sees only earlier procedures: its meaning
equals its body evaluated in `env.take k` (`env_get`). A statement that writes only addresses in
`A` leaves every other address unchanged (`frame_procs`). `Stmt.only` is a syntactic predicate
that `decide` evaluates on the program. -/

namespace CoreLang

/-- `s` contains no `store`, and every `set` in `s` writes an address in `A`. -/
def Stmt.only (A : Addr → Bool) : Stmt → Bool
  | .set a _ => A a
  | .store _ _ => false
  | .seq a b | .ite _ a b => a.only A && b.only A
  | .rep _ a => a.only A
  | _ => true

/-- `f` changes no address outside `A`. -/
def Frame (A : Addr → Bool) (f : St → St) : Prop := ∀ s a, A a = false → (f s).mem a = s.mem a

/-- `Program.env` appends the meaning of each procedure to `acc`. Existing entries in `acc` stay
as a prefix, and procedure `i` evaluates its body in the environment of earlier procedures.

The proof uses induction on the procedure list. The inductive step applies the claim to `acc`
with one new entry. That first new meaning lies in the prefix `acc ++ [p.exec acc]`. -/
theorem foldl_env (ps : List Stmt) (acc : List (St → St)) :
    let r := ps.foldl (fun env p => env ++ [p.exec env]) acc
    acc <+: r ∧ ∀ i (h : i < ps.length), r[acc.length + i]? = some (ps[i].exec (r.take (acc.length + i))) := by
  induction ps generalizing acc with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨⟨u, hu⟩, h2⟩ := ih (acc ++ [p.exec acc])
    simp only [List.foldl_cons, List.length_append, List.length_singleton] at hu h2 ⊢
    refine ⟨⟨[p.exec acc] ++ u, by simp [← hu]⟩, fun i hi => ?_⟩
    cases i with
    | zero => simp [← hu]
    | succ i => simpa [Nat.add_assoc, Nat.add_comm 1 i] using h2 i (by simpa using hi)

/-- Procedure `k` evaluates its body in the environment of all earlier procedures. This follows
from `foldl_env` with an empty accumulator `acc`. -/
theorem env_get (P : Program) (k : Nat) (h : k < P.procs.length) :
    P.env.getD k id = P.procs[k].exec (P.env.take k) := by
  have := (foldl_env P.procs []).2 k h
  simp only [List.length_nil, Nat.zero_add] at this
  simp [Program.env, List.getD_eq_getElem?_getD, this]

/-- Loop invariant rule for `rep`. If iteration `j` advances `I j` to `I (j + 1)`, then `k`
iterations of `rep` establish `I k`. The proof uses induction on `k`. -/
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

/-- Framing property for a statement. If `s` writes only addresses in `A` and every procedure in
`env` preserves addresses outside `A`, then `s` preserves all addresses outside `A`.

The proof proceeds by induction on `s`. `set` writes inside `A`, and `seq` and `ite` use the
induction hypotheses on both sub-statements. `rep` uses `rep_inv`, and `call` uses premise `he`. -/
theorem frame_exec (A : Addr → Bool) (env : List (St → St)) (s : Stmt) (ho : s.only A)
    (he : ∀ j, Frame A (env.getD j id)) : Frame A (s.exec env) := by
  induction s with
  | skip | out => intro st a _; rfl
  | set b e =>
    intro st a ha
    have : a ≠ b := by rintro rfl; simp [Stmt.only, ha] at ho
    simp [Stmt.exec, upd, this]
  | store => simp [Stmt.only] at ho
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Stmt.only, Bool.and_eq_true] at ho
    intro st x hx; simp only [Stmt.exec]; (try split) <;> simp only [ihb ho.2 _ x hx, iha ho.1 _ x hx]
  | rep n a ih =>
    intro st x hx
    exact rep_inv env n a (fun _ s => s.mem x = st.mem x) st
      (fun _ _ s hs => (ih ho s x hx).trans hs) rfl
  | call f => exact he f

/-- Framing property for procedures `0` through `n - 1` when each body satisfies `only A`. The
proof uses strong induction on the procedure index. `env_get` exposes the body, and `frame_exec`
requires framing for every procedure in its environment. Earlier procedures satisfy framing by the
induction hypothesis, and out-of-range lookups return `id`. -/
theorem frame_procs (P : Program) (A : Addr → Bool) (n : Nat) (hn : n ≤ P.procs.length)
    (h : ∀ k (hk : k < n), (P.procs[k]'(by omega)).only A) :
    ∀ k < n, Frame A (P.env.getD k id) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [env_get P k (by omega)]
    refine frame_exec A _ _ (h k hk) fun j s a ha => ?_
    by_cases hj : j < k
    · simpa [List.getD_eq_getElem?_getD, hj] using ih j hj (by omega) s a ha
    · simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

end CoreLang

namespace Snake.Correct
open CoreLang Spec
open Isa (Word)

/-! ## The core term

`toExpr` requires a `ToExpr` instance for each type in the program AST. `snake_core%` runs the
parser and `Lang.lower` at elaboration time and returns the program as a literal term. The
`#guard` runs the front end again and compares both results. This definition adds no axioms. -/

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

/-- Core-language program for the game on `board`. -/
def prog : Program := snake_core%

#guard (Snake.core Snake.board).toOption == some prog

/-- Procedure environment `prog.env`. Giving it a separate name keeps `simp` from unfolding
`prog`. -/
def env : List (St → St) := prog.env

/-- The body of procedure `k`. -/
def body (k : Nat) : Stmt := prog.procs.getD k .skip

/-! ### The names

This section names the game word addresses and procedure indices that the proofs use. Each
`#guard` tests a name against the `Lang.lower` scope. -/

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

/-- `Lang.lower` scope after lowering the game declarations on `board`. -/
def scope : Lang.Scope :=
  match program board >>= fun p => (p.foldlM Lang.decl { sc := Lang.ports }).run' 0 with
  | .ok o => o.sc
  | .error _ => []

/-- The address of the variable `x`. -/
def addrOf (x : String) : Option Nat :=
  match scope.lookup x with | some (.var a) => some a.toNat | _ => none

/-- Procedure index, parameter addresses, and result address for function `f`. -/
def fnOf (f : String) : Option (Nat × List Nat × Nat) :=
  match scope.lookup f with | some (.fn k ps r) => some (k, ps.map BitVec.toNat, r.toNat) | _ => none

#guard [("grid", grid), ("head", head.toNat), ("tail", tail.toNat), ("dir", dir.toNat),
  ("turn", turn.toNat), ("tick", tick.toNat), ("won", won.toNat), ("random", random.toNat)].all
  fun (x, a) => addrOf x == some a
#guard [("next", Fn.next), ("place_food", Fn.placeFood), ("start", Fn.start),
  ("move", Fn.move)].all fun (f, k) => (fnOf f).map (·.1) == some k
-- `next(c, d)` has `c` at 549, `d` at 550, and the result at 551.
#guard fnOf "next" == some (Fn.next, [549, 550], 551)
-- The memory words for `place_food` start at 561, right after all earlier procedures.
#guard (fnOf "place_food").map (·.2.2) == some 561
#guard prog.procs.length == 18

/-- The claim: the game on `board` follows the spec. -/
def Claim : Prop := Follows board prog grid

/-! ## Calls and frames -/

/-- Calling procedure `k` runs its body in the environment of all earlier procedures (`env_get`).
Inside the body, `simp` rewrites any call to procedure `j < k` into `env[j]?`. -/
theorem call_eq (k : Nat) (hk : k < 18) : env.getD k id = (body k).exec (env.take k) := by
  have h : k < prog.procs.length := by simpa [prog] using hk
  simpa [env, body, List.getD_eq_getElem?_getD, h] using env_get prog k h

/-- Addresses that procedures before `place_food` can write. This set covers library words below
`grid` and procedure words from `random` up to `place_food`. Those procedures are the library,
`paint`, `next`, `step_random`, and `free_cell`. -/
def helperA (a : Addr) : Bool := a.toNat < grid || random.toNat ≤ a.toNat && a.toNat < 561

/-- Every procedure before `place_food` preserves all words outside `helperA`. `decide` proves the
write-set condition on all 13 bodies, and `frame_procs` completes the proof. The expression
`env[k]?.getD id s` matches the `simp` normal form. -/
theorem helper_mem (k : Nat) (hk : k < Fn.placeFood) (s : St) (a : Addr) (ha : helperA a = false) :
    (env[k]?.getD id s).mem a = s.mem a := by
  have : ∀ k < 13, Frame helperA (env.getD k id) := frame_procs prog helperA 13 (by decide) (by decide)
  simpa [List.getD_eq_getElem?_getD] using this k hk s a ha

/-- Lookup lemma for `upd`. -/
theorem upd_apply (m : Addr → Word) (a b : Addr) (v : Word) :
    upd m a v b = if b = a then v else m b := rfl

/-- Result of `next(c, d)`: the cell index adjacent to `c` in direction `d`, modulo 512. -/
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
  have e := congrFun (call_eq Fn.next (by decide)) s
  simp only [List.getD_eq_getElem?_getD] at e; rw [e]
  by_cases h3 : s.mem 550#10 = 3#16 <;> by_cases h2 : s.mem 550#10 = 2#16 <;>
    by_cases h0 : s.mem 550#10 = 0#16 <;>
    simp [body, prog, Stmt.exec, Expr.eval, upd_apply, Isa.AluOp.eval, stepW, *]

/-! ## Cells and addresses -/

variable {p q : Cell} {i : Nat} {m m' : Addr → Word} {g : Play}

/-- Direction codes used by the program: `UP` is 0, `RIGHT` is 1, `DOWN` is 2, and `LEFT` is 3. -/
def _root_.Snake.Spec.Dir.code : Dir → Word
  | .up => 0#16 | .right => 1#16 | .down => 2#16 | .left => 3#16

/-- The cell index of `p` in the code: `32 * y + x`. -/
def idx (p : Cell) : Word := .ofNat 16 (32 * p.2 + p.1)

/-- `p` is a field cell. -/
def InField (p : Cell) : Prop := p.1 < board.cols ∧ p.2 < board.rows

instance : DecidablePred InField := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Cell index `i` is a wall: a grid word outside the field. -/
def wall (i : Nat) : Prop := i < 512 ∧ ¬ (i % 32 < board.cols ∧ i / 32 < board.rows)

instance : DecidablePred wall := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The `next` procedure agrees with `Spec.next` at cell `p` in direction `d`. It returns the
index of the next field cell, or a wall index at the edge. -/
def stepOk (p : Cell) (d : Dir) : Bool := match next board p d with
  | some q => stepW (idx p) d.code == idx q && decide (InField q)
  | none => decide (wall (stepW (idx p) d.code).toNat)

/-- `stepOk` for every field cell and every direction: 1200 cases, by `decide`. -/
theorem step_ok : ∀ x < 20, ∀ y < 15, ∀ d ∈ [Dir.up, .right, .down, .left], stepOk (x, y) d := by
  decide

/-- The `next` procedure agrees with `Spec.next`, proved from `step_ok`. Stepping within the field
produces a field cell. -/
theorem next_code (p : Cell) (hp : InField p) (d : Dir) :
    match next board p d with
    | some q => stepW (idx p) d.code = idx q ∧ InField q
    | none => wall (stepW (idx p) d.code).toNat := by
  obtain ⟨x, y⟩ := p
  have := step_ok x hp.1 y hp.2 d (by cases d <;> simp)
  revert this; unfold stepOk; split <;> simp

/-- Grid word address for cell index `i`. -/
def gridA (i : Nat) : Addr := .ofNat 10 (grid + i)

/-- Grid word address for cell `p`. -/
def loc (p : Cell) : Addr := gridA (32 * p.2 + p.1)

/-- Game word addresses: the grid, `head`, `tail`, `dir`, `turn`, `tick`, and `won`. -/
def GameA (a : Addr) : Prop := 25 ≤ a.toNat ∧ a.toNat < 543

instance : DecidablePred GameA := fun _ => inferInstanceAs (Decidable (_ ∧ _))

/-- Every field cell has a cell index below 512. -/
theorem InField.lt (hp : InField p) : 32 * p.2 + p.1 < 512 := by simp only [InField, board] at hp; omega

/-- Two grid addresses are equal only for equal indices. -/
theorem gridA_inj {j : Nat} (hi : i < 512) (hj : j < 512) : gridA i = gridA j ↔ i = j :=
  ⟨fun h => by have := congrArg BitVec.toNat h; simp only [gridA, grid, BitVec.toNat_ofNat] at this; omega,
    fun h => h ▸ rfl⟩

/-- A grid word is below `head`. -/
theorem gridA_high (hi : i < 512) {a : Addr} (ha : 537 ≤ a.toNat) :
    (gridA i = a) = False ∧ (a = gridA i) = False := by
  have hne : gridA i ≠ a := fun h => by simp only [← h, gridA, grid, BitVec.toNat_ofNat] at ha; omega
  exact ⟨eq_false hne, eq_false hne.symm⟩

/-- Every grid word is a game word. -/
theorem gridA_game (hi : i < 512) : GameA (gridA i) := by
  simp only [GameA, gridA, grid, BitVec.toNat_ofNat]; omega

/-- Two field cells share a grid address only if they are equal. -/
theorem loc_inj (hp : InField p) (hq : InField q) : loc p = loc q ↔ p = q := by
  rw [loc, loc, gridA_inj hp.lt hq.lt]; simp only [InField, board] at hp hq
  obtain ⟨x, y⟩ := p; obtain ⟨x', y'⟩ := q; simp only [Prod.mk.injEq]; omega

/-- `gridA_high` specialized to a field cell. -/
theorem loc_high (hp : InField p) {a : Addr} (ha : 537 ≤ a.toNat) :
    (loc p = a) = False ∧ (a = loc p) = False := gridA_high hp.lt ha

/-- Specialization of `gridA_game` to a field cell. -/
theorem loc_game (hp : InField p) : GameA (loc p) := gridA_game hp.lt

/-- A wall address never equals a field cell address. -/
theorem wall_ne (hw : wall i) (hp : InField p) : (gridA i = loc p) = False := by
  rw [loc, gridA_inj hw.1 hp.lt, eq_iff_iff, iff_false]; simp only [wall, InField, board] at hw hp; omega

/-- A game address never overlaps library or procedure addresses. -/
theorem game_ne {a b : Addr} (ha : GameA a) (hb : b.toNat < 25 ∨ 543 ≤ b.toNat) : (a = b) = False := by
  simp only [GameA] at ha; simp only [eq_iff_iff, iff_false]; rintro rfl; omega

/-- Every procedure before `place_food` preserves all game words. -/
theorem helper_game (k : Nat) (hk : k < Fn.placeFood) (s : St) (a : Addr) (ha : GameA a) :
    (env[k]?.getD id s).mem a = s.mem a :=
  helper_mem k hk s a (by
    simp only [GameA] at ha; simp [helperA, grid, show random.toNat = 543 from rfl]
    exact ⟨decide_eq_false (by omega), by omega⟩)

/-- Accessing `grid[c]` reads address `25 + c` modulo 1024, which equals `gridA` of the index. -/
theorem ga_wall (w : Word) : BitVec.setWidth 10 (25#16 + w) = gridA w.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [gridA, grid, BitVec.toNat_setWidth, BitVec.toNat_add]

/-- `gridA` applied to a cell index equals `loc` for that cell. The index wraps modulo 65536, and
the address wraps modulo 1024. -/
theorem gridA_idx (p : Cell) : gridA (idx p).toNat = loc p := by
  apply BitVec.eq_of_toNat_eq; simp [gridA, loc, idx, grid]; omega

/-- Increment the 16-bit loop counter by one. -/
theorem ofNat_succ (j : Nat) : BitVec.ofNat 16 j + 1#16 = BitVec.ofNat 16 (j + 1) := by
  apply BitVec.eq_of_toNat_eq; simp

set_option maxRecDepth 4000 in
/-- The wall test in `start`, `i & 31 >= COLS || i >> 5 >= ROWS`, in `simp` normal form: cell
index `j` is a wall. `decide` proves the equivalence for all 512 indices. -/
theorem wall_code : ∀ j < 512,
    ((BitVec.ofNat 16 j &&& 31#16 < 20#16 → 15#16 ≤ BitVec.ofNat 16 j >>> 5) ↔ wall j) := by
  decide

/-- Addresses of the named game variables, for `simp`. -/
theorem names : head = 537#10 ∧ tail = 538#10 ∧ dir = 539#10 ∧ turn = 540#10 ∧ tick = 541#10 ∧
    won = 542#10 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The invariant -/

/-- Direction marks for snake `s`: every cell after the head holds `d + 1`, where `d` is the
direction toward the preceding cell. -/
def Marks (m : Addr → Word) : List Cell → Prop
  | a :: b :: s => (∃ d, next board b d = some a ∧ m (loc b) = d.code + 1) ∧ Marks m (b :: s)
  | _ => True

/-- `Marks` depends only on the cells after the head. -/
theorem Marks.congr : ∀ {s : List Cell}, Marks m s → (∀ b ∈ s.tail, m' (loc b) = m (loc b)) →
    Marks m' s
  | a :: b :: s, ⟨⟨d, hd, hm⟩, hr⟩, he =>
    ⟨⟨d, hd, by rw [he b (by simp), hm]⟩, Marks.congr hr fun c hc => he c (by simp_all)⟩
  | [], _, _ | [_], _, _ => trivial

/-- `Marks` holds for a snake without its last cell. -/
theorem Marks.dropLast {t : Cell} : ∀ {l : List Cell}, Marks m (l ++ [t]) → Marks m l
  | [], _ | [_], _ => trivial
  | _ :: b :: l, ⟨h, hr⟩ => ⟨h, Marks.dropLast (l := b :: l) hr⟩

/-- The mark at tail cell `t` encodes the direction toward its predecessor `a`. -/
theorem Marks.last {a t : Cell} :
    ∀ {l : List Cell}, Marks m (l ++ [a, t]) → ∃ d, next board t d = some a ∧ m (loc t) = d.code + 1
  | [], ⟨h, _⟩ => h
  | [_], ⟨_, hr⟩ => Marks.last (l := []) hr
  | _ :: b :: l, ⟨_, hr⟩ => Marks.last (l := b :: l) hr

/-- The grid in `m` displays game `G`: `Shows` phrased with address `loc p` for each cell `p`. -/
def Pic (m : Addr → Word) (G : Game) : Prop := ∀ p, InField p → content (m (loc p)) = G.at p

/-- The three cases of `content`: 0 is free, 6 is the food, and each other word is the snake. -/
theorem content_eq {w : Word} {c : Content} :
    content w = c ↔ c = .free ∧ w = 0#16 ∨ c = .food ∧ w = 6#16 ∨ c = .snake ∧ w ≠ 0#16 ∧ w ≠ 6#16 := by
  unfold content; split <;> (try split) <;> cases c <;> simp_all

/-- RAM `m` represents the game `g` in play. -/
structure Inv (m : Addr → Word) (g : Play) : Prop where
  /-- All snake cells are distinct and lie inside the field. -/
  nodup : g.snake.Nodup
  field : ∀ p ∈ g.snake, InField p
  /-- `head` and `tail` hold the cell indices of the snake head and tail. -/
  atHead : ∀ h ∈ g.snake.head?, m head = idx h
  atTail : ∀ t ∈ g.snake.getLast?, m tail = idx t
  marks : Marks m g.snake
  /-- The grid displays the game, so every snake cell holds a word other than 0 and 6. -/
  shows : Pic m (.play g)
  /-- Every grid word outside the field holds the wall value 5. -/
  walls : ∀ i, wall i → m (gridA i) = 5#16
  words : m dir = g.dir.code ∧ m turn = g.turn.code ∧ m tick = .ofNat 16 g.tick ∧ m won = 0#16
  tickOk : 1 ≤ g.tick ∧ g.tick ≤ board.speed

/-- `Inv` still holds after updating `dir`, `turn`, and `tick` if all other game words stay
unchanged. Every remaining field of `Inv` reads an unchanged word: a grid word, `head`, `tail`,
or `won`. -/
theorem Inv.change {d t : Dir} {k : Nat} (hi : Inv m g)
    (he : ∀ a, GameA a → a.toNat < 539 ∨ a = won → m' a = m a)
    (hw : m' dir = d.code ∧ m' turn = t.code ∧ m' tick = .ofNat 16 k) (hk : 1 ≤ k ∧ k ≤ board.speed) :
    Inv m' { g with dir := d, turn := t, tick := k } := by
  have hl : ∀ i < 512, m' (gridA i) = m (gridA i) := fun i hi =>
    he _ (gridA_game hi) (.inl (by simp only [gridA, grid, BitVec.toNat_ofNat]; omega))
  exact ⟨hi.nodup, hi.field, fun h hh => (he head (by decide) (by decide)).trans (hi.atHead h hh),
    fun t ht => (he tail (by decide) (by decide)).trans (hi.atTail t ht),
    hi.marks.congr fun b hb => hl _ (hi.field b (List.mem_of_mem_tail hb)).lt,
    fun p hp => (congrArg content (hl _ hp.lt)).trans (hi.shows p hp),
    fun i hw => (hl i hw.1).trans (hi.walls i hw),
    ⟨hw.1, hw.2.1, hw.2.2, (he won (by decide) (by decide)).trans hi.words.2.2.2⟩, hk⟩

/-- `Inv` depends only on the game words. This specializes `Inv.change` with unchanged `dir`,
`turn`, and `tick`. -/
theorem Inv.congr (hi : Inv m g) (he : ∀ a, GameA a → m' a = m a) : Inv m' g :=
  hi.change (fun a ha _ => he a ha) ⟨(he dir (by decide)).trans hi.words.1,
    (he turn (by decide)).trans hi.words.2.1, (he tick (by decide)).trans hi.words.2.2.1⟩ hi.tickOk

/-! ## The three grid steps

`move` updates the grid in two steps: the tail step frees the tail cell, and the head step
advances the head into the next cell. `place_food` performs the third step by placing new food.
Each step is a lemma about `upd`, and the procedure lemmas prove that the code writes those exact
words. -/

/-- Tail step: free the tail cell `t` and set `tail` to the index of its predecessor `a`.

The new snake drops `t` from the old snake. Every field of `Inv` reads either the updated words at
`t` and `tail` or an unchanged word. -/
theorem Inv.tail_step {l : List Cell} {a t : Cell} (hi : Inv m g) (hs : g.snake = l ++ [a, t])
    (hf : g.food ≠ t) :
    Inv (upd (upd m (loc t) 0#16) tail (idx a)) { g with snake := l ++ [a] } := by
  have hs' : g.snake = (l ++ [a]) ++ [t] := by simp [hs]
  have hnd := hi.nodup; rw [hs'] at hnd
  have hne : t ∉ l ++ [a] := fun h => (List.nodup_append.1 hnd).2.2 t h t (by simp) rfl
  have hmem : l ++ [a] ⊆ g.snake := by rw [hs']; exact List.subset_append_left _ _
  have ht : InField t := hi.field t (by rw [hs']; simp)
  refine ⟨(List.nodup_append.1 hnd).1, fun p hp => hi.field p (hmem hp), fun h hh => ?_,
    fun t' ht' => ?_, (Marks.dropLast (hs' ▸ hi.marks)).congr fun b hb => ?_, fun p hp => ?_,
    fun i hw => ?_, ?_, hi.tickOk⟩
  · have hh' : h ∈ g.snake.head? := by rw [hs]; simpa [List.head?_append] using hh
    simpa [upd_apply, names, loc_high ht] using hi.atHead h hh'
  · simp only [List.getLast?_concat, Option.mem_def, Option.some.injEq] at ht'
    simp [upd_apply, names, ← ht']
  · have hb' := List.mem_of_mem_tail hb; have hbf := hi.field b (hmem hb')
    simp [upd_apply, names, loc_inj hbf ht, loc_high hbf, show b ≠ t by rintro rfl; exact hne hb']
  · have := hi.shows p hp
    by_cases hpt : p = t
    · subst hpt; simp_all [upd_apply, names, loc_high hp, Game.at, content, Ne.symm hf]
    · simpa [upd_apply, names, loc_inj hp ht, hpt, loc_high hp, Game.at, hs'] using this
  · simpa [upd_apply, names, wall_ne hw ht, gridA_high hw.1] using hi.walls i hw
  · simpa [upd_apply, names, loc_high ht] using hi.words

/-- The head step: the head moves from `h` to the cell `n` outside the snake, in the direction
`g.dir`. The old head cell gets the mark `g.dir + 1`, `head` gets the index of `n`, and `n` gets 7.

The new snake is the old snake with `n` in front. The new mark encodes the direction from `h` to
`n`. The other fields read unchanged words, because `n` is not in the snake. -/
theorem Inv.head_step {r : List Cell} {h n : Cell} (hi : Inv m g) (hs : g.snake = h :: r)
    (hn : next board h g.dir = some n) (hfree : n ∉ g.snake) :
    Inv (upd (upd (upd m (loc h) (g.dir.code + 1#16)) head (idx n)) (loc n) 7#16)
      { g with snake := n :: g.snake } := by
  have hh : InField h := hi.field h (by simp [hs])
  have hnf : InField n := by have := next_code h hh g.dir; rw [hn] at this; exact this.2
  have hhn : h ≠ n := fun e => hfree (e ▸ by simp [hs])
  have hd : (g.dir.code + 1#16 = 0#16) = False ∧ (g.dir.code + 1#16 = 6#16) = False := by
    cases g.dir <;> decide
  have rl : ∀ p, InField p → p ≠ h → p ≠ n →
      upd (upd (upd m (loc h) (g.dir.code + 1#16)) head (idx n)) (loc n) 7#16 (loc p) = m (loc p) :=
    fun p hp h1 h2 => by simp [upd_apply, names, loc_inj hp hh, loc_inj hp hnf, h1, h2, loc_high hp]
  have hnd := hi.nodup; rw [hs] at hnd
  refine ⟨List.nodup_cons.2 ⟨hfree, hi.nodup⟩, fun p hp => (List.mem_cons.1 hp).elim (· ▸ hnf) (hi.field p),
    fun x hx => ?_, fun t ht => ?_, ?_, fun p hp => ?_, fun i hw => ?_, ?_, hi.tickOk⟩
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx; subst hx
    simp [upd_apply, names, loc_high hnf]
  · have : t ∈ g.snake.getLast? := by rw [hs] at ht ⊢; simpa [List.getLast?_cons_cons] using ht
    simpa [upd_apply, names, loc_high hh, loc_high hnf] using hi.atTail t this
  · show Marks _ (n :: g.snake); rw [hs]
    refine ⟨⟨g.dir, hn, by simp [upd_apply, names, loc_inj hh hnf, hhn, loc_high hh]⟩, ?_⟩
    have hr : ∀ b ∈ r, b ∈ g.snake := fun b hb => by rw [hs]; exact List.mem_cons_of_mem _ hb
    exact (hs ▸ hi.marks).congr fun b hb => rl b (hi.field b (hr b hb))
      (fun e => (List.nodup_cons.1 hnd).1 (e ▸ hb)) (fun e => hfree (e ▸ hr b hb))
  · have := hi.shows p hp
    by_cases e1 : p = n
    · subst e1; simp [upd_apply, names, Game.at, content]
    by_cases e2 : p = h
    · subst e2; simp [upd_apply, names, loc_inj hp hnf, e1, loc_high hp, Game.at, content, hd, hs]
    · rw [rl p hp e2 e1]; simpa [Game.at, e1] using this
  · simpa [upd_apply, names, wall_ne hw hh, wall_ne hw hnf, gridA_high hw.1] using hi.walls i hw
  · simpa [upd_apply, names, loc_high hh, loc_high hnf] using hi.words

/-- Food step: place new food on the free cell `p`. The snake ate the old food, so the old food
lies in the snake and no other field cell holds 6. -/
theorem Inv.place (hi : Inv m g) (hf : g.food ∈ g.snake) (hp : InField p) (hn : p ∉ g.snake) :
    Inv (upd m (loc p) 6#16) { g with food := p } := by
  have rl : ∀ q, InField q → q ≠ p → upd m (loc p) 6#16 (loc q) = m (loc q) := fun q hq e => by
    simp [upd_apply, loc_inj hq hp, e]
  refine ⟨hi.nodup, hi.field, fun h hh => ?_, fun t ht => ?_, hi.marks.congr fun b hb => ?_,
    fun q hq => ?_, fun i hw => ?_, ?_, hi.tickOk⟩
  · simpa [upd_apply, names, loc_high hp] using hi.atHead h hh
  · simpa [upd_apply, names, loc_high hp] using hi.atTail t ht
  · have hb' := List.mem_of_mem_tail hb
    exact rl b (hi.field b hb') fun e => hn (e ▸ hb')
  · by_cases e : q = p
    · subst e; simp [upd_apply, Game.at, content, hn]
    · have := hi.shows q hq; rw [rl q hq e]
      by_cases hq' : q ∈ g.snake
      · simpa [Game.at, hq'] using this
      · simpa [Game.at, hq', e, show q ≠ g.food from fun e' => hq' (e' ▸ hf)] using this
  · simpa [upd_apply, wall_ne hw hp] using hi.walls i hw
  · simpa [upd_apply, names, loc_high hp] using hi.words

/-! ## The per-frame invariant -/

/-- Frame-start invariant for active play: `Inv` holds, the snake has at least two cells, and food
sits on a free field cell. In a won game, `won` is nonzero and every field cell shows the snake. -/
def Holds (m : Addr → Word) : Game → Prop
  | .play g => Inv m g ∧ 2 ≤ g.snake.length ∧ (Game.play g).FoodOk board
  | .won => m won ≠ 0#16 ∧ Pic m .won

/-- All field cells in row-major order: `(i % cols, i / cols)` for each index `i`. -/
def cells : List Cell :=
  (List.range (board.cols * board.rows)).map fun i => (i % board.cols, i / board.cols)

/-- `cells` contains exactly the field cells: `(x, y)` comes from index `i = 20 * y + x`. -/
theorem mem_cells : p ∈ cells ↔ InField p := by
  obtain ⟨x, y⟩ := p
  simp only [cells, InField, board, List.mem_map, List.mem_range, Prod.mk.injEq]
  exact ⟨fun ⟨i, hi, h1, h2⟩ => by omega, fun h => ⟨20 * y + x, by omega, by omega, by omega⟩⟩

/-- Each cell occurs once in `cells`, because `(i % cols, i / cols)` determines `i`. -/
theorem cells_nodup : cells.Nodup :=
  List.nodup_range.map _ fun a b h e => h (by simp only [board, Prod.mk.injEq] at e; omega)

/-- Extract the food cell from `m`: the first field cell holding 6. The proof uses these cells as
the food sequence for the specification statement. -/
def foodOf (m : Addr → Word) : Cell := (cells.find? fun p => m (loc p) == 6#16).getD (0, 0)

/-- A button bit of the input word: `k &&& n` is 0 if bit `i` of `k` is 0, for `n = 2 ^ i`. -/
theorem key_bit (k : Word) (i n : Nat) (h : BitVec.ofNat 16 n = .twoPow 16 i ∧ BitVec.twoPow 16 i ≠ 0#16) :
    (k &&& BitVec.ofNat 16 n = 0#16) = (k.getLsbD i = false) := by
  rw [h.1, BitVec.and_twoPow]; cases k.getLsbD i <;> simp [h.2]

/-- `run_code` executes the body of a procedure symbolically with `simp`. The lemmas unfold the
body, evaluate its expressions, read the memory through each write, and use the frame properties
of the procedures before `place_food`. The hypotheses in the context give the words of the state. -/
macro "run_code" : tactic => `(tactic| simp [body, prog, Stmt.exec.eq_1, Stmt.exec.eq_2,
  Stmt.exec.eq_3, Stmt.exec.eq_4, Stmt.exec.eq_5, Stmt.exec.eq_6, Stmt.exec.eq_8, exec_rep_lit,
  Nat.repeat, Expr.eval, Isa.AluOp.eval, upd_apply, names, Fn.placeFood, Fn.start, Fn.move, helper_mem, helperA, grid,
  helper_game, loc_game, gridA_game, next_res, game_ne, ga_wall, gridA_idx, land511, loc_inj,
  loc_high, wall_ne, gridA_high, gridA_inj, ofNat_succ, wall_code, BitVec.add_sub_cancel, *])

/-! ## The procedure `free_cell` -/

/-- Loop invariant for the scan in `free_cell` after `j` steps from cell index `c1`. `c` stays
a valid cell index, and the game words do not change. Either the grid word at `c` is 0, or `c`
is `(c1 + j) % 512` and all `j` prior words are not 0. -/
def ScanInv (m : Addr → Word) (c1 j : Nat) (st : St) : Prop :=
  (st.mem 557#10).toNat < 512 ∧ (∀ a, GameA a → st.mem a = m a) ∧
    (m (gridA (st.mem 557#10).toNat) = 0#16 ∨
      ((st.mem 557#10).toNat = (c1 + j) % 512 ∧ ∀ i < j, m (gridA ((c1 + i) % 512)) ≠ 0#16))

/-- `free_cell` returns a cell index below 512 in result word 556. If any grid word is 0, the
grid word at the returned index is 0.

The draws keep `c` below 512 because `c` is `random & 511`. The scan steps from the last draw
`c1` and stops at a 0 word (`ScanInv`). Its 512 steps cover every word. -/
theorem free_cell_ok (s : St) :
    ((env[12]?.getD id s).mem 556#10).toNat < 512 ∧
      ((∃ i < 512, s.mem (gridA i) = 0#16) →
        s.mem (gridA ((env[12]?.getD id s).mem 556#10).toNat) = 0#16) := by
  have e := congrFun (call_eq 12 (by decide)) s
  simp only [List.getD_eq_getElem?_getD] at e; rw [e]
  run_code
  -- Random draws: `c` stays below 512, and the game words do not change.
  generalize hr1 : Stmt.exec _ (Stmt.rep (Expr.lit 64#15) _) _ = s1
  have h1 : (s1.mem 557#10).toNat < 512 ∧ ∀ a, GameA a → s1.mem a = s.mem a := by
    rw [← hr1]
    refine rep_inv _ _ _ (fun _ st => (st.mem 557#10).toNat < 512 ∧ ∀ a, GameA a → st.mem a = s.mem a)
      _ (fun j _ st ⟨hc, hg⟩ => ?_) ⟨by simp [upd_apply, land511]; omega, fun a ha => by run_code⟩
    have hg' := hg _ (gridA_game hc)
    by_cases hz : s.mem (gridA (st.mem 557#10).toNat) = 0#16
    · exact ⟨by run_code, fun a ha => by run_code⟩
    · exact ⟨by run_code; omega, fun a ha => by run_code⟩
  obtain ⟨hc1, hg1⟩ := h1
  rw [hg1 _ (gridA_game hc1)]
  by_cases hz : s.mem (gridA (s1.mem 557#10).toNat) = 0#16
  · rw [ite_eq_left hz]; exact ⟨hc1, fun _ _ _ => hz⟩
  rw [ite_eq_right hz]
  -- The scan.
  generalize hr2 : Stmt.exec _ (Stmt.rep (Expr.lit 512#15) _) _ = s2
  have h2 : ScanInv s.mem (s1.mem 557#10).toNat 512 s2 := by
    rw [← hr2]
    refine rep_inv _ _ _ (ScanInv s.mem (s1.mem 557#10).toNat) _
      (fun j hj st ⟨hc, hg, hp⟩ => ?_)
      ⟨by run_code, fun a ha => by run_code, .inr ⟨by run_code; omega, by simp⟩⟩
    replace hj : j < 512 := by simpa [Expr.eval] using hj
    have hg' := hg _ (gridA_game hc)
    by_cases hz' : s.mem (gridA (st.mem 557#10).toNat) = 0#16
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

/-- The snake fills the field exactly when it has `cols * rows` cells. Its cells are distinct
field cells, and `cells` lists every field cell once. -/
theorem Inv.full (hi : Inv m g) :
    g.snake.length = board.cols * board.rows ↔ ∀ p, InField p → p ∈ g.snake := by
  have hsub : g.snake ⊆ cells := fun p hp => mem_cells.2 (hi.field p hp)
  have hlen : cells.length = 20 * 15 := by simp [cells, board]
  rw [show board.cols * board.rows = cells.length by rw [hlen]; rfl]
  refine ⟨fun h p hp => Classical.byContradiction fun hn => ?_, fun h => Nat.le_antisymm
    (hi.nodup.length_le_of_subset hsub) (cells_nodup.length_le_of_subset fun p hp => h p (mem_cells.1 hp))⟩
  -- If `p` is not in the snake, the snake is a subset of `cells.erase p`, so it is too short.
  have := hi.nodup.length_le_of_subset fun q hq =>
    (List.mem_erase_of_ne fun (e : q = p) => hn (e ▸ hq)).2 (hsub hq)
  rw [List.length_erase_of_mem (mem_cells.2 hp)] at this; omega

/-- When RAM `m` holds an active game `g`, `foodOf m` equals `g.food`. Because the grid shows the
game, `g.food` is the only field cell holding 6. -/
theorem Inv.food_eq (hi : Inv m g) (hf : (Game.play g).FoodOk board) : foodOf m = g.food := by
  obtain ⟨hx, hy, hs⟩ := hf
  have h6 : ∀ q, InField q → (m (loc q) = 6#16 ↔ q = g.food) := fun q hq => by
    have := hi.shows q hq
    by_cases e : q = g.food <;> by_cases hq' : q ∈ g.snake <;> simp_all [Game.at, content_eq]
  unfold foodOf
  cases e : cells.find? fun q => m (loc q) == 6#16 with
  | none => simpa [h6 _ ⟨hx, hy⟩] using List.find?_eq_none.1 e g.food (mem_cells.2 ⟨hx, hy⟩)
  | some q => simpa [h6 q (mem_cells.1 (List.mem_of_find?_eq_some e))] using List.find?_some e

/-- `place_food` follows the spec for every memory `M` that agrees with post-`place_food` memory
on the game words. The snake ate the food, so the food now lies inside the snake. If the snake
fills the field, the game is won. Otherwise, `place_food` places new food on a free cell and
`foodOf` finds it.

`free_cell_ok` yields a cell index `r`. If the snake fills the field, no grid word is 0
(`Inv.full`), so the word at `r` is not 0 and `won` becomes 1. Otherwise, a free cell holds 0,
so the word at `r` is 0. Cell `r` is then a free field cell outside the snake, and it receives
the food (`Inv.place`). -/
theorem place_food_ok (s : St) (g : Play) (hi : Inv s.mem g) (hlen : 2 ≤ g.snake.length)
    (hf : g.food ∈ g.snake) (M : Addr → Word)
    (hM : ∀ a, GameA a → M a = (env.getD Fn.placeFood id s).mem a) :
    Holds M (if g.snake.length = board.cols * board.rows then .won
      else .play { g with food := foodOf M }) := by
  obtain ⟨hr, hfree⟩ := free_cell_ok s
  generalize hr0 : ((env[12]?.getD id s).mem 556#10).toNat = r at hr hfree
  -- A cell index that is not a wall is a field cell.
  have hfield : ¬ wall r → InField (r % 32, r / 32) ∧ gridA r = loc (r % 32, r / 32) := fun hw => by
    simp only [wall, board] at hw
    exact ⟨by simp only [InField, board]; omega,
      by show gridA r = gridA (32 * (r / 32) + r % 32); rw [Nat.div_add_mod]⟩
  by_cases hfull : g.snake.length = board.cols * board.rows
  · -- The snake fills the field: no grid word is 0, and `won` becomes 1.
    rw [ite_eq_left hfull]
    have hall := hi.full.1 hfull
    have hnz : s.mem (gridA r) ≠ 0#16 := by
      by_cases hw : wall r
      · rw [hi.walls r hw]; decide
      · obtain ⟨hp, he⟩ := hfield hw
        have := hi.shows _ hp; simp only [Game.at, hall _ hp, ite_true, content_eq] at this
        rw [he]; simp_all
    have key : ∀ a, GameA a → M a = upd s.mem won 1#16 a := by
      intro a ha; rw [hM a ha, call_eq Fn.placeFood (by decide)]; clear hM hfree hall hfield hi hf
      run_code
    refine ⟨by rw [key won (by decide)]; simp [upd_apply], fun p hp => ?_⟩
    rw [key _ (loc_game hp)]
    simpa [upd_apply, names, loc_high hp, Game.at, hall p hp] using hi.shows p hp
  · -- A field cell is free, so the word at `r` is 0, and `r` gets the food.
    rw [ite_eq_right hfull]
    obtain ⟨p, hp, hn⟩ : ∃ p, InField p ∧ p ∉ g.snake := by simpa using mt hi.full.2 hfull
    have hz : s.mem (gridA r) = 0#16 := hfree ⟨_, hp.lt, by
      have := hi.shows p hp
      simp_all [Game.at, content_eq, show p ≠ g.food from fun e => hn (e ▸ hf)]; exact this⟩
    have hw : ¬ wall r := fun hw => absurd (hi.walls r hw ▸ hz) (by decide)
    obtain ⟨hq, he⟩ := hfield hw
    have hz' : s.mem (loc (r % 32, r / 32)) = 0#16 := he ▸ hz
    have hqn : (r % 32, r / 32) ∉ g.snake := fun h => by
      have := hi.shows _ hq; simp [Game.at, h, content_eq, hz'] at this
    have key : ∀ a, GameA a → M a = upd s.mem (loc (r % 32, r / 32)) 6#16 a := by
      intro a ha; rw [hM a ha, call_eq Fn.placeFood (by decide)]
      clear hM hfree hfield hi hf hn hp
      run_code
    have hi' := (hi.place hf hq hqn).congr key
    have hfo : (Game.play { g with food := (r % 32, r / 32) }).FoodOk board := ⟨hq.1, hq.2, hqn⟩
    rw [hi'.food_eq hfo]
    exact ⟨hi', hlen, hfo⟩

/-! ## The procedure `start` -/

/-- Loop invariant for the grid-filling loop in `start` after `j` iterations. -/
def FillInv (m : Addr → Word) (j : Nat) (st : St) : Prop :=
  st.mem 564#10 = .ofNat 16 j ∧ st.mem won = m won ∧
    ∀ i < j, st.mem (gridA i) = if wall i then 5#16 else 0#16

/-- Loop invariant for the snake-drawing loop in `start` after `j` iterations. Cell indices 225
through `224 + j` hold the mark `RIGHT + 1`, and all other game words stay unchanged. -/
def DrawInv (m : Addr → Word) (j : Nat) (st : St) : Prop :=
  st.mem 565#10 = .ofNat 16 j ∧ st.mem won = m won ∧
    ∀ i < 512, st.mem (gridA i) = if 225 ≤ i ∧ i < 225 + j then 2#16 else m (gridA i)

/-- The grid words after `start`, before `place_food`: 7 for the head, the mark `RIGHT + 1` for the
body, and 5 for the walls. -/
def startGrid (i : Nat) : Word :=
  if i = 227 then 7#16 else if 225 ≤ i ∧ i < 228 then 2#16 else if wall i then 5#16 else 0#16

/-- `start` initializes the spec game for every memory `M` that agrees with post-`start` memory
on the game words. The 512-iteration loop fills the grid with walls and free cells (`FillInv`),
and the 3-iteration loop draws the body (`DrawInv`). Next, the head receives 7 and the game
words receive the `Spec.start` values. The grid then matches the initial game with the food on
the head, which `decide` proves for all 300 cells. Finally, `place_food_ok` places the food. -/
theorem start_ok (s : St) (hw0 : s.mem won = 0#16) (M : Addr → Word)
    (hM : ∀ a, GameA a → M a = (env.getD Fn.start id s).mem a) :
    Holds M (.play (start board (foodOf M))) := by
  obtain ⟨Y, hY, hYw, e⟩ : ∃ Y : St, (∀ i < 512, Y.mem (gridA i) = startGrid i) ∧
      (Y.mem head = 227#16 ∧ Y.mem tail = 225#16 ∧ Y.mem dir = 1#16 ∧ Y.mem turn = 1#16 ∧
        Y.mem tick = 15#16 ∧ Y.mem won = 0#16) ∧
      (env.getD Fn.start id s).mem = (env.getD Fn.placeFood id Y).mem := by
    rw [call_eq Fn.start (by decide)]
    simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero, Stmt.exec.eq_5]
    -- The loop that fills the grid.
    generalize hr1 : Stmt.exec _ (Stmt.rep (Expr.lit 512#15) _) _ = s1
    have h1 : FillInv s.mem 512 s1 := by
      rw [← hr1]
      refine rep_inv _ _ _ (FillInv s.mem) _ (fun j hj st ⟨hc, hw, hg⟩ => ?_)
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
    generalize hr2 : Stmt.exec _ (Stmt.rep (Expr.lit 3#15) _) _ = s2
    have h2 : DrawInv s1.mem 3 s2 := by
      rw [← hr2]
      refine rep_inv _ _ _ (DrawInv s1.mem) _ (fun j hj st ⟨hc, hw, hg⟩ => ?_)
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
    have h252 : ∀ i < 512, (gridA i = 252#10) = (i = 227) := fun i hi => by
      rw [show (252#10 : Addr) = gridA 227 from rfl, gridA_inj hi (by omega)]
    run_code
    refine ⟨_, fun i hi => ?_, by run_code, rfl⟩
    have := hg2 i hi; have := hg1 i hi; unfold startGrid; run_code
  -- The grid in `Y` holds the starting game with the food on the head, before `place_food`.
  have hs : ∀ x < 20, ∀ y < 15,
      content (startGrid (32 * y + x)) = (Game.play (start board (3, 7))).at (x, y) := by
    set_option maxRecDepth 4000 in decide
  have hw : ∀ i < 512, wall i → startGrid i = 5#16 := by set_option maxRecDepth 4000 in decide
  have i0 : Inv Y.mem (start board (3, 7)) := by
    refine ⟨by decide, by decide, fun h hh => ?_, fun t ht => ?_,
      ⟨⟨.right, rfl, (hY 226 (by decide)).trans (by decide)⟩,
        ⟨.right, rfl, (hY 225 (by decide)).trans (by decide)⟩, trivial⟩,
      fun p hp => ?_, fun i h => (hY i h.1).trans (hw i h.1 h), hYw.2.2, by decide⟩
    · cases hh; exact hYw.1
    · cases ht; exact hYw.2.1
    · obtain ⟨x, y⟩ := p; exact (congrArg content (hY _ hp.lt)).trans (hs x hp.1 y hp.2)
  have := place_food_ok Y _ i0 (by decide) (by decide) M fun a ha => (hM a ha).trans (congrFun e a)
  simpa [start, board] using this

/-! ## The procedure `move` -/

/-- `move` follows `Spec.move` for every memory `M` that agrees with post-`move` memory on the
game words. If the invariant holds before `move`, it holds for `M` and the spec game using the
food cell from `M`.

The proof follows the cases in the spec. In each case, `run_code` executes the body of `move`
symbolically and produces the resulting game words.

* Wall or body collision: the tail steps and `start` runs (`start_ok`). The next cell holds
  neither 0 nor 6, and the tail step does not change it.
* Food cell: the head steps (`Inv.head_step`), then `place_food` runs (`place_food_ok`).
* Free cell or the vacated tail cell: the tail steps (`Inv.tail_step`), then the head steps.
  Because the tail steps first, the tail cell is free. -/
theorem move_ok (s : St) (g : Play) (hg : Holds s.mem (.play g)) (M : Addr → Word)
    (hM : ∀ a, GameA a → M a = (env.getD Fn.move id s).mem a) :
    Holds M (move board g (foodOf M)) := by
  obtain ⟨hi, hlen, hfx, hfy, hfs⟩ := hg
  obtain ⟨-, hturn, -, hwon⟩ := hi.words
  -- Split the snake to expose the tail `t`, the cell `a` before it, and the head `h`.
  obtain ⟨l, a, t, hlt⟩ : ∃ l a t, g.snake = l ++ [a, t] := by
    rcases List.eq_nil_or_concat g.snake with e | ⟨l1, t, e⟩
    · simp [e] at hlen
    · rcases List.eq_nil_or_concat l1 with e1 | ⟨l, a, e1⟩
      · simp [e, e1] at hlen
      · exact ⟨l, a, t, by simp [e, e1]⟩
  obtain ⟨h, r, hr⟩ := List.exists_cons_of_length_pos (by simp : 0 < (l ++ [a]).length)
  have hs : g.snake = h :: (r ++ [t]) := by rw [hlt, show l ++ [a, t] = (l ++ [a]) ++ [t] by simp, hr]; rfl
  have hH := hi.atHead h (by simp [hs])
  have hh : InField h := hi.field h (by simp [hs])
  have hT := hi.atTail t (by simp [hlt])
  have ht : InField t := hi.field t (by simp [hlt])
  obtain ⟨dt, hdt, hmt⟩ := Marks.last (hlt ▸ hi.marks)
  have hwt : stepW (idx t) dt.code = idx a := by have := next_code t ht dt; rw [hdt] at this; exact this.1
  have hne : t ∉ l ++ [a] := fun h' => by
    have hnd := hi.nodup; rw [hlt, show l ++ [a, t] = (l ++ [a]) ++ [t] by simp] at hnd
    exact (List.nodup_append.1 hnd).2.2 t h' t (by simp) rfl
  -- Crash case: the next cell holds neither 0 nor 6, so the tail steps and `start` runs.
  have crash : s.mem (gridA (stepW (idx h) g.turn.code).toNat) ≠ 0#16 →
      s.mem (gridA (stepW (idx h) g.turn.code).toNat) ≠ 6#16 →
      gridA (stepW (idx h) g.turn.code).toNat ≠ loc t → Holds M (.play (start board (foodOf M))) := by
    intro h0 h6 hnt
    have := stepW_lt (idx h) g.turn.code
    obtain ⟨X, hX, e⟩ : ∃ X : St, X.mem won = 0#16 ∧
        (env.getD Fn.move id s).mem = (env.getD Fn.start id X).mem := by
      rw [call_eq Fn.move (by decide)]
      run_code
      exact ⟨_, by run_code, rfl⟩
    exact start_ok X hX M fun a ha => (hM a ha).trans (congrFun e a)
  -- The invariant after the write `dir = turn`.
  have i1 : Inv (upd s.mem dir g.turn.code) { g with dir := g.turn } :=
    hi.change (fun b _ hb => by simp only [upd_apply]; rw [ite_eq_right]; rintro rfl; revert hb; decide)
      ⟨by simp [upd_apply], by simpa [upd_apply, names] using hturn,
        by simpa [upd_apply, names] using hi.words.2.2.1⟩ hi.tickOk
  have hw := next_code h hh g.turn
  simp only [Spec.move, hs, List.head?_cons, Option.bind_some]
  cases hn : next board h g.turn with
  | none =>
    -- The head goes into a wall.
    simp only [hn] at hw ⊢
    exact crash (by rw [hi.walls _ hw]; decide) (by rw [hi.walls _ hw]; decide) (of_eq_false (wall_ne hw ht))
  | some n =>
    simp only [hn] at hw ⊢
    have hnf : InField n := hw.2
    have hc := hi.shows n hnf
    simp only [hw.1, gridA_idx] at crash
    by_cases hf : n = g.food
    · -- The head goes into the food: the head step, then `place_food` runs.
      rw [ite_eq_left hf]
      have hns : n ∉ g.snake := hf ▸ hfs
      have h6 : s.mem (loc n) = 6#16 := by simpa [Game.at, hns, ← hf, content_eq] using hc
      obtain ⟨Y, hY, e⟩ : ∃ Y : St, (∀ b, GameA b → Y.mem b =
          upd (upd (upd (upd s.mem dir g.turn.code) (loc h) (g.turn.code + 1#16)) head (idx n))
            (loc n) 7#16 b) ∧ (env.getD Fn.move id s).mem = (env.getD Fn.placeFood id Y).mem := by
        rw [call_eq Fn.move (by decide)]; clear hM hf crash hc
        run_code
        exact ⟨_, fun b hb => by run_code, rfl⟩
      have i2 := (Inv.head_step (g := { g with dir := g.turn }) i1 hs hn hns).congr hY
      have := place_food_ok Y _ i2 (by simp [hs]) (by simp [hf]) M
        fun a ha => (hM a ha).trans (congrFun e a)
      simpa [hs] using this
    rw [ite_eq_right hf]
    have hdl : (h :: (r ++ [t])).dropLast = l ++ [a] := by rw [hr, ← List.cons_append, List.dropLast_concat]
    by_cases hb : n ∈ (h :: (r ++ [t])).dropLast
    · -- The head goes into the body.
      rw [ite_eq_left hb]
      simp [Game.at, hs ▸ (List.dropLast_sublist _).subset hb, content_eq] at hc
      exact crash hc.1 hc.2 fun e => hne ((loc_inj hnf ht).1 e ▸ hdl ▸ hb)
    · -- The head goes into a free cell, or into the cell that the tail leaves: the tail step,
      -- then the head step.
      rw [ite_eq_right hb]
      have hna : n ∉ l ++ [a] := hdl ▸ hb
      have h0 : n ≠ t → s.mem (loc n) = 0#16 := fun hnt => by
        have : n ∉ g.snake := by
          rw [hlt, show l ++ [a, t] = (l ++ [a]) ++ [t] by simp, List.mem_append]; simp [hna, hnt]
        simpa [Game.at, this, hf, content_eq] using hc
      have key : ∀ b, GameA b → M b = upd (upd (upd (upd (upd (upd s.mem dir g.turn.code)
          (loc t) 0#16) tail (idx a)) (loc h) (g.turn.code + 1#16)) head (idx n)) (loc n) 7#16 b := by
        intro b hb'
        rw [hM b hb', call_eq Fn.move (by decide)]; clear hM hf hb crash hc
        by_cases hnt : n = t
        · subst hnt; clear h0
          have : (dt.code + 1#16 = 6#16) = False := by cases dt <;> decide
          run_code
        · replace h0 := h0 hnt
          run_code
      have hft : g.food ≠ t := fun e => hfs (e ▸ by simp [hlt])
      have i2 := Inv.tail_step (g := { g with dir := g.turn }) i1 hlt hft
      have i3 := (Inv.head_step i2 hr hn hna).congr key
      refine ⟨by simpa [hdl] using i3, by simp, hfx, hfy, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun e => hf e.symm, fun e => hfs (hs ▸ (List.dropLast_sublist _).subset e)⟩

/-! ## The procedures `setup` and `loop` -/

/-- A conditional write equals writing a conditional value. In this form, the four button tests
in `loop` yield one value of `turn`, not four nested `if`s on the state. -/
theorem exec_cond_set (env : List (St → St)) (c e : Expr) (a : Addr) (s : St) :
    (Stmt.ite c (.seq (.set a e) .skip) .skip).exec env s =
      { s with mem := upd s.mem a (if c.eval s.mem ≠ 0 then e.eval s.mem else s.mem a) } := by
  simp only [Stmt.exec]; split
  · rfl
  · rw [show upd s.mem a (s.mem a) = s.mem from funext fun b => by simp only [upd_apply]; split <;> simp_all]

/-- `loop` follows `Spec.frame`, and a won game stays won. The input word `key` sits at
address 571.

`X` is the state after the button tests and `step_random`: `turn` equals `steer`, and all other
game words stay unchanged. When the tick ends, `move` runs on `X` with `tick` at 15
(`move_ok`), and `wait` preserves the game words. Otherwise, only `tick` decreases. In a won
game, `won` is not 0, so `move` does not run. -/
theorem loop_ok (s : St) (G : Game) (key : Word) (hg : Holds s.mem G) :
    Holds (env.getD 17 id { s with mem := upd s.mem 571#10 key }).mem
      (match (generalizing := false) G with
       | .play g => frame board g key (foodOf (env.getD 17 id { s with mem := upd s.mem 571#10 key }).mem)
       | .won => .won) := by
  rw [call_eq 17 (by decide)]
  simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero, Stmt.exec.eq_5, exec_cond_set]
  -- `X` is the state after the button tests and `step_random`, and `R` is the state after `wait`.
  generalize hX : Stmt.exec _ (Stmt.call 11) _ = X
  generalize hR : Stmt.exec _ (Stmt.call 4) _ = R
  have hX1 : ∀ a, GameA a → a ≠ turn → X.mem a = s.mem a := fun a ha h => by rw [← hX]; run_code
  have hXk := hX1 tick (by decide) (by decide); have hXw := hX1 won (by decide) (by decide)
  cases G with
  | won =>
    -- `won` is not 0, so `move` does not run and only `turn` and `tick` change.
    obtain ⟨hw, hgrid⟩ := hg
    refine ⟨?_, fun p hp => ?_⟩ <;> rw [← hR] <;> by_cases ht : s.mem 541#10 - 1#16 = 0#16
    all_goals try have hXp := hX1 _ (loc_game hp) (of_eq_false (loc_high hp (by decide)).1)
    all_goals try have hgp := hgrid p hp
    all_goals run_code
  | play g =>
    obtain ⟨hi, hlen, hf⟩ := hg
    obtain ⟨hd, htu, hk, hw0⟩ := hi.words
    obtain ⟨ht1, ht2⟩ := hi.tickOk
    -- The four button tests give `steer`: a case split on the direction and on the four bits.
    have hXt : X.mem turn = (steer g key).code := by
      rw [← hX]; run_code
      simp only [key_bit key 2 4 (by decide), key_bit key 3 8 (by decide), key_bit key 4 16 (by decide),
        key_bit key 5 32 (by decide), steer, List.foldl, Dir.bit]
      by_cases b2 : key[2] <;> by_cases b3 : key[3] <;> by_cases b4 : key[4] <;>
        by_cases b5 : key[5] <;> rcases g.dir with _ | _ | _ | _ <;> simp [b2, b3, b4, b5, Dir.code, Dir.back]
    have hXo : ∀ a, GameA a → a.toNat < 539 ∨ a = won → a ≠ tick ∧ X.mem a = s.mem a := fun a ha h =>
      ⟨by rintro rfl; revert h; decide, hX1 a ha (by rintro rfl; revert h; decide)⟩
    have hXd : X.mem dir = g.dir.code := (hX1 _ (by decide) (by decide)).trans hd
    simp only [frame]
    by_cases h1 : g.tick = 1
    · -- The tick expires, so `move` runs on the state with `tick` equal to 15.
      simp only [h1, ite_true]
      rw [h1] at hk
      have hS : Inv (upd (upd X.mem tick 0#16) tick 15#16)
          { g with turn := steer g key, tick := board.speed } :=
        hi.change (fun a ha h => by have := hXo a ha h; run_code)
          ⟨by run_code, by run_code, by simp [upd_apply, board]⟩ ⟨by decide, by decide⟩
      exact move_ok ⟨upd (upd X.mem tick 0#16) tick 15#16, X.out⟩ _ ⟨hS, hlen, hf⟩ R.mem
        fun a ha => by rw [← hR]; run_code
    · -- The tick decreases by one.
      simp only [h1, ite_false]
      have hsub : BitVec.ofNat 16 g.tick - 1#16 = BitVec.ofNat 16 (g.tick - 1) := by
        apply BitVec.eq_of_toNat_eq; simp [board] at ht2 ⊢; omega
      have hnz : BitVec.ofNat 16 (g.tick - 1) ≠ 0#16 := by
        intro h; have := congrArg BitVec.toNat h; simp [board] at this ht2; omega
      refine ⟨hi.change (fun a ha h => by have := hXo a ha h; rw [← hR]; run_code)
        ⟨by rw [← hR]; run_code, by rw [← hR]; run_code, by rw [← hR]; run_code⟩ ⟨by omega, by omega⟩,
        hlen, hf⟩

/-! ## The claim -/

/-- `setup` starts the game: `init` preserves the game words, so `won` is 0 when `start` runs. -/
theorem setup_ok (keys : Nat → Word) :
    Holds (prog.state keys 0).mem (.play (start board (foodOf (prog.state keys 0).mem))) := by
  obtain ⟨X, hX, e⟩ : ∃ X : St, X.mem won = 0#16 ∧ prog.state keys 0 = env.getD Fn.start id X := by
    show ∃ X : St, _ ∧ (Stmt.seq .skip (.call 16)).exec env ⟨fun _ => 0, []⟩ = _
    rw [Stmt.exec.eq_5, Stmt.exec.eq_1, Stmt.exec.eq_8, call_eq 16 (by decide)]
    run_code
    exact ⟨_, by run_code, rfl⟩
  exact start_ok X hX _ fun a _ => by rw [e]

/-- `Holds` implies both parts of the claim: food sits on a free field cell, and the grid displays
the game. `Pic` is `Shows` phrased with address `loc p`. -/
theorem Holds.claim {G : Game} (h : Holds m G) : G.FoodOk board ∧ Shows board grid m G := by
  have pic : Pic m G → Shows board grid m G := fun hp x hx y hy => by
    simpa [loc, gridA, Nat.add_assoc] using hp (x, y) ⟨hx, hy⟩
  cases G with
  | play g => exact ⟨h.2.2, pic h.1.shows⟩
  | won => exact ⟨trivial, pic h.2⟩

/-- The game on `board` follows the specification. Frame `k` takes its food cell from the grid at
frame `k`. The proof uses induction on frames: `setup_ok` establishes `Holds` at frame 0, and
`loop_ok` steps from frame `k` to frame `k + 1`. -/
theorem follows : Claim := by
  intro keys
  refine ⟨fun k => foodOf (prog.state keys k).mem, fun k => Holds.claim ?_⟩
  induction k with
  | zero => exact setup_ok keys
  | succ k ih => exact loop_ok _ _ (keys k) ih

end Snake.Correct
