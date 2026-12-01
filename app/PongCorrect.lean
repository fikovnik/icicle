import Lean
import Pong

/-! # Pong follows its rules

This file proves that the game of `Pong.lean` follows the rules of `PongSpec.lean` on `board`. The
statement observes the RAM: at the start of each frame, the words of the game show the game of the
spec. The screen is not in the statement.

The proof is about a literal term of the core language. The kernel cannot reduce `Lang.parse`,
because it is `partial`. Thus an elaborator evaluates `Pong.core board` and returns the result as
a term, and a `#guard` compares the term with the program. This puts the front end in the trusted
base: the parser and `Lang.lower` have no proof.

Proof idea: the game has no grid, only ten words. The invariant `Inv` says that the ten words hold
the values of the spec game. Each procedure of the game corresponds to one function of the spec:
`paddle` to `Spec.paddle`, `move_y` to `Spec.moveY`, and `move_x` to `Spec.moveX`. The lemma of a
procedure splits into the cases of its spec function. In each case, the tactic `run_code`
symbolically executes the code and the spec, and compares the words.

The parts of the file:

* The statement: `Spec.Shows`, `Spec.Follows`, and `Claim`.
* The core lemmas: the meaning of a call (`env_get`), and the frame property of a procedure
  (`frame_procs`).
* The core term `prog`, and the names of its words and procedures.
* Calls, frames, and words: the rewrite rules of `run_code`.
* The invariant `Inv`, the per-frame invariant `Holds`, and the tactic `run_code`.
* The procedures: `paddle_res`, `move_y_ok`, `move_x_ok`, `loop_ok`, and `setup_ok`.
* The claim: `follows`.

The proofs use these tactics and term forms. The tutorial chapter `0-lean.md` does not teach them.

* `obtain ⟨a, b⟩ := h` destructures the hypothesis `h` and names its components.
* `refine e` is `exact e` with holes `?_`. Each hole becomes a goal.
* `simpa [..] using h` simplifies the goal and `h` with the same rules. Then `h` closes the goal.
* `simp_all` simplifies each hypothesis and the goal with all the other hypotheses.
* `by_cases h : P` makes two goals: one with `h : P`, and one with `h : ¬P`.
* `split` makes one goal for each branch of an `if` or a `match` in the goal. `try t` runs `t`, and
  it does nothing if `t` fails.
* `generalize h : e = x` replaces the term `e` with a new variable `x`. `h` records the equation.
* `unfold f` replaces `f` with its definition.
* `h₁.trans h₂` chains `a = b` and `b = c` into `a = c`.
* `rintro rfl` introduces an equation and substitutes the variable with its value.
* `induction k using Nat.strongRecOn` is strong induction: the step can use each smaller number.
* `simp (disch := t)` discharges the side conditions of conditional rewrite rules with the tactic
  `t`.
-/

/-! ## The statement -/

namespace Pong.Spec
open Isa (Word)

variable (c : Config)

/-- The RAM `m` shows the game `G`. The words of the game start at the address `a`: the column and
the row of the ball, the top rows of the left and the right paddle, the points of the left and the
right player, and the winner. The winner word is 0 in play, 1 for the left player, and 2 for the
right player. -/
def Shows (a : Nat) (m : CoreLang.Addr → Word) : Game → Prop
  | .play g => (List.range 7).map (fun i => m (.ofNat 10 (a + i))) =
      [g.x, g.y, g.leftTop, g.rightTop, g.leftScore, g.rightScore, 0].map (.ofNat 16)
  | .won s => m (.ofNat 10 (a + 6)) = if s = .left then 1 else 2

/-- The statement: for each input stream, at the start of each frame, the RAM shows the game of
the spec. -/
def Follows (P : CoreLang.Program) (a : Nat) : Prop :=
  ∀ keys : Nat → Word, ∀ k, Shows a (P.state keys k).mem (run c keys k)

end Pong.Spec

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
  induction ps generalizing acc with
  -- With no procedures left, `r` is `acc`.
  | nil => simp
  | cons p ps ih =>
    -- The induction hypothesis for `acc ++ [p.exec acc]`: the suffix `u` and the meanings `h2`.
    obtain ⟨⟨u, hu⟩, h2⟩ := ih (acc ++ [p.exec acc])
    simp only [List.foldl_cons, List.length_append, List.length_singleton] at hu h2 ⊢
    refine ⟨⟨[p.exec acc] ++ u, by simp [← hu]⟩, fun i hi => ?_⟩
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
  have := (foldl_env P.procs []).2 k h
  simp only [List.length_nil, Nat.zero_add] at this
  simp [Program.env, List.getD_eq_getElem?_getD, this]

/-- The loop invariant rule of `rep`: if iteration `j` takes a state with `I j` to a state with
`I (j + 1)`, then the `k` iterations of `rep` give `I k`. The proof is an induction on `k`. -/
theorem rep_inv (env : List (St → St)) (n : Expr) (b : Stmt) (I : Nat → St → Prop) (st : St)
    (h : ∀ j < (n.eval st.mem).toNat, ∀ s, I j s → I (j + 1) (b.exec env s)) (h0 : I 0 st) :
    I (n.eval st.mem).toNat ((Stmt.rep n b).exec env st) := by
  simp only [Stmt.exec]
  -- The induction needs a plain variable `k` in place of the count.
  generalize (n.eval st.mem).toNat = k at h ⊢
  induction k with
  | zero => exact h0
  | succ k ih => exact h k (by omega) _ (ih fun j hj => h j (by omega))

/-- The frame property of a statement: if it writes only addresses of `A`, and each meaning in
`env` changes no address outside `A`, then the statement changes no address outside `A`.

The proof is an induction on the statement. `set` writes an address of `A`. `seq` and `ite` use
the induction hypotheses of their two sub-statements. `rep` uses `rep_inv`. A call uses the
premise `he`. -/
theorem frame_exec (A : Addr → Bool) (env : List (St → St)) (s : Stmt) (ho : s.only A)
    (he : ∀ j, Frame A (env.getD j id)) : Frame A (s.exec env) := by
  induction s with
  | skip | out => intro st a _; rfl
  | set b e =>
    intro st a ha
    -- `s.only A` puts `b` in `A`, thus `a` is not `b`.
    have : a ≠ b := by rintro rfl; simp [Stmt.only, ha] at ho
    simp [Stmt.exec, upd, this]
  | store => simp [Stmt.only] at ho
  | seq a b iha ihb | ite _ a b iha ihb =>
    simp only [Stmt.only, Bool.and_eq_true] at ho
    -- `ite` has two branches, and `split` makes a goal for each. `seq` has no `if`, thus `split` is
    -- in a `try`. In each goal, the two parts keep the word at the address (`iha` and `ihb`).
    intro st x hx; simp only [Stmt.exec]; (try split) <;> simp only [ihb ho.2 _ x hx, iha ho.1 _ x hx]
  | rep n a ih =>
    intro st x hx
    -- The loop invariant: the word at `x` equals the word of `st`.
    exact rep_inv env n a (fun _ s => s.mem x = st.mem x) st
      (fun _ _ s hs => (ih ho s x hx).trans hs) rfl
  | call f => exact he f

/-- The frame property of the procedures `0` to `n - 1`, if each one passes `only A`. The proof is
a strong induction on the procedure index: `env_get` gives its body, and `frame_exec` needs the
frame property of each meaning in its environment. A procedure before it has the frame property
by induction, and a lookup past the prefix gives `id`. -/
theorem frame_procs (P : Program) (A : Addr → Bool) (n : Nat) (hn : n ≤ P.procs.length)
    (h : ∀ k (hk : k < n), (P.procs[k]'(by omega)).only A) :
    ∀ k < n, Frame A (P.env.getD k id) := by
  intro k hk
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [env_get P k (by omega)]
    refine frame_exec A _ _ (h k hk) fun j s a ha => ?_
    by_cases hj : j < k
    -- A procedure before `k`: the induction hypothesis gives its frame property.
    · simpa [List.getD_eq_getElem?_getD, hj] using ih j hj (by omega) s a ha
    -- `env.take k` has no meaning `j`, thus the call is `id`.
    · simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

end CoreLang

namespace Pong.Correct
open CoreLang Spec
open Isa (Word)

/-! ## The core term

`toExpr` needs a `ToExpr` instance for each type of the program. `pong_core%` runs the parser and
`Lang.lower` at elaboration time, and it returns the program as a literal term. The `#guard` runs
the front end again and compares the results. The definition adds no axiom. -/

deriving instance Lean.ToExpr for Isa.AluOp
deriving instance Lean.ToExpr for Port
deriving instance Lean.ToExpr for Expr
deriving instance Lean.ToExpr for Stmt
deriving instance Lean.ToExpr for Program

open Lean Elab Term in
/-- The literal term of `Pong.core board`. -/
elab "pong_core%" : term => do
  match Pong.core Pong.board with
  | .ok P => return toExpr P
  | .error e => throwError e

/-- The program of the game on `board`, in the core language. -/
def prog : Program := pong_core%

#guard (Pong.core Pong.board).toOption == some prog

/-- The meanings of the procedures. Under a separate name, `simp` does not unfold `prog` here. -/
def env : List (St → St) := prog.env

/-- The body of procedure `k`. -/
def body (k : Nat) : Stmt := prog.procs.getD k .skip

/-! ### The names

The addresses of the words of the game, and the indices of the procedures that the proofs use. The
`#guard` commands check each name against the scope of `Lang.lower`. -/

/-- The address of the first word of the game, `x`. -/
def base : Nat := 25

/-- The ten words of the game, in the order of their `var` declarations. -/
abbrev A.x : Addr := 25#10
abbrev A.y : Addr := 26#10
abbrev A.leftTop : Addr := 27#10
abbrev A.rightTop : Addr := 28#10
abbrev A.leftScore : Addr := 29#10
abbrev A.rightScore : Addr := 30#10
abbrev A.won : Addr := 31#10
abbrev A.right : Addr := 32#10
abbrev A.down : Addr := 33#10
abbrev A.tick : Addr := 34#10

abbrev Fn.paddle : Nat := 11
abbrev Fn.moveY : Nat := 12
abbrev Fn.moveX : Nat := 13
abbrev Fn.setup : Nat := 14
abbrev Fn.loop : Nat := 15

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

#guard [("x", A.x), ("y", A.y), ("left_top", A.leftTop), ("right_top", A.rightTop),
  ("left_score", A.leftScore), ("right_score", A.rightScore), ("won", A.won), ("right", A.right),
  ("down", A.down), ("tick", A.tick)].all fun (x, a) => addrOf x == some a.toNat
#guard addrOf "x" == some base
#guard [("paddle", Fn.paddle), ("move_y", Fn.moveY), ("move_x", Fn.moveX), ("setup", Fn.setup),
  ("loop", Fn.loop)].all fun (f, k) => (fnOf f).map (·.1) == some k
-- `paddle(t, up, dn, col, k)` has `t` at 42, `up` at 43, `dn` at 44, and the result at 47.
#guard (fnOf "paddle").map (fun (_, ps, r) => (ps.take 3, r)) == some ([42, 43, 44], 47)
-- `move_x(row)` has `row` at 49.
#guard (fnOf "move_x").map (·.2.1) == some [49]
-- `loop(key)` gets the input word at 52.
#guard prog.key == 52#10
#guard prog.procs.length == 16

/-- The claim: the game on `board` follows the spec. -/
def Claim : Prop := Follows board prog base

/-! ## Calls and frames

The meaning of a call, and the frame properties of the procedures up to `move_y`. The library,
`fill`, `draw`, and `paddle` do not write a word of the game. `move_y` does not write the local
variable `row` of `loop`. The small lemmas of this section are rewrite rules for `run_code`. -/

/-- The meaning of a call of procedure `k` is the execution of its body with the meanings of the
procedures before `k`. This is `env_get`. -/
theorem call_eq (k : Nat) (hk : k < 16) : env.getD k id = (body k).exec (env.take k) := by
  have h : k < prog.procs.length := by simpa [prog] using hk
  simpa [env, body, List.getD_eq_getElem?_getD, h] using env_get prog k h

/-- A call of procedure `j` in the body of procedure `k`, for `j < k`, is the meaning of `j`.
`loop_ok` needs it for the calls of `move_y` and `move_x`. -/
theorem exec_call {j k : Nat} (h : j < k) (s : St) :
    Stmt.exec (env.take k) (.call j) s = env.getD j id s := by
  simp [Stmt.exec, List.getD_eq_getElem?_getD, h]

/-- The words that the procedures before `paddle` can write: the words of the library below 25,
and the words of `fill` from 35 to 40. -/
def fillA (a : Addr) : Bool := a.toNat < 25 || 35 ≤ a.toNat && a.toNat < 41

/-- The procedures before `paddle` preserve each word outside `fillA`, for example the words of
`paddle`. `decide` checks the bodies of the 10 procedures, and `frame_procs` does the rest. The
form `env[k]?.getD id s` is the simp normal form. -/
theorem fill_mem (k : Nat) (hk : k < 10) (s : St) (a : Addr) (ha : fillA a = false) :
    (env[k]?.getD id s).mem a = s.mem a := by
  have : ∀ k < 10, Frame fillA (env.getD k id) := frame_procs prog fillA 10 (by decide) (by decide)
  simpa [List.getD_eq_getElem?_getD] using this k hk s a ha

/-- The words that the procedures before `move_y` can write: `fillA`, and the words of `draw` and
`paddle` from 41 to 47. -/
def helperA (a : Addr) : Bool := a.toNat < 25 || 35 ≤ a.toNat && a.toNat < 48

/-- The procedures before `move_y` preserve each word outside `helperA`, for example the words of
the game and `key`. The proof is the same as for `fill_mem`, with 12 procedures. -/
theorem helper_mem (k : Nat) (hk : k < 12) (s : St) (a : Addr) (ha : helperA a = false) :
    (env[k]?.getD id s).mem a = s.mem a := by
  have : ∀ k < 12, Frame helperA (env.getD k id) := frame_procs prog helperA 12 (by decide) (by decide)
  simpa [List.getD_eq_getElem?_getD] using this k hk s a ha

/-- `move_y` preserves each word from 48: `move_y` and the procedures before it write only words
below 48. `loop_ok` needs it for the local variable `row` of `loop` (54): it holds the row of the
ball across the call of `move_y`. The proof is the same as for `fill_mem`, with 13 procedures. -/
theorem move_y_mem (s : St) (a : Addr) (ha : 48 ≤ a.toNat) :
    (env.getD Fn.moveY id s).mem a = s.mem a := by
  have : ∀ k < 13, Frame (fun a => a.toNat < 48) (env.getD k id) :=
    frame_procs prog _ 13 (by decide) (by decide)
  exact this Fn.moveY (by decide) s a (by simpa using ha)

/-- A read of `upd`. -/
theorem upd_apply (m : Addr → Word) (a b : Addr) (v : Word) :
    upd m a v b = if b = a then v else m b := rfl

/-! ## Words

The code computes with 16-bit words, and the spec with natural numbers. The invariant stores the
number `n` of the spec as the word `.ofNat 16 n`. These rules rewrite the bitvector arithmetic of
the code to natural-number arithmetic. The numbers of the game are small, thus no value wraps
around. Example: with `y = 3`, the code condition `y + 1 == ROWS` is `.ofNat 16 3 + 1#16 = 29#16`.
`BitVec.ofNat_add_ofNat` (a lemma of core) rewrites it to `.ofNat 16 4 = .ofNat 16 29`, and
`ofNat_eq` rewrites that to `4 = 29`. -/

/-- The difference of two words is the word of the difference, if it does not go below 0. -/
theorem ofNat_sub {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 16 a - BitVec.ofNat 16 b = BitVec.ofNat 16 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp; omega

/-- Two words of numbers below 65536 are equal exactly when the numbers are equal. -/
theorem ofNat_eq {a b : Nat} (ha : a < 65536) (hb : b < 65536) :
    (BitVec.ofNat 16 a = BitVec.ofNat 16 b) = (a = b) := by
  apply propext; constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; rw [h]

/-- A comparison gives the word 1 or 0, and `&&` is `&&&` of two such words. This rule rewrites
`&&` to `∧`. `move_x_ok` needs it for the condition `left_top <= row && row < left_top + PAD`: the
hypotheses of a case give the condition as a whole, not each conjunct. -/
theorem flag_and (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1#16 else 0#16) &&& (if q then 1#16 else 0#16)) = if p ∧ q then 1#16 else 0#16 := by
  by_cases p <;> by_cases q <;> simp [*]

/-- A button bit of the input word: `k &&& n` is not 0 exactly when bit `i` of `k` is 1, for
`n = 2 ^ i`. The hypothesis has the form that `decide` proves. -/
theorem key_bit (k : Word) (i n : Nat) (h : BitVec.ofNat 16 n = .twoPow 16 i ∧ BitVec.twoPow 16 i ≠ 0#16) :
    (k &&& BitVec.ofNat 16 n != 0#16) = k.getLsbD i := by
  rw [h.1, BitVec.and_twoPow]; cases k.getLsbD i <;> simp [h.2]

/-- The four buttons of `loop`: BUT1 is 1, BUT2 is 2, UP is 4, and DOWN is 16. -/
theorem key_bits (k : Word) : (k &&& 1#16 != 0#16) = k.getLsbD 0 ∧ (k &&& 2#16 != 0#16) = k.getLsbD 1 ∧
    (k &&& 4#16 != 0#16) = k.getLsbD 2 ∧ (k &&& 16#16 != 0#16) = k.getLsbD 4 :=
  ⟨key_bit k 0 1 (by decide), key_bit k 1 2 (by decide), key_bit k 2 4 (by decide),
    key_bit k 4 16 (by decide)⟩

/-- The names of the words of the game, for `simp`. `simp` does not unfold an `abbrev` such as
`A.y`. Thus it cannot decide `A.y = 33#10`. `names` gives the literal addresses, and `simp` decides
`26#10 = 33#10` with its rules for literals. -/
theorem names : A.x = 25#10 ∧ A.y = 26#10 ∧ A.leftTop = 27#10 ∧ A.rightTop = 28#10 ∧
    A.leftScore = 29#10 ∧ A.rightScore = 30#10 ∧ A.won = 31#10 ∧ A.right = 32#10 ∧ A.down = 33#10 ∧
    A.tick = 34#10 := by decide

/-- The values of `board` that the rules use. With these rules, `simp` keeps the name `board` in a
term such as `paddle board u d t`, and `paddle_bound` can match it. -/
theorem board_vals : board.cols = 40 ∧ board.rows = 29 ∧ board.pad = 5 ∧ board.speed = 2 ∧
    board.win = 5 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## The invariant -/

/-- The ten words of the game. -/
def words (m : Addr → Word) : List Word :=
  [m A.x, m A.y, m A.leftTop, m A.rightTop, m A.leftScore, m A.rightScore, m A.won, m A.right,
    m A.down, m A.tick]

/-- The values of the ten words for the game `g` in play: `won` is 0, and a direction is 1 or 0. -/
def code (g : Play) : List Word :=
  [g.x, g.y, g.leftTop, g.rightTop, g.leftScore, g.rightScore, 0, g.right.toNat, g.down.toNat,
    g.tick].map (.ofNat 16)

/-- The bounds of a game in play. The ball is between the paddle columns, each paddle is in the
field, each score is below `win`, and `tick` is from 1 to `speed`. The word arithmetic needs them:
with these bounds, no value wraps around, and `x - 1` and `y - 1` do not go below 0. -/
def Bounds (g : Play) : Prop :=
  1 ≤ g.x ∧ g.x + 1 < board.cols ∧ g.y < board.rows ∧ g.leftTop + board.pad ≤ board.rows ∧
    g.rightTop + board.pad ≤ board.rows ∧ g.leftScore < board.win ∧ g.rightScore < board.win ∧
    1 ≤ g.tick ∧ g.tick ≤ board.speed

/-- The RAM `m` holds the game `g` in play: the ten words have the values of `g`, and `g`
satisfies `Bounds`. -/
def Inv (m : Addr → Word) (g : Play) : Prop := words m = code g ∧ Bounds g

/-- The invariant at the start of a frame. A won game has the winner in `won`. -/
def Holds (m : Addr → Word) : Game → Prop
  | .play g => Inv m g
  | .won s => m A.won = if s = .left then 1 else 2

/-- `Holds` depends only on the ten words. `loop_ok` uses it for the call of `wait` after `move_x`.
The proof is one step for each constructor of `Game`: `simp_all` rewrites the words of `m'` to the
words of `m`. -/
theorem Holds.congr {m m' : Addr → Word} {G : Game} (he : words m' = words m) (h : Holds m G) :
    Holds m' G := by
  cases G <;> simp_all [Holds, Inv, words]

/-- The invariant implies the claim: the first seven words are the words of `Shows`. -/
theorem Holds.shows {m : Addr → Word} {G : Game} (h : Holds m G) : Shows base m G := by
  cases G with
  | play g =>
    have hw := h.1; simp only [words, code, List.map, names, List.cons.injEq] at hw
    simp [Shows, base, List.range_succ, hw]
  | won w => exact h

/-- A paddle stays in the field: its top row stays at most 24, which is `rows - pad`. `loop_ok`
needs it for the bounds of the new game. The proof follows the three cases of `paddle`. -/
theorem paddle_bound {u d : Bool} {t : Nat} (h : t ≤ 24) : paddle board u d t ≤ 24 := by
  unfold paddle; simp only [board_vals]
  -- Each case gives `simp` the branch of `paddle` and `omega` the bound: one step for all cases.
  by_cases h1 : u = true ∧ t > 0 <;> by_cases h2 : d = true ∧ t + 5 < 29 <;> simp [h1, h2] <;> omega

/-- `run_code` symbolically executes the body of a procedure and the spec with `simp`, and it
closes the goal.

1. It unfolds `Inv` and `Holds` in each hypothesis and in the goal. Then each word of the game is a
   hypothesis such as `s.mem A.x = .ofNat 16 g.x`, and `Bounds` gives arithmetic facts.
2. It gets the body of the procedure from `prog`.
3. `simp` evaluates the body and the spec functions. It reads each word through the writes
   (`upd_apply`) and through the calls of the procedures before `move_y` (`fill_mem`,
   `helper_mem`). The rules of the section "Words" rewrite the code conditions to arithmetic
   conditions. `omega` decides each `if` condition from the hypotheses of the case
   (`ite_eq_left`, `ite_eq_right`), thus the code and the spec take the same branch. `omega` also
   discharges the side conditions of the rules, and `decide` proves that a word is not in `fillA`
   or `helperA`. `simp` uses each hypothesis of the context (`*`): the words and the bounds of
   step 1, and the hypotheses of the case.
4. `omega` proves the bounds that are left. -/
macro "run_code" : tactic => `(tactic| (
  try simp only [Inv, Holds, words, code, Bounds, List.map, List.cons.injEq, covers, board_vals] at *
  try simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero]
  simp (disch := first | omega | (simp only [fillA, helperA]; decide)) [Stmt.exec, Expr.eval,
    Isa.AluOp.eval, upd_apply, fill_mem, helper_mem, Nat.mod_eq_of_lt, BitVec.ofNat_add_ofNat,
    ofNat_sub, ofNat_eq, flag_and, ite_eq_left, ite_eq_right, names, board_vals, key_bits,
    paddle_bound, start, paddles, frame, moveY, moveX, point, covers, Fn.paddle, Fn.moveY,
    Fn.moveX, Fn.setup, Fn.loop, *] <;> omega))

/-! ## The procedures -/

/-- `paddle(t, up, dn, col, k)` computes `Spec.paddle` in its result word 47: the buttons are the
words `up` (43) and `dn` (44), and the top row is the natural number of `t` (42). `loop_ok` uses it
for the two paddles.

The statement has no hypothesis, thus `simp` can use it as a rewrite rule. The code tests
`t < ROWS - PAD`, and `ROWS - PAD` is the constant 24. Thus no comparison wraps around, for any
word `t`. The proof executes the code in each case of the four conditions: the two buttons,
`t > 0`, and `t < 24`. -/
theorem paddle_res (s : St) :
    (env[Fn.paddle]?.getD id s).mem 47#10 =
      .ofNat 16 (paddle board (s.mem 43#10 != 0) (s.mem 44#10 != 0) (s.mem 42#10).toNat) := by
  rw [← List.getD_eq_getElem?_getD, call_eq Fn.paddle (by decide)]
  -- The rules of the section "Words" need the word `t` as `.ofNat 16 t`.
  obtain ⟨t, ht, hlt⟩ : ∃ t, s.mem 42#10 = .ofNat 16 t ∧ t < 65536 := ⟨_, by simp, (s.mem 42#10).isLt⟩
  rw [ht]
  -- `run_code` does not unfold `paddle`, because `loop_ok` needs the name for `paddle_bound`.
  unfold paddle
  -- Each case gives `run_code` the values of the four conditions: one step for all cases.
  by_cases hu : s.mem 43#10 = 0#16 <;> by_cases ht0 : t = 0 <;> by_cases hd : s.mem 44#10 = 0#16 <;>
    by_cases hr : t < 24 <;> run_code

/-- `move_y` follows `Spec.moveY`: the ball bounces off a wall, and it moves one row. The call
that erases the ball does not change a word of the game. `loop_ok` uses it. The proof follows the
cases of `Spec.moveY`. -/
theorem move_y_ok (s : St) (g : Play) (hi : Inv s.mem g) :
    Inv (env.getD Fn.moveY id s).mem (moveY board g) := by
  rw [call_eq Fn.moveY (by decide)]
  cases hd : g.down
  · by_cases h0 : g.y = 0
    -- The ball moves up from row 0: it bounces down.
    · run_code
    -- The ball moves up one row.
    · run_code
  · by_cases h0 : g.y + 1 = board.rows
    -- The ball moves down from the last row: it bounces up.
    · run_code
    -- The ball moves down one row.
    · run_code

/-- The call `move_x(r)` follows `Spec.moveX` with the row `r`: the ball bounces off a paddle and
moves one column, or a player gets a point. The call writes `r` to the parameter `row` (49), and
the paddle test reads it. The calls that paint the ball and a point do not change a word of the
game. `loop_ok` uses it. The code compares the word of `r`, thus the proof needs the hypothesis
`hrows`: with it, the word does not wrap around. The proof follows the cases of `Spec.moveX`. -/
theorem move_x_ok (s : St) (g : Play) (r : Nat) (hi : Inv s.mem g) (hrows : r < board.rows) :
    Holds (env.getD Fn.moveX id { s with mem := upd s.mem 49#10 (.ofNat 16 r) }).mem
      (moveX board r g) := by
  rw [call_eq Fn.moveX (by decide)]
  cases hr : g.right
  · by_cases hx : g.x = 1
    · by_cases hc : covers board g.leftTop r
      -- The ball moves to the left paddle and bounces off it.
      · run_code
      · by_cases hwin : g.rightScore + 1 = board.win
        -- The left paddle misses the ball, and the right player wins.
        · run_code
        -- The left paddle misses the ball, and the right player gets a point.
        · run_code
    -- The ball moves one column to the left.
    · run_code
  · by_cases hx : g.x + 2 = board.cols
    · by_cases hc : covers board g.rightTop r
      -- The ball moves to the right paddle and bounces off it.
      · run_code
      · by_cases hwin : g.leftScore + 1 = board.win
        -- The right paddle misses the ball, and the left player wins.
        · run_code
        -- The right paddle misses the ball, and the left player gets a point.
        · run_code
    -- The ball moves one column to the right.
    · run_code

/-- `loop` follows `Spec.frame`, and a won game stays won. The input word is at `key`, 52.
`follows` uses it.

In a won game, `won` is not 0, thus only `wait` runs. In a game in play, the two calls of `paddle`
compute `Spec.paddles` (`paddle_res`), and `tick` decreases by 1. If `tick` reaches 0, the local
variable `row` (54) gets the row of the ball. Then `move_y` and `move_x` run (`move_y_ok`,
`move_x_ok`), and `wait` preserves the words of the game (`Holds.congr`). `move_y` preserves `row`
(`move_y_mem`), thus `move_x` gets the row of the ball before `move_y`.

`hh` depends on `G`. Without `generalizing := false`, the `match` also generalizes `hh`. Then it
is not the `match` of `Spec.run`, and `follows` cannot use `loop_ok`. -/
theorem loop_ok (s : St) (G : Game) (key : Word) (hh : Holds s.mem G) :
    Holds (env.getD Fn.loop id { s with mem := upd s.mem 52#10 key }).mem
      (match (generalizing := false) G with | .play g => frame board g key | .won w => .won w) := by
  rw [call_eq Fn.loop (by decide)]
  cases G with
  | won w =>
    -- `won` is 1 or 2. `cases` gives `run_code` the word: one step for both cases.
    cases w <;> run_code
  | play g =>
    -- `run_code` reads the result word of each call of `paddle` with `hp`. The macro cannot name
    -- `paddle_res`, because the proof of `paddle_res` uses the macro.
    have hp := paddle_res
    by_cases ht : g.tick = 1
    · -- `tick` reaches 0: the ball moves in the game with the new paddles and `tick = speed`.
      have hg : frame board g key = move board { paddles board g key with tick := board.speed } := by
        simp [frame, paddles, ht]
      show Holds _ (frame board g key)
      rw [hg]
      -- `Stmt.exec.eq_5` and `eq_6` unfold each `seq` and `if` into the executions of its parts.
      -- Then each call is a term `Stmt.exec _ (Stmt.call _) _`, and `generalize` can find it.
      simp only [body, prog, List.getD_cons_succ, List.getD_cons_zero, Stmt.exec.eq_5,
        Stmt.exec.eq_6]
      -- `Y` is the state after `move_y`, and `X` the state after `move_x`.
      generalize hY : Stmt.exec _ (Stmt.call Fn.moveY) _ = Y
      generalize hX : Stmt.exec _ (Stmt.call Fn.moveX) _ = X
      have hiY : Inv Y.mem (moveY board { paddles board g key with tick := board.speed }) := by
        -- `run_code` proves `Inv` before the call: the paddles, `tick`, and `won == 0`.
        rw [← hY, exec_call (by decide)]; exact move_y_ok _ _ (by run_code)
      have hrow : Y.mem 54#10 = .ofNat 16 g.y := by
        -- `run_code` reads `row` before the call: `loop` writes the word `y` to it.
        rw [← hY, exec_call (by decide), move_y_mem _ _ (by decide)]; run_code
      have hhX : Holds X.mem (move board { paddles board g key with tick := board.speed }) := by
        -- Before the call, `loop` writes `row` to the parameter of `move_x`. `hrow` gives the
        -- value, thus the state is the state of the call `move_x(g.y)` in `move_x_ok`.
        rw [← hX, exec_call (by decide)]; simp only [Stmt.exec, Expr.eval, hrow]
        -- `run_code` proves the bound on the row from the bounds of `g`.
        exact move_x_ok _ _ _ hiY (by run_code)
      -- After `move_x`, only `wait` runs, and it preserves the ten words.
      exact Holds.congr (by run_code) hhX
    · -- `tick` does not reach 0: only the paddles and `tick` change.
      run_code

/-- `setup` establishes `Holds` for the start state of the spec. The memory is zero-initialized,
thus the points and `won` are 0. `init` and `draw` preserve the words of the game. `follows` uses
it. -/
theorem setup_ok (keys : Nat → Word) : Holds (prog.state keys 0).mem (.play (start board)) := by
  -- `prog.setup` only calls `setup`, because no `var` declaration of the game has an initializer.
  show Holds (env.getD Fn.setup id ⟨fun _ => 0, []⟩).mem _
  rw [call_eq Fn.setup (by decide)]
  run_code

/-! ## The claim -/

/-- The game on `board` follows the spec. The proof is by induction on the frames: `setup_ok`
establishes `Holds` at frame 0, and `loop_ok` preserves it from frame `k` to frame `k + 1`.
`Holds.shows` gives the claim. -/
theorem follows : Claim := by
  intro keys k
  apply Holds.shows
  induction k with
  | zero => exact setup_ok keys
  | succ k ih => exact loop_ok _ _ (keys k) ih

-- The proof uses only the three permitted axioms.
/-- info: 'Pong.Correct.follows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms follows

end Pong.Correct
