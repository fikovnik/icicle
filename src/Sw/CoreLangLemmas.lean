import Sw.CoreLang

/-! # Lemmas about the core language

General facts about the core language (`Sw/CoreLang.lean`) shared by game proofs such as
`app/SnakeCorrect.lean` and `app/PongCorrect.lean`:

* Rewrite lemmas for memory lookups and statements (`upd_apply`, `exec_call_take`,
  `exec_rep_lit`, `exec_cond_set`).
* Procedure `k` sees only the procedures before it: its meaning is its statement, executed in the
  environment `env.take k` (`env_get`).
* Loop invariant rule for `rep` (`rep_inv`).
* Frame property: a statement or a prefix of procedures that writes only addresses in `A` leaves
  every address outside `A` unchanged (`Stmt.only`, `Frame`, `frame_exec`, `frame_procs`).

The proofs use these tactics and term forms beyond `0-lean.md`: `obtain`, `refine`, `simpa`,
`simp_all`, `by_cases`, `split`, `try`, `generalize`, `rintro rfl`, `funext`, `.trans`, and
`Nat.strongRecOn`. -/

namespace CoreLang
open Isa (Word)

/-- A read of `upd m a v` at `b` gives `v` if `b = a`, and `m b` otherwise. Game proofs use it as
a `simp` rule to read through memory writes. It holds by the definition of `upd`. -/
theorem upd_apply (m : Addr → Word) (a b : Addr) (v : Word) :
    upd m a v b = if b = a then v else m b := rfl

/-- If `j < k`, a call of procedure `j` in the prefix `env.take k` runs the same procedure as in
`env`. Game proofs use it when a procedure body calls an earlier procedure (for example `loop_ok`
in `app/PongCorrect.lean`). The proof unfolds `Stmt.exec` and simplifies the prefix lookup with
`h`. -/
theorem exec_call_take {env : List (St → St)} {j k : Nat} (h : j < k) (s : St) :
    Stmt.exec (env.take k) (.call j) s = env.getD j id s := by
  simp [Stmt.exec, List.getD_eq_getElem?_getD, h]

/-- A `rep` with a literal count `k` runs its body `k.toNat` times. Game proofs use it (often with a
small upper bound for `simp`) to unroll short loops with a constant count. Because `k` has 15 bits,
`k.toNat < 65536`, thus `(Expr.lit k).eval st.mem` equals `k.toNat` with no wraparound. -/
theorem exec_rep_lit (env : List (St → St)) (k : BitVec 15) (b : Stmt) (st : St) :
    (Stmt.rep (.lit k) b).exec env st = Nat.repeat (b.exec env) k.toNat st := by
  simp [Stmt.exec, Expr.eval, Nat.mod_eq_of_lt (show k.toNat < 65536 by omega)]

/-- A conditional write is a write of a conditional value. Game proofs use it (for example `loop_ok`
in `app/SnakeCorrect.lean`) to merge consecutive conditional assignments to one address into one
update, with no case split on the whole state. The proof does a case split on the condition: in
the false branch, the write of the current word leaves `s.mem` unchanged. -/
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
