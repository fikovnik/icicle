import Sw.CoreLang

/-! # Lemmas about the core language

General facts about the core language (`Sw/CoreLang.lean`) shared by game proofs such as
`app/SnakeCorrect.lean` and `app/PongCorrect.lean`:

* Procedure `k` sees only the procedures before it: its meaning is its statement, executed in the
  environment `env.take k` (`env_get`).
* Loop invariant rule for `rep` (`rep_inv`).
* Frame property: a statement or a prefix of procedures that writes only addresses in `A` leaves
  every address outside `A` unchanged (`Stmt.only`, `Frame`, `frame_exec`, `frame_procs`). -/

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

/-- `Program.env` appends each procedure denotation to `acc`. Existing entries stay intact
(`acc <+: r` means `acc` is a prefix of `r`). Procedure `i` evaluates its body in the environment
of all earlier procedures.

The proof uses induction on `ps`. The inductive step applies the claim to `acc ++ [p.exec acc]`,
which puts the first new procedure inside the prefix. -/
theorem foldl_env (ps : List Stmt) (acc : List (St → St)) :
    let r := ps.foldl (fun env p => env ++ [p.exec env]) acc
    acc <+: r ∧ ∀ i (h : i < ps.length), r[acc.length + i]? = some (ps[i].exec (r.take (acc.length + i))) := by
  -- Induct on the procedures `ps`, and generalize the accumulator `acc`.
  induction ps generalizing acc with
  -- With no procedures left, `r` equals `acc`. The prefix claim holds immediately, and the lookup
  -- claim is vacuous.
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

/-- Procedure `k` evaluates its body in the environment of all earlier procedures. This follows
from `foldl_env` with an empty accumulator `acc`. -/
theorem env_get (P : Program) (k : Nat) (h : k < P.procs.length) :
    P.env.getD k id = P.procs[k].exec (P.env.take k) := by
  -- Get the lookup at index `k` from `foldl_env` with the empty accumulator.
  have := (foldl_env P.procs []).2 k h
  -- Simplify the index `[].length + k` of the lookup to `k`.
  simp only [List.length_nil, Nat.zero_add] at this
  -- Rewrite `getD` with `getElem?`, and apply the lookup `this` to `Program.env`.
  simp [Program.env, List.getD_eq_getElem?_getD, this]

/-- Loop invariant rule for `rep`. If iteration `j` advances `I j` to `I (j + 1)`, then `k`
iterations of `rep` establish `I k`. The proof uses induction on `k`. -/
theorem rep_inv (env : List (St → St)) (n : Expr) (b : Stmt) (I : Nat → St → Prop) (st : St)
    (h : ∀ j < (n.eval st.mem).toNat, ∀ s, I j s → I (j + 1) (b.exec env s)) (h0 : I 0 st) :
    I (n.eval st.mem).toNat ((Stmt.rep n b).exec env st) := by
  -- Unfold `Stmt.exec` on `rep` to expose `Nat.repeat` on the count `(n.eval st.mem).toNat`.
  simp only [Stmt.exec]
  -- Replace the count expression with a variable `k : Nat`, for the induction.
  generalize (n.eval st.mem).toNat = k at h ⊢
  -- Induct on the iteration count `k`.
  induction k with
  -- After 0 iterations, `Nat.repeat` is the identity, so `h0` gives `I 0 st`.
  | zero => exact h0
  -- For `k + 1` iterations, apply the step hypothesis `h` to `ih`, the invariant after `k`
  -- iterations.
  | succ k ih => exact h k (by omega) _ (ih fun j hj => h j (by omega))

/-- Framing property for a statement. If `s` writes only addresses in `A` and every procedure in
`env` preserves addresses outside `A`, then `s` preserves all addresses outside `A`.

The proof proceeds by induction on `s`. `set` writes inside `A`, and `seq` and `ite` use the
induction hypotheses on both sub-statements. `rep` uses `rep_inv`, and `call` uses premise `he`. -/
theorem frame_exec (A : Addr → Bool) (env : List (St → St)) (s : Stmt) (ho : s.only A)
    (he : ∀ j, Frame A (env.getD j id)) : Frame A (s.exec env) := by
  -- Induct on the syntax of the statement `s`.
  induction s with
  -- `skip` and `out` do not write memory, so every address keeps its value.
  | skip | out => intro st a _; rfl
  | set b e =>
    -- Introduce a state `st` and an address `a` outside `A`.
    intro st a ha
    -- Because `s.only A` holds, the write address `b` is in `A`, so `a ≠ b`.
    have : a ≠ b := by rintro rfl; simp [Stmt.only, ha] at ho
    -- The write at `b` does not change the word at `a`, because `a ≠ b`.
    simp [Stmt.exec, upd, this]
  -- `Stmt.only` is false for `store`, so `ho` gives a contradiction.
  | store => simp [Stmt.only] at ho
  | seq a b iha ihb | ite _ a b iha ihb =>
    -- Split `s.only A` into the write-set conditions for both sub-statements `a` and `b`.
    simp only [Stmt.only, Bool.and_eq_true] at ho
    -- `ite` has two branches, and `split` creates a goal for each. `seq` has no `if`, so `try`
    -- guards `split`. In every goal, `iha` and `ihb` preserve the word at the address.
    intro st x hx; simp only [Stmt.exec]; (try split) <;> simp only [ihb ho.2 _ x hx, iha ho.1 _ x hx]
  | rep n a ih =>
    -- Introduce a state `st` and an address `x` outside `A`.
    intro st x hx
    -- Use `rep_inv` with the loop invariant that the word at `x` is `st.mem x`.
    exact rep_inv env n a (fun _ s => s.mem x = st.mem x) st
      (fun _ _ s hs => (ih ho s x hx).trans hs) rfl
  -- A procedure call: the premise `he` on the environment gives the frame property directly.
  | call f => exact he f

/-- Framing property for procedures `0` through `n - 1` when each body satisfies `only A`. The
proof uses strong induction on the procedure index. `env_get` exposes the body, and `frame_exec`
requires framing for every procedure in its environment. Earlier procedures satisfy framing by the
induction hypothesis, and out-of-range lookups return `id`. -/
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
    -- For `j ≥ k`, `(P.env.take k)[j]?` is `none`, so `getD` returns `id` and keeps `s.mem a`.
    · simp [List.getD_eq_getElem?_getD, List.getElem?_take, hj]

end CoreLang
