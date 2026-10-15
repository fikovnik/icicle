import PocCounter.Spec
import PocCounter.Circuit

namespace PocCounter

def BitVec.isOne (b : BitVec 1) : Bool := b == 1

def counterNext (reset enable : Expr 1) (q : Expr 8) : Expr 8 :=
  .mux reset (.const 0) (.mux enable (.add q (.const 1)) q)

theorem counterNext_eval (env : Env) (reset enable : Expr 1) (q : Expr 8) :
    (counterNext reset enable q).eval env =
      Spec.step (q.eval env) ⟨BitVec.isOne (reset.eval env), BitVec.isOne (enable.eval env)⟩ := by
  simp [counterNext, Expr.eval, Spec.step, BitVec.isOne]

def coreCircuit : Circuit where
  name := "counter_core"
  inputs := [⟨"reset", 1⟩, ⟨"enable", 1⟩]
  regs := [⟨"q", 8, 0, counterNext (.var ⟨"reset"⟩) (.var ⟨"enable"⟩) (.var ⟨"q"⟩)⟩]
  outputs := [⟨"q_out", 8, .var ⟨"q"⟩⟩]

theorem coreCircuit_wellFormed : coreCircuit.wellFormed = true := by decide

def coreDrive (i : Spec.Inputs) : List (String × Nat) :=
  [("reset", i.reset.toNat), ("enable", i.enable.toNat)]

def CoreRel (env : Env) (q : BitVec 8) : Prop :=
  env.read (⟨"q"⟩ : Var 8) = q

theorem core_init : CoreRel coreCircuit.initEnv 0 := by
  unfold CoreRel
  decide

theorem core_cycle (env : Env) (q : BitVec 8) (i : Spec.Inputs) (h : CoreRel env q) :
    CoreRel (coreCircuit.cycle env (coreDrive i)) (Spec.step q i) := by
  unfold CoreRel at *
  have hq : ∀ a b : Nat, ((env.set "reset" a).set "enable" b).read (⟨"q"⟩ : Var 8) = q := by
    intro a b
    simpa [Env.read, Env.set] using h
  simp only [Circuit.cycle, Circuit.step, coreDrive, coreCircuit, List.foldl, counterNext_eval,
    Expr.eval, hq]
  cases i with
  | mk r e => cases r <;> cases e <;> simp [Env.read, Env.set, BitVec.isOne]

theorem core_run (env : Env) (q : BitVec 8) (is : List Spec.Inputs) (h : CoreRel env q) :
    CoreRel (coreCircuit.run env (is.map coreDrive)) (Spec.run q is) := by
  induction is generalizing env q with
  | nil => exact h
  | cons i is ih => exact ih _ _ (core_cycle env q i h)

theorem core_run_init (is : List Spec.Inputs) :
    CoreRel (coreCircuit.run coreCircuit.initEnv (is.map coreDrive)) (Spec.run 0 is) :=
  core_run _ _ is core_init

end PocCounter
