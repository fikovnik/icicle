import PocCounter.Counter

namespace PocCounter

structure BoardPin where
  port : String
  pin : Nat
  activeLow : Bool

structure Board where
  clock : BoardPin
  clockMHz : Nat
  resetButton : BoardPin
  pauseButton : BoardPin
  leds : List BoardPin

def olimexHX1K : Board where
  clock := ⟨"CLK", 15, false⟩
  clockMHz := 100
  resetButton := ⟨"BUT1", 41, true⟩
  pauseButton := ⟨"BUT2", 42, true⟩
  leds := [⟨"LED1", 40, false⟩, ⟨"LED2", 51, false⟩]

def BoardPin.active (p : BoardPin) : Expr 1 :=
  if p.activeLow then .not (.var ⟨p.port⟩) else .var ⟨p.port⟩

def BoardPin.drive (p : BoardPin) (e : Expr 1) : Expr 1 :=
  if p.activeLow then .not e else e

abbrev divWidth : Nat := 26

def qVar : Var 8 := ⟨"q"⟩
def divVar : Var divWidth := ⟨"div"⟩
def rstMeta : Var 1 := ⟨"rst_meta"⟩
def rstSync : Var 1 := ⟨"rst_sync"⟩
def pauseMeta : Var 1 := ⟨"pause_meta"⟩
def pauseSync : Var 1 := ⟨"pause_sync"⟩

@[simp] theorem qVar_name : qVar.name = "q" := rfl
@[simp] theorem divVar_name : divVar.name = "div" := rfl
@[simp] theorem rstMeta_name : rstMeta.name = "rst_meta" := rfl
@[simp] theorem rstSync_name : rstSync.name = "rst_sync" := rfl
@[simp] theorem pauseMeta_name : pauseMeta.name = "pause_meta" := rfl
@[simp] theorem pauseSync_name : pauseSync.name = "pause_sync" := rfl

def tick (D : Nat) : Expr 1 :=
  .eq (.var divVar) (.const (BitVec.ofNat divWidth (D - 1)))

def resetSig : Expr 1 := .var rstSync

def enableSig (D : Nat) : Expr 1 := .and (tick D) (.not (.var pauseSync))

def divNext (D : Nat) : Expr divWidth :=
  .mux resetSig (.const 0) (.mux (tick D) (.const 0) (.add (.var divVar) (.const 1)))

def boardCircuit (b : Board) (D : Nat) : Circuit where
  name := "counter_board"
  inputs := [⟨b.resetButton.port, 1⟩, ⟨b.pauseButton.port, 1⟩]
  regs := [
    ⟨rstMeta.name, 1, 0, b.resetButton.active⟩,
    ⟨rstSync.name, 1, 0, .var rstMeta⟩,
    ⟨pauseMeta.name, 1, 0, b.pauseButton.active⟩,
    ⟨pauseSync.name, 1, 0, .var pauseMeta⟩,
    ⟨divVar.name, divWidth, 0, divNext D⟩,
    ⟨qVar.name, 8, 0, counterNext resetSig (enableSig D) (.var qVar)⟩]
  outputs := b.leds.mapIdx fun i p => ⟨p.port, 1, p.drive (.bit qVar i)⟩

def boardDivider : Nat := 50000000

def deployed : Circuit := boardCircuit olimexHX1K boardDivider

theorem deployed_wellFormed : deployed.wellFormed = true := by decide

def boardDrive (l : Bool × Bool) : List (String × Nat) :=
  [("BUT1", l.1.toNat), ("BUT2", l.2.toNat)]

def coreInputOf (D : Nat) (env : Env) : Spec.Inputs :=
  ⟨BitVec.isOne (resetSig.eval env), BitVec.isOne ((enableSig D).eval env)⟩

theorem board_step_q (D : Nat) (env : Env) :
    ((boardCircuit olimexHX1K D).step env).read qVar =
      Spec.step (env.read qVar) (coreInputOf D env) := by
  simp only [Circuit.step, boardCircuit, List.foldl, coreInputOf]
  simp only [Env.read, Env.set, qVar_name, ite_true, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [counterNext_eval]
  rfl

theorem boardDrive_q (env : Env) (l : Bool × Bool) :
    (List.foldl (fun e p => e.set p.1 p.2) env (boardDrive l)).read qVar = env.read qVar := by
  simp [boardDrive, Env.read, Env.set]

theorem board_run_q (D : Nat) (env : Env) (ls : List (Bool × Bool)) :
    ((boardCircuit olimexHX1K D).run env (ls.map boardDrive)).read qVar =
      Spec.run (env.read qVar)
        (((boardCircuit olimexHX1K D).trace env (ls.map boardDrive)).map (coreInputOf D)) := by
  induction ls generalizing env with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.map, Circuit.run, Circuit.trace, Spec.run]
    rw [ih, Circuit.cycle, board_step_q, boardDrive_q]

theorem enableSig_isOne (D : Nat) (env : Env) :
    BitVec.isOne ((enableSig D).eval env) =
      (env.read divVar == BitVec.ofNat divWidth (D - 1) && env.read pauseSync == 0) := by
  simp only [enableSig, tick, Expr.eval]
  generalize env.read pauseSync = p
  generalize (env.read divVar == BitVec.ofNat divWidth (D - 1)) = t
  revert p
  cases t <;> decide

theorem board_reset (D : Nat) (env : Env) (h : env.read rstSync = 1) :
    ((boardCircuit olimexHX1K D).step env).read qVar = 0 ∧
      ((boardCircuit olimexHX1K D).step env).read divVar = 0 := by
  constructor
  · rw [board_step_q]
    simp [coreInputOf, resetSig, Expr.eval, h, BitVec.isOne, Spec.step]
  · simp only [Env.read, rstSync_name] at h
    simp [Circuit.step, boardCircuit, Env.read, Env.set, divNext, resetSig, Expr.eval, h]

theorem board_step_div (D : Nat) (env : Env) :
    ((boardCircuit olimexHX1K D).step env).read divVar = (divNext D).eval env := by
  simp [Circuit.step, boardCircuit, Env.read, Env.set]

theorem board_div_lt (D : Nat) (hD : 0 < D) (hD' : D ≤ 2 ^ divWidth) (env : Env)
    (h : (env.read divVar).toNat < D) :
    (((boardCircuit olimexHX1K D).step env).read divVar).toNat < D := by
  have hpow : 2 ^ divWidth = 67108864 := rfl
  rw [board_step_div]
  show (if env.read rstSync = 1 then (0 : BitVec divWidth)
        else if BitVec.ofBool (env.read divVar == BitVec.ofNat divWidth (D - 1)) = 1 then 0
        else env.read divVar + 1).toNat < D
  split
  · simp; omega
  split
  · simp; omega
  rename_i hc
  have hne : (env.read divVar).toNat ≠ D - 1 := by
    intro heq
    apply hc
    have : env.read divVar = BitVec.ofNat divWidth (D - 1) := by
      apply BitVec.eq_of_toNat_eq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt hD Nat.one_pos) hD')]
    simp [this]
  rw [BitVec.toNat_add, hpow]
  have h1 : (1 : BitVec divWidth).toNat = 1 := rfl
  rw [h1]
  omega

theorem board_reset_latency (D : Nat) (env : Env) (l1 l2 : Bool × Bool)
    (h1 : l1.1 = false) (h2 : l2.1 = false) :
    ((boardCircuit olimexHX1K D).run env [boardDrive l1, boardDrive l2]).read rstSync = 1 := by
  obtain ⟨a, b⟩ := l1
  obtain ⟨c, d⟩ := l2
  simp only at h1 h2
  subst h1 h2
  cases b <;> cases d <;>
    simp [Circuit.run, Circuit.cycle, Circuit.step, boardCircuit, olimexHX1K, boardDrive,
      BoardPin.active, Env.read, Env.set, Expr.eval]

theorem board_leds (D : Nat) (env : Env) :
    (boardCircuit olimexHX1K D).output env "LED1" =
        some ((BitVec.ofBool ((env.read qVar).getLsbD 0)).toNat) ∧
      (boardCircuit olimexHX1K D).output env "LED2" =
        some ((BitVec.ofBool ((env.read qVar).getLsbD 1)).toNat) := by
  simp [Circuit.output, boardCircuit, olimexHX1K, BoardPin.drive, Expr.eval]

end PocCounter
