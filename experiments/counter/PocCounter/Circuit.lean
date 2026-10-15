namespace PocCounter

structure Var (w : Nat) where
  name : String
deriving Repr

inductive Expr : Nat → Type where
  | const {w : Nat} : BitVec w → Expr w
  | var {w : Nat} : Var w → Expr w
  | bit {w : Nat} : Var w → Nat → Expr 1
  | not : Expr 1 → Expr 1
  | and : Expr 1 → Expr 1 → Expr 1
  | eq {w : Nat} : Expr w → Expr w → Expr 1
  | add {w : Nat} : Expr w → Expr w → Expr w
  | mux {w : Nat} : Expr 1 → Expr w → Expr w → Expr w

abbrev Env := String → Nat

def Env.set (env : Env) (name : String) (v : Nat) : Env :=
  fun n => if n = name then v else env n

def Env.read (env : Env) (x : Var w) : BitVec w :=
  BitVec.ofNat w (env x.name)

def Expr.eval (env : Env) : Expr w → BitVec w
  | .const v => v
  | .var x => env.read x
  | .bit x i => BitVec.ofBool ((env.read x).getLsbD i)
  | .not a => ~~~(a.eval env)
  | .and a b => a.eval env &&& b.eval env
  | .eq a b => BitVec.ofBool (a.eval env == b.eval env)
  | .add a b => a.eval env + b.eval env
  | .mux s a b => if s.eval env = 1 then a.eval env else b.eval env

structure Reg where
  name : String
  width : Nat
  init : Nat
  next : Expr width

structure Port where
  name : String
  width : Nat

structure Output where
  name : String
  width : Nat
  expr : Expr width

structure Circuit where
  name : String
  inputs : List Port
  regs : List Reg
  outputs : List Output

namespace Circuit

def step (c : Circuit) (env : Env) : Env :=
  c.regs.foldl (fun acc r => acc.set r.name (r.next.eval env).toNat) env

def initEnv (c : Circuit) : Env :=
  fun n => match c.regs.find? (·.name = n) with
    | some r => r.init
    | none => 0

def cycle (c : Circuit) (env : Env) (inp : List (String × Nat)) : Env :=
  c.step (inp.foldl (fun e p => e.set p.1 p.2) env)

def run (c : Circuit) (env : Env) : List (List (String × Nat)) → Env
  | [] => env
  | i :: is => c.run (c.cycle env i) is

def trace (c : Circuit) (env : Env) : List (List (String × Nat)) → List Env
  | [] => []
  | i :: is => i.foldl (fun e p => e.set p.1 p.2) env :: c.trace (c.cycle env i) is

def output (c : Circuit) (env : Env) (name : String) : Option Nat :=
  (c.outputs.find? (·.name = name)).map (fun o => (o.expr.eval env).toNat)

end Circuit

def Expr.reads : Expr w → List (String × Nat)
  | .const _ => []
  | .var (w := w) x => [(x.name, w)]
  | .bit (w := w) x _ => [(x.name, w)]
  | .not a => a.reads
  | .and a b => a.reads ++ b.reads
  | .eq a b => a.reads ++ b.reads
  | .add a b => a.reads ++ b.reads
  | .mux s a b => s.reads ++ a.reads ++ b.reads

def Expr.bitsInRange : Expr w → Bool
  | .bit (w := w) _ i => i < w
  | .const _ | .var _ => true
  | .not a => a.bitsInRange
  | .and a b | .eq a b | .add a b => a.bitsInRange && b.bitsInRange
  | .mux s a b => s.bitsInRange && a.bitsInRange && b.bitsInRange

def isIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => c.isAlpha && cs.all (fun c => c.isAlphanum || c = '_')

namespace Circuit

def declared (c : Circuit) : List (String × Nat) :=
  c.inputs.map (fun p => (p.name, p.width)) ++ c.regs.map (fun r => (r.name, r.width))

def allNames (c : Circuit) : List String :=
  c.inputs.map (·.name) ++ c.regs.map (·.name) ++ c.outputs.map (·.name)

def exprOk (c : Circuit) (e : Expr w) : Bool :=
  e.reads.all (c.declared.contains ·) && e.bitsInRange

def wellFormed (c : Circuit) : Bool :=
  isIdent c.name && c.allNames.all isIdent && decide c.allNames.Nodup &&
  c.inputs.all (·.width > 0) &&
  c.regs.all (fun r => r.width > 0 && r.init < 2 ^ r.width && c.exprOk r.next) &&
  c.outputs.all (fun o => o.width > 0 && c.exprOk o.expr)

end Circuit

end PocCounter
