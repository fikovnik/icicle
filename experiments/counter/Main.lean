import PocCounter

open PocCounter

def mutantCircuit : Circuit :=
  { coreCircuit with
    regs := [⟨"q", 8, 0,
      .mux (.var ⟨"enable"⟩) (.add (.var ⟨"q"⟩) (.const 1)) (.mux (.var ⟨"reset"⟩) (.const 0) (.var ⟨"q"⟩))⟩] }

def hex (digits n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  "".pushn '0' (digits - s.length) ++ s

def coreVectors : List String := Id.run do
  let mut out := #[]
  for s in List.range 256 do
    for r in [false, true] do
      for e in [false, true] do
        let expected := (Spec.step (BitVec.ofNat 8 s) ⟨r, e⟩).toNat
        out := out.push (hex 5 ((s <<< 10) ||| (r.toNat <<< 9) ||| (e.toNat <<< 8) ||| expected))
  return out.toList

def simDivider : Nat := 5

def scenario : List (Bool × Bool) :=
  let idle := (true, true)
  let reset := (false, true)
  let pause := (true, false)
  let both := (false, false)
  List.replicate 30 idle ++ List.replicate 3 reset ++
  List.replicate 1400 idle ++
  List.replicate 40 pause ++ List.replicate 20 idle ++
  List.replicate 10 both ++
  List.replicate 20 pause ++ List.replicate 50 idle ++
  [reset] ++ List.replicate 7 idle ++
  List.replicate 2 reset ++ List.replicate 30 idle

def toEnv (vals : List (String × Nat)) : Env :=
  fun n => ((vals.find? (·.1 = n)).map (·.2)).getD 0

def materialize (c : Circuit) (env : Env) : List (String × Nat) :=
  c.declared.map fun (n, _) => (n, env n)

def boardVectors (c : Circuit) (vals : List (String × Nat)) : List (Bool × Bool) → List String
  | [] => []
  | l :: ls =>
    let vals' := materialize c (c.cycle (toEnv vals) (boardDrive l))
    let env' := toEnv vals'
    let led1 := (c.output env' "LED1").getD 0
    let led2 := (c.output env' "LED2").getD 0
    let q := (env'.read qVar).toNat
    hex 3 ((l.1.toNat <<< 11) ||| (l.2.toNat <<< 10) ||| (led1 <<< 9) ||| (led2 <<< 8) ||| q) ::
      boardVectors c vals' ls

def lines (ls : List String) : String := String.join (ls.map (· ++ "\n"))

def main (args : List String) : IO Unit := do
  let dir : System.FilePath := args.headD "build"
  IO.FS.createDirAll dir
  let write (name content : String) : IO Unit := do
    IO.FS.writeFile (dir / name) content
    IO.println s!"wrote {dir / name}"
  let simBoard := boardCircuit olimexHX1K simDivider
  let board := boardVectors simBoard (materialize simBoard simBoard.initEnv) scenario
  write "counter_core.v" (coreCircuit.toVerilog "clk")
  write "counter_core_mutant.v" (mutantCircuit.toVerilog "clk")
  write "core_vectors.hex" (lines coreVectors)
  write "counter_board_sim.v" (simBoard.toVerilog olimexHX1K.clock.port)
  write "board_vectors.hex" (lines board)
  write "vectors.vh" s!"`define CORE_N {coreVectors.length}\n`define BOARD_N {board.length}\n"
  write "counter_board.v" (deployed.toVerilog olimexHX1K.clock.port)
  write "counter_board.pcf" olimexHX1K.toPcf
