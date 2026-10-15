import PocCounter.Board

namespace PocCounter

def Expr.toVerilog : Expr w → String
  | .const (w := w) v => s!"{w}'d{v.toNat}"
  | .var x => x.name
  | .bit x i => s!"{x.name}[{i}]"
  | .not a => s!"(~{a.toVerilog})"
  | .and a b => s!"({a.toVerilog} & {b.toVerilog})"
  | .eq a b => s!"({a.toVerilog} == {b.toVerilog})"
  | .add a b => s!"({a.toVerilog} + {b.toVerilog})"
  | .mux s a b => s!"({s.toVerilog} ? {a.toVerilog} : {b.toVerilog})"

private def range (w : Nat) : String := s!"[{w - 1}:0]"

def Circuit.toVerilog (c : Circuit) (clock : String) : String :=
  let ports :=
    [s!"input wire {clock}"] ++
    c.inputs.map (fun p => s!"input wire {range p.width} {p.name}") ++
    c.outputs.map (fun o => s!"output wire {range o.width} {o.name}")
  let decls := c.regs.map fun r => s!"  reg {range r.width} {r.name} = {r.width}'d{r.init};\n"
  let updates := c.regs.map fun r => s!"    {r.name} <= {r.next.toVerilog};\n"
  let assigns := c.outputs.map fun o => s!"  assign {o.name} = {o.expr.toVerilog};\n"
  "// Generated from Lean by experiments/counter. Do not edit.\n" ++
  s!"module {c.name} (\n  " ++ ",\n  ".intercalate ports ++ "\n);\n" ++
  String.join decls ++
  s!"  always @(posedge {clock}) begin\n" ++ String.join updates ++ "  end\n" ++
  String.join assigns ++
  "endmodule\n"

def Board.toPcf (b : Board) : String :=
  let pins := [b.clock, b.resetButton, b.pauseButton] ++ b.leds
  "# Generated from Lean by experiments/counter. Do not edit.\n" ++
  String.join (pins.map fun p => s!"set_io {p.port} {p.pin}\n") ++
  s!"set_frequency {b.clock.port} {b.clockMHz}\n"

end PocCounter
