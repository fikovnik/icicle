import Sw.CoreLang

/-! # Core language printer

`Program.print` formats a core language program as text. The output shows what `Lang.lower`
produces from a source program. No parser reads this text. -/

namespace CoreLang

/-- Format an expression as text. When `inner` is true (an operator operand), operator
expressions appear in parentheses. -/
def Expr.print (e : Expr) (inner := false) : String :=
  let par (s : String) := if inner then s!"({s})" else s
  match e with
  | .lit k => s!"{k.toNat}"
  | .var a => s!"m[{a.toNat}]"
  | .load i => s!"m[{i.print}]"
  | .op o a b =>
    let (x, y) := (a.print true, b.print true)
    par <| match o with
      | .add => s!"{x} + {y}" | .sub => s!"{x} - {y}" | .and => s!"{x} & {y}"
      | .or => s!"{x} | {y}" | .eq => s!"{x} == {y}" | .ltu => s!"{x} < {y}"
      | .not => s!"~{y}" | .shr => s!"{y} >> 1"
  | .shl a => par s!"{a.print true} << 1"

/-- Return the port name as written in source programs. -/
def Port.name : Port → String | .ctl => "ctl" | .mosi => "mosi" | .sck => "sck"

/-- Indent the lines of a block. An empty block prints as `skip`, so every block has at least one
line. -/
def block : List String → List String
  | [] => ["  skip"]
  | ls => ls.map ("  " ++ ·)

/-- Format a statement as lines. `seq` and `skip` emit no line of their own, so a chain of `seq`
prints as one block. -/
def Stmt.lines : Stmt → List String
  | .skip => []
  | .set a e => [s!"m[{a.toNat}] = {e.print}"]
  | .store i e => [s!"m[{i.print}] = {e.print}"]
  | .out p e => [s!"{p.name} = {e.print}"]
  | .seq s t => s.lines ++ t.lines
  | .ite c s t => s!"if {c.print}:" :: block s.lines ++
    match t.lines with | [] => [] | ls => "else:" :: block ls
  | .rep n s => s!"rep {n.print}:" :: block s.lines
  | .call f => [s!"call {f}"]

/-- The text of a program. `call k` calls the procedure under `proc k:`. -/
def Program.print (P : Program) : String :=
  "\n".intercalate <| (P.procs.zipIdx.flatMap fun (s, k) => s!"proc {k}:" :: block s.lines) ++
    "setup:" :: block P.setup.lines ++ s!"key: m[{P.key.toNat}]" :: "loop:" :: block P.loop.lines

end CoreLang
