import Lang.Parser

/-! # The core terms of the library

The parser has no proof. Also, a proof cannot unfold a call of the parser, because the parser
functions are opaque `partial` definitions. Thus the proofs are about these core terms, and a test
checks that `parse` produces the same functions from the source of `library`. -/

namespace Lang.Lib
open Isa (Word)

/-- `s₁ ;; s₂` is the sequence `.seq s₁ s₂`. It is right-associative, as in the parser. -/
scoped infixr:30 " ;; " => Stmt.seq

/-- The word `k` as a literal. -/
abbrev u (k : Nat) : Expr := Parser.u k

/-- `a op b` for a binary operator of the core. -/
abbrev op (o : Op2) (a b : Expr) : Expr := .op2 o a b

/-- A function of type `unit`: the result is the unit value. -/
def proc (name : Name) (params : List Name) (body : Stmt) : Fn :=
  ⟨name, params, body, .lit .unit, .unit⟩

/-- A call of a function of type `unit` inside the library. The result goes to `_unit`. -/
abbrev call (f : Name) (args : List Expr) : Stmt := .call "_unit" f args

/-- `a * b`. In the core, the condition `m != 0 && m <= b` desugars to
`if !(m == 0): !(b < m) else: false`. -/
def mul : Fn :=
  ⟨"*", ["*.a", "*.b"],
    .set "*.r" (u 0) ;; .set "*.x" (.var "*.a") ;; .set "*.m" (u 1) ;;
    .while (.ite (.op1 .not (op .eq (.var "*.m") (u 0)))
        (.op1 .not (op .lt (.var "*.b") (.var "*.m"))) (.lit (.bool false)))
      (.ite (.op1 .not (op .eq (op .and (.var "*.b") (.var "*.m")) (u 0)))
          (.set "*.r" (op .add (.var "*.r") (.var "*.x"))) .skip ;;
        .set "*.x" (.op1 (.shl 1) (.var "*.x")) ;; .set "*.m" (.op1 (.shl 1) (.var "*.m"))),
    .var "*.r", .u16⟩

/-- The code of `send8` after `mosi = b`: `sck = 1; sck = 0` for the first bit, and for each of
the `n` further bits, `mosi = mosi << 1` before the pulse. -/
def clocks : Nat → Stmt
  | 0 => .set "sck" (u 1) ;; .set "sck" (u 0)
  | n + 1 => .set "sck" (u 1) ;; .set "sck" (u 0) ;; .set "mosi" (.op1 (.shl 1) (.var "mosi")) ;;
      clocks n

def send8 : Fn := proc "send8" ["send8.b"] (.set "mosi" (.var "send8.b") ;; clocks 7)

/-- `cmd` and `data`: write the control word `c`, then send the byte. -/
def byte (f : Name) (c : Nat) : Fn :=
  proc f [f ++ ".b"] (.set "ctl" (u c) ;; call "send8" [.var (f ++ ".b")])

def cmd : Fn := byte "cmd" 4
def data : Fn := byte "data" 5

def data16 : Fn :=
  proc "data16" ["data16.w"]
    (call "data" [.op1 (.shr 8) (.var "data16.w")] ;; call "data" [.var "data16.w"])

def wait (turns : Nat) : Fn :=
  proc "wait" ["wait.ms"]
    (Parser.loop "wait.i" (.var "wait.ms")
      (.set "wait.n" (u turns) ;;
        .while (op .lt (u 0) (.var "wait.n")) (.set "wait.n" (op .sub (.var "wait.n") (u 1)))))

def init : Fn :=
  proc "init" []
    (call "cmd" [u 0x01] ;; call "wait" [u 150] ;; call "cmd" [u 0x11] ;; call "wait" [u 150] ;;
      call "cmd" [u 0x36] ;; call "data" [u 0x28] ;; call "cmd" [u 0x3A] ;; call "data" [u 0x55] ;;
      call "cmd" [u 0x29] ;; call "wait" [u 50])

def setColor : Fn := proc "set_color" ["set_color.c"] (.set "color" (.var "set_color.c"))

/-- The number of pixels from `a` to `b` inclusive: `b - a + 1`. -/
abbrev span (a b : Name) : Expr := op .add (op .sub (.var b) (.var a)) (u 1)

def drawRect : Fn :=
  proc "draw_rect" ["draw_rect.x1", "draw_rect.y1", "draw_rect.x2", "draw_rect.y2"]
    (call "cmd" [u 0x2A] ;; call "data16" [.var "draw_rect.x1"] ;;
      call "data16" [.var "draw_rect.x2"] ;; call "cmd" [u 0x2B] ;;
      call "data16" [.var "draw_rect.y1"] ;; call "data16" [.var "draw_rect.y2"] ;;
      call "cmd" [u 0x2C] ;; .set "draw_rect.hi" (.op1 (.shr 8) (.var "color")) ;;
      Parser.loop "draw_rect.j" (span "draw_rect.y1" "draw_rect.y2")
        (Parser.loop "draw_rect.i" (span "draw_rect.x1" "draw_rect.x2")
          (call "data" [.var "draw_rect.hi"] ;; call "data" [.var "color"])))

def clearScreen (w h : Nat) : Fn :=
  proc "clear_screen" [] (call "draw_rect" [u 0, u 0, op .sub (u w) (u 1), op .sub (u h) (u 1)])

def keyPress : Fn := ⟨"key_press", [], .input "key_press._0u16", .var "key_press._0u16", .u16⟩

/-- The functions of `library w h turns`, in source order. -/
def fns (w h turns : Nat) : List Fn :=
  [mul, send8, cmd, data, data16, wait turns, init, setColor, drawRect, clearScreen w h, keyPress]

/-- `P` starts with the functions of the library. `Lang.step` looks up the first function with a
given name, thus a call of a library function runs the core term of this file. The parser places
the library before the functions of the program. -/
def Has (P : Program) (w h turns : Nat) : Prop := ∃ rest, P.fns = fns w h turns ++ rest

/-! ## The test against the parser -/

deriving instance BEq for Expr, Stmt, Fn

/-- The functions of the parsed library, for a program whose `main` only calls `init()`. -/
def parsed (w h turns : Nat) : Option (List Fn) :=
  (parse "fun main() : unit = init()" (library w h turns)).toOption.map (·.fns)

#guard parsed 320 240 boardTurns == some (fns 320 240 boardTurns)
#guard parsed 8 4 2 == some (fns 8 4 2)

end Lang.Lib
