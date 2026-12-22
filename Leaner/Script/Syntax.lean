/-! Syntax and source locations for the first Script grammar.
All offsets are zero-based byte positions. The end position is exclusive. -/
namespace Leaner.Script

structure Span where
  start : Nat
  stop : Nat
  deriving Repr, DecidableEq

inductive Op where
  | add | mul
  deriving Repr, DecidableEq

inductive Expr where
  | literal (span : Span) (value : Nat)
  | group (span : Span) (inner : Expr)
  | binary (span : Span) (op : Op) (left right : Expr)
  deriving Repr, DecidableEq

def Expr.span : Expr → Span
  | .literal s _ | .group s _ | .binary s .. => s

structure Log where
  span : Span
  argument : Expr
  deriving Repr, DecidableEq

abbrev Program := List Log

inductive ErrorKind where
  | syntaxError | unsupported | invalidUTF8 | limit
  deriving Repr, DecidableEq

structure Diagnostic where
  kind : ErrorKind
  span : Span
  message : String
  deriving Repr

def maxBytes : Nat := 4096

end Leaner.Script
