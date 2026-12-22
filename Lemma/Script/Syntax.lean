/-! Syntax and source locations for the first Script grammar.
All offsets are zero-based byte positions. The end position is exclusive. -/
namespace Lemma.Script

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

/-- Tokens needed by the expression grammar. Parentheses count as a pair. -/
def Expr.tokens : Expr → Nat
  | .literal .. => 1
  | .group _ e => e.tokens + 2
  | .binary _ _ l r => l.tokens + 1 + r.tokens

/-- Each call adds the six tokens in `console.log( );`. Empty statements
and blocks require no evaluator steps and are absent from the syntax tree. -/
def tokensNeeded : Program → Nat
  | [] => 0
  | s :: rest => s.argument.tokens + 6 + tokensNeeded rest

end Lemma.Script
