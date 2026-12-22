import Lemma.Script.Lex

/-!
The Script goal accepts zero or more semicolon-terminated console.log
calls. Expressions consist of unsigned decimal integers, parentheses and
left-associative + and * with the usual precedence. Tokens are consumed
through the unique EOF token before the host may run the program.
-/
namespace Lemma.Script
namespace Parser

-- Only tokenize constructs an input stream. Its final token locates EOF.
private def peek (ts : List Token) := ts.headD ⟨.eof, ⟨0, 0⟩, false⟩

private def expect (wanted : Kind) (desc : String) (ts : List Token) : Except Diagnostic (Token × List Token) := do
  let t := peek ts
  if t.kind = wanted then return (t, ts.drop 1)
  if wanted = .semi && (t.kind = .eof || (t.kind = .console && t.lineBreakBefore)) then
    throw ⟨.unsupported, t.span, "explicit semicolon required"⟩
  throw ⟨.syntaxError, t.span, "expected " ++ desc⟩

private def infixOp : Kind → Option (Op × Nat)
  | .plus => some (.add, 1)
  | .star => some (.mul, 2)
  | _ => none

private def exhausted (ts : List Token) : Diagnostic :=
  ⟨.limit, (peek ts).span, "expression nesting limit"⟩

-- Parsing an operand and then inspecting the following operator takes at
-- most two recursive calls per token. Parentheses restart at precedence 0.
mutual
  private def expression : Nat → Nat → List Token → Except Diagnostic (Expr × List Token)
    | 0, _, ts => .error (exhausted ts)
    | fuel + 1, prec, ts => do
      let t := peek ts
      match t.kind with
      | .plus => throw ⟨.unsupported, t.span, "unary plus"⟩
      | .number n => operators fuel prec (.literal t.span n) (ts.drop 1)
      | .lparen =>
        let (inner, rest) ← expression fuel 0 (ts.drop 1)
        let (closing, rest) ← expect .rparen "')'" rest
        operators fuel prec (.group ⟨t.span.start, closing.span.stop⟩ inner) rest
      | _ => throw ⟨.syntaxError, t.span, "expected an integer or '('"⟩

  private def operators : Nat → Nat → Expr → List Token → Except Diagnostic (Expr × List Token)
    | 0, _, _, ts => .error (exhausted ts)
    | fuel + 1, prec, left, ts => do
      let some (op, level) := infixOp (peek ts).kind | return (left, ts)
      if level < prec then return (left, ts)
      let (right, rest) ← expression fuel (level + 1) (ts.drop 1)
      let span := Span.mk left.span.start right.span.stop
      operators fuel prec (.binary span op left right) rest
end

private def statement (fuel : Nat) (ts : List Token) : Except Diagnostic (Log × List Token) := do
  match (peek ts).kind with
  | .number _ | .plus | .lparen | .log | .semi =>
    throw ⟨.unsupported, (peek ts).span, "only console.log statements are supported"⟩
  | _ => pure ()
  let (start, ts) ← expect .console "console" ts
  let (_, ts) ← expect .dot "'.'" ts
  let (_, ts) ← expect .log "log" ts
  let (_, ts) ← expect .lparen "'('" ts
  if (peek ts).kind = .rparen then
    throw ⟨.unsupported, (peek ts).span, "console.log requires one argument"⟩
  let (argument, ts) ← expression (2 * fuel) 0 ts
  let (_, ts) ← expect .rparen "')'" ts
  let (last, ts) ← expect .semi "';'" ts
  return (⟨⟨start.span.start, last.span.stop⟩, argument⟩, ts)

def statements : Nat → List Token → Program → Except Diagnostic Program
  | 0, ts, _ => .error (exhausted ts)
  | _ + 1, [⟨.eof, _, _⟩], acc => .ok acc.reverse
  | fuel + 1, ⟨.semi, _, _⟩ :: ts, acc => statements fuel ts acc
  | fuel + 1, ⟨.lbrace, _, _⟩ :: ⟨.rbrace, _, _⟩ :: ts, acc => statements fuel ts acc
  | _ + 1, ⟨.lbrace, span, _⟩ :: _, _ =>
    .error ⟨.unsupported, span, "only empty blocks are supported"⟩
  | fuel + 1, ts, acc => do
    let (stmt, rest) ← statement fuel ts
    statements fuel rest (stmt :: acc)

end Parser

def parse (bytes : List UInt8) : Except Diagnostic Program := do
  let tokens ← tokenize bytes
  Parser.statements tokens.length tokens []

end Lemma.Script
