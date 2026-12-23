import Lemma.Script.Parse

/-! The R2 grammar shares tokens and precedence with the arithmetic parser.
Keep the latter's syntax type closed so its exact cost proof still applies. -/
namespace Lemma.Script.Functions
open Parser

inductive Term where
  | number (span : Span) (n : Nat)
  | boolean (span : Span) (b : Bool)
  | string (span : Span) (units : List UInt16)
  | ref (span : Span) (name : String)
  | group (span : Span) (inner : Term)
  | neg (span : Span) (inner : Term)
  | call (span : Span) (name : String) (arg : Term)
  | binary (span : Span) (op : Op) (left right : Term)
  | branch (span : Span) (condition yes no : Term)
  deriving Repr

def Term.span : Term → Span
  | .number s _ | .boolean s _ | .string s _ | .ref s _ | .group s _ | .neg s _
  | .call s .. | .binary s .. | .branch s .. => s

structure Decl where
  span : Span
  name : String
  param : String
  body : Term
  deriving Repr

structure Print where
  span : Span
  arg : Term
  deriving Repr

structure ScriptBody where
  -- Last declaration wins. Logs remain in source order.
  decls : List Decl
  logs : List Print
  deriving Repr

private def identifier (ts : List Token) : Except Diagnostic (String × List Token) := do
  match (peek ts).kind with
  | .ident name => return (name, ts.drop 1)
  | .console | .log => throw ⟨.unsupported, (peek ts).span, "reserved host name"⟩
  | _ => throw ⟨.syntaxError, (peek ts).span, "expected identifier"⟩

mutual
  private def term : Nat → Nat → List Token → Except Diagnostic (Term × List Token)
    | 0, _, ts => .error (exhausted ts)
    | fuel + 1, prec, ts => do
      let t := peek ts
      let rest := ts.drop 1
      let (left, rest) ← match t.kind with
        | .number n => pure (Term.number t.span n, rest)
        | .stringLiteral units _ => pure (.string t.span units, rest)
        | .boolean b => pure (.boolean t.span b, rest)
        | .bang => do
          let (arg, rest) ← term fuel 3 rest
          pure (.neg ⟨t.span.start, arg.span.stop⟩ arg, rest)
        | .ident name => do
          if (peek rest).kind != .lparen then pure (.ref t.span name, rest)
          else
            if (peek (rest.drop 1)).kind == .rparen then
              throw ⟨.unsupported, t.span, "expected one argument"⟩
            let (arg, rest) ← term fuel 0 (rest.drop 1)
            let (close, rest) ← expect .rparen "')'" rest
            pure (.call ⟨t.span.start, close.span.stop⟩ name arg, rest)
        | .lparen => do
          let (inner, rest) ← term fuel 0 rest
          let (close, rest) ← expect .rparen "')'" rest
          pure (.group ⟨t.span.start, close.span.stop⟩ inner, rest)
        | .plus | .console | .log | .functionKw =>
          throw ⟨.unsupported, t.span, "unsupported expression"⟩
        | _ => throw ⟨.syntaxError, t.span, "expected expression"⟩
      more fuel prec left rest

  private def more : Nat → Nat → Term → List Token → Except Diagnostic (Term × List Token)
    | 0, _, _, ts => .error (exhausted ts)
    | fuel + 1, prec, left, ts => do
      let some (op, level) := infixOp (peek ts).kind | return (left, ts)
      if level < prec then return (left, ts)
      let (right, rest) ← term fuel (level + 1) (ts.drop 1)
      more fuel prec (.binary ⟨left.span.start, right.span.stop⟩ op left right) rest
end

-- Lower a function body with a return on every path to a single term.
-- Only a statement list can supply a fallback after an if without an else.
-- A bare nested arm must not consume the following statement as its own.
private def returning : Nat → Bool → List Token → Except Diagnostic (Term × List Token)
  | 0, _, ts => .error (exhausted ts)
  | fuel + 1, _, ⟨.returnKw, _, _⟩ :: ts => do
    if (peek ts).lineBreakBefore || (peek ts).kind == .semi then
      throw ⟨.unsupported, (peek ts).span, "return requires a same-line expression"⟩
    let (value, ts) ← term (2 * fuel) 0 ts
    let (_, ts) ← expect .semi "';'" ts
    return (value, ts)
  | fuel + 1, _, ⟨.lbrace, _, _⟩ :: ts => do
    let (body, ts) ← returning fuel true ts
    let (_, ts) ← expect .rbrace "'}'" ts
    return (body, ts)
  | fuel + 1, allowTail, ⟨.ifKw, start, _⟩ :: ts => do
    let (_, ts) ← expect .lparen "'('" ts
    let (condition, ts) ← term (2 * fuel) 0 ts
    let (_, ts) ← expect .rparen "')'" ts
    if (peek ts).kind matches .elseKw | .rbrace | .eof then
      throw ⟨.syntaxError, (peek ts).span, "expected statement after condition"⟩
    let (yes, ts) ← returning fuel false ts
    let hasElse := (peek ts).kind == .elseKw
    unless hasElse || allowTail do
      throw ⟨.unsupported, (peek ts).span, "conditional arm must return on both paths"⟩
    let ts := if hasElse then ts.drop 1 else ts
    if hasElse && ((peek ts).kind matches .elseKw | .rbrace | .eof) then
      throw ⟨.syntaxError, (peek ts).span, "expected statement after else"⟩
    let (no, ts) ← returning fuel allowTail ts
    return (.branch ⟨start.start, no.span.stop⟩ condition yes no, ts)
  | _ + 1, _, ts => .error ⟨.unsupported, (peek ts).span, "expected a return on every path"⟩

private def declaration (fuel : Nat) (start : Span) (ts : List Token) :
    Except Diagnostic (Decl × List Token) := do
  let (name, ts) ← identifier ts
  let (_, ts) ← expect .lparen "'('" ts
  if (peek ts).kind == .rparen then
    throw ⟨.unsupported, (peek ts).span, "expected one parameter"⟩
  let (param, ts) ← identifier ts
  let (_, ts) ← expect .rparen "')'" ts
  let (_, ts) ← expect .lbrace "'{'" ts
  let (body, ts) ← returning fuel true ts
  let (close, ts) ← expect .rbrace "'}'" ts
  return (⟨⟨start.start, close.span.stop⟩, name, param, body⟩, ts)

private def statements : Nat → List Token → List Decl → List Print → Except Diagnostic ScriptBody
  | 0, ts, _, _ => .error (exhausted ts)
  | _ + 1, [⟨.eof, _, _⟩], ds, logs => .ok ⟨ds, logs.reverse⟩
  | n + 1, ⟨.semi, _, _⟩ :: ts, ds, logs
  | n + 1, ⟨.lbrace, _, _⟩ :: ⟨.rbrace, _, _⟩ :: ts, ds, logs => statements n ts ds logs
  | n + 1, ⟨.functionKw, s, _⟩ :: ts, ds, logs => do
    let (d, ts) ← declaration n s ts
    statements n ts (d :: ds) logs
  | n + 1, ⟨.console, s, _⟩ :: ts, ds, logs => do
    let (_, ts) ← expect .dot "'.'" ts
    let (_, ts) ← expect .log "log" ts
    let (_, ts) ← expect .lparen "'('" ts
    if (peek ts).kind == .rparen then
      throw ⟨.unsupported, (peek ts).span, "console.log requires one argument"⟩
    let (arg, ts) ← term (2 * n) 0 ts
    let (_, ts) ← expect .rparen "')'" ts
    let (last, ts) ← expect .semi "';'" ts
    statements n ts ds (⟨⟨s.start, last.span.stop⟩, arg⟩ :: logs)
  | _ + 1, ⟨.returnKw, s, _⟩ :: _, _, _ =>
    .error ⟨.syntaxError, s, "return outside function"⟩
  | _ + 1, ⟨.rparen, s, _⟩ :: _, _, _
  | _ + 1, ⟨.rbrace, s, _⟩ :: _, _, _ =>
    .error ⟨.syntaxError, s, "unexpected closing delimiter"⟩
  | _ + 1, ts, _, _ => .error ⟨.unsupported, (peek ts).span, "unsupported statement"⟩

end Lemma.Script.Functions

namespace Lemma.Script

inductive File where
  | arithmetic (p : Program)
  | functions (p : Functions.ScriptBody)

def parseFile (bytes : List UInt8) : Except Diagnostic File := do
  let ts ← tokenize bytes
  match Parser.statements ts.length ts [] with
  | .ok p => return .arithmetic p
  | .error err =>
    if ts.any (fun t => match t.kind with
      | .ident _ | .boolean _ | .stringLiteral .. | .functionKw | .returnKw | .ifKw | .elseKw | .bang => true
      | _ => false) then
      return .functions (← Functions.statements ts.length ts [] [])
    throw err

end Lemma.Script
