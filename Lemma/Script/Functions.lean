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
  deriving Repr

def Term.span : Term → Span
  | .number s _ | .boolean s _ | .string s _ | .ref s _ | .group s _ | .neg s _
  | .call s .. | .binary s .. => s

inductive Stmt where
  | empty (span : Span)
  | block (span : Span) (body : List Stmt)
  | branch (span : Span) (condition : Term) (yes : Stmt) (no : Option Stmt)
  | ret (span : Span) (value : Option Term)
  | print (span : Span) (arg : Term)
  | discard (span : Span) (call : Term)
  deriving Repr

def Stmt.span : Stmt → Span
  | .empty s | .block s .. | .branch s .. | .ret s .. | .print s .. | .discard s .. => s

structure Decl where
  span : Span
  name : String
  param : String
  body : List Stmt
  deriving Repr

structure ScriptBody where
  -- Last declaration wins. Executable statements remain in source order.
  decls : List Decl
  body : List Stmt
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

-- Parse both arms before execution. Recursing on the whole then statement
-- makes an else bind to the nearest unmatched if.
mutual
  private def statement : Nat → Bool → List Token → Except Diagnostic (Stmt × List Token)
    | 0, _, ts => .error (exhausted ts)
    | _ + 1, _, ⟨.semi, s, _⟩ :: ts => .ok (.empty s, ts)
    | fuel + 1, inFunction, ⟨.lbrace, s, _⟩ :: ts => do
      let (body, ts) ← blockBody fuel inFunction ts []
      let (close, ts) ← expect .rbrace "'}'" ts
      return (.block ⟨s.start, close.span.stop⟩ body, ts)
    | fuel + 1, inFunction, ⟨.ifKw, s, _⟩ :: ts => do
      let (_, ts) ← expect .lparen "'('" ts
      let (condition, ts) ← term (2 * fuel) 0 ts
      let (_, ts) ← expect .rparen "')'" ts
      let (yes, ts) ← statement fuel inFunction ts
      if (peek ts).kind != .elseKw then
        return (.branch ⟨s.start, yes.span.stop⟩ condition yes none, ts)
      let (no, ts) ← statement fuel inFunction (ts.drop 1)
      return (.branch ⟨s.start, no.span.stop⟩ condition yes (some no), ts)
    | fuel + 1, inFunction, ⟨.returnKw, s, _⟩ :: ts => do
      unless inFunction do throw ⟨.syntaxError, s, "return outside function"⟩
      if (peek ts).kind == .semi then
        return (.ret ⟨s.start, (peek ts).span.stop⟩ none, ts.drop 1)
      if (peek ts).lineBreakBefore || (peek ts).kind == .rbrace then
        throw ⟨.unsupported, (peek ts).span, "return requires a same-line expression or ';'"⟩
      let (value, ts) ← term (2 * fuel) 0 ts
      let (last, ts) ← expect .semi "';'" ts
      return (.ret ⟨s.start, last.span.stop⟩ (some value), ts)
    | fuel + 1, _, ⟨.console, s, _⟩ :: ts => do
      let (_, ts) ← expect .dot "'.'" ts
      let (_, ts) ← expect .log "log" ts
      let (_, ts) ← expect .lparen "'('" ts
      if (peek ts).kind == .rparen then
        throw ⟨.unsupported, (peek ts).span, "console.log requires one argument"⟩
      let (arg, ts) ← term (2 * fuel) 0 ts
      let (_, ts) ← expect .rparen "')'" ts
      let (last, ts) ← expect .semi "';'" ts
      return (.print ⟨s.start, last.span.stop⟩ arg, ts)
    | fuel + 1, _, ts@(⟨.ident _, s, _⟩ :: ⟨.lparen, _, _⟩ :: _) => do
      let (call, ts) ← term (2 * fuel) 0 ts
      unless call matches .call .. do
        throw ⟨.unsupported, s, "expected a direct call statement"⟩
      let (last, ts) ← expect .semi "';'" ts
      return (.discard ⟨s.start, last.span.stop⟩ call, ts)
    | _ + 1, _, ts =>
      let t := peek ts
      if t.kind matches .elseKw | .rparen | .rbrace | .eof then
        .error ⟨.syntaxError, t.span, "expected statement"⟩
      else .error ⟨.unsupported, t.span, "unsupported statement"⟩

  private def blockBody : Nat → Bool → List Token → List Stmt →
      Except Diagnostic (List Stmt × List Token)
    | 0, _, ts, _ => .error (exhausted ts)
    | fuel + 1, inFunction, ts, acc => do
      if (peek ts).kind == .rbrace then return (acc.reverse, ts)
      let (stmt, ts) ← statement fuel inFunction ts
      blockBody fuel inFunction ts (stmt :: acc)
end

private def declaration (fuel : Nat) (start : Span) (ts : List Token) :
    Except Diagnostic (Decl × List Token) := do
  let (name, ts) ← identifier ts
  let (_, ts) ← expect .lparen "'('" ts
  if (peek ts).kind == .rparen then
    throw ⟨.unsupported, (peek ts).span, "expected one parameter"⟩
  let (param, ts) ← identifier ts
  let (_, ts) ← expect .rparen "')'" ts
  let (_, ts) ← expect .lbrace "'{'" ts
  let (body, ts) ← blockBody fuel true ts []
  let (close, ts) ← expect .rbrace "'}'" ts
  return (⟨⟨start.start, close.span.stop⟩, name, param, body⟩, ts)

private def statements : Nat → List Token → List Decl → List Stmt → Except Diagnostic ScriptBody
  | 0, ts, _, _ => .error (exhausted ts)
  | _ + 1, [⟨.eof, _, _⟩], ds, acc => .ok ⟨ds, acc.reverse⟩
  | n + 1, ⟨.functionKw, s, _⟩ :: ts, ds, acc => do
    let (d, ts) ← declaration n s ts
    statements n ts (d :: ds) acc
  | n + 1, ts, ds, acc => do
    let (stmt, ts) ← statement n false ts
    statements n ts ds (stmt :: acc)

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
      | .lbrace | .ident _ | .boolean _ | .stringLiteral .. | .functionKw | .returnKw | .ifKw | .elseKw | .bang => true
      | _ => false) then
      return .functions (← Functions.statements ts.length ts [] [])
    throw err

end Lemma.Script
