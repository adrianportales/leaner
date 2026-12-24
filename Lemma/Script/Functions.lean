import Lemma.Script.Parse

/-! The R2 grammar shares tokens and precedence with the arithmetic parser.
Keep the latter's syntax type closed so its exact cost proof still applies. -/
namespace Lemma.Script.Functions
open Parser

inductive Term where
  | number (span : Span) (n : Nat)
  | boolean (span : Span) (b : Bool)
  | string (span : Span) (units : List UInt16)
  | literal (span : Span) (array : Bool) (items : List (String × Term))
  | property (span : Span) (base : Term) (key : String)
  | undefinedLit (span : Span)
  | nullLit (span : Span)
  | assign (span : Span) (name : String) (op : AssignOp) (rhs : Term)
  | ref (span : Span) (name : String)
  | group (span : Span) (inner : Term)
  | neg (span : Span) (inner : Term)
  | call (span : Span) (name : String) (arg : Term)
  | errorClass (span : Span) (name base : String)
  | construct (span : Span) (name : String) (arg : Term)
  | instanceOf (span : Span) (lhs rhs : Term)
  | binary (span : Span) (op : Op) (left right : Term)
  deriving Repr

def Term.span : Term → Span
  | .number s _ | .boolean s _ | .string s _ | .ref s _ | .group s _ | .neg s _
  | .literal s .. | .property s .. | .errorClass s .. | .construct s .. | .instanceOf s ..
  | .undefinedLit s | .nullLit s | .assign s .. | .call s .. | .binary s .. => s

-- Patterns compile to an ordered sequence. A selection saves its source
-- until pop, so nested defaults can suspend evaluation for a function call.
inductive Action where
  | bind (span : Span) (name : String)
  | fallback (expr : Term)
  | iterate | requireObject
  | element (index : Nat)
  | get (span : Span) (key : String)
  | arrayRest (index : Nat)
  | objectRest (keys : List String)
  | pop
  deriving Repr

abbrev Pattern := List Action

def names (p : Pattern) : List String :=
  p.filterMap fun
    | .bind _ name => some name
    | _ => none

inductive Stmt where
  | empty (span : Span)
  | block (span : Span) (body : List Stmt)
  | branch (span : Span) (condition : Term) (yes : Stmt) (no : Option Stmt)
  | ret (span : Span) (value : Option Term)
  | unpack (span : Span) (target : Pattern) (rhs : Term)
  | declare (span : Span) (target : Pattern) (writable : Bool) (init : Option Term)
  | print (span : Span) (arg : Term)
  | raise (span : Span) (value : Term)
  | protect (span : Span) (body : List Stmt) (handler : Option (Pattern × List Stmt))
      (cleanup : Option (List Stmt))
  | setField (span : Span) (key : String) (rhs : Term)
  | hostTry (span : Span) (ctor : String) (callback : Option String) (body : List Stmt)
      (ownStrict : Bool) (message : Option Term)
  | hostCall (span : Span) (name : String) (args : List Term)
  | discard (span : Span) (call : Term)
  deriving Repr

def Stmt.span : Stmt → Span
  | .empty s | .block s .. | .branch s .. | .ret s .. | .print s .. | .discard s .. => s
  | .unpack s .. | .declare s .. | .hostCall s .. | .hostTry s .. | .raise s ..
  | .protect s .. | .setField s .. => s

structure Decl where
  span : Span
  name : String
  param : Pattern
  body : List Stmt
  strict : Bool
  deriving Repr

structure ScriptBody where
  -- Last declaration wins. Executable statements remain in source order.
  decls : List Decl
  body : List Stmt
  strict : Bool
  deriving Repr

private def identifier (ts : List Token) : Except Diagnostic (String × List Token) := do
  match (peek ts).kind with
  | .ident name => return (name, ts.drop 1)
  | .console | .log => throw ⟨.unsupported, (peek ts).span, "reserved host name"⟩
  | _ => throw ⟨.syntaxError, (peek ts).span, "expected identifier"⟩

private def staticKey (t : Token) : Except Diagnostic String := do
  match t.kind with
  | .ident name => return name
  | .number n => return toString n
  | .stringLiteral units _ =>
    if units.any (fun u => 0xd800 ≤ u && u ≤ 0xdfff) then
      throw ⟨.unsupported, t.span, "surrogate in property key"⟩
    return Strings.display units
  | .lbracket => throw ⟨.unsupported, t.span, "computed property"⟩
  | _ => throw ⟨.syntaxError, t.span, "expected property name"⟩

private def closeKind (array : Bool) := if array then Kind.rbracket else Kind.rbrace

mutual
  private def term : Nat → Nat → List Token → Except Diagnostic (Term × List Token)
    | 0, _, ts => .error (exhausted ts)
    | fuel + 1, prec, ts => do
      let t := peek ts
      let rest := ts.drop 1
      let (left, rest) ← match t.kind with
        | .number n => pure (Term.number t.span n, rest)
        | .stringLiteral units _ => pure (.string t.span units, rest)
        | .lbracket | .lbrace => items fuel t.span (t.kind == .lbracket) rest []
        | .nullLit => pure (.nullLit t.span, rest)
        | .boolean b => pure (.boolean t.span b, rest)
        | .bang => do
          let (arg, rest) ← term fuel 3 rest
          pure (.neg ⟨t.span.start, arg.span.stop⟩ arg, rest)
        | .newKw => do
          unless (peek rest).kind matches .ident _ do
            throw ⟨.unsupported, t.span, "complex constructor target"⟩
          let (name, tail) ← identifier rest
          if (peek tail).kind != .lparen then
            if (peek tail).kind == .dot || (peek tail).kind == .lbracket then
              throw ⟨.unsupported, t.span, "member constructor"⟩
            pure (.construct ⟨t.span.start, (peek rest).span.stop⟩ name (.undefinedLit t.span), tail)
          else
            let (arg, tail) ← if (peek (tail.drop 1)).kind == .rparen then
                pure (Term.undefinedLit t.span, tail.drop 1)
              else term fuel 0 (tail.drop 1)
            if (peek tail).kind == .comma then
              throw ⟨.unsupported, t.span, "multiple constructor arguments"⟩
            let (close, tail) ← expect .rparen "')'" tail
            pure (.construct ⟨t.span.start, close.span.stop⟩ name arg, tail)
        | .thisKw => throw ⟨.unsupported, t.span, "this outside constructor field assignment"⟩
        | .ident name => do
          if ["eval", "arguments"].contains name && (peek rest).kind.assignment?.isNone then
            throw ⟨.unsupported, t.span, "eval and arguments values"⟩
          if (peek rest).kind != .lparen then pure (.ref t.span name, rest)
          else
            let (arg, rest) ← if (peek (rest.drop 1)).kind == .rparen then
                pure (Term.undefinedLit t.span, rest.drop 1)
              else term fuel 0 (rest.drop 1)
            let (close, rest) ← expect .rparen "')'" rest
            pure (.call ⟨t.span.start, close.span.stop⟩ name arg, rest)
        | .lparen => do
          let (inner, rest) ← term fuel 0 rest
          let (close, rest) ← expect .rparen "')'" rest
          pure (.group ⟨t.span.start, close.span.stop⟩ inner, rest)
        | .plus | .console | .log | .functionKw | .classKw =>
          throw ⟨.unsupported, t.span, "unsupported expression"⟩
        | _ => throw ⟨.syntaxError, t.span, "expected expression"⟩
      more fuel prec left rest

  private def more : Nat → Nat → Term → List Token → Except Diagnostic (Term × List Token)
    | 0, _, _, ts => .error (exhausted ts)
    | fuel + 1, prec, left, ts => do
      if (peek ts).kind == .dot || (peek ts).kind == .lbracket then
        let key := peek (ts.drop 1)
        let dot := (peek ts).kind == .dot
        unless (if dot then key.kind matches .ident _ else key.kind matches .number _ | .stringLiteral ..) do
          throw ⟨.unsupported, key.span, "expected static member name"⟩
        let (last, tail) ← if dot then pure (key, ts.drop 2)
          else expect .rbracket "']'" (ts.drop 2)
        let access := Term.property ⟨left.span.start, last.span.stop⟩ left (← staticKey key)
        if (peek tail).kind == .lparen then
          throw ⟨.unsupported, access.span, "method call"⟩
        more fuel prec access tail
      else if prec == 0 && (peek ts).kind == .instanceOfKw then
        let (rhs, rest) ← term fuel 1 (ts.drop 1)
        more fuel prec (.instanceOf ⟨left.span.start, rhs.span.stop⟩ left rhs) rest
      else if prec == 0 && (peek ts).kind.assignment?.isSome then
        let op := (peek ts).kind.assignment?.getD .set
        if left matches .property .. then
          throw ⟨.unsupported, left.span, "property assignment"⟩
        let .ref _ name := left
          | throw ⟨.syntaxError, left.span, "invalid assignment target"⟩
        let (rhs, rest) ← term fuel 0 (ts.drop 1)
        return (.assign ⟨left.span.start, rhs.span.stop⟩ name op rhs, rest)
      else
        let some (op, level) := infixOp (peek ts).kind | return (left, ts)
        if level < prec then return (left, ts)
        let (right, rest) ← term fuel (level + 1) (ts.drop 1)
        more fuel prec (.binary ⟨left.span.start, right.span.stop⟩ op left right) rest

  private def items : Nat → Span → Bool → List Token → List (String × Term) →
      Except Diagnostic (Term × List Token)
    | 0, _, _, ts, _ => .error (exhausted ts)
    | fuel + 1, start, array, ts, acc => do
      let t := peek ts
      if t.kind == closeKind array then
        return (.literal ⟨start.start, t.span.stop⟩ array acc.reverse, ts.drop 1)
      if t.kind == .spread || (array && t.kind == .comma) then
        throw ⟨.unsupported, t.span, "spread or sparse literal"⟩
      let key ← if array then pure "" else staticKey t
      if !array then
        let following := (peek (ts.drop 1)).kind
        if following == .lparen || (["get", "set", "async"].contains key &&
            (following matches .lbracket | .ident _ | .stringLiteral .. | .number _)) then
          throw ⟨.unsupported, t.span, "object method or accessor"⟩
      let (value, rest) ← if array then term fuel 0 ts
        else if (peek (ts.drop 1)).kind == .colon then do
          if key == "__proto__" then
            throw ⟨.unsupported, t.span, "prototype setter"⟩
          term fuel 0 (ts.drop 2)
        else do
          let (name, rest) ← identifier ts
          pure (.ref t.span name, rest)
      let sep := peek rest
      unless sep.kind == .comma || sep.kind == closeKind array do
        throw ⟨.syntaxError, sep.span, "expected comma or end of literal"⟩
      items fuel start array (if sep.kind == .comma then rest.drop 1 else rest) ((key, value) :: acc)
end

mutual
  private def pattern : Nat → List Token → Except Diagnostic (Pattern × List Token)
    | 0, ts => .error (exhausted ts)
    | fuel + 1, ts => do
      let t := peek ts
      let array := t.kind == .lbracket
      if array || t.kind == .lbrace then
        let first := if array then Action.iterate else Action.requireObject
        entries fuel array (ts.drop 1) 0 [] [first]
      else
        let (name, rest) ← identifier ts
        return ([.bind t.span name], rest)

  private def entries : Nat → Bool → List Token → Nat → List String → Pattern →
      Except Diagnostic (Pattern × List Token)
    | 0, _, ts, _, _, _ => .error (exhausted ts)
    | fuel + 1, array, ts, index, keys, rev => do
      let t := peek ts
      if t.kind == closeKind array then return (rev.reverse, ts.drop 1)
      if array && t.kind == .comma then
        return ← entries fuel array (ts.drop 1) (index + 1) keys rev
      if t.kind == .spread then
        let action := if array then Action.arrayRest index else Action.objectRest keys
        let (target, rest) ← pattern fuel (ts.drop 1)
        unless array || (target matches [.bind ..]) do
          throw ⟨.syntaxError, t.span, "expected object rest identifier"⟩
        unless (peek rest).kind == closeKind array do
          throw ⟨.syntaxError, (peek rest).span, "rest must be last without an initializer or comma"⟩
        return ((action :: rev).reverse ++ target ++ [.pop], rest.drop 1)
      let key ← if array then pure "" else staticKey t
      let (target, rest) ← if array then pattern fuel ts
        else if (peek (ts.drop 1)).kind == .colon then pattern fuel (ts.drop 2)
        else do
          let (name, rest) ← identifier ts
          pure ([Action.bind t.span name], rest)
      let rev := (if array then Action.element index else Action.get t.span key) :: rev
      let (rev, rest) ← if (peek rest).kind == .assign then do
          let (expr, rest) ← term (2 * fuel) 0 (rest.drop 1)
          pure (Action.fallback expr :: rev, rest)
        else pure (rev, rest)
      let rev := Action.pop :: target.reverse ++ rev
      let sep := peek rest
      unless sep.kind == .comma || sep.kind == closeKind array do
        throw ⟨.syntaxError, sep.span, "expected comma or end of pattern"⟩
      entries fuel array (if sep.kind == .comma then rest.drop 1 else rest)
        (index + 1) (if array then keys else key :: keys) rev
end

-- A binding list contributes one initialization step per name, in source
-- order. The surrounding statement list accumulates these in reverse.
private def bindings (writable : Bool) : Nat → List Token → List Stmt →
    Except Diagnostic (List Stmt × List Token)
  | 0, ts, _ => .error (exhausted ts)
  | fuel + 1, ts, acc => do
    let token := peek ts
    let (target, ts) ← pattern (2 * fuel) ts
    let (init, ts) ← if (peek ts).kind == .assign then do
        let (rhs, ts) ← term (2 * fuel) 0 (ts.drop 1)
        pure (some rhs, ts)
      else do
        unless writable && (target matches [.bind ..]) do
          throw ⟨.syntaxError, token.span, "declaration requires an initializer"⟩
        pure (none, ts)
    let span : Span := ⟨token.span.start, (init.map (·.span.stop)).getD token.span.stop⟩
    let acc := Stmt.declare span target writable init :: acc
    if (peek ts).kind == .comma then
      bindings writable fuel (ts.drop 1) acc
    else
      let (_, ts) ← expect .semi "';'" ts
      return (acc, ts)

-- Check the entire scope, including declarations following a return or in
-- a block that will never run. Nested blocks validate their own names.
private def checkBindings (body : List Stmt) (reserved : List String) :
    Except Diagnostic Unit := do
  let mut names := reserved
  for stmt in body do
    if let .declare _ target .. := stmt then
      for action in target do
        if let .bind span name := action then
          if names.contains name then
            throw ⟨.syntaxError, span, "duplicate binding " ++ name⟩
          names := name :: names

private def hostArgs : Nat → List Token → List Term → Except Diagnostic (List Term × List Token)
  | 0, ts, _ => .error (exhausted ts)
  | fuel + 1, ts, acc => do
    if (peek ts).kind == .rparen then return (acc.reverse, ts.drop 1)
    let (arg, ts) ← term (2 * fuel) 0 ts
    if (peek ts).kind == .comma then
      hostArgs fuel (ts.drop 1) (arg :: acc)
    else
      let (_, ts) ← expect .rparen "')'" ts
      return ((arg :: acc).reverse, ts)

-- Only unescaped string literal statements in the directive prologue can
-- activate strict mode. Keep later strings and ordinary blocks independent.
private def directives : List Token → Bool × List Token
  | ⟨.stringLiteral units escaped, _, _⟩ :: ⟨.semi, _, _⟩ :: rest =>
    let (strict, tail) := directives rest
    (strict || (!escaped && units == "use strict".toList.map (·.toNat.toUInt16)), tail)
  | ts => (false, ts)

-- Check the complete region, including unexecuted branches. Property names
-- after a dot or before an object colon are not identifier references.
private def strictNames (ts : List Token) (stop : Nat) : Except Diagnostic Unit := do
  let mut afterDot := false
  for (t, following) in ts.zip (ts.drop 1) do
    if t.span.start >= stop then break
    unless afterDot || following.kind == .colon do
      match t.kind with
      | .ident name =>
        if ["implements", "interface", "package", "private", "protected", "public",
            "static", "yield", "arguments", "eval"].contains name then
          throw ⟨.syntaxError, t.span, "invalid strict mode identifier " ++ name⟩
      | .withKw => throw ⟨.syntaxError, t.span, "with is forbidden in strict mode"⟩
      | _ => pure ()
    afterDot := t.kind == .dot

-- Parse both arms before execution. Recursing on the whole then statement
-- makes an else bind to the nearest unmatched if.
mutual
  private def statement : Nat → Bool → List Token → Except Diagnostic (Stmt × List Token)
    | 0, _, ts => .error (exhausted ts)
    | _ + 1, _, ⟨.stringLiteral .., s, _⟩ :: ⟨.semi, _, _⟩ :: ts => .ok (.empty s, ts)
    | _ + 1, _, ⟨.semi, s, _⟩ :: ts => .ok (.empty s, ts)
    | fuel + 1, inFunction, ⟨.lbrace, s, _⟩ :: ts => do
      let (body, ts) ← blockBody fuel inFunction ts []
      let (close, ts) ← expect .rbrace "'}'" ts
      checkBindings body []
      return (.block ⟨s.start, close.span.stop⟩ body, ts)
    | _ + 1, _, ⟨.lexical _, s, _⟩ :: _ =>
      .error ⟨.syntaxError, s, "lexical declaration requires a block here"⟩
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
    | fuel + 1, inFunction, ⟨.tryKw, s, _⟩ :: ts => do
      let (_, ts) ← expect .lbrace "'{'" ts
      let (body, ts) ← blockBody fuel inFunction ts []
      let (_, ts) ← expect .rbrace "'}'" ts
      checkBindings body []
      let (handler, close, ts) ← if (peek ts).kind == .catchKw then do
          let ts := ts.drop 1
          let (target, ts) ← if (peek ts).kind == .lparen then do
              let (target, ts) ← pattern (2 * fuel) (ts.drop 1)
              unless (names target).Nodup do
                throw ⟨.syntaxError, s, "duplicate catch binding"⟩
              let (_, ts) ← expect .rparen "')'" ts
              pure (target, ts)
            else pure ([], ts)
          let (_, ts) ← expect .lbrace "'{'" ts
          let (code, ts) ← blockBody fuel inFunction ts []
          let (close, ts) ← expect .rbrace "'}'" ts
          checkBindings code (names target)
          pure (some (target, code), close, ts)
        else pure (none, peek ts, ts)
      if (peek ts).kind != .finallyKw then
        if handler.isNone then throw ⟨.syntaxError, close.span, "expected catch or finally"⟩
        return (.protect ⟨s.start, close.span.stop⟩ body handler none, ts)
      let (_, ts) ← expect .lbrace "'{'" (ts.drop 1)
      let (cleanup, ts) ← blockBody fuel inFunction ts []
      let (close, ts) ← expect .rbrace "'}'" ts
      checkBindings cleanup []
      return (.protect ⟨s.start, close.span.stop⟩ body handler (some cleanup), ts)
    | fuel + 1, _, ⟨.throwKw, s, _⟩ :: ts => do
      if (peek ts).lineBreakBefore then throw ⟨.syntaxError, s, "newline after throw"⟩
      let (value, ts) ← term (2 * fuel) 0 ts
      let (last, ts) ← expect .semi "';'" ts
      return (.raise ⟨s.start, last.span.stop⟩ value, ts)
    | fuel + 1, _, ⟨.thisKw, s, _⟩ :: ⟨.dot, _, _⟩ :: ⟨.ident key, _, _⟩ :: ⟨.assign, _, _⟩ :: ts => do
      if ["__proto__", "constructor"].contains key then
        throw ⟨.unsupported, s, "constructor or prototype mutation"⟩
      let (value, ts) ← term (2 * fuel) 0 ts
      let (last, ts) ← expect .semi "';'" ts
      return (.setField ⟨s.start, last.span.stop⟩ key value, ts)
    | fuel + 1, _, ⟨.hostFn "assert", s, _⟩ :: ⟨.dot, _, _⟩ ::
        ⟨.ident "throws", _, _⟩ :: ts => do
      let (_, ts) ← expect .lparen "'('" ts
      let (ctor, ts) ← identifier ts
      let (_, ts) ← expect .comma "','" ts
      let (callback, body, ownStrict, ts) ← match ts with
        | ⟨.ident name, _, _⟩ :: tail => pure (some name, [], false, tail)
        | _ => do
          let arrow := (peek ts).kind != .functionKw
          let (_, ts) ← expect .lparen "'('" (if arrow then ts else ts.drop 1)
          let (_, ts) ← expect .rparen "')'" ts
          if arrow && (peek ts).lineBreakBefore then
            throw ⟨.syntaxError, (peek ts).span, "newline before arrow"⟩
          let ts ← if arrow then do pure (← expect .arrow "'=>'" ts).2 else pure ts
          if arrow && (peek ts).kind != .lbrace then
            let (value, tail) ← term (2 * fuel) 0 ts
            pure (none, [Stmt.ret value.span (some value)], false, tail)
          else
            let (_, start) ← expect .lbrace "'{'" ts
            let (strict, code) := directives start
            let (body, tail) ← blockBody fuel true code []
            let (close, tail) ← expect .rbrace "'}'" tail
            if strict then strictNames start close.span.stop
            checkBindings body []
            pure (none, body, strict, tail)
      let (message, ts) ← if (peek ts).kind == .comma then do
          let (message, ts) ← term (2 * fuel) 0 (ts.drop 1)
          pure (some message, ts)
        else pure (none, ts)
      let (_, ts) ← expect .rparen "')'" ts
      let (last, ts) ← expect .semi "';'" ts
      return (.hostTry ⟨s.start, last.span.stop⟩ ctor callback body ownStrict message, ts)
    | fuel + 1, _, ⟨.hostFn name, s, _⟩ :: ts => do
      let (name, ts) ← if (peek ts).kind == .dot then do
          let (method, ts) ← identifier (ts.drop 1)
          pure (name ++ "." ++ method, ts)
        else pure (name, ts)
      let (_, ts) ← expect .lparen "'('" ts
      let (args, ts) ← hostArgs fuel ts []
      let (last, ts) ← expect .semi "';'" ts
      return (.hostCall ⟨s.start, last.span.stop⟩ name args, ts)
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
    | _ + 1, _, ⟨.lparen, _, _⟩ :: ⟨.functionKw, s, _⟩ :: _ =>
      .error ⟨.unsupported, s, "function expression"⟩
    | _ + 1, _, ⟨.ident _, s, _⟩ :: ⟨.colon, _, _⟩ :: _ =>
      .error ⟨.unsupported, s, "labeled statement"⟩
    | fuel + 1, _, ts@(⟨.lbracket, _, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.lparen, _, _⟩ :: _) => do
      let start := peek ts
      let grouped := start.kind == .lparen
      let (target, ts) ← pattern (2 * fuel) (if grouped then ts.drop 1 else ts)
      let (_, ts) ← expect .assign "'='" ts
      let (rhs, ts) ← term (2 * fuel) 0 ts
      let ts ← if grouped then do pure (← expect .rparen "')'" ts).2 else pure ts
      let (last, ts) ← expect .semi "';'" ts
      return (.unpack ⟨start.span.start, last.span.stop⟩ target rhs, ts)
    | fuel + 1, _, ts@(⟨.nullLit, s, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.newKw, s, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.ident _, s, _⟩ :: _) => do
      let (call, ts) ← term (2 * fuel) 0 ts
      unless call matches .call .. | .assign .. | .ref .. | .construct .. | .property .. do
        throw ⟨.unsupported, s, "unsupported expression statement"⟩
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
    | fuel + 1, inFunction, ⟨.lexical writable, _, _⟩ :: ts, acc => do
      let (acc, ts) ← bindings writable fuel ts acc
      blockBody fuel inFunction ts acc
    | fuel + 1, inFunction, ts, acc => do
      if (peek ts).kind == .rbrace then return (acc.reverse, ts)
      let (stmt, ts) ← statement fuel inFunction ts
      blockBody fuel inFunction ts (stmt :: acc)
end

private def declaration (strict : Bool) (fuel : Nat) (start : Span) (ts : List Token) :
    Except Diagnostic (Decl × List Token) := do
  let region := ts
  let (name, ts) ← identifier ts
  if name == "undefined" then
    throw ⟨.unsupported, start, "restricted global function name"⟩
  let (_, ts) ← expect .lparen "'('" ts
  let (param, ts) ← if (peek ts).kind == .rparen then pure ([], ts) else pattern (2 * fuel) ts
  unless (names param).Nodup do
    throw ⟨.syntaxError, start, "duplicate parameter binding"⟩
  let (_, ts) ← expect .rparen "')'" ts
  let (_, ts) ← expect .lbrace "'{'" ts
  let (ownStrict, ts) := directives ts
  if ownStrict && !(param matches [] | [.bind ..]) then
    throw ⟨.syntaxError, start, "strict directive with non-simple parameters"⟩
  let (body, ts) ← blockBody fuel true ts []
  let (close, ts) ← expect .rbrace "'}'" ts
  if ownStrict && !strict then strictNames region close.span.stop
  checkBindings body (names param)
  return (⟨⟨start.start, close.span.stop⟩, name, param, body, strict || ownStrict⟩, ts)

private def statements (strict : Bool) : Nat → List Token → List Decl → List Stmt → Except Diagnostic ScriptBody
  | 0, ts, _, _ => .error (exhausted ts)
  | _ + 1, [⟨.eof, _, _⟩], ds, acc => do
    let body := acc.reverse
    checkBindings body ("undefined" :: ds.map (·.name))
    return ⟨ds, body, strict⟩
  | n + 1, ⟨.lexical writable, _, _⟩ :: ts, ds, acc => do
    let (acc, ts) ← bindings writable n ts acc
    statements strict n ts ds acc
  | n + 1, ⟨.classKw, s, _⟩ :: ts, ds, acc => do
    -- The default derived constructor forwards its argument to the base.
    -- Like let, the class binding is uninitialized until this statement.
    let region := ts
    let (name, ts) ← identifier ts
    unless (peek ts).kind == .extendsKw && ((peek (ts.drop 1)).kind matches .ident _) do
      throw ⟨.unsupported, s, "expected an error subclass"⟩
    let (base, ts) ← identifier (ts.drop 1)
    unless (peek ts).kind == .lbrace && (peek (ts.drop 1)).kind == .rbrace do
      throw ⟨.unsupported, s, "only default error subclass constructors are supported"⟩
    let span := Span.mk s.start (peek (ts.drop 1)).span.stop
    strictNames region span.stop
    let decl := Stmt.declare span [.bind s name] true (some (.errorClass span name base))
    statements strict n (ts.drop 2) ds (decl :: acc)
  | n + 1, ⟨.functionKw, s, _⟩ :: ts, ds, acc => do
    let (d, ts) ← declaration strict n s ts
    statements strict n ts (d :: ds) acc
  | n + 1, ts, ds, acc => do
    let (stmt, ts) ← statement n false ts
    statements strict n ts ds (stmt :: acc)

def parseBody (ts : List Token) : Except Diagnostic ScriptBody := do
  let (strict, body) := directives ts
  if strict && body.any (·.kind == .withKw) then strictNames body (peek body.reverse).span.stop
  let script ← statements strict body.length body [] []
  if strict then strictNames body (peek body.reverse).span.stop
  return script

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
    -- Only the Test262 embedding accepts arrows as host callbacks.
    if let some token := ts.find? (·.kind == .arrow) then
      throw ⟨.unsupported, token.span, "arrow expression"⟩
    if ts.any (fun t => match t.kind with
      | .lbracket | .nullLit | .compound _ | .lbrace | .ident _ | .boolean _ | .stringLiteral .. | .lexical _
      | .functionKw | .returnKw | .ifKw | .elseKw | .bang | .throwKw | .tryKw | .newKw | .classKw => true
      | _ => false) then
      return .functions (← Functions.parseBody ts)
    throw err

end Lemma.Script
