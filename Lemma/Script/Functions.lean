import Lemma.Script.Parse
import Lemma.Script.Data

/-! The R2 grammar shares tokens and precedence with the arithmetic parser.
Keep the latter's syntax type closed so its exact cost proof still applies. -/
namespace Lemma.Script.Functions
open Parser

inductive Key (α : Type) where
  | named (key : String)
  | computed (expr : α)
  | privateName (name : String)
  deriving Repr

inductive LiteralKind where
  | object | array | arguments
  deriving Repr

inductive Term where
  | functionExpr (span : Span) (index : Nat) (inferred : String) (strict : Bool)
  | invoke (span : Span) (callee args : Term)
  | computedItem (span : Span) (key value : Term)
  | accessor (span : Span) (index : Nat) (key : String) (setter strict : Bool)
  | hasProperty (span : Span) (lhs rhs : Term)
  | classExpr (span : Span) (index : Nat) (inferred : String)
  | newExpr (span : Span) (callee args : Term)
  | privateIn (span : Span) (key : String) (rhs : Term)
  | number (span : Span) (n : Nat)
  | boolean (span : Span) (b : Bool)
  | string (span : Span) (units : List UInt16)
  | literal (span : Span) (kind : LiteralKind) (items : List (String × Term))
  | property (span : Span) (base : Term) (key : Key Term)
  | undefinedLit (span : Span)
  | nullLit (span : Span)
  | assign (span : Span) (name : String) (op : AssignOp) (rhs : Term)
  | ref (span : Span) (name : String)
  | group (span : Span) (inner : Term)
  | delete (span : Span) (base : Term) (key : Key Term)
  | neg (span : Span) (inner : Term)
  | call (span : Span) (name : String) (arg : Term)
  | fieldAssign (span : Span) (base : Term) (key : Key Term) (op : AssignOp) (rhs : Term) (fromSuper : Bool)
  | superProperty (span : Span) (key : Key Term)
  | receiver (span : Span)
  | superCall (span : Span) (args : Term)
  | methodCall (span : Span) (base : Term) (key : Key Term) (args : Term) (fromSuper : Bool)
  | construct (span : Span) (name : String) (arg : Term)
  | instanceOf (span : Span) (lhs rhs : Term)
  | binary (span : Span) (op : Op) (left right : Term)
  deriving Repr

def Term.span : Term → Span
  | .functionExpr s .. | .invoke s .. | .computedItem s .. => s
  | .accessor s .. | .hasProperty s .. | .delete s .. | .classExpr s .. | .newExpr s .. | .privateIn s .. => s
  | .number s _ | .boolean s _ | .string s _ | .ref s _ | .group s _ | .neg s _
  | .literal s .. | .property s .. | .receiver s | .superProperty s .. | .fieldAssign s .. | .superCall s .. | .methodCall s .. | .construct s .. | .instanceOf s ..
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

inductive Member (α : Type) (κ : Type := String) where
  | constructor (param : Pattern) (body : List α)
  -- Access is none for a method, false for a getter and true for a setter.
  | privateFn (isStatic : Bool) (name : String) (access : Option Bool) (param : Pattern) (body : List α)
  | privateField (isStatic : Bool) (name : String) (init : Term)
  | accessor (isStatic setter : Bool) (key : κ) (param : Pattern) (body : List α)
  | method (isStatic : Bool) (key : κ) (param : Pattern) (body : List α)
  | field (isStatic : Bool) (key : κ) (init : Term)
  | staticBlock (span : Span) (body : List α)
  deriving Repr

def Member.privateName? : Member α κ → Option String
  | .privateField _ name _ | .privateFn _ name .. => some name
  | _ => none

inductive Stmt where
  | initPrivate (span : Span) (key : String) (rhs : Term)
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
  | setField (span : Span) (key : PropKey) (rhs : Term)
  | hostTry (span : Span) (ctor : String) (callback : Option Term) (body : List Stmt)
      (ownStrict : Bool) (message : Option Term)
  | hostCall (span : Span) (name : String) (args : List Term)
  | discard (span : Span) (call : Term)
  deriving Repr

def Stmt.span : Stmt → Span
  | .empty s | .block s .. | .branch s .. | .ret s .. | .print s .. | .discard s .. => s
  | .unpack s .. | .declare s .. | .hostCall s .. | .hostTry s .. | .raise s ..
  | .protect s .. | .setField s .. | .initPrivate s .. => s

structure Decl where
  span : Span
  name : String
  param : Pattern
  body : List Stmt
  strict : Bool
  deriving Repr

structure ClassSpec where
  name : Option String
  base : Option String
  members : List (Member Stmt (Key Term))
  freePrivate : List (String × Span)
  deriving Repr

structure ScriptBody where
  -- Last declaration wins. Executable statements remain in source order.
  decls : List Decl
  body : List Stmt
  strict : Bool
  templates : Array ClassSpec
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

def inferName (name : String) : Term → Term
  | .classExpr span index _ => .classExpr span index name
  | .functionExpr span index _ strict => .functionExpr span index name strict
  | .group span inner => .group span (inferName name inner)
  | e => e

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
        | .deleteKw => do
          let (arg, tail) ← term fuel 3 rest
          let .property _ base key := arg
            | throw ⟨.unsupported, t.span, "delete requires an ordinary property"⟩
          if key matches .privateName _ then throw ⟨.syntaxError, t.span, "delete private name"⟩
          pure (.delete ⟨t.span.start, arg.span.stop⟩ base key, tail)
        | .bang => do
          let (arg, rest) ← term fuel 3 rest
          pure (.neg ⟨t.span.start, arg.span.stop⟩ arg, rest)
        | .functionBody index strict => pure (.functionExpr t.span index "" strict, rest)
        | .classBody index _ => pure (.classExpr t.span index "", rest)
        | .privateName key => do
          let (_, rest) ← expect .inKw "'in'" rest
          let (rhs, tail) ← term fuel 1 rest
          pure (.privateIn ⟨t.span.start, rhs.span.stop⟩ key rhs, tail)
        | .newKw => do
          if (peek rest).kind matches .classBody .. | .functionBody .. | .lparen then
            let (callee, tail) ← match (peek rest).kind with
              | .functionBody index strict => pure (Term.functionExpr (peek rest).span index "" strict, rest.drop 1)
              | .classBody index _ => pure (Term.classExpr (peek rest).span index "", rest.drop 1)
              | _ => do
                let (expr, tail) ← term fuel 0 (rest.drop 1)
                let (_, tail) ← expect .rparen "')'" tail
                pure (expr, tail)
            if (peek tail).kind != .lparen then
              pure (.newExpr ⟨t.span.start, callee.span.stop⟩ callee (.literal t.span .arguments []), tail)
            else
              let (args, tail) ← arguments fuel (peek tail).span (tail.drop 1) []
              pure (.newExpr ⟨t.span.start, args.span.stop⟩ callee args, tail)
          else
            unless (peek rest).kind matches .ident _ do
              throw ⟨.unsupported, t.span, "complex constructor target"⟩
            let (name, tail) ← identifier rest
            if (peek tail).kind != .lparen then
              if (peek tail).kind == .dot || (peek tail).kind == .lbracket then
                throw ⟨.unsupported, t.span, "member constructor"⟩
              pure (.construct ⟨t.span.start, (peek rest).span.stop⟩ name (.literal t.span .arguments []), tail)
            else
              let (args, tail) ← arguments fuel (peek tail).span (tail.drop 1) []
              pure (.construct ⟨t.span.start, args.span.stop⟩ name args, tail)
        | .thisKw => pure (.receiver t.span, rest)
        | .superKw => do
          if (peek rest).kind == .lparen then
            let (args, tail) ← arguments fuel (peek rest).span (rest.drop 1) []
            pure (.superCall ⟨t.span.start, args.span.stop⟩ args, tail)
          else
            let (key, token, rest) ← accessKey fuel rest
            if key matches .privateName _ then
              throw ⟨.syntaxError, t.span, "private access through super"⟩
            if (peek rest).kind != .lparen then
              pure (.superProperty ⟨t.span.start, token.span.stop⟩ key, rest)
            else
              let (args, tail) ← arguments fuel (peek rest).span (rest.drop 1) []
              pure (.methodCall ⟨t.span.start, args.span.stop⟩ (.receiver t.span) key args true, tail)
        | .ident name => do
          if ["eval", "arguments"].contains name && (peek rest).kind.assignment?.isNone then
            throw ⟨.unsupported, t.span, "eval and arguments values"⟩
          if (peek rest).kind != .lparen then pure (.ref t.span name, rest)
          else
            let (args, rest) ← arguments fuel (peek rest).span (rest.drop 1) []
            pure (.call ⟨t.span.start, args.span.stop⟩ name args, rest)
        | .lparen => do
          let (inner, rest) ← term fuel 0 rest
          let (close, rest) ← expect .rparen "')'" rest
          pure (.group ⟨t.span.start, close.span.stop⟩ inner, rest)
        | .plus | .console | .log | .functionKw | .classKw =>
          throw ⟨.unsupported, t.span, "unsupported expression"⟩
        | _ => throw ⟨.syntaxError, t.span, "expected expression"⟩
      more fuel prec left rest

  private def accessKey : Nat → List Token → Except Diagnostic (Key Term × Token × List Token)
    | 0, ts => .error (exhausted ts)
    | fuel + 1, ts => do
      if (peek ts).kind == .lbracket then
        let (expr, rest) ← term fuel 0 (ts.drop 1)
        let (close, rest) ← expect .rbracket "']'" rest
        return (.computed expr, close, rest)
      let (_, ts) ← expect .dot "'.'" ts
      match (peek ts).kind with
      | .privateName key => return (.privateName key, peek ts, ts.drop 1)
      | .ident key => return (.named key, peek ts, ts.drop 1)
      | _ => throw ⟨.unsupported, (peek ts).span, "expected member name"⟩

  -- Reuse ordered literal evaluation to collect arguments for class calls.
  private def arguments : Nat → Span → List Token → List (String × Term) →
      Except Diagnostic (Term × List Token)
    | 0, _, ts, _ => .error (exhausted ts)
    | fuel + 1, start, ts, rev => do
      if (peek ts).kind == .rparen then
        return (.literal ⟨start.start, (peek ts).span.stop⟩ .arguments rev.reverse, ts.drop 1)
      if (peek ts).kind == .spread then throw ⟨.unsupported, (peek ts).span, "spread argument"⟩
      let (arg, ts) ← term fuel 0 ts
      let rev := ("", arg) :: rev
      if (peek ts).kind == .comma then return ← arguments fuel start (ts.drop 1) rev
      let (close, ts) ← expect .rparen "')'" ts
      return (.literal ⟨start.start, close.span.stop⟩ .arguments rev.reverse, ts)

  private def more : Nat → Nat → Term → List Token → Except Diagnostic (Term × List Token)
    | 0, _, _, ts => .error (exhausted ts)
    | fuel + 1, prec, left, ts => do
      if (peek ts).kind == .dot || (peek ts).kind == .lbracket then
        let (name, last, tail) ← accessKey fuel ts
        if (peek tail).kind == .lparen then
          let (args, tail) ← arguments fuel (peek tail).span (tail.drop 1) []
          more fuel prec (.methodCall ⟨left.span.start, args.span.stop⟩ left name args false) tail
        else
          more fuel prec (.property ⟨left.span.start, last.span.stop⟩ left name) tail
      else if (peek ts).kind == .lparen then
        let (args, tail) ← arguments fuel (peek ts).span (ts.drop 1) []
        let span : Span := ⟨left.span.start, args.span.stop⟩
        let call := match left with
          | .group _ (.property _ base key) => Term.methodCall span base key args false
          | _ => Term.invoke span left args
        more fuel prec call tail
      else if prec == 0 && (peek ts).kind == .inKw then
        let (rhs, rest) ← term fuel 1 (ts.drop 1)
        more fuel prec (.hasProperty ⟨left.span.start, rhs.span.stop⟩ left rhs) rest
      else if prec == 0 && (peek ts).kind == .instanceOfKw then
        let (rhs, rest) ← term fuel 1 (ts.drop 1)
        more fuel prec (.instanceOf ⟨left.span.start, rhs.span.stop⟩ left rhs) rest
      else if prec == 0 && (peek ts).kind.assignment?.isSome then
        let op := (peek ts).kind.assignment?.getD .set
        if let .property _ base key := left then
          let (rhs, rest) ← term fuel 0 (ts.drop 1)
          return (.fieldAssign ⟨left.span.start, rhs.span.stop⟩ base key op rhs false, rest)
        if let .superProperty span key := left then
          let (rhs, rest) ← term fuel 0 (ts.drop 1)
          return (.fieldAssign ⟨span.start, rhs.span.stop⟩ (.receiver span) key op rhs true, rest)
        let .ref _ name := left
          | throw ⟨.syntaxError, left.span, "invalid assignment target"⟩
        let (rhs, rest) ← term fuel 0 (ts.drop 1)
        return (.assign ⟨left.span.start, rhs.span.stop⟩ name op (inferName name rhs), rest)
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
        let kind := if array then LiteralKind.array else LiteralKind.object
        return (.literal ⟨start.start, t.span.stop⟩ kind acc.reverse, ts.drop 1)
      if array && t.kind == .comma then
        -- A hole counts towards length but has no own property.
        return ← items fuel start true (ts.drop 1) (("hole", .undefinedLit t.span) :: acc)
      if t.kind == .spread then throw ⟨.unsupported, t.span, "spread literal"⟩
      if !array && t.kind == .lbracket then
        let (key, rest) ← term fuel 0 (ts.drop 1)
        let (_, rest) ← expect .rbracket "']'" rest
        let (_, rest) ← expect .colon "':'" rest
        let (expr, rest) ← term fuel 0 rest
        let sep := peek rest
        unless sep.kind == .comma || sep.kind == .rbrace do
          throw ⟨.syntaxError, sep.span, "expected comma or end of literal"⟩
        let item := Term.computedItem t.span key expr
        return ← items fuel start false (if sep.kind == .comma then rest.drop 1 else rest) (("", item) :: acc)
      if let .accessorBody index key setter strict := t.kind then
        if array then throw ⟨.syntaxError, t.span, "unexpected accessor"⟩
        let sep := peek (ts.drop 1)
        unless sep.kind == .comma || sep.kind == .rbrace do
          throw ⟨.syntaxError, sep.span, "expected comma or end of literal"⟩
        let value := Term.accessor t.span index key setter strict
        return ← items fuel start false (ts.drop (if sep.kind == .comma then 2 else 1)) ((key, value) :: acc)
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
          let (value, tail) ← term fuel 0 (ts.drop 2)
          pure (inferName key value, tail)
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
        return ← entries fuel array (ts.drop 1) (index + 1) keys (.pop :: .element index :: rev)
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
          let expr := match target with
            | [.bind _ name] => inferName name expr
            | _ => expr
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
        let rhs := match target with
          | [.bind _ name] => inferName name rhs
          | _ => rhs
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
    | fuel + 1, _, ⟨.hostFn "assert", s, _⟩ :: ⟨.dot, _, _⟩ ::
        ⟨.ident "throws", _, _⟩ :: ts => do
      let (_, ts) ← expect .lparen "'('" ts
      let (ctor, ts) ← identifier ts
      let (_, ts) ← expect .comma "','" ts
      let (callback, body, ownStrict, ts) ← match ts with
        | ⟨.ident name, span, _⟩ :: tail => pure (some (Term.ref span name), [], false, tail)
        | ⟨.functionBody index strict, span, _⟩ :: tail =>
          pure (some (Term.functionExpr span index "" strict), [], false, tail)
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
    | fuel + 1, _, ts@(⟨.lparen, s, _⟩ :: ⟨.functionBody .., _, _⟩ :: _) => do
      let (call, tail) ← term (2 * fuel) 0 ts
      let (last, tail) ← expect .semi "';'" tail
      return (.discard ⟨s.start, last.span.stop⟩ call, tail)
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
    | fuel + 1, _, ts@(⟨.deleteKw, s, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.thisKw, s, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.superKw, s, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.nullLit, s, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.newKw, s, _⟩ :: _)
    | fuel + 1, _, ts@(⟨.ident _, s, _⟩ :: _) => do
      let (call, ts) ← term (2 * fuel) 0 ts
      unless call matches .invoke .. | .delete .. | .call .. | .assign .. | .ref .. | .newExpr .. | .construct .. | .property ..
          | .methodCall .. | .superCall .. | .receiver .. | .fieldAssign .. | .superProperty .. do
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

-- A class method binds an ordered list of arguments. An omitted argument
-- reads as undefined and runs its default in the parameter environment.
private def parameters : Nat → List Token → Nat → Pattern → Except Diagnostic (Pattern × Nat × List Token)
  | 0, ts, _, _ => .error (exhausted ts)
  | fuel + 1, ts, index, rev => do
    if (peek ts).kind == .rparen then return (rev.reverse, index, ts.drop 1)
    if (peek ts).kind == .spread then throw ⟨.unsupported, (peek ts).span, "rest parameter"⟩
    let (p, ts) ← pattern (2 * fuel) ts
    let rev := Action.element index :: rev
    let (rev, ts) ← if (peek ts).kind == .assign then do
        let (expr, ts) ← term (2 * fuel) 0 (ts.drop 1)
        let expr := match p with
          | [.bind _ name] => inferName name expr
          | _ => expr
        pure (Action.fallback expr :: rev, ts)
      else pure (rev, ts)
    let rev := Action.pop :: p.reverse ++ rev
    if (peek ts).kind == .comma then return ← parameters fuel (ts.drop 1) (index + 1) rev
    let (_, ts) ← expect .rparen "')'" ts
    return (rev.reverse, index + 1, ts)

private def classRegion (ts : List Token) (stop : Nat) (allowCall : Bool) :
    Except Diagnostic Unit := do
  strictNames ts stop
  unless allowCall do
    for (t, next) in ts.zip (ts.drop 1) do
      if t.span.start >= stop then break
      if t.kind == .superKw && next.kind == .lparen then
        throw ⟨.syntaxError, t.span, "super() requires a derived constructor"⟩

private def members (derived : Bool) : Nat → List Token → List (Member Stmt (Key Term)) →
    Except Diagnostic (List (Member Stmt (Key Term)) × Token × List Token)
  | 0, ts, _ => .error (exhausted ts)
  | fuel + 1, ts, rev => do
    let t := peek ts
    if t.kind == .rbrace then return (rev.reverse, t, ts.drop 1)
    if t.kind == .semi then return ← members derived fuel (ts.drop 1) rev
    let following := (peek (ts.drop 1)).kind
    let isStatic := t.kind == .ident "static" &&
      !(following matches .lparen | .assign | .semi | .rbrace)
    let ts := if isStatic then ts.drop 1 else ts
    if isStatic && (peek ts).kind == .lbrace then
      let (body, tail) ← blockBody fuel false (ts.drop 1) []
      let (close, tail) ← expect .rbrace "'}'" tail
      checkBindings body []
      classRegion ts close.span.stop false
      return ← members derived fuel tail (.staticBlock ⟨t.span.start, close.span.stop⟩ body :: rev)
    let access := match (peek ts).kind, (peek (ts.drop 1)).kind with
      | .ident name, k =>
        if (name == "get" || name == "set") && (k matches .ident _ | .stringLiteral .. | .number _ | .lbracket | .privateName _) then
          some (name == "set")
        else none
      | _, _ => none
    let ts := if access.isSome then ts.drop 1 else ts
    let (key, ts) ← match (peek ts).kind with
      | .privateName name => do
        if name == "constructor" then throw ⟨.syntaxError, t.span, "invalid private name"⟩
        -- Only complementary accessors of the same kind may share a name.
        for previous in rev do
          if previous.privateName? == some name then
            if let .privateFn flag _ (some setter) .. := previous then
              if flag == isStatic && access == some (!setter) then continue
            throw ⟨.syntaxError, t.span, "duplicate private name"⟩
        pure (Key.privateName name, ts.drop 1)
      | .lbracket => do
        let (expr, tail) ← term (2 * fuel) 0 (ts.drop 1)
        let (close, tail) ← expect .rbracket "']'" tail
        classRegion ts close.span.stop false
        pure (.computed expr, tail)
      | _ => do pure (.named (← staticKey (peek ts)), ts.drop 1)
    if isStatic && (key matches .named "prototype") then
      throw ⟨.syntaxError, t.span, "static prototype member"⟩
    if (peek ts).kind == .lparen then
      let ctor := !isStatic && (key matches .named "constructor")
      if ctor && access.isSome then throw ⟨.syntaxError, t.span, "constructor accessor"⟩
      if ctor && rev.any (· matches .constructor ..) then
        throw ⟨.syntaxError, t.span, "duplicate constructor"⟩
      let (param, count, tail) ← parameters fuel (ts.drop 1) 0 []
      if let some setter := access then
        unless (if setter then count == 1 else param.isEmpty) do
          throw ⟨.syntaxError, t.span, "invalid accessor parameter count"⟩
      unless (names param).Nodup do throw ⟨.syntaxError, t.span, "duplicate parameter"⟩
      let (_, tail) ← expect .lbrace "'{'" tail
      let (directive, tail) := directives tail
      if directive && param.any (fun a => !(a matches .element _ | .pop | .bind ..)) then
        throw ⟨.syntaxError, t.span, "strict directive with non-simple parameters"⟩
      let (body, tail) ← blockBody fuel true tail []
      let (close, tail) ← expect .rbrace "'}'" tail
      classRegion ts close.span.stop (ctor && derived)
      checkBindings body (names param)
      let item := match key, access with
        | .privateName name, _ => Member.privateFn isStatic name access param body
        | _, some setter => .accessor isStatic setter key param body
        | _, none => if ctor then .constructor param body else .method isStatic key param body
      return ← members derived fuel tail (item :: rev)
    if access.isSome then throw ⟨.syntaxError, t.span, "expected accessor parameters"⟩
    if key matches .named "constructor" then throw ⟨.syntaxError, t.span, "constructor field"⟩
    if key matches .named "__proto__" then throw ⟨.unsupported, t.span, "prototype field"⟩
    let (init, tail) ← if (peek ts).kind == .assign then term (2 * fuel) 0 (ts.drop 1)
      else pure (Term.undefinedLit t.span, ts)
    classRegion ts init.span.stop false
    unless (peek tail).kind == .semi || (peek tail).kind == .rbrace do
      throw ⟨.unsupported, t.span, "expected method or semicolon-terminated field"⟩
    let field := match key with
      | .privateName name => Member.privateField isStatic name init
      | _ => .field isStatic key init
    members derived fuel tail (field :: rev)

-- Recognize literal accessors only in expression positions. A class body
-- follows its name or the class keyword and has no comma separators.
private def literalPosition : List Token → Bool
  | ⟨.comma, _, _⟩ :: _ => true
  | ⟨.lbrace, _, _⟩ :: prev :: _ =>
    (prev.kind matches .assign | .lparen | .comma | .colon | .lbracket | .returnKw | .throwKw | .compound _)
  | _ => false

-- Parse the body once, including nested function expressions. Evaluating
-- the template later captures the current lexical environment.
private def callableTemplate (t : Token) (ts : List Token) (index : Nat) (access : Option Bool) :
    Except Diagnostic (Token × ClassSpec × List Token) := do
  let fuel := ts.length
  let (name, key, args) ← if access.isSome then do
      if (peek ts).kind == .lbracket then
        let (expr, tail) ← term fuel 0 (ts.drop 1)
        let (_, tail) ← expect .rbracket "']'" tail
        pure (none, Key.computed expr, tail)
      else pure (none, Key.named (← staticKey (peek ts)), ts.drop 1)
    else if (peek ts).kind == .lparen then pure (none, Key.named "", ts)
    else do
      let (name, tail) ← identifier ts
      pure (some name, Key.named "", tail)
  let (_, args) ← expect .lparen "'('" args
  let (param, count, tail) ← parameters fuel args 0 []
  if let some setter := access then
    unless (if setter then count == 1 else param.isEmpty) do
      throw ⟨.syntaxError, t.span, "invalid accessor parameter count"⟩
  unless (names param).Nodup do throw ⟨.syntaxError, t.span, "duplicate parameter"⟩
  let (_, tail) ← expect .lbrace "'{'" tail
  let (strict, tail) := directives tail
  if strict && param.any (fun a => !(a matches .element _ | .pop | .bind ..)) then
    throw ⟨.syntaxError, t.span, "strict directive with non-simple parameters"⟩
  let (body, tail) ← blockBody fuel true tail []
  let (close, rest) ← expect .rbrace "'}'" tail
  checkBindings body (names param)
  for token in args do
    if token.span.start >= close.span.start then break
    if token.kind matches .superKw | .privateName _ then
      throw ⟨.unsupported, token.span, "super or private name in nested callable"⟩
  let region := if access.isSome then args else ts
  if strict then strictNames region close.span.stop
  else if let .error err := strictNames region close.span.stop then
    throw ⟨.unsupported, err.span, "context-dependent strict identifier"⟩
  let (kind, item) := match access with
    | some setter =>
      let label := match key with | .named s => s | _ => ""
      (Kind.accessorBody index label setter strict, Member.accessor false setter key param body)
    | none => (Kind.functionBody index strict, Member.constructor param body)
  return (⟨kind, ⟨t.span.start, close.span.stop⟩, t.lineBreakBefore⟩, ⟨name, none, [item], []⟩, rest)

-- Compile nested class bodies first. Expressions keep a stable index into
-- the script's parsed templates. Evaluation allocates a fresh class each time.
private def classTemplates (tokens : List Token) (offset : Nat) :
    Except Diagnostic (List Token × Array ClassSpec) := do
  if !tokens.any (fun t => t.kind matches .classKw | .functionKw | .ident "get" | .ident "set") then
    return (tokens, #[])
  let mut ts := []
  let mut templates : Array ClassSpec := #[]
  let rev := tokens.reverse
  let mut before := rev
  for t in rev do
    before := before.drop 1
    let functionExpr := t.kind == .functionKw && ((peek before).kind matches
      .assign | .compound _ | .comma | .lparen | .lbracket | .colon | .returnKw | .throwKw | .newKw | .bang)
    let accessor := (t.kind matches .ident "get" | .ident "set") && literalPosition before &&
      ((peek ts).kind == .lbracket || (((peek ts).kind matches .ident _ | .number _ | .stringLiteral ..) &&
        (peek (ts.drop 1)).kind == .lparen))
    if functionExpr || accessor then
      let access := if accessor then some (t.kind == .ident "set") else none
      let (token, spec, rest) ← callableTemplate t ts (offset + templates.size) access
      templates := templates.push spec
      ts := token :: rest
      continue
    if t.kind != .classKw then
      ts := t :: ts
      continue
    let region := ts
    let (name, tail) ← if (peek ts).kind matches .ident _ then do
        let (name, tail) ← identifier ts
        pure (some name, tail)
      else pure (none, ts)
    let (base, tail) ← if (peek tail).kind == .extendsKw then do
        unless (peek (tail.drop 1)).kind matches .ident _ do
          throw ⟨.unsupported, t.span, "expected named superclass"⟩
        let (parent, tail) ← identifier (tail.drop 1)
        pure (some parent, tail)
      else pure (none, tail)
    strictNames region (peek tail).span.start
    unless (peek tail).kind == .lbrace do throw ⟨.unsupported, t.span, "complex class heritage"⟩
    let (items, close, rest) ← members base.isSome ts.length (tail.drop 1) []
    let privateNames := items.filterMap Member.privateName?
    -- Nested classes may use private names declared by enclosing classes,
    -- even if the outer declaration follows the nested class expression.
    let mut free := []
    for token in tail do
      if token.span.start >= close.span.start then break
      let uses ← match token.kind with
        | .privateName key => pure [(key, token.span)]
        | .classBody index _ => do
          let some (inner : ClassSpec) := templates[index - offset]?
            | throw ⟨.unsupported, token.span, "missing class template"⟩
          pure inner.freePrivate
        | _ => pure []
      for use in uses do
        unless privateNames.contains use.1 do free := use :: free
    let kind := Kind.classBody (offset + templates.size) name
    templates := templates.push ⟨name, base, items, free.reverse⟩
    ts := ⟨kind, ⟨t.span.start, close.span.stop⟩, t.lineBreakBefore⟩ :: rest
  for t in ts do
    if let .classBody index _ := t.kind then
      if let some (spec : ClassSpec) := templates[index - offset]? then
        if let (key, span) :: _ := spec.freePrivate then
          throw ⟨.syntaxError, span, "undeclared private field #" ++ key⟩
  return (ts, templates)

private def statements (strict : Bool) : Nat → List Token → List Decl → List Stmt → Except Diagnostic ScriptBody
  | 0, ts, _, _ => .error (exhausted ts)
  | _ + 1, [⟨.eof, _, _⟩], ds, acc => do
    let body := acc.reverse
    checkBindings body ("undefined" :: ds.map (·.name))
    return ⟨ds, body, strict, #[]⟩
  | n + 1, ⟨.lexical writable, _, _⟩ :: ts, ds, acc => do
    let (acc, ts) ← bindings writable n ts acc
    statements strict n ts ds acc
  | n + 1, ⟨.classBody index binding, s, _⟩ :: ts, ds, acc => do
    let some name := binding | throw ⟨.syntaxError, s, "class declaration requires a name"⟩
    let decl := Stmt.declare s [.bind s name] true (some (.classExpr s index ""))
    statements strict n ts ds (decl :: acc)
  | n + 1, ⟨.functionKw, s, _⟩ :: ts, ds, acc => do
    let (d, ts) ← declaration strict n s ts
    statements strict n ts (d :: ds) acc
  | n + 1, ts, ds, acc => do
    let (stmt, ts) ← statement n false ts
    statements strict n ts ds (stmt :: acc)

def parseBody (ts : List Token) (offset : Nat := 0) : Except Diagnostic ScriptBody := do
  let (strict, tokens) := directives ts
  let (body, templates) ← classTemplates tokens offset
  if let some t := body.find? (·.kind == .superKw) then
    throw ⟨.syntaxError, t.span, "super outside a class"⟩
  if let some t := body.find? (·.kind matches .privateName _) then
    throw ⟨.syntaxError, t.span, "private name outside a class"⟩
  if strict && body.any (·.kind == .withKw) then strictNames body (peek body.reverse).span.stop
  let script ← statements strict body.length body [] []
  if strict then strictNames body (peek body.reverse).span.stop
  return { script with templates }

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
      | .functionKw | .returnKw | .ifKw | .elseKw | .bang | .throwKw | .tryKw | .newKw | .classKw | .superKw | .thisKw | .privateName _ => true
      | _ => false) then
      return .functions (← Functions.parseBody ts)
    throw err

end Lemma.Script
