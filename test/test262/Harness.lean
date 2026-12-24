import Lemma.Script.Run
import Test262Sources

/-! Synchronous Script host for Test262. The driver checks the upstream
assert.js and sta.js versions before using these native overrides. Includes
and the test are parsed separately. Every request starts with fresh globals. -/

open Lemma.Script Lemma.Script.Functions
open Lemma.Source

namespace Test262

structure Realm where
  globals : Bindings := .empty
  functions : List Decl := []

-- A host call is reserved only in this embedding. A shadowing declaration,
-- a first-class reference or an unsupported method cannot bypass the host.
private def reserve (token : Token) : Except String Token := do
  match token.kind with
  | .ident name =>
    if name == "assert" || name == "$DONOTEVALUATE" then
      return { token with kind := .hostFn name }
    if ["$262", "Test262Error", "compareArray", "formatIdentityFreeValue",
        "formatSimpleValue", "isNegativeZero", "isPrimitive", "print"].contains name then
      throw "unsupported"
  | .console => throw "unsupported"
  | _ => pure ()
  return token

-- A property name such as the method in assert.compareArray is not a
-- reference to the similarly named global function.
private def hostTokens (tokens : List Token) : Except String (List Token) := do
  let mut afterDot := false
  let mut rev := []
  for token in tokens do
    let t ← if afterDot then pure token else reserve token
    rev := t :: rev
    afterDot := token.kind == .dot
  return rev.reverse

-- Value equality identifies NaNs and distinguishes the signs of zero.
-- Aggregate identity is unavailable, including for nested array elements.
private def same (a b : Datum) : Except String Bool :=
  match a, b with
  | .primitive x, .primitive y => .ok (decide (x = y))
  | .primitive _, _ | _, .primitive _ => .ok false
  | _, _ => .error "unsupported"

private def compareItems : List Datum → List Datum → Except String Bool
  | [], [] => .ok true
  | x :: xs, y :: ys => do
    if !(← same x y) then return false
    compareItems xs ys
  | _, _ => .ok false

private def check (name : String) (args : List Datum) : Except String Bool := do
  match name, args with
  | "$DONOTEVALUATE", _ => return false
  | "assert", .primitive (.bool true) :: _ => return true
  | "assert", _ => return false
  | "assert.sameValue", x :: y :: _ => same x y
  | "assert.notSameValue", x :: y :: _ => return !(← same x y)
  | "assert.compareArray", .array xs :: .array ys :: _ => compareItems xs ys
  | _, _ => throw "unsupported"

private def diagnostic (d : Diagnostic) : String :=
  if d.kind == .limit then "limit" else "unsupported"

-- Do not let an absent standard global masquerade as an unresolvable
-- identifier when an assertion expects a ReferenceError.
private def standardGlobal (name : String) : Bool :=
  ["globalThis", "Infinity", "NaN", "undefined", "eval", "isFinite", "isNaN",
   "parseFloat", "parseInt", "decodeURI", "decodeURIComponent", "encodeURI",
   "encodeURIComponent", "escape", "unescape", "Array", "ArrayBuffer", "BigInt",
   "Boolean", "DataView", "Date", "Error", "AggregateError", "EvalError",
   "RangeError", "ReferenceError", "SyntaxError", "TypeError", "URIError",
   "Function", "FinalizationRegistry", "Iterator", "Map", "Number", "Object",
   "Promise", "Proxy", "RegExp", "Set", "SharedArrayBuffer", "String", "Symbol",
   "WeakMap", "WeakRef", "WeakSet", "Atomics", "JSON", "Math", "Reflect", "Intl",
   "Temporal", "DisposableStack", "AsyncDisposableStack", "SuppressedError",
   "Int8Array", "Uint8Array", "Uint8ClampedArray", "Int16Array", "Uint16Array",
   "Int32Array", "Uint32Array", "BigInt64Array", "BigUint64Array", "Float16Array",
   "Float32Array", "Float64Array"].contains name

private def missing (e : Term) (env : Scope) (ds : List Decl) (k : List Kont) : Bool :=
  match e with
  | .ref _ name | .call _ name _ | .assign _ name .. =>
    (env.lookup name).isNone && !ds.any (·.name == name) &&
      (standardGlobal name || !k.any (· matches .hostGuard ..))
  | _ => false

private def depth : Bindings → Nat
  | .empty => 0
  | .scope outer => depth outer + 1
  | .bind _ _ _ outer | .vector _ _ outer => depth outer

-- Unwind suspended calls, then drop only the callback's local scopes.
-- Earlier writes to captured bindings and globals survive the exception.
private def unwind (fault : Fault) (env : Scope) : List Kont → Except String Control
  | [] => .ok (.threw fault)
  | .resume caller strict :: rest => unwind fault { env with locals := caller, strict } rest
  | .hostGuard expected base strict next :: rest => do
    unless fault == expected do throw "assertion"
    let locals := Nat.repeat Env.leave (depth env.locals - base) env.locals
    return .ready next { env with locals, strict } rest
  | _ :: rest => unwind fault env rest

private def handleThrow (state : Control) (fault : Fault) : Except String Control :=
  match state with
  | .ready _ env k | .eval _ env k | .value _ env k => unwind fault env k
  | _ => .error "internal"

private def execute (ds : List Decl) : Nat → Control → Except String Realm
  | 0, _ => .error "limit"
  | _ + 1, .ready [] env [] => .ok ⟨env.globals, ds⟩
  | _ + 1, .threw fault => .error fault.constructorName
  | _ + 1, .rejected d => .error (diagnostic d)
  | _ + 1, .ready [] _ (.hostGuard .. :: _)
  | _ + 1, .value _ _ (.hostGuard .. :: _) => .error "assertion"
  | fuel + 1, .ready (.hostTry span ctor callback body ownStrict message :: next) env k => do
    let some expected := errorConstructor ctor | throw "unsupported"
    if (env.lookup ctor).isSome || ds.any (·.name == ctor) then throw "unsupported"
    if let some name := callback then
      -- Resolve the callback before evaluating the message. A lexical cell
      -- cannot contain a function in the supported value model.
      match env.lookup name with
      | some (.error fault) => return ← execute ds fuel (← unwind fault env k)
      | none => unless ds.any (·.name == name) do throw "unsupported"
      | some (.ok _) => pure ()
    if let some expr := message then
      -- Argument evaluation is outside the protected invocation.
      let run := Stmt.hostTry span ctor callback body ownStrict none
      return ← execute ds fuel (.eval expr env (.discard (run :: next) :: k))
    let guardFrame := Kont.hostGuard expected (depth env.locals) env.strict next :: k
    if let some name := callback then
      if (env.lookup name).isSome then throw "assertion"
      let some d := ds.find? (·.name == name) | throw "unsupported"
      execute ds fuel (.value (.primitive .undefined) env (.invoke (some d) :: guardFrame))
    else
      let locals := env.locals.enter (declarations body)
      let inner := { env with locals, strict := env.strict || ownStrict }
      execute ds fuel (.ready body inner guardFrame)
  | fuel + 1, .hostCall name args next env k => do
    unless ← check name args do throw "assertion"
    execute ds fuel (.ready next env k)
  | fuel + 1, state => do
    if let .ready (.hostCall _ name _ :: _) _ _ := state then
      unless ["assert", "assert.sameValue", "assert.notSameValue", "assert.compareArray",
          "$DONOTEVALUATE"].contains name do throw "unsupported"
    if let .eval e env k := state then
      if missing e env ds k then throw "unsupported"
    if let .value _ env (.unpack (.bind _ name :: _) false _ :: _) := state then
      if (env.lookup name).isNone && standardGlobal name then throw "unsupported"
    let some ([], next) := Functions.step .missing ds state | throw "internal"
    if let .threw fault := next then
      execute ds fuel (← handleThrow state fault)
    else execute ds fuel next

def runScript (realm : Realm) (bytes : List UInt8) : Except String Realm := do
  let tokens ← (tokenize bytes).mapError diagnostic
  let body ← (parseBody (← hostTokens tokens)).mapError diagnostic
  let cells := declarations body.body
  let existing := fun name =>
    ((Scope.mk .empty realm.globals false).lookup name).isSome || realm.functions.any (·.name == name)
  if cells.any (existing ·.1) || body.decls.any (existing ·.name) then
    throw "unsupported"
  let env : Scope := ⟨.empty, realm.globals.enter cells, body.strict⟩
  execute (body.decls ++ realm.functions) defaultFuel (.ready body.body env [])

def runCase (readSource : Test262Sources.Reader) (mode test : String) (includes : List String) : IO String := do
  let mut realm : Realm := {}
  for path in includes do
    match runScript realm (← readSource path).data.toList with
    | .ok updated => realm := updated
    | .error why => return "include " ++ why
  match runScript realm (Test262Sources.script mode (← readSource test)) with
  | .ok _ => return "normal"
  | .error why => return why

end Test262

def main (args : List String) : IO Unit := do
  let readSource ← Test262Sources.reader args
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let mode :: test :: includes := (line.dropRight 1).splitOn "\t"
      | throw (IO.userError "expected a test path")
    unless mode == "sloppy" || mode == "strict" do throw (IO.userError "invalid script mode")
    IO.println (← Test262.runCase readSource mode test includes)
