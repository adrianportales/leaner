import Lemma.Script.Run
import Test262Sources

/-! Synchronous Script host for Test262. The driver checks the upstream
assert.js and sta.js versions before using these native overrides. Includes
and the test are parsed separately. Every request starts with fresh globals. -/

open Lemma.Script Lemma.Script.Functions
open Lemma.Source

namespace Test262

structure Realm where
  globals : Bindings := .bind "Test262Error" false (some (.ctor .test262)) .empty
  nextId : Nat := 0
  heap : ClassHeap := {}
  functions : List Decl := []

-- A host call is reserved only in this embedding. A shadowing declaration,
-- a first-class reference or an unsupported method cannot bypass the host.
private def reserve (token : Token) : Except String Token := do
  match token.kind with
  | .ident name =>
    if name == "assert" || name == "$DONOTEVALUATE" then
      return { token with kind := .hostFn name }
    if ["$262", "compareArray", "formatIdentityFreeValue",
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
-- Constructor bindings are unique per realm. Instance IDs span includes.
private def same (a b : Datum) : Except String Bool :=
  match a.same b with
  | some result => .ok result
  | none => .error "unsupported"

private def compareArrays (heap : ClassHeap) (a b : Datum) : Except String Bool := do
  let some len := heap.arrayLength a | throw "unsupported"
  let some other := heap.arrayLength b | throw "unsupported"
  if len != other then return false
  if len > Arrays.scanLimit then throw "limit"
  for i in [:len] do
    let key := toString i
    let .value x := heap.lookup a key | throw "unsupported"
    let .value y := heap.lookup b key | throw "unsupported"
    if !(← same x y) then return false
  return true

private def check (heap : ClassHeap) (name : String) (args : List Datum) : Except String Bool := do
  match name, args with
  | "$DONOTEVALUATE", _ => return false
  | "assert", .primitive (.bool true) :: _ => return true
  | "assert", _ => return false
  | "assert.sameValue", x :: y :: _ => same x y
  | "assert.notSameValue", x :: y :: _ => return !(← same x y)
  | "assert.compareArray", a :: b :: _ => compareArrays heap a b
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
    name != "Object" && name != "Array" && name != "Symbol" && (env.lookup name).isNone && (resolveCtor env ds name).isNone &&
      (standardGlobal name || !k.any (· matches .hostGuard .. | .handler ..))
  | _ => false

-- Like upstream assert.js, a failed check throws a catchable Test262Error.
-- Empty fields mark a generated assertion whose diagnostic text is not
-- modeled. Only explicit construction supplies a message field and can
-- satisfy a runtime negative at the outer boundary.
private def assertion (env : Scope) (k : List Kont) : Control :=
  .abrupt (.raised (.constructed .test262 env.nextId [])) { env with nextId := env.nextId + 1 } k

private def matchesExpected (heap : ClassHeap) (expected : Constructor) : Datum → Bool
  | .constructed id .. => id == expected
  | v@(.object _) =>
    match heap.lookup v "constructor" with
    | .value (.ctor id) => id == expected
    | _ => false
  | _ => false

private def execute (ds : List Decl) : Nat → Control → Except String Realm
  | 0, _ => .error "limit"
  | _ + 1, .ready [] env [] => .ok ⟨env.globals, env.nextId, env.heap, ds⟩
  | _ + 1, .abrupt (.raised (.constructed (.native fault) ..)) _ [] => .error fault.constructorName
  | _ + 1, .abrupt (.raised (.constructed .test262 _ [])) _ [] => .error "assertion"
  | _ + 1, .abrupt (.raised (.constructed .test262 ..)) _ [] => .error "Test262Error"
  | _ + 1, .abrupt (.raised _) _ [] => .error "uncaught"
  | _ + 1, .rejected d => .error (diagnostic d)
  | fuel + 1, .ready [] env (.hostGuard _ strict _ :: rest)
  | fuel + 1, .value _ env (.hostGuard _ strict _ :: rest)
  | fuel + 1, .abrupt (.returned _) env (.hostGuard _ strict _ :: rest) =>
    execute ds fuel (assertion { env with strict } rest)
  | fuel + 1, .abrupt (.raised v) env (.hostGuard expected strict next :: rest) =>
    if matchesExpected env.heap expected v then execute ds fuel (.ready next { env with strict } rest)
    else execute ds fuel (assertion { env with strict } rest)
  | fuel + 1, .ready (.hostTry _ ctor callback body ownStrict message :: next) env k => do
    if let some (.error err) := env.lookup ctor then
      return ← execute ds fuel (raiseFault env k err)
    let some expected := resolveCtor env ds ctor | throw "unsupported"
    if let some expr := callback then
      return ← execute ds fuel (.eval expr env (.hostCallback expected message next :: k))
    let target := Callback.anonymous body ownStrict
    let stack := Kont.hostStart expected target next :: k
    match message with
    | some expr => execute ds fuel (.eval expr env stack)
    | none => execute ds fuel (.value (.primitive .undefined) env stack)
  | fuel + 1, .value fn env (.hostCallback expected message next :: k) => do
    let target := match fn with
      | .ctor _ | .methodRef .. | .boundFn .. | .builtin _ => Callback.method fn
      | _ => .nonCallable
    -- Evaluate the message outside the guard with the first two arguments
    -- already resolved, even if the message reassigns a constructor alias.
    let stack := Kont.hostStart expected target next :: k
    match message with
    | some expr => execute ds fuel (.eval expr env stack)
    | none => execute ds fuel (.value (.primitive .undefined) env stack)
  | fuel + 1, .value _ env (.hostStart expected target next :: k) =>
    let guardFrame := Kont.hostGuard expected env.strict next :: k
    match target with
    | .nonCallable => execute ds fuel (assertion env k)
    | .method fn => execute ds fuel (.value (.values []) env
        (.invokeValue ⟨0, 0⟩ fn (.primitive .undefined) :: guardFrame))
    | .anonymous body ownStrict =>
      let locals := env.locals.enter (declarations body)
      let inner := { env with locals, strict := env.strict || ownStrict }
      execute ds fuel (.ready body inner (.leave [] :: guardFrame))
  | fuel + 1, .hostCall name args next env k => do
    unless ← check env.heap name args do
      if name == "$DONOTEVALUATE" then throw "assertion"
      return ← execute ds fuel (assertion env k)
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
    execute ds fuel next

def runScript (realm : Realm) (bytes : List UInt8) : Except String Realm := do
  let tokens ← (tokenize bytes).mapError diagnostic
  let body ← (parseBody (← hostTokens tokens) realm.heap.templates.size).mapError diagnostic
  let cells := declarations body.body
  let existing := fun name =>
    ((Scope.mk .empty realm.globals false realm.nextId realm.heap).lookup name).isSome || realm.functions.any (·.name == name)
  if cells.any (existing ·.1) || body.decls.any (existing ·.name) then
    throw "unsupported"
  let heap := { realm.heap with templates := realm.heap.templates ++ body.templates }
  let heap := heap.installDeclarations body.decls
  let env : Scope := ⟨.empty, realm.globals.enter cells, body.strict, realm.nextId, heap⟩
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
