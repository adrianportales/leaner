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

-- Missing built-ins must never satisfy a negative ReferenceError test.
private def missing (e : Term) (env : Scope) (ds : List Decl) : Bool :=
  match e with
  | .ref _ name | .call _ name _ | .assign _ name .. =>
    (env.lookup name).isNone && !ds.any (·.name == name)
  | _ => false

private def execute (ds : List Decl) : Nat → Control → Except String Realm
  | 0, _ => .error "limit"
  | _ + 1, .ready [] env [] => .ok ⟨env.globals, ds⟩
  | _ + 1, .threw fault =>
    .error (match fault with
      | .referenceError => "ReferenceError"
      | .typeError => "TypeError"
      | .rangeError => "RangeError"
      | _ => "unsupported")
  | _ + 1, .rejected d => .error (diagnostic d)
  | fuel + 1, .hostCall name args next env k => do
    unless ← check name args do throw "assertion"
    execute ds fuel (.ready next env k)
  | fuel + 1, state => do
    if let .ready (.hostCall _ name _ :: _) _ _ := state then
      unless ["assert", "assert.sameValue", "assert.notSameValue", "assert.compareArray",
          "$DONOTEVALUATE"].contains name do throw "unsupported"
    if let .eval e env _ := state then
      if missing e env ds then throw "unsupported"
    let some ([], next) := Functions.step .missing ds state | throw "internal"
    execute ds fuel next

def runScript (realm : Realm) (bytes : List UInt8) : Except String Realm := do
  let tokens ← (tokenize bytes).mapError diagnostic
  let body ← (parseBody (← hostTokens tokens)).mapError diagnostic
  let cells := declarations body.body
  let existing := fun name =>
    ((Scope.mk .empty realm.globals).lookup name).isSome || realm.functions.any (·.name == name)
  if cells.any (existing ·.1) || body.decls.any (existing ·.name) then
    throw "unsupported"
  let env : Scope := ⟨.empty, realm.globals.enter cells⟩
  execute (body.decls ++ realm.functions) defaultFuel (.ready body.body env [])

def runCase (readSource : Test262Sources.Reader) (test : String) (includes : List String) : IO String := do
  let mut realm : Realm := {}
  for path in includes do
    match runScript realm (← readSource path).data.toList with
    | .ok updated => realm := updated
    | .error why => return "include " ++ why
  match runScript realm (← readSource test).data.toList with
  | .ok _ => return "normal"
  | .error why => return why

end Test262

def main (args : List String) : IO Unit := do
  let readSource ← Test262Sources.reader args
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let test :: includes := (line.dropRight 1).splitOn "\t"
      | throw (IO.userError "expected a test path")
    IO.println (← Test262.runCase readSource test includes)
