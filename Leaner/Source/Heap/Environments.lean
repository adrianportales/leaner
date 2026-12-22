import Leaner.Source.Heap.Convert

/-!
ECMA-262 §§9.1, 13.1, 14.11 and 16.1. A declarative binding lives
in the cell store. A global var or function uses the realm's global
object. An object environment keeps its binding object in a hidden cell,
so even closures called after leaving a with statement see live properties.
-/
namespace Leaner.Source.Heap

def strictCode : Eval Bool := do
  let f ← frame
  let some code := (← program).code[f.index]? | block "missing execution context"
  return code.strict || (f.scope.resolve "*strict*").isSome

/-- PutValue suppresses only an ordinary false result in sloppy code.
An exception from a setter, conversion or proxy trap always propagates. -/
def assignKey (id : Nat) (k : Key) (v : Val) (receiver : Option Val := none) :
    Eval Unit := do
  if !(← askBool (.set id k v (receiver.getD (.obj id)))) then
    if ← strictCode then fault .typeError

def eraseKey (id : Nat) (k : Key) : Eval Bool := do
  let success ← askBool (.delete id k)
  if !success then
    if ← strictCode then fault .typeError
  return success

namespace Environments

/-- Annex B.3.2. A block function is visible in its block at entry.
Copy its current value to the variable environment only on reaching the
declaration. A with object or catch binding cannot intercept that write. -/
def publishBlock (name : String) : Eval Unit := do
  let f ← frame
  let cells := (← world).cells
  let value ← checked (cells.read f.scope name)
  let some vars := f.varScope | return ← assignKey (← world).global (.name name) value
  let next ← checked (cells.update vars name value false)
  editWorld fun w => { w with cells := next }

theorem publishBlock_local {c : Context} {vars : Lexical} {name : String} {v : Val}
    {next : Cells} (localVars : c.frame.varScope = some vars)
    (read : c.world.cells.read c.frame.scope name = .ok v)
    (write : c.world.cells.update vars name v false = .ok next) :
    publishBlock name c = .ok () { c with world.cells := next } := by
  simp only [publishBlock, frame, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind,
    checked, localVars, read, write]
  rfl

/-- GlobalDeclarationInstantiation for a fresh script. Validate all
bindings before defining any properties. Preallocate the function slots
in source order, then install closures over the lexical declarations. -/
def globals (lexical functions variables : List String) : Eval Unit := do
  let id := (← world).global
  for name in lexical do
    if let some p ← own id (.name name) then
      if !p.configurable then fault .syntaxError
  let extensible ← askBool (.extensible id)
  for name in functions.reverse do
    match ← own id (.name name) with
    | none => ensure extensible
    | some p => ensure (p.configurable || (p.writable && p.enumerable))
  let mut missing := []
  for name in variables do
    if (← own id (.name name)).isNone then
      ensure extensible
      missing := name :: missing
  for name in functions ++ missing.reverse do
    ensure (← define id (.name name) {
      value := some .undefined, writable := some true, enumerable := some true,
      configurable := some false })

private def exposed (id : Nat) (key : Key) : Eval Bool := do
  if !(← hasKey id key) then return false
  if let .obj list ← getKey id (← wellKnown "unscopables") then
    return !(← getKey list key).truthy
  return true

/-- The binding base accompanies a value on the operand stack across
RHS evaluation and possible suspension. An object denotes a with binding,
true the global object environment, undefined the lexical environment and
null an unresolvable name. No sentinel is exposed to source code. -/
def resolve (name : String) : Eval Val := do
  let scope := (← frame).scope
  if name.startsWith "*" || name.startsWith "#" ||
      ((scope.resolve "*with*").isNone && (scope.resolve "*eval*").isNone) then
    if (scope.resolve name).isSome then return .undefined
  else
    for (key, b) in scope do
      if key == name then return .undefined
      if key == "*with*" then
        let id ← requireObject (← checked ((← world).cells.readAt b))
        if ← exposed id (.name name) then return .obj id
      if key == "*eval*" then
        let id ← requireObject (← checked ((← world).cells.readAt b))
        if ((← world).store.getOwn id (.name name)).isSome then return .obj id
  if ← hasKey (← world).global (.name name) then return .bool true
  return .null

def receiver (base : Val) : Eval Val := do
  let .obj id := base | return .undefined
  if let some .evalEnvironment ← getSlot id then return .undefined
  return base

def load (base : Val) (name : String) (optional := false) : Eval Val := do
  match base with
  | .undefined => checked ((← world).cells.read (← frame).scope name)
  | .obj id =>
    if !(← hasKey id (.name name)) then
      if ← strictCode then fault .referenceError
      return .undefined
    getName id name
  | .prim (.bool true) => getName (← world).global name
  | .null => if optional then return .undefined else fault .referenceError
  | _ => block "invalid environment reference"

def store (base : Val) (name : String) (v : Val) : Eval Unit := do
  match base with
  | .undefined =>
    let some b := (← frame).scope.resolve name | fault .referenceError
    -- An immutable named function expression binding has a non-strict
    -- SetMutableBinding flag. A const binding always rejects reassignment.
    if b.readOnly then
      if !(← strictCode) then return
    let cells ← checked ((← world).cells.updateAt b v false)
    editWorld fun w => { w with cells }
  | .obj id =>
    -- HasProperty is observable even when the reference is non-strict.
    if !(← hasKey id (.name name)) then
      if ← strictCode then fault .referenceError
    assignKey id (.name name) v
  | .prim (.bool true) =>
    let id := (← world).global
    if !(← hasKey id (.name name)) then
      if ← strictCode then fault .referenceError
    assignKey id (.name name) v
  | .null =>
    if ← strictCode then fault .referenceError
    discard <| askBool (.set (← world).global (.name name) v (.obj (← world).global))
  | _ => block "invalid environment reference"

def erase (name : String) : Eval Bool := do
  match ← resolve name with
  | .undefined => return false
  | .null => return true
  | .obj id => eraseKey id (.name name)
  | _ => eraseKey (← world).global (.name name)

end Environments
end Leaner.Source.Heap
