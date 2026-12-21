import Leaner.Source.Heap.Iterator
import Leaner.Source.Heap.Arguments

/-!
The internal methods preserve the original receiver across prototype
traversal. DefineProperty on an Array can run two conversions before using
the then-current length. Integer-indexed views re-read the buffer after
coercion and never inherit a numeric key, including an invalid index.
-/
namespace Leaner.Source.Heap

def readBuffer (id : Nat) : Eval Bytes.Buffer := do
  let some (.buffer b) ← getSlot id | fault .typeError
  return b

namespace Properties

private structure Numeric where
  buffer : Nat
  view : Bytes.TypedView
  index : JS.Number

private def numeric (id : Nat) (k : Key) : Eval (Option Numeric) := do
  let some (.typed buffer view) ← getSlot id | return none
  let .str s := k | return none
  let some index := Bytes.canonicalIndex (.string s) | return none
  return some ⟨buffer, view, index⟩

private def Numeric.read (p : Numeric) : Eval Val := do
  return .prim (Bytes.typedGet (← readBuffer p.buffer) p.view p.index)

private def Numeric.valid (p : Numeric) : Eval Bool := do
  return (← p.read) != .undefined

private def Numeric.write (p : Numeric) (v : Val) : Eval Unit := do
  let value ← scalar (← toPrimitive v .number)
  let b ← readBuffer p.buffer
  putSlot p.buffer (.buffer (← checked (Bytes.typedSet b p.view p.index value)))

private def exportBinding (id : Nat) (k : Key) : Eval (Option Binding) := do
  let .str name := k | return none
  let some (.moduleNamespace entries) ← getSlot id | return none
  return entries.lookup name

private def defineOwn (id : Nat) (k : Key) (d : Descriptor) : Eval Bool := do
  if let some binding ← exportBinding id k then
    let v ← checked ((← world).cells.readAt binding)
    if d.configurable == some true || d.enumerable == some false ||
        d.isAccessor || d.writable == some false then return false
    return d.value.all (·.sameValue v)
  if let some p ← numeric id k then
    if !(← p.valid) || d.isAccessor || d.configurable == some false ||
        d.enumerable == some false || d.writable == some false then return false
    if let some v := d.value then p.write v
    return true
  if k == .length && (← world).store.isArray id then
    if let some v := d.value then
      let first ← toNumber v
      let second ← toNumber v
      let n ← checked (checkArrayLength first second)
      return ← editStore (·.define id k { d with value := some (.nat n) })
  Arguments.defineOwn id k d

private def getOwn (id : Nat) (k : Key) : Eval (Option Property) := do
  if let some binding ← exportBinding id k then
    return some (.data (← checked ((← world).cells.readAt binding)) true true false)
  if let some p ← numeric id k then
    let v ← p.read
    if v == .undefined then return none
    return some (.data v true true true)
  Arguments.getOwn id k

private def ownKeys (id : Nat) : Eval (List Key) := do
  let regular := (← world).store.ownKeys id
  if let some (.moduleNamespace entries) ← getSlot id then
    return (entries.map fun p => Key.str p.1) ++ regular
  if let some (.typed b view) ← getSlot id then
    let n := Bytes.typedLength (← readBuffer b) view
    if n > 1048576 then block "large typed array enumeration"
    return (List.range n).map Key.index ++ regular
  return regular

private def read (id : Nat) (k : Key) (receiver : Val) : Eval Val := do
  if let some binding ← exportBinding id k then return ← checked ((← world).cells.readAt binding)
  if let some p ← numeric id k then return ← p.read
  match ← Arguments.getOwn id k with
  | some (.data v ..) => return v
  | some (.accessor (some getter) ..) => call (.obj getter) receiver
  | some (.accessor none ..) => return .undefined
  | none =>
    let some parent := (← world).store.getPrototype id | return .undefined
    getKey parent k (some receiver)

private def has (id : Nat) (k : Key) : Eval Bool := do
  if (← exportBinding id k).isSome then return true
  if let some p ← numeric id k then return ← p.valid
  if (← world).store.hasOwn id k then return true
  let some parent := (← world).store.getPrototype id | return false
  hasKey parent k

private def assign (id : Nat) (k : Key) (v receiver : Val) : Eval Bool := do
  if let some (.moduleNamespace _) ← getSlot id then return false
  if let some p ← numeric id k then
    if receiver == .obj id then
      p.write v
      return true
    if !(← p.valid) then return true
  else
    Arguments.beforeSet id k v receiver
    -- OrdinarySet only needs the attributes of a data property here.
    match (← world).store.getOwn id k with
    | some (.accessor _ (some setter) ..) =>
      discard <| call (.obj setter) receiver [v]
      return true
    | some (.accessor _ none ..) | some (.data _ false ..) => return false
    | some (.data _ true ..) => pure ()
    | none =>
      if let some parent := (← world).store.getPrototype id then
        return ← askBool (.set parent k v receiver)
  let .obj target := receiver | return false
  match ← own target k with
  | some (.data _ true ..) => define target k { value := some v }
  | some _ => return false
  | none => define target k (.data v)

private def remove (id : Nat) (k : Key) : Eval Bool := do
  if (← exportBinding id k).isSome then return false
  if let some p ← numeric id k then return !(← p.valid)
  Arguments.remove id k

private def setPrototype (id : Nat) (parent : Option Nat) : Eval Bool := do
  if some id == (← world).proto "Object" then return parent.isNone
  editStore (·.setPrototype id parent)

def action (q : Request) : Eval Reply := do
  match q with
  | .get id k r => return .value (← read id k r)
  | .set id k v r => return .value (.bool (← assign id k v r))
  | .define id k d => return .value (.bool (← defineOwn id k d))
  | .delete id k => return .value (.bool (← remove id k))
  | .has id k => return .value (.bool (← has id k))
  | .own id k => return .own (← getOwn id k)
  | .keys id => return .keys (← ownKeys id)
  | .prototype id => return .value (protoValue ((← world).store.getPrototype id))
  | .setPrototype id proto => return .value (.bool (← setPrototype id proto))
  | .extensible id => return .value (.bool ((← world).store.isExtensible id))
  | .preventExtensions id => return .value (.bool (← editStore (·.preventExtensions id)))
  | _ => block "expected an internal object method"

end Properties
end Leaner.Source.Heap
