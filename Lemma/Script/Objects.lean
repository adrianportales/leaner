import Lemma.Script.Classes

/-! Object operations for the script machine. Descriptor validation, key
order and integrity levels use the same ordinary objects as the heap model. -/
namespace Lemma.Script.Functions
open Source

def propertyName (v : Datum) : Option String := do
  let .primitive p := v | failure
  let units := p.text
  if units.any (fun u => 0xd800 ≤ u && u ≤ 0xdfff) then failure
  return Strings.display units

def ownNames (obj : Heap.Object) (enumerable : Bool) : List String :=
  obj.ownKeys.filterMap fun k => do
    let .str units := k | failure
    guard (!enumerable || (obj.getOwn k).any (·.enumerable))
    return Strings.display units

namespace ObjectApi

def methods := ["defineProperty", "defineProperties", "getOwnPropertyDescriptor",
  "getOwnPropertyDescriptors", "keys", "getOwnPropertyNames", "hasOwn", "is",
  "preventExtensions", "isExtensible", "freeze", "isFrozen", "seal", "isSealed"]

structure State where
  heap : ClassHeap
  nextId : Nat

inductive Error where
  | typeError
  | unsupported

abbrev M := ExceptT Error (StateM State)

private def bool (b : Bool) : Datum := .primitive (.bool b)

private def fresh (fields : List (String × Datum)) : M Datum := do
  let s ← get
  set (State.mk (s.heap.literal s.nextId fields) (s.nextId + 1))
  return .object s.nextId

private def dataValue (p : Heap.Property) : M Datum := do
  let .data v .. := p | throw .unsupported
  let some value := (← get).heap.decode v | throw .unsupported
  return value

-- A batch is converted in source order before any definitions are applied.
-- The source key list is a snapshot, but enumerability is checked again
-- when each key is visited because earlier getters can mutate the source.
structure Batch where
  target : Datum
  address : Address
  source : Datum := .primitive .undefined
  remaining : List String := []
  ready : List (String × Heap.Descriptor) := []

def descriptorKeys := ["enumerable", "configurable", "value", "writable", "get", "set"]

-- Called after each Get. Validate callability immediately, but wait until
-- both accessors have been read to reject a mixed descriptor.
def addField (heap : ClassHeap) (d : Heap.Descriptor) (key : String) (v : Datum) :
    Except Fault (ClassHeap × Heap.Descriptor) := do
  match key with
  | "enumerable" => return (heap, { d with enumerable := some v.truthy })
  | "configurable" => return (heap, { d with configurable := some v.truthy })
  | "writable" => return (heap, { d with writable := some v.truthy })
  | "value" =>
    let (value, heap) := heap.encode v
    return (heap, { d with value := some value })
  | _ =>
    let (fn, heap) ← match v with
      | .primitive .undefined => pure (none, heap)
      | .methodRef .. | .boundFn .. | .ctor _ | .builtin _ =>
        let (id, h) := heap.intern v
        pure (some id, h)
      | _ => throw .typeError
    if key == "get" then return (heap, { d with getter := some fn })
    return (heap, { d with setter := some fn })

private def fromProperty (p : Heap.Property) : M Datum := do
  let heap := (← get).heap
  let function := fun (id : Option Nat) =>
    (id.bind fun i => heap.refs[i]?).getD (.primitive .undefined)
  let fields ← match p with
    | .data _ w .. => do pure [("value", ← dataValue p), ("writable", bool w)]
    | .accessor g s .. => pure [("get", function g), ("set", function s)]
  fresh (fields ++ [("enumerable", bool p.enumerable), ("configurable", bool p.configurable)])

private def keyOf (v : Datum) : M String := do
  let some key := propertyName v | throw .unsupported
  return key

-- Strings can be reflected without allocating a mutable wrapper.
private def view (target : Datum) : M Heap.Object := do
  if let some a := target.address then return (← get).heap.objectAt a
  match target with
  | .primitive (.string units) =>
    let entries := units.zipIdx.map fun (u, i) =>
      (Heap.Key.name (toString i), Heap.Property.data (.prim (.string [u])) false true false)
    return { properties := entries ++ [(.length, .data (.nat units.length) false false false)] }
  | .primitive _ => return {}
  | _ => throw .unsupported

def run (method : String) (args : List Datum) : M Datum := do
  let target := args[0]?.getD (.primitive .undefined)
  let second := args[1]?.getD (.primitive .undefined)
  if method == "is" then
    let some equal := target.same second | throw .unsupported
    return bool equal
  if method == "" then
    if target.nullish then return ← fresh []
    if target matches .primitive _ then throw .unsupported
    return target
  if target matches .primitive _ then
    match method with
    | "isExtensible" => return bool false
    | "isFrozen" | "isSealed" => return bool true
    | "freeze" | "seal" | "preventExtensions" => return target
    | "defineProperty" | "defineProperties" => throw .typeError
    | _ => if target.nullish then throw .typeError
  let obj ← view target
  let heap := (← get).heap
  match method with
  | "isExtensible" => return bool obj.extensible
  | "isSealed" | "isFrozen" => return bool (obj.integrity (method == "isFrozen"))
  | "preventExtensions" | "freeze" | "seal" =>
    let some a := target.address | throw .unsupported
    let updated := if method == "preventExtensions" then { obj with extensible := false }
      else obj.restrict (method == "freeze")
    modify fun s => { s with heap := heap.putObject a updated }
    return target
  | "hasOwn" => return bool (obj.getOwn (.name (← keyOf second))).isSome
  | "keys" | "getOwnPropertyNames" =>
    let keys := ownNames obj (method == "keys")
    let items := keys.map fun key => some (Datum.primitive (.string (Heap.utf16 key)))
    let s ← get
    set (State.mk (s.heap.arrayLiteral s.nextId items) (s.nextId + 1))
    return .object s.nextId
  | "getOwnPropertyDescriptor" =>
    let some p := obj.getOwn (.name (← keyOf second)) | return .primitive .undefined
    fromProperty p
  | "getOwnPropertyDescriptors" =>
    let mut fields := []
    for k in ownNames obj false do
      if let some p := obj.getOwn (.name k) then
        fields := (k, ← fromProperty p) :: fields
    fresh fields.reverse
  | _ => throw .unsupported

end ObjectApi
end Lemma.Script.Functions
