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

-- A defineProperties failure retains definitions made before the refusal.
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

private def accessor (input : Option Datum) : M (Option (Option Nat)) := do
  match input with
  | none => return none
  | some (.primitive .undefined) => return some none
  | some v =>
    unless v matches .methodRef .. | .boundFn .. | .ctor _ | .builtin _ do throw .typeError
    let (id, heap) := (← get).heap.intern v
    modify fun s => { s with heap }
    return some (some id)

-- Reading a descriptor supplied by the program must distinguish an absent
-- field from a present undefined. Effectful descriptor inputs need a script
-- continuation and are outside this synchronous conversion.
private def toDescriptor (v : Datum) : M Heap.Descriptor := do
  if v matches .primitive _ then throw .typeError
  unless v.address.isSome do throw .unsupported
  let heap := (← get).heap
  let field := fun key => do
    match heap.findProperty v key with
    | none => pure none
    | some p => some <$> dataValue p
  let enumerable ← field "enumerable"
  let configurable ← field "configurable"
  let value ← field "value"
  let writable ← field "writable"
  let getter ← accessor (← field "get")
  let setter ← accessor (← field "set")
  let encoded ← match value with
    | none => pure none
    | some v => do
      let (val, h) := (← get).heap.encode v
      modify fun s => { s with heap := h }
      pure (some val)
  let d : Heap.Descriptor := {
    value := encoded, getter, setter, writable := writable.map Datum.truthy,
    enumerable := enumerable.map Datum.truthy, configurable := configurable.map Datum.truthy }
  unless d.valid do throw .typeError
  return d

private def fromProperty (p : Heap.Property) : M Datum := do
  let heap := (← get).heap
  let function := fun (id : Option Nat) =>
    (id.bind fun i => heap.refs[i]?).getD (.primitive .undefined)
  let fields ← match p with
    | .data _ w .. => do pure [("value", ← dataValue p), ("writable", bool w)]
    | .accessor g s .. => pure [("get", function g), ("set", function s)]
  fresh (fields ++ [("enumerable", bool p.enumerable), ("configurable", bool p.configurable)])

private def define (a : Address) (key : String) (d : Heap.Descriptor) : M Unit := do
  let some heap := (← get).heap.define a key d | throw .typeError
  modify fun s => { s with heap }

private def keyOf (v : Datum) : M String := do
  let some key := propertyName v | throw .unsupported
  return key

-- Reflect the indexed properties of primitive strings and dense arrays
-- without making a mutable wrapper or giving arrays reference identity.
private def view (target : Datum) : M Heap.Object := do
  if let some a := target.address then return (← get).heap.objectAt a
  match target with
  | .primitive (.string units) =>
    let entries := units.zipIdx.map fun (u, i) =>
      (Heap.Key.name (toString i), Heap.Property.data (.prim (.string [u])) false true false)
    return { properties := entries ++ [(.length, .data (.nat units.length) false false false)] }
  | .primitive _ => return {}
  | .array items =>
    let mut entries := []
    for item in items, i in [:items.length] do
      let (val, heap) := (← get).heap.encode item
      modify fun s => { s with heap }
      entries := (Heap.Key.name (toString i), Heap.Property.data val true true true) :: entries
    return { properties := entries.reverse ++ [(.length, .data (.nat items.length) true false false)] }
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
    return .array ((ownNames obj (method == "keys")).map fun key => .primitive (.string (Heap.utf16 key)))
  | "getOwnPropertyDescriptor" =>
    let some p := obj.getOwn (.name (← keyOf second)) | return .primitive .undefined
    fromProperty p
  | "getOwnPropertyDescriptors" =>
    let mut fields := []
    for k in ownNames obj false do
      if let some p := obj.getOwn (.name k) then
        fields := (k, ← fromProperty p) :: fields
    fresh fields.reverse
  | "defineProperty" =>
    let some a := target.address | throw .unsupported
    let key ← keyOf second
    define a key (← toDescriptor (args[2]?.getD (.primitive .undefined)))
    return target
  | "defineProperties" =>
    let some a := target.address | throw .unsupported
    if second.nullish then throw .typeError
    let some source := second.address | throw .unsupported
    let mut descriptors := []
    for key in ownNames (heap.objectAt source) true do
      let some p := (heap.objectAt source).getOwn (.name key) | throw .unsupported
      descriptors := (key, ← toDescriptor (← dataValue p)) :: descriptors
    for (k, d) in descriptors.reverse do define a k d
    return target
  | _ => throw .unsupported

end ObjectApi
end Lemma.Script.Functions
