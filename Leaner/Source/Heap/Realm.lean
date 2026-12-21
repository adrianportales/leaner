import Leaner.Source.Heap.Functions
import Leaner.Source.Heap.Primitive

/-!
Build a fresh single-agent realm without calling any user code. Constructors,
prototypes, well-known symbols and aliases have stable identities. Registry
entries are internal references, independent of subsequent global writes.
-/
namespace Leaner.Source.Heap.Realm

abbrev Setup := StateT World (Except String)

def ref (name : String) : Setup Nat := do
  let some id := (← get).intrinsic name | throw ("missing intrinsic " ++ name)
  return id

def sym (name : String) : Setup Nat := do
  let some id := (← get).wellKnown.lookup name | throw ("missing symbol " ++ name)
  return id

def register (name : String) (id : Nat) : Setup Unit := do
  let w ← get
  if (w.intrinsic name).isSome then throw ("duplicate intrinsic " ++ name)
  set { w with intrinsics := (name, id) :: w.intrinsics }

def add (name : String) (o : Object) (slot : Option Slot := none) : Setup Nat := do
  let (w,id) := (← get).alloc o slot
  set w
  register name id
  return id

def install (id : Nat) (k : Key) (p : Property) : Setup Unit := do
  let (store,ok) := (← get).store.define id k p.descriptor
  if !ok then throw "invalid intrinsic descriptor"
  modify fun w => { w with store }

def value (id : Nat) (key : String) (v : Val) (writable := true) (configurable := true) :
    Setup Unit := install id (.name key) (.data v writable false configurable)

def native (path name : String) (arity : Nat) (constructable := false)
    (parent := "Function.prototype") : Setup Nat := do
  let proto ← ref parent
  let id ← add path { proto := some proto, properties := [
    (.length, .data (.nat arity) false false true),
    (.name "name", .data (.str name) false false true)] }
    (some (.function (.native path constructable)))
  modify fun w => { w with nativeNames := (id, name) :: w.nativeNames }
  return id

def global (name : String) (v : Val) : Setup Unit := do value (← get).global name v

def attach (className : String) (arity : Nat) (constructable := true)
    (parent := "Function.prototype") : Setup Nat := do
  let proto ← ref (className ++ ".prototype")
  let ctor ← native className className arity constructable parent
  value ctor "prototype" (.obj proto) false false
  value proto "constructor" (.obj ctor)
  global className (.obj ctor)
  return ctor

def constructor (className : String) (arity : Nat) (constructable := true)
    (parent := "Object.prototype") (ctorParent := "Function.prototype") : Setup Nat := do
  discard <| add (className ++ ".prototype") { proto := some (← ref parent) }
  attach className arity constructable ctorParent

def literal (name : String) (parent := "Object.prototype") : Setup Nat := do
  add name { proto := some (← ref parent) }

def tag (owner name : String) : Setup Unit := do
  install (← ref owner) (.sym (← sym "toStringTag")) (.data (.str name) false false true)

def methods (owner : String) (items : List (String × Nat)) : Setup Unit := do
  let id ← ref owner
  for (key, arity) in items do
    let fn ← native (owner ++ "." ++ key) key arity
    value id key (.obj fn)

def alias (owner key source : String) : Setup Unit := do
  let id ← ref source
  register (owner ++ "." ++ key) id
  value (← ref owner) key (.obj id)

def symbolAlias (owner key source : String) : Setup Unit := do
  let id ← ref source
  register (owner ++ ".@@" ++ key) id
  install (← ref owner) (.sym (← sym key)) (.data (.obj id) true false true)

def symbolMethod (owner key : String) (arity : Nat) (writable := true) (configurable := true) :
    Setup Unit := do
  let fn ← native (owner ++ ".@@" ++ key) ("[Symbol." ++ key ++ "]") arity
  install (← ref owner) (.sym (← sym key)) (.data (.obj fn) writable false configurable)

def species (owner : String) : Setup Unit := do
  let fn ← native (owner ++ ".get @@species") "get [Symbol.species]" 0
  install (← ref owner) (.sym (← sym "species")) (.accessor (some fn) none false true)

def getter (owner key : String) (setter := false) : Setup Unit := do
  let read ← native (owner ++ ".get " ++ key) ("get " ++ key) 0
  let write ← if setter then some <$> native (owner ++ ".set " ++ key) ("set " ++ key) 1
    else pure none
  install (← ref owner) (.name key) (.accessor (some read) write false true)

def singleton (name : String) (rows : List (String × Nat)) : Setup Nat := do
  let id ← literal name
  global name (.obj id)
  methods name rows
  tag name name
  return id

def iteratorPrototype (name : String) : Setup Unit := do
  let path := name ++ "Iterator.prototype"
  discard <| literal path "Iterator.prototype"
  methods path [("next", 0)]
  tag path (name ++ " Iterator")

def knownSymbols : List String :=
  ["asyncIterator", "hasInstance", "isConcatSpreadable", "iterator", "match", "matchAll",
   "replace", "search", "species", "split", "toPrimitive", "toStringTag", "unscopables",
   "dispose", "asyncDispose"]

private def knownSymbolInfo (name : String) : SymbolInfo :=
  { description := some (utf16 ("Symbol." ++ name)) }

private def symbols : Setup Unit := do
  let ctor ← constructor "Symbol" 0 false
  methods "Symbol" [("for",1), ("keyFor",1)]
  for name in knownSymbols do
    let (w,id) := (← get).symbol (knownSymbolInfo name)
    set { w with wellKnown := (name,id) :: w.wellKnown }
    value ctor name (.sym id) false false
  methods "Symbol.prototype" [("toString",0), ("valueOf",0)]
  getter "Symbol.prototype" "description"
  symbolMethod "Symbol.prototype" "toPrimitive" 1 false
  tag "Symbol.prototype" "Symbol"

def errorTypes : List String :=
  ["EvalError", "RangeError", "ReferenceError", "SyntaxError", "TypeError", "URIError", "AggregateError"]

private def errors : Setup Unit := do
  discard <| constructor "Error" 1
  for cls in "Error" :: errorTypes do
    if cls != "Error" then
      discard <| constructor cls (if cls == "AggregateError" then 2 else 1) true "Error.prototype" "Error"
    let proto ← ref (cls ++ ".prototype")
    value proto "message" (.str "")
    value proto "name" (.str cls)
  methods "Error.prototype" [("toString",0)]

private def boxed (name : String) (v : Val) (rows : List (String × Nat)) : Setup Unit := do
  discard <| add (name ++ ".prototype") (boxObject (some (← ref "Object.prototype")) v) (some (.box v))
  discard <| attach name 1
  methods (name ++ ".prototype") rows

private def primitives : Setup Unit := do
  boxed "String" (.str "") Primitive.stringPrototype
  boxed "Boolean" (.bool false) Primitive.booleanPrototype
  boxed "Number" (.nat 0) Primitive.numberPrototype
  discard <| constructor "BigInt" 1 false
  tag "BigInt.prototype" "BigInt"
  methods "BigInt.prototype" Primitive.bigintPrototype
  for (name, arity) in Primitive.global do
    unless ["Number","Boolean","String","BigInt"].contains name do
      global name (.obj (← native name name arity))
  for (name, v) in Primitive.globalConstants do value (← get).global name (.prim v) false false
  methods "Number" (Primitive.number.filter fun row => !("parse".toList.isPrefixOf row.1.toList))
  for key in ["parseInt","parseFloat"] do alias "Number" key key
  for (key, v) in Primitive.numberConstants do value (← ref "Number") key (.prim v) false false
  methods "BigInt" Primitive.bigint
  methods "String" Primitive.string
  symbolMethod "String.prototype" "iterator" 0
  alias "String.prototype" "trimLeft" "String.prototype.trimStart"
  alias "String.prototype" "trimRight" "String.prototype.trimEnd"
  let math ← singleton "Math" Primitive.math
  for (key,v) in Primitive.mathConstants do value math key (.prim v) false false
  methods "Math" [("random",0), ("sumPrecise",1)]

def core : Setup Unit := do
  let base ← add "Object.prototype" {}
  let globalId ← literal "globalThis"
  modify fun w => { w with global := globalId }
  global "globalThis" (.obj globalId)
  discard <| add "Function.prototype" { proto := some base, properties := [
    (.length, .data (.nat 0) false false true), (.name "name", .data (.str "") false false true)] }
    (some (.function (.native "Function.prototype")))
  discard <| attach "Object" 1
  discard <| attach "Function" 1
  let thrower ← native "%ThrowTypeError%" "" 0
  modify fun w => { w with store := (w.store.freeze thrower).1 }
  for name in ["caller","arguments"] do
    let id ← ref "Function.prototype"
    install id (.name name) (.accessor (some thrower) (some thrower) false true)
  methods "Function.prototype" [("apply",2),("bind",1),("call",1),("toString",0)]
  global "eval" (.obj (← native "eval" "eval" 1))
  symbols
  symbolMethod "Function.prototype" "hasInstance" 1 false false
  discard <| literal "Iterator.prototype"
  symbolMethod "Iterator.prototype" "iterator" 0
  iteratorPrototype "String"
  primitives
  errors

def build (setup : Setup Unit) : World :=
  match setup.run {} with
  | .ok (_,w) => { w with intrinsics := w.intrinsics.reverse }
  | .error message => { setupError := some message }

private def layout : List (String × Nat) :=
  [("Object.prototype",0), ("globalThis",1), ("Function.prototype",2)]

/-- Index the full table behind a boundary visible to the kernel. Reading
a built-in still uses its actual entry. Allocating and mutating a fresh
object does not require reducing the library installation. -/
private def indexArray {α : Type} (a : HeapArray α) (size : Nat) (fallback : α) : HeapArray α :=
  let entries := if a.size = size then a.toArray
    else ((List.range size).map fun i => a[i]?.getD fallback).toArray
  HeapArray.indexed entries size (by unfold entries; split <;> simp_all)

private theorem indexArray_eq {α : Type} (a : HeapArray α) (fallback : α) :
    indexArray a a.size fallback = a := by
  apply HeapArray.ext
  simp [indexArray]

-- Creating a private class token needs the current symbol count. Its
-- initial value and the symbol identities are fixed by Realm.symbols.
private def initialSymbols : Array SymbolInfo := (knownSymbols.map knownSymbolInfo).toArray

private def validMetadata (w : World) : Bool :=
  (w.classes.isEmpty && w.privateNames.isEmpty && w.privateSlots.isEmpty) &&
  (w.templates.isEmpty && w.joining.isEmpty && w.metaObjects.isEmpty) &&
  (w.moduleEnvs.isEmpty && w.namespaces.isEmpty) &&
  (w.symbols == initialSymbols && w.wellKnown == knownSymbols.zipIdx.reverse)

private def indexedMetadata (w : World) : World :=
  { w with
    classes := [], privateNames := [], privateSlots := []
    templates := [], joining := [], metaObjects := []
    moduleEnvs := #[], namespaces := #[]
    symbols := initialSymbols, wellKnown := knownSymbols.zipIdx.reverse }

private theorem indexedMetadata_eq (w : World) (h : validMetadata w) : indexedMetadata w = w := by
  simp only [validMetadata, Bool.and_eq_true, List.isEmpty_iff, Array.isEmpty_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨classes, names⟩, slots⟩, ⟨⟨templates, joining⟩, meta⟩⟩, ⟨envs, spaces⟩⟩, syms, keys⟩ := h
  unfold indexedMetadata
  rw [← envs, ← spaces, ← classes, ← names, ← slots, ← templates, ← joining, ← meta, ← syms, ← keys]

def validLayout (w : World) (size : Nat) : Bool :=
  w.setupError.isNone && w.global == 1 && w.intrinsics.take 3 == layout &&
  w.store.objects.size == size && w.slots.size == size && w.cells == ({} : Cells) &&
  validMetadata w

def indexed (w : World) (size : Nat) : World :=
  { indexedMetadata w with
    global := 1, setupError := none, cells := {}
    intrinsics := layout ++ w.intrinsics.drop 3
    store.objects := indexArray w.store.objects size {}
    slots := indexArray w.slots size none }

theorem indexed_eq (w : World) (size : Nat) (h : validLayout w size) : indexed w size = w := by
  simp only [validLayout, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨err, globalId⟩, first⟩, objects⟩, slots⟩, cells⟩, cached⟩ := h
  have os := indexArray_eq w.store.objects {}
  have ss := indexArray_eq w.slots none
  rw [objects] at os
  rw [slots] at ss
  unfold indexed
  rw [indexedMetadata_eq w cached, os, ss, ← first, List.take_append_drop, ← globalId, ← err, ← cells]

/-- Observing a fresh allocation requires no assumption about the
entries before the boundary. -/
theorem indexed_alloc (w : World) (size : Nat) (o : Object) (s : Option Slot) :
    let (next, id) := (indexed w size).alloc o s
    id = size ∧ next.store.get? id = some o ∧ next.slot id = s :=
  ⟨rfl, Store.get_alloc (indexed w size).store o, World.alloc_slot (indexed w size) o s rfl⟩

-- Fresh reads and updates must also reduce with an opaque library.
example (w : World) (o : Object) (s : Slot) :
    let (next, id) := (indexed w 64).alloc o
    (next.update id s).slot id = some s ∧ next.store.get? id = some o := ⟨rfl, rfl⟩

end Leaner.Source.Heap.Realm
