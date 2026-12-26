import Lemma.Script.Data
import Lemma.Source.Heap.Arrays
import Lemma.Source.Heap.Objects
import Lemma.Script.Functions

namespace Lemma.Script.Functions
open Source

-- The class binding can be reassigned. Keep the resolved superclass and
-- the declaring class of each method independent of subsequent writes.
structure ClassInfo where
  id : Constructor
  ancestors : List Constructor
  members : List (Member Stmt PropKey)
  binding : Option String
  captured : Bindings
  strict : Bool

def ClassInfo.initializers (info : ClassInfo) (isStatic : Bool) : List Stmt :=
  info.members.filterMap fun
    | .privateField flag key init =>
      if flag == isStatic then some (.initPrivate init.span key init) else none
    | .field flag key init =>
      if flag == isStatic then some (.setField init.span key init) else none
    | .staticBlock span body => if isStatic then some (.block span body) else none
    | _ => none

def ClassInfo.constructor? (info : ClassInfo) : Option (Pattern × List Stmt) :=
  info.members.findSome? fun
    | .constructor param body => some (param, body)
    | _ => none

inductive Address where
  | object (serial : Nat)
  | classObject (id : Constructor)
  | prototype (id : Constructor)
  | intrinsic (name : String)
  deriving DecidableEq

def Datum.address : Datum → Option Address
  | .constructed _ serial _ | .object serial => some (.object serial)
  | .prototype id => some (.prototype id)
  | .ctor id@(.classId ..) | .ctor id@(.closure ..) | .ctor id@(.declared ..) => some (.classObject id)
  | .ctor .array => some (.classObject .array)
  | .builtin name => if name == "" || name == "Symbol" then none else some (.intrinsic name)
  | _ => none

namespace Arrays

-- A realm starts with these ordinary descriptors. A write installs a new
-- object in that realm only. The constructor and prototype refer to each
-- other through the same reference table used by user-defined properties.
def prototypeMethods := Heap.Arrays.methods
def staticMethods := Heap.Arrays.statics ++ [("fromAsync", 1)]

def initialRefs : Array Datum :=
  #[.ctor .array, .prototype .array, .builtin "Array.speciesGetter", .builtin "ThrowTypeError"] ++
    ((prototypeMethods ++ staticMethods).map fun m => Datum.builtin ("Array." ++ m.1)).toArray

private def methodProperties (methods : List (String × Nat)) (start : Nat) :=
  methods.zipIdx.map fun (m, i) =>
    (Heap.Key.name m.1, Heap.Property.data (.obj (start+i)) true false true)

def prototype : Heap.Object :=
  let obj := Heap.Object.array none 0
  { obj with properties := obj.properties ++
      [(.name "constructor", .data (.obj 0) true false true)] ++ methodProperties prototypeMethods 4 }

def constructor : Heap.Object :=
  { properties := [(.name "length", .data (.nat 1) false false true),
      (.name "name", .data (.str "Array") false false true),
      (.name "prototype", .data (.obj 1) false false false)] ++
      methodProperties staticMethods (4 + prototypeMethods.length) ++
      [(.sym 0, .accessor (some 2) none false true)] }

def functionObject (name : String) : Heap.Object :=
  let array := name.take 6 == "Array."
  let label := if name == "Array.speciesGetter" then "get [Symbol.species]" else
    if array then name.drop 6 else name
  let entries := if array then prototypeMethods ++ staticMethods else Heap.Objects.statics
  let arity := (entries.lookup label).getD 0
  { properties := [(.name "length", .data (.nat arity) false false true),
      (.name "name", .data (.str label) false false true)] }

end Arrays

-- Private elements and ordinary property descriptors share receiver IDs.
structure ClassHeap where
  templates : Array ClassSpec := #[]
  cells : Array (Bool × Option Datum) := #[]
  classes : List ClassInfo := []
  strictFunctions : List Constructor := []
  -- Private slots are separate from string properties and object rest.
  -- One brand installs all methods and accessors for an owner at once.
  brands : List (Address × Constructor × Bool) := []
  slots : List (Address × Constructor × String × Datum) := []
  objects : List (Address × Heap.Object) := []
  refs : Array Datum := Arrays.initialRefs

namespace ClassHeap

-- When a class escapes its defining scope, both that scope and all its
-- classes must still see updates to the same lexical bindings. Receiver
-- and home bindings are specific to their own calls.
def capture (heap : ClassHeap) : Bindings → Bindings × ClassHeap
  | .empty => (.empty, heap)
  | .scope outer =>
    let (rest, heap) := capture heap outer
    (.scope rest, heap)
  | .vector name values outer =>
    let (rest, heap) := capture heap outer
    (.vector name values rest, heap)
  | .bind name writable value outer =>
    let (rest, heap) := capture heap outer
    if name == "this" || name.toList.head? == some '@' || (value matches some (.cell _)) ||
        (!writable && value.isSome) then
      (.bind name writable value rest, heap)
    else
      (.bind name writable (some (.cell heap.cells.size)) rest,
        { heap with cells := heap.cells.push (writable, value) })

def readCell (heap : ClassHeap) (index : Nat) : Except Fault Datum :=
  match heap.cells[index]? with
  | some (_, some value) => .ok value
  | _ => .error .referenceError

def writeCell (heap : ClassHeap) (index : Nat) (v : Datum) (initializing : Bool) :
    Except Fault ClassHeap := do
  let some (writable, current) := heap.cells[index]? | throw .referenceError
  if current.isNone && !initializing then throw .referenceError
  if current.isSome && (initializing || !writable) then throw .typeError
  return { heap with cells := heap.cells.setIfInBounds index (writable, some v) }

def find (heap : ClassHeap) (id : Constructor) : Option ClassInfo :=
  heap.classes.find? (·.id == id)

-- The nearest declaring class owns a private name. A superclass is
-- not a lexical parent, even if it declares an identically spelled field.
def privateOwner (heap : ClassHeap) (key : String) : Bindings → Option Constructor
  | .empty => none
  | .scope rest | .vector _ _ rest => heap.privateOwner key rest
  | .bind name _ value rest =>
    if name == "@home" then
      if let some (.ctor owner) := value then
        if (heap.find owner).any (fun info => info.members.any (·.privateName? == some key)) then
          some owner
        else heap.privateOwner key rest
      else heap.privateOwner key rest
    else heap.privateOwner key rest

def objectAt (heap : ClassHeap) (a : Address) : Heap.Object :=
  match heap.objects.lookup a, a with
  | some obj, _ => obj
  | none, .classObject .array => Arrays.constructor
  | none, .prototype .array => Arrays.prototype
  | none, .intrinsic name => Arrays.functionObject name
  | _, _ => {}

-- The pinned Test262 suite includes nonextensible-applies-to-private.
-- Check only installation. Freezing an existing receiver preserves access
-- to its previously initialized private elements.
def installBrand (heap : ClassHeap) (info : ClassInfo) (receiver : Datum) (isStatic : Bool) :
    Except Fault ClassHeap := do
  unless info.members.any (fun
    | .privateFn flag .. => flag == isStatic
    | _ => false) do return heap
  let some a := receiver.address | throw .typeError
  let brand := (a, info.id, isStatic)
  if !(heap.objectAt a).extensible || heap.brands.contains brand then throw .typeError
  return { heap with brands := brand :: heap.brands }

def chain (heap : ClassHeap) (id : Constructor) : List Constructor :=
  id :: ((heap.find id).map (·.ancestors)).getD []

def slot (heap : ClassHeap) (receiver : Datum) (owner : Constructor) (key : String) : Option Datum := do
  let address ← receiver.address
  heap.slots.findSome? fun (a, id, k, value) =>
    if a == address && id == owner && k == key then some value else none

def storeSlot (heap : ClassHeap) (receiver : Datum) (owner : Constructor) (key : String)
    (value : Datum) (initializing : Bool) : Except Fault ClassHeap := do
  let some address := receiver.address | throw .typeError
  if initializing && !(heap.objectAt address).extensible then throw .typeError
  if (heap.slot receiver owner key).isSome == initializing then throw .typeError
  let others := heap.slots.filter fun (a, id, k, _) => a != address || id != owner || k != key
  return { heap with slots := (address, owner, key, value) :: others }

def putObject (heap : ClassHeap) (a : Address) (obj : Heap.Object) : ClassHeap :=
  { heap with objects := (a, obj) :: heap.objects.filter (·.1 != a) }

-- Reuse the ordinary object algorithms, interning script references for
-- SameValue checks. Script serials are independent of these table indices.
def intern (heap : ClassHeap) (v : Datum) : Nat × ClassHeap :=
  match heap.refs.findIdx? (fun other => v.same other == some true) with
  | some id => (id, heap)
  | none => (heap.refs.size, { heap with refs := heap.refs.push v })

def encode (heap : ClassHeap) : Datum → Heap.Val × ClassHeap
  | .primitive p => (.prim p, heap)
  | .species => (.sym 0, heap)
  | v =>
    let (id, next) := heap.intern v
    (.obj id, next)

def decode (heap : ClassHeap) : Heap.Val → Option Datum
  | .prim p => some (.primitive p)
  | .obj id => heap.refs[id]?
  | .sym 0 => some .species
  | .sym _ => none

def arrayLength (heap : ClassHeap) (v : Datum) : Option Nat := do
  let a ← v.address
  let o := heap.objectAt a
  guard o.isArray
  let some (.data (.prim (.number n)) ..) := o.getOwn .length | failure
  return n.toUint32

-- ArrayCreate permits large sparse lengths without allocating the holes.
def newArray (heap : ClassHeap) (serial length : Nat) : ClassHeap :=
  heap.putObject (.object serial) (.array none length)

def arrayLiteral (heap : ClassHeap) (serial : Nat) (items : List (Option Datum)) : ClassHeap := Id.run do
  let mut h := heap
  let mut entries := []
  for item in items, i in [:items.length] do
    if let some v := item then
      let (val, next) := h.encode v
      h := next
      entries := (Heap.Key.name (toString i), Heap.Property.data val true true true) :: entries
  let obj := Heap.Object.array none items.length
  return h.putObject (.object serial) { obj with properties := obj.properties ++ entries.reverse }

-- Array length assignment converts primitives before the heap operation.
-- Keep the resulting heap on refusal: shrinking may have already deleted
-- higher indices before meeting a non-configurable element.
def defineChecked (heap : ClassHeap) (a : Address) (key : PropKey) (d : Heap.Descriptor) :
    Except (Option Fault) (ClassHeap × Bool) := do
  let obj := heap.objectAt a
  let mut desc := d
  if obj.isArray && key == .name "length" then
    if let some val := d.value then
      let n ← match val with
        | .prim (.number n) => pure n
        | .prim (.string units) => pure (StringNumeric.toNumber units)
        | .prim (.bool b) => pure (JS.Number.ofNat (if b then 1 else 0))
        | .prim .null => pure JS.Number.zero
        | .prim .undefined => throw (some .rangeError)
        | .prim (.bigint _) => throw (some .typeError)
        | _ => throw none
      let .ok length := Heap.arrayLength n | throw (some .rangeError)
      desc := { d with value := some (.nat length) }
  let (updated, ok) := obj.define key.heapKey desc
  return (heap.putObject a updated, ok)

def define (heap : ClassHeap) (a : Address) (key : PropKey) (d : Heap.Descriptor) :
    Option ClassHeap := do
  let (obj, ok) := (heap.objectAt a).define key.heapKey d
  guard ok
  return heap.putObject a obj

def createData (heap : ClassHeap) (a : Address) (key : PropKey) (v : Datum) : Option ClassHeap := do
  let (value, heap) := heap.encode v
  heap.define a key (.data value)

-- The input is in source order. Duplicate keys replace the old value
-- without changing the insertion order of the property.
def literal (heap : ClassHeap) (serial : Nat) (fields : List (String × Datum)) : ClassHeap :=
  fields.foldl (fun h (k, v) => (h.createData (.object serial) k v).getD h) heap

inductive Lookup where
  | value (v : Datum)
  | method (owner : Constructor) (params : Pattern) (body : List Stmt)
  | accessor (owner : Constructor) (fn : Option (Pattern × List Stmt))
  | descriptor (fn : Option Datum)
  | unsupported

-- Accessor halves share one brand. A missing half is distinct from an
-- absent private name, since the brand check succeeds for either half.
def privateLookup (heap : ClassHeap) (receiver : Datum) (owner : Constructor) (key : String)
    (setter : Bool := false) : Option Lookup := do
  if let some value := heap.slot receiver owner key then return .value value
  let some a := receiver.address | failure
  let some info := heap.find owner | failure
  let mut accessor := false
  for member in info.members do
    if let .privateFn flag name access param body := member then
      if name == key && heap.brands.contains (a, owner, flag) then
        if access.isNone then return .method owner param body
        if access == some setter then return .accessor owner (some (param, body))
        accessor := true
  if accessor then return .accessor owner none
  failure

-- Method references preserve their original home even when detached or
-- installed as an accessor on an unrelated object.
def methodBody (heap : ClassHeap) (owner : Constructor) (key : PropKey) (isStatic isPrivate : Bool)
    (access : Option Bool) : Option (Pattern × List Stmt) := do
  let info ← heap.find owner
  info.members.reverse.findSome? fun
    | .privateFn flag name kind param body =>
      if isPrivate && access == kind && flag == isStatic && .name name == key then some (param, body) else none
    | .method flag name param body =>
      if !isPrivate && access.isNone && flag == isStatic && name == key then some (param, body) else none
    | .accessor flag setter name param body =>
      if !isPrivate && access == some setter && flag == isStatic && name == key then some (param, body) else none
    | _ => none

private def parameterCount : Pattern → Nat
  | .element n :: .fallback _ :: _ => n
  | .element n :: tail => max (n + 1) (parameterCount tail)
  | _ :: tail => parameterCount tail
  | [] => 0

private def installFunction (heap : ClassHeap) (id : Constructor) (arity : Nat) (strict : Bool) : ClassHeap :=
  let (protoRef, h₁) := heap.encode (.prototype id)
  let (ctorRef, h₂) := h₁.encode (.ctor id)
  let function : Heap.Object := { properties := [
    (.name "length", .data (.nat arity) false false true),
    (.name "name", .data (.str id.name) false false true),
    (.name "prototype", .data protoRef (!(id matches .classId ..)) false false)] }
  let h := (h₂.putObject (.classObject id) function).putObject (.prototype id)
    { properties := [(.name "constructor", .data ctorRef true false true)] }
  if strict then { h with strictFunctions := id :: h.strictFunctions } else h

def installDeclarations (heap : ClassHeap) (decls : List Decl) : ClassHeap :=
  decls.foldr (fun d h => h.installFunction (.declared d.name) (if d.param.isEmpty then 0 else 1) d.strict) heap

def installClass (heap : ClassHeap) (info : ClassInfo) : ClassHeap := Id.run do
  let id := info.id
  let ctor := Address.classObject id
  let proto := Address.prototype id
  let arity := (info.constructor?.map fun (param, _) => parameterCount param).getD 0
  let mut h := installFunction { heap with classes := info :: heap.classes } id arity info.strict
  for member in info.members do
    let (flag, key, access) ← match member with
      | .method flag name .. => pure (flag, name, none)
      | .accessor flag setter name .. => pure (flag, name, some setter)
      | _ => continue
    let (ref, next) := h.intern (.methodRef id key flag false access)
    let desc : Heap.Descriptor := match access with
      | none => { value := some (.obj ref), writable := some true, configurable := some true }
      | some false => { getter := some (some ref), configurable := some true }
      | some true => { setter := some (some ref), configurable := some true }
    h := (next.define (if flag then ctor else proto) key desc).getD next
  return h

-- Lookup starting at the home object's prototype for super, otherwise at
-- the receiver. A super access never falls back to the receiver's storage.
def findProperty (heap : ClassHeap) (v : Datum) (key : PropKey)
    (home : Option (Constructor × Bool) := none) : Option Heap.Property := do
  let k := key.heapKey
  let mut chain := []
  let mut stat := false
  if let some (owner, flag) := home then
    chain := (heap.chain owner).drop 1
    stat := flag
  else
    let a ← v.address
    if let some p := (heap.objectAt a).getOwn k then return p
    match v with
    | .object _ => if (heap.objectAt a).isArray then chain := [.array]
    | .constructed id .. => chain := heap.chain id
    | .prototype id => chain := (heap.chain id).drop 1
    | .ctor id =>
      chain := (heap.chain id).drop 1
      stat := true
    | _ => failure
  for id in chain do
    let a := if stat then Address.classObject id else Address.prototype id
    if let some p := (heap.objectAt a).getOwn k then return p
  -- Function.prototype's restricted properties throw on reads and writes.
  if key == .name "arguments" || key == .name "caller" then
    if let .ctor id := v then
      if heap.strictFunctions.contains id || id == .array then
        return .accessor (some 3) (some 3) false true
  failure

def lookup (heap : ClassHeap) (v : Datum) (key : PropKey)
    (home : Option (Constructor × Bool) := none) : Lookup :=
  match heap.findProperty v key home, key with
  | some (.data val ..), _ => (heap.decode val).map Lookup.value |>.getD .unsupported
  | some (.accessor getter ..), _ => .descriptor (getter.bind fun i => heap.refs[i]?)
  | none, .species => .value (.primitive .undefined)
  | none, .name key =>
    if let some (owner, stat) := home then
      if stat && ["name", "length", "prototype", "call", "bind", "apply", "caller", "arguments"].contains key ||
          owner.nativeBase.isSome && ["name", "message", "stack"].contains key then .unsupported
      else (Datum.missingProperty key).map Lookup.value |>.getD .unsupported
    else if v matches .ctor (.classId ..) | .ctor (.closure ..) | .ctor .array then
      if ["call", "bind", "apply", "caller", "arguments"].contains key then .unsupported
      else (Datum.missingProperty key).map Lookup.value |>.getD .unsupported
    else if v matches .builtin _ then (Datum.missingProperty key).map Lookup.value |>.getD .unsupported
    else (v.property key).map Lookup.value |>.getD .unsupported

end ClassHeap
end Lemma.Script.Functions
