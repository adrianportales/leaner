import Lemma.Script.Data
import Lemma.Script.Functions

namespace Lemma.Script.Functions
open Source

-- The class binding can be reassigned. Keep the resolved superclass and
-- the declaring class of each method independent of subsequent writes.
structure ClassInfo where
  id : Constructor
  ancestors : List Constructor
  members : List (Member Stmt)
  binding : Option String
  captured : Bindings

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
  deriving DecidableEq

def Datum.address : Datum → Option Address
  | .constructed _ serial _ => some (.object serial)
  | .ctor id@(.classId ..) => some (.classObject id)
  | _ => none

-- A base constructor may return an existing object. Its private members
-- follow that object's identity even when public fields are immutable.
def Datum.privateAddress : Datum → Option Address
  | .object serial _ => some (.object serial)
  | other => other.address

-- Only constructed objects and class constructors have mutable public fields.
-- References in locals, suspended callers and includes share one store.
structure ClassHeap where
  templates : Array ClassSpec := #[]
  cells : Array (Bool × Option Datum) := #[]
  classes : List ClassInfo := []
  -- Private slots are separate from string properties and object rest.
  -- One brand installs all methods and accessors for an owner at once.
  brands : List (Address × Constructor × Bool) := []
  slots : List (Address × Constructor × String × Datum) := []
  fields : List (Address × String × Datum) := []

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
    if name == "this" || name.startsWith "@" || (value matches some (.cell _)) ||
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

def installBrand (heap : ClassHeap) (info : ClassInfo) (receiver : Datum) (isStatic : Bool) :
    Except Fault ClassHeap := do
  unless info.members.any (fun
    | .privateFn flag .. => flag == isStatic
    | _ => false) do return heap
  let some a := receiver.privateAddress | throw .typeError
  let brand := (a, info.id, isStatic)
  if heap.brands.contains brand then throw .typeError
  return { heap with brands := brand :: heap.brands }

def chain (heap : ClassHeap) (id : Constructor) : List Constructor :=
  id :: ((heap.find id).map (·.ancestors)).getD []

def slot (heap : ClassHeap) (receiver : Datum) (owner : Constructor) (key : String) : Option Datum := do
  let address ← receiver.privateAddress
  heap.slots.findSome? fun (a, id, k, value) =>
    if a == address && id == owner && k == key then some value else none

def storeSlot (heap : ClassHeap) (receiver : Datum) (owner : Constructor) (key : String)
    (value : Datum) (initializing : Bool) : Except Fault ClassHeap := do
  let some address := receiver.privateAddress | throw .typeError
  if (heap.slot receiver owner key).isSome == initializing then throw .typeError
  let others := heap.slots.filter fun (a, id, k, _) => a != address || id != owner || k != key
  return { heap with slots := (address, owner, key, value) :: others }

def write (heap : ClassHeap) (address : Address) (key : String) (v : Datum) : ClassHeap :=
  let others := heap.fields.filter fun (a, k, _) => a != address || k != key
  { heap with fields := (address, key, v) :: others }

private def own (heap : ClassHeap) (address : Address) (key : String) : Option Datum :=
  heap.fields.findSome? fun (a, k, v) => if a == address && k == key then some v else none

inductive Lookup where
  | value (v : Datum)
  | method (owner : Constructor) (params : Pattern) (body : List Stmt)
  | accessor (owner : Constructor) (fn : Option (Pattern × List Stmt))
  | unsupported

-- Accessor halves share one brand. A missing half is distinct from an
-- absent private name, since the brand check succeeds for either half.
def privateLookup (heap : ClassHeap) (receiver : Datum) (owner : Constructor) (key : String)
    (setter : Bool := false) : Option Lookup := do
  if let some value := heap.slot receiver owner key then return .value value
  let some a := receiver.privateAddress | failure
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

-- Method values keep their defining class even if stored in a field.
def methodBody (heap : ClassHeap) (owner : Constructor) (key : String) (isStatic isPrivate : Bool) :
    Option (Pattern × List Stmt) := do
  let info ← heap.find owner
  info.members.reverse.findSome? fun
    | .privateFn flag name none param body =>
      if isPrivate && flag == isStatic && name == key then some (param, body) else none
    | .method flag name param body =>
      if !isPrivate && flag == isStatic && name == key then some (param, body) else none
    | _ => none

-- Start ordinary calls at the receiver. For super.m(), lookup starts at
-- the home class's parent while the receiver stays unchanged.
def lookup (heap : ClassHeap) (v : Datum) (key : String) (home : Option Constructor := none)
    (setter : Bool := false) : Lookup := Id.run do
  let isStatic := v matches .ctor _
  let id ← match v with
    | .constructed id .. | .ctor id => pure id
    | _ => return (v.property key).map Lookup.value |>.getD .unsupported
  if home.isNone && !isStatic then
    if let some address := v.address then
      if let some val := heap.own address key then return .value val
  let chain := match home with
    | some owner => (heap.chain owner).drop 1
    | none => heap.chain id
  for owner in chain do
    if isStatic then
      if let some val := heap.own (.classObject owner) key then return .value val
    if let some info := heap.find owner then
      -- The last definition wins. An accessor preserves the opposite
      -- half of an earlier accessor pair until a data method intervenes.
      let mut accessor := false
      for member in info.members.reverse do
        match member with
        | .method flag name param body =>
          if flag == isStatic && name == key then
            if accessor then return .accessor owner none
            return .method owner param body
        | .accessor flag write name param body =>
          if flag == isStatic && name == key then
            if write == setter then return .accessor owner (some (param, body))
            accessor := true
        | _ => pure ()
      if accessor then return .accessor owner none
  if home.isSome then
    -- A missing super property does not fall back to the receiver's fields.
    -- Keep inherited built-ins outside the modeled prototype chain.
    if isStatic && ["name", "length", "prototype", "call", "bind", "apply", "caller", "arguments"].contains key then
      return .unsupported
    if chain.any (·.nativeBase.isSome) && ["name", "message", "stack"].contains key then
      return .unsupported
    return (Datum.missingProperty key).map Lookup.value |>.getD .unsupported
  return (v.property key).map Lookup.value |>.getD .unsupported

def property (heap : ClassHeap) (v : Datum) (key : String) : Option Datum :=
  match heap.lookup v key with
  | .value val => some val
  | _ => none

def excluding (heap : ClassHeap) (v : Datum) (keys : List String) (serial : Nat) : Datum :=
  let extra := heap.fields.filterMap fun (a, k, val) =>
    if v.address == some a && !keys.contains k then some (k, val) else none
  .object serial (extra ++ v.excluding keys)

end ClassHeap
end Lemma.Script.Functions
