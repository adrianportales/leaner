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

def ClassInfo.initializers (info : ClassInfo) (isStatic : Bool) : List Stmt :=
  info.members.filterMap fun
    | .field flag key init =>
      if flag == isStatic then some (.setField init.span key init) else none
    | .staticBlock span body => if isStatic then some (.block span body) else none
    | _ => none

def ClassInfo.method (info : ClassInfo) (key : String) (isStatic : Bool) :
    Option (Pattern × List Stmt) :=
  info.members.reverse.findSome? fun
    | .method flag name param body =>
      if name == key && flag == isStatic then some (param, body) else none
    | _ => none

inductive Address where
  | object (serial : Nat)
  | classObject (id : Constructor)
  deriving DecidableEq

def Datum.address : Datum → Option Address
  | .constructed _ serial _ => some (.object serial)
  | .ctor (.classId name base) => some (.classObject (.classId name base))
  | _ => none

-- Only constructed objects and class constructors have mutable fields.
-- References in locals, suspended callers and includes share one store.
structure ClassHeap where
  classes : List ClassInfo := []
  fields : List (Address × String × Datum) := []

namespace ClassHeap

def find (heap : ClassHeap) (id : Constructor) : Option ClassInfo :=
  heap.classes.find? (·.id == id)

def chain (heap : ClassHeap) (id : Constructor) : List Constructor :=
  id :: ((heap.find id).map (·.ancestors)).getD []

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
      if !(key == "constructor" && !isStatic) then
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
  if home.isSome then return .unsupported
  return (v.property key).map Lookup.value |>.getD .unsupported

def property (heap : ClassHeap) (v : Datum) (key : String) : Option Datum :=
  match heap.lookup v key with
  | .value val => some val
  | _ => none

def excluding (heap : ClassHeap) (v : Datum) (keys : List String) : Datum :=
  let extra := heap.fields.filterMap fun (a, k, val) =>
    if v.address == some a && !keys.contains k then some (k, val) else none
  match v.excluding keys with
  | .object fields => .object (extra ++ fields)
  | other => other

end ClassHeap
end Lemma.Script.Functions
