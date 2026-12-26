import Lemma.Source.Env
import Lemma.Source.Heap.Object

namespace Lemma.Script.Functions
open Source

-- Class names are display names. Each evaluation has its own identity,
-- including repeated executions of an anonymous or named class expression.
inductive Constructor where
  | native (fault : Fault)
  | declared (name : String)
  | classId (serial : Nat) (name : String) (base : Option Fault)
  | array
  | closure (serial : Nat) (name : String)
  | test262
  deriving DecidableEq

def Constructor.name : Constructor → String
  | .native fault => fault.constructorName
  | .declared name | .classId _ name _ => name
  | .array => "Array"
  | .closure _ name => name
  | .test262 => "Test262Error"

def Constructor.nativeBase : Constructor → Option Fault
  | .native fault => some fault
  | .classId _ _ base => base
  | _ => none

-- The script layer exposes just the well-known species symbol. Preserve
-- its distinct key type through reflection, lookup and assignment.
inductive PropKey where
  | name (text : String)
  | species
  deriving DecidableEq, Repr

instance : Coe String PropKey := ⟨.name⟩

def PropKey.heapKey : PropKey → Heap.Key
  | .name s => .name s
  | .species => .sym 0

def PropKey.display : PropKey → String
  | .name s => s
  | .species => "[Symbol.species]"

-- Script arrays and ordinary objects both use object identities. Internal
-- argument and string iteration lists never escape as script values.
inductive Datum where
  -- Internal indirection for local bindings captured by class expressions.
  | cell (index : Nat)
  | selfBinding (id : Constructor)
  | primitive (value : Value)
  | values (items : List Datum)
  | object (serial : Nat)
  | prototype (owner : Constructor)
  | species
  | builtin (name : String)
  | boundFn (serial : Nat) (fn receiver : Datum) (args : List Datum)
  | ctor (identity : Constructor)
  | methodRef (owner : Constructor) (key : PropKey) (isStatic isPrivate : Bool) (access : Option Bool)
  | constructed (identity : Constructor) (serial : Nat) (fields : List (String × Datum))

abbrev Bindings := Env Datum

namespace Datum

-- Stable identity for references in descriptors and the Test262 host.
def same (a b : Datum) : Option Bool :=
  match a, b with
  | .primitive x, .primitive y => some (decide (x = y))
  | .ctor x, .ctor y | .prototype x, .prototype y => some (x == y)
  | .species, .species => some true
  | .builtin x, .builtin y => some (x == y)
  | .methodRef a x s p f, .methodRef b y t q g =>
    some (a == b && x == y && s == t && p == q && f == g)
  | .constructed _ x _, .constructed _ y _ | .object x, .object y
  | .boundFn x .., .boundFn y .. => some (x == y)
  | .values _, .values _ => none
  | _, _ => some false

def truthy : Datum → Bool
  | .primitive v => v.truthy
  | _ => true

def nullish : Datum → Bool
  | .primitive v => v.nullish
  | _ => false

-- Array patterns consume Unicode code points, while string properties
-- index individual UTF-16 code units.
private def points : List UInt16 → List Datum → List Datum
  | [], acc => acc.reverse
  | [a], acc => (.primitive (.string [a]) :: acc).reverse
  | a :: b :: tail, acc =>
    if 0xd800 ≤ a && a ≤ 0xdbff && 0xdc00 ≤ b && b ≤ 0xdfff then
      points tail (.primitive (.string [a, b]) :: acc)
    else points (b :: tail) (.primitive (.string [a]) :: acc)

def elements? : Datum → Option (List Datum)
  | .values xs => some xs
  | .primitive (.string units) => some (points units [])
  | _ => none

private def index? (key : String) : Option Nat := do
  let n ← key.toNat?
  guard (toString n == key)
  return n

-- An ordinary missing property is undefined unless it could be supplied
-- by an unmodeled prototype.
def missingProperty (key : String) : Option Datum := do
  if ["__proto__", "constructor", "toString", "valueOf", "hasOwnProperty",
      "toLocaleString", "propertyIsEnumerable", "isPrototypeOf", "__defineGetter__",
      "__defineSetter__", "__lookupGetter__", "__lookupSetter__"].contains key then
    failure
  return .primitive .undefined

def property (v : Datum) (key : String) : Option Datum := do
  match v with
  | .methodRef _ keyName _ isPrivate access =>
    let name := if isPrivate then "#" ++ keyName.display else keyName.display
    let tag := match access with | none => "" | some true => "set " | some false => "get "
    if key == "name" then return .primitive (.string (Heap.utf16 (tag ++ name)))
    failure
  | .ctor identity =>
    if key == "name" then return .primitive (.string (identity.name.toList.map (·.toNat.toUInt16)))
    failure
  | .constructed identity _ fields =>
    if key == "constructor" then return .ctor identity
    if let some (_, value) := fields.find? (·.1 == key) then return value
    if identity == .test262 && key == "message" then failure
    if let some fault := identity.nativeBase then
      if key == "name" then return .primitive (.string (fault.constructorName.toList.map (·.toNat.toUInt16)))
      -- Implementation-dependent messages and stacks are not modeled.
      if key == "message" || key == "stack" then failure
  | .object _ | .prototype _ => pure ()
  | .primitive (.string units) =>
    if key == "length" then return .primitive (.number (.ofNat units.length))
    if let some n := index? key then
      if let some u := units[n]? then return .primitive (.string [u])
      return .primitive .undefined
    failure
  | _ => failure
  missingProperty key

def excluding (v : Datum) (keys : List String) : List (String × Datum) :=
  let fields : List (String × Datum) := match v with
    | .constructed (.declared _) _ fields | .constructed .test262 _ fields => fields
    | .primitive (.string units) =>
      units.zipIdx.map fun (u, i) => (toString i, .primitive (.string [u]))
    | _ => []
  fields.filter fun entry => !keys.contains entry.1

end Datum
end Lemma.Script.Functions
