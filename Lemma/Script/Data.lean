import Lemma.Source.Env

namespace Lemma.Script.Functions
open Source

-- Each top-level declaration has a unique binding in the shared realm.
-- Keep its identity distinct from a native constructor with the same name.
inductive Constructor where
  | native (fault : Fault)
  | declared (name : String)
  | classId (name : String) (base : Option Fault)
  | test262
  deriving DecidableEq

def Constructor.name : Constructor → String
  | .native fault => fault.constructorName
  | .declared name | .classId name _ => name
  | .test262 => "Test262Error"

def Constructor.nativeBase : Constructor → Option Fault
  | .native fault => some fault
  | .classId _ base => base
  | _ => none

-- Immutable aggregate values for literal sources and rest bindings. Property
-- mutation, prototypes and implicit object-to-primitive conversion need a heap.
inductive Datum where
  | primitive (value : Value)
  | array (items : List Datum)
  | object (fields : List (String × Datum))
  | ctor (identity : Constructor)
  | constructed (identity : Constructor) (serial : Nat) (fields : List (String × Datum))

abbrev Bindings := Env Datum

namespace Datum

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
  | .array xs => some xs
  | .primitive (.string units) => some (points units [])
  | _ => none

private def index? (key : String) : Option Nat := do
  let n ← key.toNat?
  guard (toString n == key)
  return n

-- Return none when a lookup would need a prototype supplied by the host.
def property (v : Datum) (key : String) : Option Datum := do
  match v with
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
  | .object fields =>
    if let some (_, value) := fields.find? (·.1 == key) then return value
  | .array xs =>
    if key == "length" then return .primitive (.number (.ofNat xs.length))
    if let some n := index? key then return xs[n]?.getD (.primitive .undefined)
    failure
  | .primitive (.string units) =>
    if key == "length" then return .primitive (.number (.ofNat units.length))
    if let some n := index? key then
      if let some u := units[n]? then return .primitive (.string [u])
      return .primitive .undefined
    failure
  | _ => failure
  if ["__proto__", "constructor", "toString", "valueOf", "hasOwnProperty",
      "toLocaleString", "propertyIsEnumerable", "isPrototypeOf", "__defineGetter__",
      "__defineSetter__", "__lookupGetter__", "__lookupSetter__"].contains key then
    failure
  return .primitive .undefined

def excluding (v : Datum) (keys : List String) : Datum :=
  let fields : List (String × Datum) := match v with
    | .object fields | .constructed (.declared _) _ fields | .constructed .test262 _ fields => fields
    | .array xs => xs.zipIdx.map fun (x, i) => (toString i, x)
    | .primitive (.string units) =>
      units.zipIdx.map fun (u, i) => (toString i, .primitive (.string [u]))
    | _ => []
  .object (fields.filter fun entry => !keys.contains entry.1)

end Datum
end Lemma.Script.Functions
