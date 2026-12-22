import Leaner.Source.Heap.Json
import Leaner.Source.Heap.Scalar

/-!
ECMA-262 2026 §25.5. A reviver walks the live object graph postorder
while comparing each value with its parse record. Serialization
consults toJSON, the replacer and primitive wrappers for every item before
descending. The cycle guard refers to ancestors only, so shared subgraphs
are serialized separately.
-/
namespace Leaner.Source.Heap.Json

def setup : Realm.Setup Unit := do
  discard <| Realm.singleton "JSON" [("parse",2), ("stringify",3), ("rawJSON",1), ("isRawJSON",1)]

/-- The internal brand is separate from the ordinary own property. The
latter is frozen from birth, so its text always agrees with the token. -/
def Raw.object (token : Raw) : Object :=
  { proto := none, extensible := false
    properties := [(.name "rawJSON", .data (.string token.text) false true false)] }

theorem Raw.frozen (token : Raw) : token.object.integrity true = true := rfl

theorem Raw.property (token : Raw) : token.object.getOwn (.name "rawJSON") =
    some (.data (.string token.text) false true false) := rfl

/-- Checking the internal brand during serialization can reuse the
validated token. No descriptor change can substitute other text. -/
theorem Raw.define_preserves (token : Raw) (k : Key) (d : Descriptor) :
    (token.object.define k d).1.getOwn (.name "rawJSON") =
      some (.data (.string token.text) false true false) := by
  rw [Object.define_ordinary (o := token.object) rfl]
  split
  · rename_i eq
    subst k
    rw [token.property]
    cases h : d.apply token.object.extensible _ with
    | none => rfl
    | some p =>
      rw [Descriptor.locked rfl rfl h]
      rfl
  · exact token.property

theorem Raw.delete_refused (r : Raw) :
    r.object.delete (.name "rawJSON") = (r.object, false) := by
  rfl

private def rawJSON (input : Val) : Eval Val := do
  let token ← checked (parseRaw (← toUnits input))
  return .obj (← alloc token.object (some (.rawJSON token)))

-- A proxy (even a revoked proxy) has its own slots. Do not consult the
-- target, prototypes, traps, getters, or the name of any public property.
private def rawToken (v : Val) : Eval (Option Raw) := do
  let .obj id := v | return none
  let some (.rawJSON token) ← getSlot id | return none
  return some token

-- During materialization, record the original value at each node.
-- This captures object identity before the first user callback.
private inductive Snapshot where
  | prim (value : Value) (source : Units)
  | array (id : Nat) (items : List Snapshot)
  | object (id : Nat) (fields : List (Units × Snapshot))

private def Snapshot.value : Snapshot → Val
  | .prim v _ => .prim v
  | .array id _ | .object id _ => .obj id

mutual
  private def materialize : Parsed → Eval Snapshot
    | .prim (v, source) => pure (.prim v source)
    | .array items => do
      let children ← materializeList items
      let id ← arrayOf (children.map Snapshot.value)
      return .array id children
    | .object fields => do
      let proto := (← world).proto "Object"
      let children ← materializeFields fields
      let entries := children.map fun (k, child) =>
        (Key.str k, Property.data child.value true true true)
      let id ← alloc { proto, properties := entries }
      return .object id children

  private def materializeList : List Parsed → Eval (List Snapshot)
    | [] => pure []
    | t :: ts => do return (← materialize t) :: (← materializeList ts)

  private def materializeFields : List (Units × Parsed) → Eval (List (Units × Snapshot))
    | [] => pure []
    | (k,t) :: ts => do
      let v ← materialize t
      return (k, v) :: (← materializeFields ts)
end

private def enumerableNames (id : Nat) : Eval (List Units) := do
  let mut rev := []
  for key in ← keys id do
    if let .str s := key then
      if let some p ← own id key then
        if p.enumerable then rev := s :: rev
  return rev.reverse

private def replace (holder : Nat) (key : Key) (v : Val) : Eval Unit := do
  if v == .undefined then discard <| askBool (.delete holder key)
  else discard <| define holder key (.data v)

-- §25.5.2.4. Replacing a container invalidates its entire parse record,
-- even when the replacement has equal-looking children. Mutations of an
-- original container are detected one property at a time using SameValue.
private def revive (fn : Val) : Nat → Nat → Key → Option Snapshot → Eval Val
  | 0, _, _, _ => block "JSON reviver depth"
  | n+1, holder, key, snapshot => do
    let v ← getKey holder key
    let context ← make
    let record := snapshot.filter fun r => r.value.sameValue v
    if let some (.prim _ source) := record then
      createData context (.name "source") (.string source)
    if let .obj id := v then
      if ← isArray v then
        let mut items := match record with
          | some (.array _ items) => items
          | _ => []
        for i in steps (← lengthOf id) do
          let k := Key.index i
          replace id k (← revive fn n id k items.head?)
          items := items.tail
      else
        let fields := match record with
          | some (.object _ fields) => fields
          | _ => []
        for s in ← enumerableNames id do
          replace id (.str s) (← revive fn n id (.str s) (fields.lookup s))
    call fn (.obj holder) [key.value, v, .obj context]

private def wrap (v : Val) : Eval Nat := do
  let root ← make
  createData root (.str []) v
  return root

private def parseObject (args : List Val) : Eval Val := do
  let t ← checked (parseWithSource (← toUnits (arg args)))
  let root ← materialize t
  let fn := arg args 1
  if !(← callable fn) then return root.value
  revive fn 65536 (← wrap root.value) (.str []) (some root)

private structure Options where
  replacer : Option Val := none
  names : Option (List Units) := none

private def stringOrNumber (v : Val) : Bool :=
  match v with
  | .prim (.string _) | .prim (.number _) => true
  | _ => false

private def includeName (v : Val) : Eval Bool := do
  if let .obj id := v then
    if let some (.box p) ← getSlot id then return stringOrNumber p
  return stringOrNumber v

private def options (replacer : Val) : Eval Options := do
  if ← callable replacer then return { replacer := some replacer }
  if !(← isArray replacer) then return {}
  let id ← requireObject replacer
  let mut rev := []
  for i in steps (← lengthOf id) do
    let v ← getKey id (.index i)
    if ← includeName v then
      let name ← toUnits v
      if !rev.contains name then rev := name :: rev
  return { names := some rev.reverse }

private def spacing (v : Val) : Eval Value := do
  if let .prim p := v then return p
  if let .obj id := v then
    match ← getSlot id with
    | some (.box (.prim (.string _))) => return .string (← toUnits v)
    | some (.box (.prim (.number _))) => return .number (← toNumber v)
    | _ => pure ()
  return .undefined

private def unwrapped (v : Val) : Eval Val := do
  let .obj id := v | return v
  match ← getSlot id with
  | some (.box (.prim (.string _))) => return .string (← toUnits v)
  | some (.box (.prim (.number _))) => return .prim (.number (← toNumber v))
  | some (.box (.prim p)) => return .prim p
  | _ => return v

private def prepared (opts : Options) (holder : Nat) (key : Key) : Eval Val := do
  let mut v ← getKey holder key
  if v.isObject || v.brand == "BigInt" then
    let fn ← readKey v (.name "toJSON")
    if ← callable fn then v ← call fn v [key.value]
  if let some fn := opts.replacer then v ← call fn (.obj holder) [key.value,v]
  return v

private def visit (opts : Options) : Nat → List Nat → Nat → Key → Eval (TreeOf (Value ⊕ Raw))
  | 0, _, _, _ => block "JSON serialization depth"
  | n+1, parents, holder, key => do
    let value ← prepared opts holder key
    if let some token ← rawToken value then return .prim (.inr token)
    let v ← unwrapped value
    match v with
    | .prim (.bigint _) => fault .typeError
    | .prim value => return .prim (.inl value)
    | .sym _ => return .prim (.inl .undefined)
    | .obj id =>
      if ← callable v then return .prim (.inl .undefined)
      if parents.contains id then fault .typeError
      if ← isArray v then
        let mut rev := []
        for i in steps (← lengthOf id) do
          let item ← visit opts n (id :: parents) id (.index i)
          rev := item :: rev
        return .array rev.reverse
      let names ← match opts.names with
        | some ns => pure ns
        | none => enumerableNames id
      let mut rev := []
      for name in names do
        let t ← visit opts n (id :: parents) id (.str name)
        rev := (name,t) :: rev
      return .object rev.reverse

private def stringify (args : List Val) : Eval Val := do
  let opts ← options (arg args 1)
  let space ← spacing (arg args 2)
  let tree ← visit opts 65536 [] (← wrap (arg args)) (.str [])
  return .prim (← checked (renderPrepared tree space))

def run : Native := fun name _ args _ =>
  match name with
  | "JSON.isRawJSON" => do return .bool (← rawToken (arg args)).isSome
  | "JSON.rawJSON" => rawJSON (arg args)
  | "JSON.parse" => parseObject args
  | "JSON.stringify" => stringify args
  | _ => block ("unsupported JSON method " ++ name)

end Leaner.Source.Heap.Json
