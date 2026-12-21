import Leaner.Source.Heap.Json
import Leaner.Source.Heap.Scalar

/-!
JSON.parse and JSON.stringify with heap operations in their observable
order. A reviver walks the live object graph postorder. Serialization
consults toJSON, the replacer and primitive wrappers for every item before
descending. The cycle guard refers to ancestors only, so shared subgraphs
are serialized separately.
-/
namespace Leaner.Source.Heap.Json

def setup : Realm.Setup Unit := do
  discard <| Realm.singleton "JSON" [("parse",2), ("stringify",3)]

mutual
  private def materialize : Tree → Eval Val
    | .prim v => pure (.prim v)
    | .array items => do return .obj (← arrayOf (← materializeList items))
    | .object fields => do
      let proto := (← world).proto "Object"
      let entries ← materializeFields fields
      return .obj (← alloc { proto, properties := entries })

  private def materializeList : List Tree → Eval (List Val)
    | [] => pure []
    | t :: ts => do return (← materialize t) :: (← materializeList ts)

  private def materializeFields : List (Units × Tree) → Eval (List (Key × Property))
    | [] => pure []
    | (k,t) :: ts => do
      let v ← materialize t
      return (.str k, .data v true true true) :: (← materializeFields ts)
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

private def revive (fn : Val) : Nat → Nat → Key → Eval Val
  | 0, _, _ => block "JSON reviver depth"
  | n+1, holder, key => do
    let v ← getKey holder key
    if let .obj id := v then
      if ← isArray v then
        for i in steps (← lengthOf id) do
          let k := Key.index i
          replace id k (← revive fn n id k)
      else
        for s in ← enumerableNames id do
          replace id (.str s) (← revive fn n id (.str s))
    call fn (.obj holder) [key.value, v]

private def wrap (v : Val) : Eval Nat := do
  let root ← make
  createData root (.str []) v
  return root

private def parseObject (args : List Val) : Eval Val := do
  let t ← checked (parse (← toUnits (arg args)))
  let v ← materialize t
  let fn := arg args 1
  if !(← callable fn) then return v
  revive fn 65536 (← wrap v) (.str [])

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
  unwrapped v

private def visit (opts : Options) : Nat → List Nat → Nat → Key → Eval Tree
  | 0, _, _, _ => block "JSON serialization depth"
  | n+1, parents, holder, key => do
    let v ← prepared opts holder key
    match v with
    | .prim (.bigint _) => fault .typeError
    | .prim value => return .prim value
    | .sym _ => return .prim .undefined
    | .obj id =>
      if ← callable v then return .prim .undefined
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
  return .prim (← checked (renderOrdered tree space))

def run : Native := fun name _ args _ =>
  match name with
  | "JSON.parse" => parseObject args
  | "JSON.stringify" => stringify args
  | _ => block ("unsupported JSON method " ++ name)

end Leaner.Source.Heap.Json
