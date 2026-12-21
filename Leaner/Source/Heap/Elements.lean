import Leaner.Source.Heap.Iterator

/-!
Private elements are keyed by object identity and a fresh lexical token.
They are distinct from property descriptors, including when a derived
constructor installs them on a frozen object returned by its superclass.
-/
namespace Leaner.Source.Heap.Elements

def token (k : Key) : Eval (Option Nat) := do
  let .sym i := k | return none
  if ((← world).privateNames.lookup i).isSome then return some i
  return none

def nameKey (k : Key) : Eval Key := do
  let .sym i := k | return k
  let some desc := (← world).privateNames.lookup i | return k
  return .str desc

def lookup (id i : Nat) : Eval (Option PrivateMember) := do
  return (← world).privateSlots.lookup (id, i)

private def add (id i : Nat) (v : PrivateMember) : Eval Unit := do
  if (← lookup id i).isSome then fault .typeError
  editWorld fun w => { w with privateSlots := ((id, i), v) :: w.privateSlots }

def read (id i : Nat) : Eval Val := do
  match ← lookup id i with
  | some (.field v) => return v
  | some (.method fn) => return .obj fn
  | some (.accessor (some getter) _) => call (.obj getter) (.obj id)
  | _ => fault .typeError

def write (id i : Nat) (v : Val) : Eval Unit := do
  match ← lookup id i with
  | some (.field _) =>
    editWorld fun w => { w with
      privateSlots := ((id, i), .field v) :: w.privateSlots.filter (·.1 != (id, i)) }
  | some (.accessor _ (some setter)) => discard <| call (.obj setter) (.obj id) [v]
  | _ => fault .typeError

def install (members : Elements) (id : Nat) : Eval Unit := do
  for (i, m) in members.methods.reverse do add id i m
  for element in members.fields.reverse do
    match element with
    | .staticBlock fn => discard <| call (.obj fn) (.obj id)
    | .field k init =>
      -- A synthetic initializer can use the name for NamedEvaluation.
      -- No arguments object is visible in a field initializer.
      let v ← match init with
        | some fn => do call (.obj fn) (.obj id) [(← nameKey k).value]
        | none => pure .undefined
      if let some i ← token k then add id i (.field v)
      else createData id k v

def initializeInstance (ctor id : Nat) : Eval Unit := do
  let some data := (← world).classes.lookup ctor | block "missing class definition"
  data.instances.install id

theorem read_field {c : Context} {id i : Nat} {v : Val}
    (h : c.world.privateSlots.lookup (id, i) = some (.field v)) :
    read id i c = .ok v c := by
  simp [read, lookup, world, bind, pure, Progress.bind, h]

theorem read_unbranded {c : Context} {id i : Nat}
    (h : c.world.privateSlots.lookup (id, i) = none) :
    read id i c = .error (.fault .typeError) c := by
  simp [read, lookup, world, bind, pure, Progress.bind, h]
  rfl

end Leaner.Source.Heap.Elements
