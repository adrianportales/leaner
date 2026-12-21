import Leaner.Source.Heap.Functions

/-!
All computed names and method closures are evaluated before the class
binding becomes readable. Static elements then run once, in source order.
Each superclass call uses the active function's current prototype and the
original new.target, even when the call occurs inside an arrow.
-/
namespace Leaner.Source.Heap.Classes

def privateName (name : String) : Eval Unit := do
  let desc := utf16 name
  let (w, token) := (← world).symbol { description := some desc }
  editWorld fun _ => { w with privateNames := (token, desc) :: w.privateNames }
  reserve name false (some (.sym token))

private def homeOf (ctor : Nat) (isStatic : Bool) : Eval Nat := do
  if isStatic then return ctor
  requireObject (← getName ctor "prototype")

private def bindHome (id home : Nat) : Eval Unit := do
  let some (.function (.closure i scope _)) ← getSlot id | block "missing class closure"
  putSlot id (.function (.closure i scope (some home)))

def beginClass (index : Nat) (heritage : Option Val) (name : Option Key) : Eval Nat := do
  let mut parent := (← world).proto "Object"
  let mut superCtor := (← world).proto "Function"
  if let some base := heritage then
    if base == .null then parent := none
    else
      if !(← isConstructor base) then fault .typeError
      let id ← requireObject base
      parent ← requireProto (← getName id "prototype")
      superCtor := some id
  let ctor ← closure index
  let proto ← homeOf ctor false
  bindHome ctor proto
  if let some k := name then defineValue ctor "name" (.string (← staticName k))
  if heritage.isSome then
    ensure (← askBool (.setPrototype proto parent))
    ensure (← askBool (.setPrototype ctor superCtor))
  editWorld fun w => { w with classes := (ctor, {}) :: w.classes }
  return ctor

private def change (ctor : Nat) (isStatic : Bool) (f : Elements → Elements) : Eval Unit := do
  let some data := (← world).classes.lookup ctor | block "missing class"
  let updated := if isStatic then { data with statics := f data.statics }
    else { data with instances := f data.instances }
  editWorld fun w => { w with classes := (ctor, updated) :: w.classes.filter (·.1 != ctor) }

/-- Private accessors can be declared in either order. The parser rejects
duplicate declarations and incompatible kinds for a private name. -/
private def mergePrivate (xs : Elements) (i fn : Nat) (mode : Define) : Elements :=
  let (get, set) := match xs.methods.lookup i with
    | some (.accessor g s) => (g, s)
    | _ => (none, none)
  let member := match mode with
    | .getter => PrivateMember.accessor (some fn) set
    | .setter => .accessor get (some fn)
    | _ => .method fn
  { xs with methods := (i, member) :: xs.methods.filter (·.1 != i) }

def publicMethod (id : Nat) (k : Key) (fn : Nat) (mode : Define) (enumerable : Bool) :
    Eval Unit := do
  setHome fn id k mode
  let d : Descriptor := { enumerable := some enumerable, configurable := some true }
  let desc := match mode with
    | .getter => { d with getter := some (some fn) }
    | .setter => { d with setter := some (some fn) }
    | _ => { d with value := some (.obj fn), writable := some true }
  ensure (← define id k desc)

def method (ctor : Nat) (k : Key) (fn : Nat) (mode : Define) (isStatic : Bool) : Eval Unit := do
  let home ← homeOf ctor isStatic
  if let some i ← Elements.token k then
    setHome fn home (← Elements.nameKey k) mode
    change ctor isStatic (mergePrivate · i fn mode)
  else publicMethod home k fn mode false

def field (ctor : Nat) (k : Key) (value : Val) (isStatic : Bool) : Eval Unit := do
  let mut init := none
  if value != .undefined then
    let fn ← requireCallable value
    bindHome fn (← homeOf ctor isStatic)
    init := some fn
  change ctor isStatic fun xs => { xs with fields := .field k init :: xs.fields }

def staticBlock (ctor fn : Nat) : Eval Unit := do
  bindHome fn ctor
  change ctor true fun xs => { xs with fields := .staticBlock fn :: xs.fields }

def finish (ctor : Nat) : Eval Unit := do
  let some data := (← world).classes.lookup ctor | block "class not started"
  data.statics.install ctor

def superConstructor : Eval Val := do
  let callee ← requireObject (← readName "*callee*")
  return protoValue (← prototype callee)

def superCall (target : Val) (args : List Val) : Eval Val := do
  let v ← construct target args (some (← readName "*new.target*"))
  let some b := (← frame).scope.resolve "*this*" | block "missing derived receiver"
  if ((← world).cells.readAt b).isOk then fault .referenceError
  writeName "*this*" v true
  Elements.initializeInstance (← requireObject (← readName "*callee*")) (← requireObject v)
  return v

def superReference (receiver : Val) : Eval Val := do
  let home ← requireObject (← readName "*home*")
  let parent := protoValue (← prototype home)
  return .obj (← alloc {} (some (.superRef parent receiver)))

def superParts (base : Val) : Eval (Option (Val × Val)) := do
  let .obj id := base | return none
  let some (.superRef parent receiver) ← getSlot id | return none
  return some (parent, receiver)

end Leaner.Source.Heap.Classes
