import Leaner.Source.Heap.Binary.Base

/-!
ECMA-262 2025 §§25.1–25.3. The caller has already evaluated the
argument expressions. Observe the buffer again after any coercion or
constructor that could have resized, detached or written to it.
-/
namespace Leaner.Source.Heap.Binary

open TypedArray

private def accessors : List (String × Kind × Bool) :=
  (kinds.filter (· != .uint8Clamped)).flatMap fun k =>
    [("get" ++ elementName k, k, false), ("set" ++ elementName k, k, true)]

private def dataOps := accessors.map fun (name, op) => ("DataView.prototype." ++ name, op)

def setupBuffers : Realm.Setup Unit := do
  discard <| Realm.constructor "ArrayBuffer" 1
  Realm.methods "ArrayBuffer" [("isView", 1)]
  Realm.species "ArrayBuffer"
  let buf := "ArrayBuffer.prototype"
  Realm.getter buf "byteLength"
  Realm.methods buf [("slice", 2)]
  Realm.getter buf "maxByteLength"
  Realm.getter buf "resizable"
  Realm.methods buf [("resize", 1), ("transfer", 0), ("transferToFixedLength", 0)]
  Realm.getter buf "detached"
  Realm.tag buf "ArrayBuffer"
  discard <| Realm.constructor "DataView" 1
  let view := "DataView.prototype"
  for key in ["buffer", "byteLength", "byteOffset"] do Realm.getter view key
  Realm.methods view (accessors.map fun (name, _, write) => (name, if write then 2 else 1))
  Realm.tag view "DataView"

private def bufferType (shared : Bool) : String :=
  if shared then "SharedArrayBuffer" else "ArrayBuffer"

/-- Buffer prototype methods require the particular brand. DataView
and typed array access use readBuffer for either kind. -/
def brandedBuffer (id : Nat) (shared : Bool) : Eval Bytes.Buffer := do
  let b ← readBuffer id
  ensure ((← world).shared.contains id == shared)
  return b

def createBuffer (args : List Val) (ctor : Val) (shared := false) : Eval Val := do
  let n ← toIndex (arg args)
  let maxLength ← match arg args 1 with
    | .obj id => do optionalIndex (← getName id "maxByteLength")
    | _ => pure .undefined
  let b ← checked (Bytes.allocate (.number (.ofNat n)) maxLength)
  let id ← makeFrom ctor (bufferType shared) (some (.buffer b))
  if shared then editWorld fun w => { w with shared := id :: w.shared }
  return .obj id

private def isView (v : Val) : Eval Bool := do
  let .obj id := v | return false
  match ← getSlot id with
  | some (.view ..) | some (.typed ..) => return true
  | _ => return false

def sliceBuffer (id : Nat) (initial : Bytes.Buffer) (args : List Val) (shared := false) :
    Eval Val := do
  if initial.detached then fault .typeError
  let first ← endpoint initial.byteLength (arg args)
  let last ← endpoint initial.byteLength (arg args 1) initial.byteLength
  let count := last - first
  let ctor ← speciesConstructor id (bufferType shared)
  let target ← requireObject (← construct ctor [.nat count])
  let dest ← brandedBuffer target shared
  -- In this realm a shared data block has one buffer identity.
  if dest.detached || target == id || dest.byteLength < count then fault .typeError
  let source ← readBuffer id
  if source.detached then fault .typeError
  -- If the source shrank, retain the species result's remaining bytes.
  let available := min count (source.byteLength - first)
  putSlot target (.buffer (copyRaw source dest first 0 available))
  return .obj target

private def bufferMethod (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  let id ← requireObject receiver
  let b ← brandedBuffer id false
  match name with
  | "ArrayBuffer.prototype.get byteLength" => return .nat (if b.detached then 0 else b.byteLength)
  | "ArrayBuffer.prototype.get resizable" => return .bool b.resizable
  | "ArrayBuffer.prototype.get maxByteLength" => return .nat b.maxByteLength
  | "ArrayBuffer.prototype.get detached" => return .bool b.detached
  | "ArrayBuffer.prototype.slice" => sliceBuffer id b args
  | "ArrayBuffer.prototype.resize" =>
    -- A fixed buffer rejects before converting the argument. A detached
    -- resizable buffer still performs the conversion.
    if !b.resizable then fault .typeError
    let n ← toIndex (arg args)
    let resized ← checked (Bytes.resize (← readBuffer id) (.number (.ofNat n)))
    putSlot id (.buffer resized)
    return .undefined
  | "ArrayBuffer.prototype.transfer" | "ArrayBuffer.prototype.transferToFixedLength" =>
    let size ← optionalIndex (arg args)
    let fixed := name == "ArrayBuffer.prototype.transferToFixedLength"
    let (old, fresh) ← checked (Bytes.transfer (← readBuffer id) size fixed)
    let target ← make "ArrayBuffer" (some (.buffer fresh))
    putSlot id (.buffer old)
    return .obj target
  | _ => block ("unknown ArrayBuffer method " ++ name)

private def createDataView (args : List Val) (ctor : Val) : Eval Val := do
  let buffer ← requireObject (arg args)
  discard <| readBuffer buffer
  let offset ← toIndex (arg args 1)
  let initial ← readBuffer buffer
  if initial.detached then fault .typeError
  if offset > initial.byteLength then fault .rangeError
  let length ← optionalIndex (arg args 2)
  let start := Value.number (.ofNat offset)
  -- The first bounds check uses the length captured *before* converting
  -- byteLength, even if that conversion grew the buffer.
  discard <| checked (Bytes.dataView initial start length)
  let proto ← constructorProto ctor "DataView"
  let view ← checked (Bytes.dataView (← readBuffer buffer) start length)
  return .obj (← alloc { proto } (some (.view buffer view)))

private def dataMethod (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  let id ← requireObject receiver
  let some (.view buffer view) ← getSlot id | fault .typeError
  match name with
  | "DataView.prototype.get buffer" => return .obj buffer
  | "DataView.prototype.get byteLength" =>
    return .nat (← checked (Bytes.dataByteLength (← readBuffer buffer) view))
  | "DataView.prototype.get byteOffset" =>
    return .nat (← checked (Bytes.dataByteOffset (← readBuffer buffer) view))
  | _ =>
    let some (kind, write) := dataOps.lookup name | block ("unknown DataView method " ++ name)
    let i ← toIndex (arg args)
    let offset := Value.number (.ofNat i)
    if write then
      let input ← elementInput kind (arg args 1)
      let current ← readBuffer buffer
      let little := Value.bool (arg args 2).truthy
      let updated ← checked (Bytes.dataSet current view kind offset input little)
      putSlot buffer (.buffer updated)
      return .undefined
    let little := Value.bool (arg args 1).truthy
    return .prim (← checked (Bytes.dataGet (← readBuffer buffer) view kind offset little))

def runBuffers : Native := fun name receiver args newTarget => do
  if let some ctor := newTarget then
    match name with
    | "ArrayBuffer" => return ← createBuffer args ctor
    | "DataView" => return ← createDataView args ctor
    | _ => fault .typeError
  match name with
  | "ArrayBuffer" | "DataView" => fault .typeError
  | "ArrayBuffer.get @@species" => return receiver
  | "ArrayBuffer.isView" => return .bool (← isView (arg args))
  | _ =>
    if "ArrayBuffer.prototype.".toList.isPrefixOf name.toList then
      return ← bufferMethod name receiver args
    if "DataView.prototype.".toList.isPrefixOf name.toList then
      return ← dataMethod name receiver args
    block ("unknown buffer intrinsic " ++ name)

/-- Length conversion precedes the maxByteLength getter. -/
theorem buffer_options_order (c : Context) (options : Nat) (ctor : Val) :
    ∃ k, runBuffers "ArrayBuffer" .undefined [.nat 1, .obj options] (some ctor) c =
      .suspend (.get options (.name "maxByteLength") (.obj options)) c k := ⟨_, rfl⟩

theorem dataView_requires_new (args : List Val) (v : Val) (c : Context) :
    runBuffers "DataView" v args none c = .error (.fault .typeError) c := rfl

example (options : Nat) (ctor : Val) (c : Context) :
    runBuffers "ArrayBuffer" .undefined [.prim (.number .negInf), .obj options] (some ctor) c =
      .error (.fault .rangeError) c := rfl

end Leaner.Source.Heap.Binary
