import Leaner.Source.Heap.Binary.Base

/-!
TypedArray construction, species and bulk assignment (§§23.2.2–23.2.5).
The internal name of the nonglobal %TypedArray% constructor is TypedArray.
Concrete constructors inherit from it. Custom constructors can return
an existing view, even one sharing the source's storage.
-/
namespace Leaner.Source.Heap.Binary

open TypedArray

def setupTyped (methods : List (String × Nat)) : Realm.Setup Unit := do
  let proto ← Realm.literal "TypedArray.prototype"
  let ctor ← Realm.native "TypedArray" "TypedArray" 0 true
  Realm.value ctor "prototype" (.obj proto) false false
  Realm.value proto "constructor" (.obj ctor)
  Realm.methods "TypedArray" [("of", 0), ("from", 1)]
  Realm.species "TypedArray"
  for key in ["buffer", "byteLength", "byteOffset", "length"] do
    Realm.getter "TypedArray.prototype" key
  Realm.methods "TypedArray.prototype" methods
  Realm.alias "TypedArray.prototype" "toString" "Array.prototype.toString"
  let tag ← Realm.native "TypedArray.prototype.get @@toStringTag" "get [Symbol.toStringTag]" 0
  Realm.install proto (.sym (← Realm.sym "toStringTag")) (.accessor (some tag) none false true)
  Realm.symbolAlias "TypedArray.prototype" "iterator" "TypedArray.prototype.values"
  for (name, kind) in constructors do
    let concrete ← Realm.constructor name 3 true "TypedArray.prototype" "TypedArray"
    let size := Val.nat (Bytes.bytesPerElement kind)
    Realm.value concrete "BYTES_PER_ELEMENT" size false false
    Realm.value (← Realm.ref (name ++ ".prototype")) "BYTES_PER_ELEMENT" size false false

private def bindView (id buffer : Nat) (spec : Bytes.TypedView) : Eval View := do
  putSlot id (.typed buffer spec)
  return ⟨id, buffer, spec⟩

private def allocateView (id : Nat) (kind : Kind) (len : Nat) : Eval View := do
  let (b, spec) ← checked (Bytes.typedAllocate kind (.number (.ofNat len)))
  bindView id (← make "ArrayBuffer" (some (.buffer b))) spec

/-- SetTypedArrayFromTypedArray always snapshots the input, including
for overlapping views with different element sizes. The old immutable
buffer is that snapshot. Equal types preserve all bits. -/
private def setTyped (target : View) (offset : Nat) (source : View) (count : Nat) : Eval Unit := do
  ensure (isBig target.kind == isBig source.kind)
  let snapshot ← source.current
  if source.kind == target.kind then
    let b := copyRaw snapshot (← target.current) source.spec.offset
      (target.location offset) (count * target.size)
    putSlot target.buffer (.buffer b)
    return
  for i in steps count do
    let x := Bytes.typedGet snapshot source.spec (.ofNat i)
    target.write (offset + i) (.prim x)

private def fromBuffer (id : Nat) (kind : Kind) (buffer : Nat) (args : List Val) : Eval View := do
  let offset ← toIndex (arg args 1)
  -- Misalignment rejects before the argument for the length is coerced.
  if offset % Bytes.bytesPerElement kind != 0 then fault .rangeError
  let length ← optionalIndex (arg args 2)
  let spec ← checked (Bytes.typedView (← readBuffer buffer) kind (.number (.ofNat offset)) length)
  bindView id buffer spec

private def mapped (fn thisArg value : Val) (i : Nat) : Eval Val := do
  if fn == .undefined then return value
  call fn thisArg [value, .nat i]

def View.writeList (target : View) (values : List Val) (fn thisArg : Val := .undefined) :
    Eval Unit := do
  for (v, i) in values.zipIdx do
    target.write i (← mapped fn thisArg v i)

private def fromLike (target : View) (source len offset : Nat) (fn thisArg : Val) :
    Eval Unit := do
  for i in steps len do
    let x ← getKey source (.index i)
    target.write (offset + i) (← mapped fn thisArg x i)

private def initializeView (id : Nat) (kind : Kind) (src : Nat) (args : List Val) : Eval View := do
  match ← getSlot src with
  | some (.typed buffer spec) =>
    let source := View.mk src buffer spec
    let len ← source.validate
    let target ← allocateView id kind len
    setTyped target 0 source len
    return target
  | some (.buffer _) => fromBuffer id kind src args
  | _ =>
    if let some f ← getMethod (.obj src) (← wellKnown "iterator") then
      let it ← iteratorFrom (.obj src) (.obj f)
      let values ← it.toList
      let target ← allocateView id kind values.length
      target.writeList values
      return target
    let len ← lengthOf src
    let target ← allocateView id kind len
    fromLike target src len 0 .undefined .undefined
    return target

def createTyped (kind : Kind) (args : List Val) (ctor : Val) : Eval Val := do
  -- An object argument is inspected only after reading newTarget.prototype.
  -- A primitive argument is the length and is converted before that lookup.
  if let .obj src := arg args then
    let id ← makeFrom ctor (typeName kind)
    return (← initializeView id kind src args).value
  let len ← toIndex (arg args)
  let id ← makeFrom ctor (typeName kind)
  return (← allocateView id kind len).value

/-- Validate the returned view *after* user code has run. Only the
single-number form imposes a minimum length on the result. -/
private def fromConstructor (ctor : Val) (args : List Val) : Eval View := do
  let view ← requireView (← construct ctor args)
  let length ← view.validate
  if let [.prim (.number minimum)] := args then
    if (JS.Number.ofNat length).lt minimum then fault .typeError
  return view

def View.species (exemplar : View) (args : List Val) : Eval View := do
  let ctor ← speciesConstructor exemplar.id (typeName exemplar.kind)
  let result ← fromConstructor ctor args
  ensure (isBig result.kind == isBig exemplar.kind)
  return result

def View.sameType (exemplar : View) (len : Nat) : Eval View := do
  let ctor ← getIntrinsic (typeName exemplar.kind)
  fromConstructor (.obj ctor) [.nat len]

def ofTyped (ctor : Val) (items : List Val) : Eval Val := do
  ensure (← isConstructor ctor)
  let result ← fromConstructor ctor [.nat items.length]
  result.writeList items
  return result.value

def fromTyped (ctor : Val) (args : List Val) : Eval Val := do
  ensure (← isConstructor ctor)
  let source := arg args
  let fn := arg args 1
  let thisArg := arg args 2
  if fn != .undefined then ensure (← callable fn)
  if let some f ← getMethod source (← wellKnown "iterator") then
    -- Finish the iterator before construction and mapping. A mapper
    -- failure at that stage does not close an already exhausted iterator.
    let it ← iteratorFrom source (.obj f)
    let values ← it.toList
    let target ← fromConstructor ctor [.nat values.length]
    target.writeList values fn thisArg
    return target.value
  let obj ← toObject source
  let len ← lengthOf obj
  let target ← fromConstructor ctor [.nat len]
  fromLike target obj len 0 fn thisArg
  return target.value

def setElements (target : View) (args : List Val) : Eval Val := do
  let offset ← toNumber (arg args 1)
  if offset == .negInf || offset.truncInt < 0 then fault .rangeError
  -- Positive infinity and overflow are checked after validating both
  -- views or, for array-like input, after observing its length.
  let index := offset.truncInt.toNat
  let targetLength ← target.validate
  if let some source ← asView (arg args) then
    let len ← source.validate
    if offset == .posInf || index + len > targetLength then fault .rangeError
    setTyped target index source len
  else
    let source ← toObject (arg args)
    let len ← lengthOf source
    if offset == .posInf || index + len > targetLength then fault .rangeError
    fromLike target source len index .undefined .undefined
  return .undefined

theorem primitive_bad_length (k : Kind) (ctor : Val) (c : Context) :
    createTyped k [.prim (.number .negInf)] ctor c = .error (.fault .rangeError) c := rfl

theorem set_negative_offset (target : View) (source : Val) (c : Context) :
    setElements target [source, .prim (.number (.ofInt (-1)))] c =
      .error (.fault .rangeError) c := rfl

end Leaner.Source.Heap.Binary
