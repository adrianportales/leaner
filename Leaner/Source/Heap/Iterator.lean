import Leaner.Source.Heap.Convert
import Leaner.Source.Heap.Steps

/-!
Iterator records retain the original next method. An abrupt exit by a
consumer closes its iterator, while an error in next/done/value propagates
without a second call. A pending throw takes precedence over return errors.
-/
namespace Leaner.Source.Heap

def isConstructor (v : Val) : Eval Bool := do
  match (← world).callable v with
  | some (.native _ ctor) | some (.bound _ _ _ ctor) => return ctor
  | some (.closure i ..) => return (← program).code[i]?.any (·.form.constructable)
  | none => return false

def isArray (v : Val) : Eval Bool := do
  let .obj id := v | return false
  let target ← resolveProxyChain id false
  return (← world).store.isArray target

def iteratorFrom (v method : Val) : Eval Iterator := do
  let id ← requireObject (← call method v)
  return ⟨id, ← getName id "next"⟩

def iterator (v : Val) : Eval Iterator := do
  let some id ← getMethod v (← wellKnown "iterator") | fault .typeError
  iteratorFrom v (.obj id)

def Iterator.step (it : Iterator) : Eval (Option Val) := do
  let id ← requireObject (← call it.next (.obj it.id))
  if (← getName id "done").truthy then return none
  return some (← getName id "value")

def iteratorResult (v : Val) (done : Bool) : Eval Val := do
  let id ← make
  createData id (.name "value") v
  createData id (.name "done") (.bool done)
  return .obj id

def Iterator.close (it : Iterator) : Eval Unit := do
  let some method ← getMethod (.obj it.id) (.name "return") | return
  discard <| requireObject (← call (.obj method) (.obj it.id))

def Signal.isThrow : Signal → Bool
  | .fault _ | .abrupt (.thrown _) => true
  | _ => false

def Iterator.closeAbrupt {α : Type} (it : Iterator) (exit : Signal) : Eval α := do
  try it.close catch e => if !exit.isThrow then throw e
  throw exit

/-- Traverse lazily so callbacks can mutate the iterated object. The
guard is a model limit, never an implicit normal end to the sequence. -/
def Iterator.fold {α : Type} (it : Iterator) (init : α) (f : α → Val → Nat → Eval α) :
    Eval α := do
  let mut acc := init
  for i in steps 9007199254740991 do
    let some v ← it.step | return acc
    try acc ← f acc v i catch e => it.closeAbrupt e
  block "iterator exceeds maximum safe index"

def Iterator.toList (it : Iterator) : Eval (List Val) := do
  let xs ← it.fold [] fun xs v _ => pure (v :: xs)
  return xs.reverse

def iteratorList (v : Val) : Eval (List Val) := do (← iterator v).toList

end Leaner.Source.Heap
