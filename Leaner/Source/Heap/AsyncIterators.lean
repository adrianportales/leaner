import Leaner.Source.Heap.Realm

/-!
Asynchronous iteration. The wrapper for a synchronous iterator unwraps
the value in a separate Promise job. A real async iterator supplies an
awaitable result, whose value is used directly by for-await-of.
-/
namespace Leaner.Source.Heap.AsyncIterators

def setup : Realm.Setup Unit := do
  discard <| Realm.literal "AsyncIterator.prototype" "Object.prototype"
  Realm.symbolMethod "AsyncIterator.prototype" "asyncIterator" 0
  discard <| Realm.literal "AsyncFromSyncIterator.prototype" "AsyncIterator.prototype"
  Realm.methods "AsyncFromSyncIterator.prototype" [("next", 1), ("return", 1), ("throw", 1)]

def fromSync (it : Iterator) : Eval Iterator := do
  let id ← make "AsyncFromSyncIterator" (some (.asyncFromSync it))
  return ⟨id, ← getName id "next"⟩

def get (v : Val) : Eval Iterator := do
  let some id ← getMethod v (← wellKnown "asyncIterator") | fromSync (← iterator v)
  iteratorFrom v (.obj id)

/-- Both failures in PromiseResolve and later rejections close an
unfinished sync iterator, except when processing its return method. -/
private def continuation (it : Iterator) (cap : Promises.Capability) (result : Nat)
    (closeOnRejection : Bool) : Eval Unit := do
  let done := (← getName result "done").truthy
  let value ← getName result "value"
  let close := !done && closeOnRejection
  let p ← try
      Promises.promiseResolve (.obj (← getIntrinsic "Promise")) value
    catch e =>
      if close then it.closeAbrupt e else throw e
  Promises.subscribe (← requireObject p) (.fromSync cap done (if close then some it else none))

private def forward (name : String) (self : Val) (args : List Val)
    (cap : Promises.Capability) : Eval Unit := do
  let some (.asyncFromSync it) ← getSlot (← requireObject self) | fault .typeError
  let receiver := Val.obj it.id
  let params := args.take 1
  match name with
  | "AsyncFromSyncIterator.prototype.next" =>
    continuation it cap (← requireObject (← call it.next receiver params)) true
  | "AsyncFromSyncIterator.prototype.return" =>
    let some method ← getMethod receiver (.name "return") | do
      discard <| Promises.deliver cap (.ok (← iteratorResult (arg args) true))
      return
    continuation it cap (← requireObject (← call (.obj method) receiver params)) false
  | "AsyncFromSyncIterator.prototype.throw" =>
    let some method ← getMethod receiver (.name "throw") | do
      it.close
      fault .typeError
    continuation it cap (← requireObject (← call (.obj method) receiver params)) true
  | _ => block ("unknown async iterator method " ++ name)

def run : Native := fun name self args newTarget => do
  if newTarget.isSome then fault .typeError
  if name == "AsyncIterator.prototype.@@asyncIterator" then return self
  let cap ← Promises.newCapability
  if let .error reason ← Promises.capture (forward name self args cap) then
    discard <| Promises.deliver cap (.error reason)
  return cap.promise

/-- Preserve the original throw even if getting, calling or awaiting
return fails. The non-throw exit used by suspend must still propagate. -/
def close (receiver : Val) (pending : Abrupt) : Eval Unit := do
  try
    let some method ← getMethod receiver (.name "return") | abrupt pending
    AsyncTasks.suspend (← call (.obj method) receiver)
  catch e =>
    if e.isThrow && (Signal.abrupt pending).isThrow then abrupt pending
    else throw e

def closed (sent : Sent) (pending : Abrupt) : Eval Unit := do
  if let .thrown _ := pending then abrupt pending
  if sent.kind == .throwing then abrupt (.thrown sent.value)
  discard <| requireObject sent.value
  abrupt pending

theorem closed_throw (c : Context) (v : Val) (sent : Sent) :
    closed sent (.thrown v) c = .error (.abrupt (.thrown v)) c := by rfl

theorem closed_rejection (c : Context) (v reason : Val) :
    closed ⟨.throwing, reason⟩ (.returned v) c = .error (.abrupt (.thrown reason)) c := by rfl

end Leaner.Source.Heap.AsyncIterators
