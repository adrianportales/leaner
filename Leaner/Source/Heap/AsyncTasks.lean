import Leaner.Source.Heap.Promises.Core

/-!
Async functions start synchronously. An await installs a reaction and
retains a frame with the original handler stack. The job which resumes
that frame uses the latest world. A pending operation with no available
job is distinct from both an exception and successful termination.
-/
namespace Leaner.Source.Heap.AsyncTasks

private def context (id : Nat) : Eval AsyncActivation := do
  let some a := (← world).asyncContexts[id]?.join | block "invalid async context"
  return a

private def save (id : Nat) (value : Option AsyncActivation) : Eval Unit :=
  editWorld fun w => { w with asyncContexts := w.asyncContexts.setIfInBounds id value }

/-- Execute up to the next await, return, or throw. Only the terminal
two outcomes settle the function's own promise. -/
private def segment (id : Nat) (f : Frame) : Eval Unit := do
  let result ← Promises.capture (askValue (.enterUser f))
  let a ← context id
  if a.suspended.isNone then
    save id none
    discard <| Promises.deliver a.capability result

def start (f : Frame) : Eval Val := do
  let capability ← Promises.newCapability
  let id := (← world).asyncContexts.size
  editWorld fun w => { w with asyncContexts := w.asyncContexts.push (some ⟨capability, none⟩) }
  segment id { f with asyncId := some id }
  return capability.promise

def suspend (v : Val) : Eval Unit := do
  let f ← frame
  let some id := f.asyncId | block "await outside async context"
  Promises.awaitValue v id
  save id (some { (← context id) with suspended := some f })
  editFrame fun current => { current with handlers := [] }
  abrupt (.returned .undefined)

def resume (id : Nat) (rejected : Bool) (value : Val) : Eval Unit := do
  let a ← context id
  let some f := a.suspended | block "async context is already running"
  save id (some { a with suspended := none })
  let kind := if rejected then ResumeKind.throwing else .next
  segment id { f with sent := ⟨kind, value⟩ }

/-- One machine request per microtask, including jobs that call no JS. -/
def drain : Eval Unit := do
  for _ in steps 9007199254740991 do
    if !(← askBool .runJob) then return
  block "Promise job limit"

def waitFor (v : Val) : Eval Val := do
  let p ← Promises.promiseResolve (.obj (← getIntrinsic "Promise")) v
  drain
  match ← Promises.outcome (← requireObject p) with
  | some (.ok x) => return x
  | some (.error reason) => abrupt (.thrown reason)
  | none => block "pending Promise without scheduled jobs"

end Leaner.Source.Heap.AsyncTasks
