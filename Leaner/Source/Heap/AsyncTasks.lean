import Leaner.Source.Heap.AsyncGenerators.Core

/-!
Async functions start synchronously. An await installs a reaction and
retains a frame with the original handler stack. The job which resumes
that frame uses the latest world. A pending operation with no available
job is distinct from both an exception and successful termination.
-/
namespace Leaner.Source.Heap.AsyncTasks

/-- Execute up to the next await, return, or throw. Only the terminal
two outcomes settle the function's own promise. -/
private def segment (id : Nat) (f : Frame) : Eval Unit := do
  let result ← Promises.capture (askValue (.enterUser f))
  let a ← context id
  if a.suspended.isNone then
    save id none
    let .task cap := a.target | block "invalid async function"
    discard <| Promises.deliver cap result

def start (f : Frame) : Eval Val := do
  let capability ← Promises.newCapability
  let id ← create (.task capability)
  segment id { f with asyncId := some id }
  return capability.promise

def resume (id : Nat) (rejected : Bool) (value : Val) : Eval Unit := do
  let a ← context id
  if let .returning g := a.target then
    save id none
    return ← AsyncGenerators.resumeReturn g (if rejected then .error value else .ok value)
  let some f := a.suspended | block "async context is already running"
  let kind := if rejected then ResumeKind.throwing else .next
  let f := { f with sent := ⟨kind, value⟩ }
  if let .generator g := a.target then
    save id none
    return ← AsyncGenerators.resume g f
  save id (some { a with suspended := none })
  segment id f

/-- One machine request per microtask, including jobs that call no JS. -/
def drain : Eval Unit := do
  for _ in steps 9007199254740991 do
    if !(← askBool .runJob) then return
  block "Promise job limit"

/-- The internal module capability never needs an observable
constructor lookup on the intrinsics exposed to user code. -/
def settle (p : Val) : Eval Val := do
  drain
  match ← Promises.outcome (← requireObject p) with
  | some (.ok x) => return x
  | some (.error reason) => abrupt (.thrown reason)
  | none => block "pending Promise without scheduled jobs"

def waitFor (v : Val) : Eval Val := do
  settle (← Promises.promiseResolve (.obj (← getIntrinsic "Promise")) v)

end Leaner.Source.Heap.AsyncTasks
