import Leaner.Source.Heap.AsyncTasks.Core

/-!
An async generator serializes its requests. Keep the busy flag set
while resolving an iterator result, since even a then getter on that
ordinary object can reenter the generator. Process queued sends in the
same job until an actual await or an empty queue suspends the work.
-/
namespace Leaner.Source.Heap.AsyncGenerators

private def state (id : Nat) : Eval AsyncGenerator := do
  let some (.asyncGenerator s) ← getSlot id | fault .typeError
  return s

private def save (id : Nat) (s : AsyncGenerator) : Eval Unit :=
  putSlot id (.asyncGenerator s)

def contents (s : AsyncGenerator) : List AsyncRequest := s.front ++ s.back.reverse

def enqueue (s : AsyncGenerator) (r : AsyncRequest) : AsyncGenerator :=
  { s with back := r :: s.back, busy := true }

private def ready (s : AsyncGenerator) : AsyncGenerator :=
  if s.front.isEmpty then { s with front := s.back.reverse, back := [] } else s

theorem enqueue_fifo (s : AsyncGenerator) (r : AsyncRequest) :
    contents (enqueue s r) = contents s ++ [r] := by
  simp [contents, enqueue]

theorem ready_preserves_requests (s : AsyncGenerator) :
    contents (ready s) = contents s := by
  cases s with
  | mk paused atStart busy front back => cases front <;> simp [ready, contents]

def yieldValue (v : Val) : Eval Unit := do
  let f ← frame
  let some id := f.generator | block "yield outside async generator"
  let s ← state id
  save id { s with paused := some { f with asyncId := none } }
  AsyncTasks.detach v

private def complete (id : Nat) (completion : Except Val Val) : Eval Unit := do
  let s ← state id
  let req :: front := s.front | block "missing async generator request"
  save id { s with front }
  match completion with
  | .ok v =>
    let result ← iteratorResult v s.paused.isNone
    discard <| Promises.deliver req.capability (.ok result)
  | .error e => discard <| Promises.deliver req.capability (.error e)

/-- A true result allows another queued request in the current job.
An await keeps the current request at the front of the queue. -/
private def execute (id : Nat) (f : Frame) : Eval Bool := do
  let contextId ← AsyncTasks.create (.generator id)
  save id { (← state id) with paused := none, atStart := false }
  let result ← Promises.capture (askValue (.enterUser { f with asyncId := some contextId }))
  if (← AsyncTasks.context contextId).suspended.isSome then return false
  AsyncTasks.save contextId none
  complete id result
  return true

private def returnResult (id : Nat) (result : Except Val Val) : Eval Bool := do
  let s ← state id
  if let some f := s.paused then
    if !s.atStart then
      let sent : Sent := match result with
        | .ok v => ⟨.returning, v⟩
        | .error e => ⟨.throwing, e⟩
      return ← execute id { f with sent }
  save id { s with paused := none, atStart := false }
  complete id result
  return true

private def awaitReturn (id : Nat) (v : Val) : Eval Bool := do
  let contextId ← AsyncTasks.create (.returning id)
  match ← Promises.capture (Promises.awaitValue v contextId) with
  | .ok _ => return false
  | .error reason =>
    AsyncTasks.save contextId none
    returnResult id (.error reason)

private def next (id : Nat) (s : AsyncGenerator) (sent : Sent) : Eval Bool := do
  if sent.kind == .returning then return ← awaitReturn id sent.value
  if let some f := s.paused then
    if !s.atStart || sent.kind == .next then
      return ← execute id { f with sent := if s.atStart then {} else sent }
  save id { s with paused := none, atStart := false }
  complete id (if sent.kind == .throwing then .error sent.value else .ok .undefined)
  return true

private def pump (id : Nat) : Eval Unit := do
  for _ in steps 9007199254740991 do
    let s := ready (← state id)
    let req :: _ := s.front | do
      save id { s with busy := false }
      return
    save id s
    if !(← next id s req.sent) then return
  block "async generator queue limit"

def requestStep (self : Val) (sent : Sent) : Eval Val := do
  let cap ← Promises.newCapability
  match ← Promises.capture (do
    let id ← requireObject self
    let s ← state id
    save id (enqueue s ⟨sent, cap⟩)
    if !s.busy then pump id) with
  | .error reason => discard <| Promises.deliver cap (.error reason)
  | .ok _ => pure ()
  return cap.promise

def resume (id : Nat) (f : Frame) : Eval Unit := do
  if ← execute id f then pump id

def resumeReturn (id : Nat) (result : Except Val Val) : Eval Unit := do
  if ← returnResult id result then pump id

end Leaner.Source.Heap.AsyncGenerators
