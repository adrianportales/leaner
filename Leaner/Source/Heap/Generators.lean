import Leaner.Source.Heap.Realm

/-!
A suspended generator retains an ordinary frame, including pending
finally completions and iteration records. A resumption enters that
frame via the same call machine as any other user function. There is
no saved copy of the world and no recursive interpreter.
-/
namespace Leaner.Source.Heap.Generators

def setup : Realm.Setup Unit := do
  let ctor ← Realm.native "GeneratorFunction" "GeneratorFunction" 1 true "Function"
  let fn ← Realm.literal "GeneratorFunction.prototype" "Function.prototype"
  let proto ← Realm.literal "Generator.prototype" "Iterator.prototype"
  Realm.value ctor "prototype" (.obj fn) false false
  Realm.value fn "prototype" (.obj proto) false
  Realm.value fn "constructor" (.obj ctor) false
  Realm.tag "GeneratorFunction.prototype" "GeneratorFunction"
  Realm.value proto "constructor" (.obj fn) false
  Realm.methods "Generator.prototype" [("next", 1), ("return", 1), ("throw", 1)]
  Realm.tag "Generator.prototype" "Generator"

/-- Parameter initialization runs at the original call. The body starts
only on next, when the first caller-supplied value is ignored. -/
def start : Eval Unit := do
  let id ← makeFrom (← readName "*callee*") "Generator"
  let f := { (← frame) with generator := some id }
  putSlot id (.generator (.paused f true))
  editFrame fun current => { current with handlers := [] }
  abrupt (.returned (.obj id))

private def pause (result : Val) (delegate : Option Iterator) : Eval Unit := do
  let f ← frame
  let some id := f.generator | block "yield outside generator"
  let pc := if delegate.isSome then f.pc - 1 else f.pc
  putSlot id (.generator (.paused { f with pc, delegate, sent := {} } false))
  -- Unwinding the *saved* handlers is deferred to resumption.
  editFrame fun current => { current with handlers := [] }
  abrupt (.returned result)

def yieldValue (v : Val) : Eval Unit := do
  pause (← iteratorResult v false) none

def receive : Eval Val := do
  let sent := (← frame).sent
  editFrame fun f => { f with sent := {} }
  match sent.kind with
  | .next => return sent.value
  | .throwing => abrupt (.thrown sent.value)
  | .returning => abrupt (.returned sent.value)

private def delegateStep (it : Iterator) (sent : Sent) : Eval Val := do
  let receiver := Val.obj it.id
  match sent.kind with
  | .next => call it.next receiver [sent.value]
  | .throwing =>
    let some method ← getMethod receiver (.name "throw") | do
      it.close
      fault .typeError
    call (.obj method) receiver [sent.value]
  | .returning =>
    let some method ← getMethod receiver (.name "return") | abrupt (.returned sent.value)
    call (.obj method) receiver [sent.value]

/-- Forward a result whose done flag is false verbatim. Reading its value
at the outer yield would observably invoke getters too soon. -/
def delegateYield (it : Iterator) : Eval Val := do
  let sent := (← frame).sent
  editFrame fun f => { f with sent := {}, delegate := none }
  let result ← requireObject (← delegateStep it sent)
  if !(← getName result "done").truthy then
    pause (.obj result) (some it)
  let v ← getName result "value"
  if sent.kind == .returning then abrupt (.returned v)
  return v

private def finished (sent : Sent) : Eval Val := do
  match sent.kind with
  | .next => iteratorResult .undefined true
  | .returning => iteratorResult sent.value true
  | .throwing => abrupt (.thrown sent.value)

def resume (self : Val) (sent : Sent) : Eval Val := do
  let id ← requireObject self
  let some (.generator state) ← getSlot id | fault .typeError
  match state with
  | .executing => fault .typeError
  | .completed => finished sent
  | .paused saved atStart =>
    if atStart && sent.kind != .next then
      putSlot id (.generator .completed)
      return ← finished sent
    putSlot id (.generator .executing)
    let active := if atStart then saved else { saved with sent }
    let v ← try askValue (.enterUser active) catch e =>
      putSlot id (.generator .completed)
      throw e
    if let some (.generator (.paused ..)) ← getSlot id then return v
    putSlot id (.generator .completed)
    iteratorResult v true

def run : Native := fun name self args newTarget => do
  if name == "GeneratorFunction" then block "dynamic generator compilation"
  if newTarget.isSome then fault .typeError
  let kind ← match name with
    | "Generator.prototype.next" => pure ResumeKind.next
    | "Generator.prototype.return" => pure .returning
    | "Generator.prototype.throw" => pure .throwing
    | _ => block ("unknown generator method " ++ name)
  resume self ⟨kind, arg args⟩

theorem rejects_reentry (c : Context) (id : Nat) (sent : Sent)
    (h : c.world.slot id = some (.generator .executing)) :
    resume (.obj id) sent c = .error (.fault .typeError) c := by
  simp [resume, getSlot, requireObject, world, bind, pure, Progress.bind, h]
  rfl

theorem throw_completed (c : Context) (id : Nat) (v : Val)
    (h : c.world.slot id = some (.generator .completed)) :
    resume (.obj id) ⟨.throwing, v⟩ c = .error (.abrupt (.thrown v)) c := by
  simp [resume, getSlot, requireObject, world, bind, pure, Progress.bind, h, finished]
  rfl

end Leaner.Source.Heap.Generators
