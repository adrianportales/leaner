import Leaner.Source.Heap.AsyncIterators
import Leaner.Source.Heap.Generators

/-!
Async generators use the ordinary lexical and exception frames. The
generator is created after parameter initialization. Delegation awaits
the inner iterator result, whereas plain yield awaits the value itself.
-/
namespace Leaner.Source.Heap.AsyncGenerators

def setup : Realm.Setup Unit := do
  let ctor ← Realm.native "AsyncGeneratorFunction" "AsyncGeneratorFunction" 1 true "Function"
  let fn ← Realm.literal "AsyncGeneratorFunction.prototype" "Function.prototype"
  let proto ← Realm.literal "AsyncGenerator.prototype" "AsyncIterator.prototype"
  Realm.value ctor "prototype" (.obj fn) false false
  Realm.value fn "prototype" (.obj proto) false
  Realm.value fn "constructor" (.obj ctor) false
  Realm.tag "AsyncGeneratorFunction.prototype" "AsyncGeneratorFunction"
  Realm.value proto "constructor" (.obj fn) false
  Realm.methods "AsyncGenerator.prototype" [("next", 1), ("return", 1), ("throw", 1)]
  Realm.tag "AsyncGenerator.prototype" "AsyncGenerator"

def start : Eval Unit := do
  let id ← makeFrom (← readName "*callee*") "AsyncGenerator"
  let f := { (← frame) with generator := some id }
  putSlot id (.asyncGenerator { paused := some f })
  AsyncTasks.detach (.obj id)

private def forward (it : Iterator) (sent : Sent) : Eval (DelegateStep × Val) := do
  let self := Val.obj it.id
  match sent.kind with
  | .next => return (.forward, ← call it.next self [sent.value])
  | .throwing =>
    let some method ← getMethod self (.name "throw") | do
      let some close ← getMethod self (.name "return") | fault .typeError
      return (.missingThrow, ← call (.obj close) self)
    return (.forward, ← call (.obj method) self [sent.value])
  | .returning =>
    let some method ← getMethod self (.name "return") | return (.missingReturn, sent.value)
    return (.returning, ← call (.obj method) self [sent.value])

def delegate (it : Iterator) : Eval Unit := do
  let sent := (← frame).sent
  editFrame fun f => { f with delegate := none, sent := {} }
  let (step, v) ← forward it sent
  editFrame fun f => { f with delegate := some it, delegateStep := step }
  try AsyncTasks.suspend v catch e =>
    -- A throwing constructor getter can fail PromiseResolve before suspension.
    editFrame fun f => { f with delegate := none, delegateStep := .forward }
    throw e

def delegated : Eval Val := do
  let f ← frame
  let some it := f.delegate | block "missing async delegation"
  editFrame fun x => { x with delegate := none, delegateStep := .forward }
  let value ← Generators.receive
  if f.delegateStep == .missingReturn then abrupt (.returned value)
  let result ← requireObject value
  if f.delegateStep == .missingThrow then fault .typeError
  let done := (← getName result "done").truthy
  let inner ← getName result "value"
  if !done then
    -- Resume at the first of the two paired delegation instructions.
    editFrame fun x => { x with delegate := some it, pc := x.pc - 2 }
    yieldValue inner
  if f.delegateStep == .returning then abrupt (.returned inner)
  return inner

def run : Native := fun name self args newTarget => do
  if name == "AsyncGeneratorFunction" then block "dynamic async generator compilation"
  if newTarget.isSome then fault .typeError
  let kind ← match name with
    | "AsyncGenerator.prototype.next" => pure ResumeKind.next
    | "AsyncGenerator.prototype.return" => pure .returning
    | "AsyncGenerator.prototype.throw" => pure .throwing
    | _ => block ("unknown async generator method " ++ name)
  requestStep self ⟨kind, arg args⟩

end Leaner.Source.Heap.AsyncGenerators
