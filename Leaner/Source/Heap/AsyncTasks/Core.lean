import Leaner.Source.Heap.Promises.Core

/-!
Await suspends the current user frame without unwinding its handlers.
The associated Promise job resumes this frame in the latest world.
-/
namespace Leaner.Source.Heap.AsyncTasks

def context (id : Nat) : Eval AsyncActivation := do
  let some a := (← world).asyncContexts[id]?.join | block "invalid async context"
  return a

def save (id : Nat) (value : Option AsyncActivation) : Eval Unit :=
  editWorld fun w => { w with asyncContexts := w.asyncContexts.setIfInBounds id value }

def create (target : AsyncTarget) : Eval Nat := do
  let id := (← world).asyncContexts.size
  editWorld fun w => { w with asyncContexts := w.asyncContexts.push (some ⟨target, none⟩) }
  return id

def detach (value : Val) : Eval Unit := do
  editFrame fun current => { current with handlers := [] }
  abrupt (.returned value)

def suspend (v : Val) : Eval Unit := do
  let f ← frame
  let some id := f.asyncId | block "await outside async context"
  Promises.awaitValue v id
  save id (some { (← context id) with suspended := some f })
  detach .undefined

end Leaner.Source.Heap.AsyncTasks
