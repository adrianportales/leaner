import Leaner.Source.Heap.AsyncIterators

/-!
Array.fromAsync, ECMA-262 2026 §23.1.2.2. Each invocation proceeds up
to its first Await in the caller's job. Subsequent segments run as
Promise reactions. Nothing here drains the queue or polls a promise.
-/
namespace Leaner.Source.Heap.ArrayFromAsync
open Promises

def setup : Realm.Setup Unit :=
  Realm.methods "Array" [("fromAsync", 1)]

private def waitOn (value : Val) (k : ArrayAwait) : Eval Unit := do
  let p ← promiseResolve (.obj (← getIntrinsic "Promise")) value
  subscribe (← requireObject p) (.fromArray k)

private def reject (cap : Capability) (reason : Val) : Eval Unit := do
  discard <| deliver cap (.error reason)

/-- Convert a synchronous throw in the current segment into rejection of
the outer async function. Model limits propagate through capture. -/
def segment (cap : Capability) (body : Eval Unit) : Eval Unit := do
  if let .error reason ← capture body then reject cap reason

/-- AsyncIteratorClose with a pending throw (§7.4.14). The original
exception wins over failures of GetMethod, Call and Await. A successful
call must still be awaited, even when it returns a primitive. -/
private def consumerError (s : ArrayState) (reason : Val) : Eval Unit := do
  if let .iterable it := s.source then
    let close : Eval Bool := do
      let self := Val.obj it.id
      let some fn ← getMethod self (.name "return") | return false
      waitOn (← call (.obj fn) self) (.closing s.capability reason)
      return true
    if let .ok true ← capture close then return
  reject s.capability reason

private def finish (s : ArrayState) : Eval Unit := do
  setKey s.output .length (.nat s.index)
  discard <| deliver s.capability (.ok (.obj s.output))

/-- Begin one iteration. An exhausted array-like input completes immediately,
while each iterable input requires an awaited call to next. -/
def advance (s : ArrayState) : Eval Unit := do
  match s.source with
  | .iterable it =>
    if s.index ≥ 0x1fffffffffffff then
      let error ← make "TypeError" (some (.error "TypeError"))
      return ← consumerError s (.obj error)
    waitOn (← call it.next (.obj it.id)) (.input s)
  | .arrayLike source length =>
    if s.index ≥ length then return ← finish s
    waitOn (← getKey source (.index s.index)) (.input s)

private def storeValue (s : ArrayState) (value : Val) : Eval Unit := do
  match ← capture (createData s.output (.index s.index) value) with
  | .error reason => consumerError s reason
  | .ok () => advance { s with index := s.index + 1 }

private def consume (s : ArrayState) (value : Val) : Eval Unit := do
  if s.mapper == .undefined then return ← storeValue s value
  let mapValue : Eval Unit := do
    let mapped ← call s.mapper s.thisArg [value, .nat s.index]
    waitOn mapped (.mapped s)
  if let .error reason ← capture mapValue then consumerError s reason

-- A real async iterator supplies an awaited result object. Its value
-- field goes directly to the mapper or property definition. The
-- async-from-sync adapter already awaits each yielded value itself.
private def inputReady (s : ArrayState) (value : Val) : Eval Unit := do
  match s.source with
  | .arrayLike .. => consume s value
  | .iterable _ =>
    let result ← requireObject value
    if (← getName result "done").truthy then return ← finish s
    consume s (← getName result "value")

def resume (k : ArrayAwait) (result : Except Val Val) : Eval Unit :=
  match k, result with
  | .input s, .error reason => reject s.capability reason
  | .input s, .ok value => segment s.capability (inputReady s value)
  | .mapped s, .error reason => consumerError s reason
  | .mapped s, .ok value => segment s.capability (storeValue s value)
  | .closing cap reason, _ => reject cap reason

private def sourceOf (items : Val) : Eval ArraySource := do
  if let some method ← getMethod items (← wellKnown "asyncIterator") then
    return .iterable (← iteratorFrom items (.obj method))
  if let some method ← getMethod items (← wellKnown "iterator") then
    let it ← iteratorFrom items (.obj method)
    return .iterable (← AsyncIterators.fromSync it)
  let source ← toObject items
  return .arrayLike source (← lengthOf source)

private def destination (ctor : Val) (source : ArraySource) : Eval Nat := do
  let length := match source with
    | .iterable _ => none
    | .arrayLike _ n => some n
  if ← isConstructor ctor then
    return ← requireObject (← construct ctor (length.toList.map Val.nat))
  newArray (length.getD 0)

private def start (capability : Capability) (ctor : Val) (args : List Val) : Eval Unit := do
  let mapper := arg args 1
  if mapper != .undefined then ensure (← callable mapper)
  -- Both iterator acquisition (including the next getter) and the
  -- array-like length lookup precede construction of the destination.
  let source ← sourceOf (arg args)
  let output ← destination ctor source
  advance { capability, output, source, mapper, thisArg := arg args 2 }

def run : Native := fun name receiver args newTarget => do
  if name != "Array.fromAsync" then block ("unknown async array method " ++ name)
  if newTarget.isSome then fault .typeError
  let cap ← newCapability
  segment cap (start cap receiver args)
  return cap.promise

/-- The reaction consumes exactly the head job and sees the post-dequeue
world. The queue is never reset to the state at suspension. -/
theorem runJob_dispatch (resumeAsync : Nat → Bool → Val → Eval Unit)
    {c : Context} {k : ArrayAwait} {result : Except Val Val} {q : Jobs}
    (h : c.world.promiseJobs.pop = some (.reaction (.fromArray k) result, q)) :
    ∃ next, runJob resumeAsync c =
        .suspend (.fromArray k result) { c with world.promiseJobs := q } next ∧
      ∀ v d, next (.ok (.value v)) d = .ok true d := by
  simp only [runJob, world, Bind.bind, instMonadEval, Progress.bind, h]
  exact ⟨_, rfl, fun _ _ => rfl⟩

theorem input_rejected (s : ArrayState) (reason : Val) (c : Context) :
    ∃ next, resume (.input s) (.error reason) c =
      .suspend (.call s.capability.reject .undefined [reason] none) c next :=
  ⟨_, rfl⟩

theorem mapper_rejected (s : ArrayState) (it : Iterator) (reason : Val) (c : Context) :
    ∃ getReturn, resume (.mapped { s with source := .iterable it }) (.error reason) c =
        .suspend (.get it.id (.name "return") (.obj it.id)) c getReturn ∧
      ∀ other d, ∃ next, getReturn (.error (.abrupt (.thrown other))) d =
        .suspend (.call s.capability.reject .undefined [reason] none) d next :=
  ⟨_, rfl, fun _ _ => ⟨_, rfl⟩⟩

theorem close_preserves_throw (cap : Capability) (reason : Val)
    (result : Except Val Val) (c : Context) :
    ∃ next, resume (.closing cap reason) result c =
      .suspend (.call cap.reject .undefined [reason] none) c next :=
  ⟨_, rfl⟩

/-- No implicit Await of the value field on the async iterator path.
Even a promise is stored unchanged when the mapper is absent. -/
theorem store_iterator_value (s : ArrayState) (it : Iterator) (result : Nat)
    (value : Val) (a b c : Context) :
    ∃ done read write,
      resume (.input { s with source := .iterable it, mapper := .undefined })
          (.ok (.obj result)) a =
        .suspend (.get result (.name "done") (.obj result)) a done ∧
      done (.ok (.value (.bool false))) b =
        .suspend (.get result (.name "value") (.obj result)) b read ∧
      read (.ok (.value value)) c =
        .suspend (.define s.output (.index s.index) (.data value)) c write :=
  ⟨_, _, _, rfl, rfl, rfl⟩

/-- A successful mapped write resumes at the next index in the new world. -/
theorem write_advance (s : ArrayState) (value : Val) (c : Context) :
    ∃ write, resume (.mapped s) (.ok value) c =
        .suspend (.define s.output (.index s.index) (.data value)) c write ∧
      ∀ d, write (.ok (.value (.bool true))) d =
        segment s.capability (advance { s with index := s.index + 1 }) d :=
  ⟨_, rfl, fun _ => rfl⟩

/-- Even at the exact iteration limit, a fresh TypeError is created and
iterator close begins before any further next call. -/
theorem index_limit (s : ArrayState) (it : Iterator) (c : Context) :
    ∃ close, advance { s with source := .iterable it, index := 2^53 - 1 } c =
        .suspend (.get it.id (.name "return") (.obj it.id))
          { c with world := (c.world.alloc { proto := c.world.proto "TypeError" }
                                (some (.error "TypeError"))).1 } close ∧
      ∀ e, ∃ next, close (.ok (.value .undefined)) e =
        .suspend (.call s.capability.reject .undefined [.obj c.world.store.objects.size] none)
          e next :=
  ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩

/-- Set the final length before delivering the array-like result. -/
theorem array_like_last (s : ArrayState) (src : Nat) (c : Context) :
    ∃ setLength, advance { s with source := .arrayLike src s.index } c =
        .suspend (.set s.output .length (.nat s.index) (.obj s.output)) c setLength ∧
      ∀ e, ∃ next, setLength (.ok (.value (.bool true))) e =
        .suspend (.call s.capability.resolve .undefined [.obj s.output] none) e next := by
  simp only [advance, ge_iff_le, Nat.le_refl, if_true]
  exact ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩

example (receiver target : Val) (args : List Val) (c : Context) :
    run "Array.fromAsync" receiver args (some target) c = .error (.fault .typeError) c := rfl

end Leaner.Source.Heap.ArrayFromAsync
