import Leaner.Source.Heap.Iterator

/-!
Promise jobs, capabilities and built-in callbacks (ECMA-262 2025 §27.2).
This module sits below function invocation. Callback bodies issue ordinary
heap requests, so user code can mutate the world, throw, or suspend.
The single-agent host uses FIFO scheduling and a no-op rejection tracker.
-/
namespace Leaner.Source.Heap.Promises

def Jobs.toList (q : Jobs) : List Job := q.front ++ q.back.reverse

def Jobs.enqueue (q : Jobs) (job : Job) : Jobs := { q with back := job :: q.back }

-- Reactions and the tail of the queue both use newest-first storage.
def Jobs.notify (q : Jobs) (reactions : List Reaction) (result : Except Val Val) : Jobs :=
  { q with back := (reactions.map fun r => Job.reaction r result) ++ q.back }

def Jobs.pop (q : Jobs) : Option (Job × Jobs) :=
  match q.front with
  | j :: rest => some (j, { q with front := rest })
  | [] => match q.back.reverse with
    | j :: rest => some (j, { front := rest })
    | [] => none

def Status.outcome : Status → Option (Except Val Val)
  | .pending _ => none
  | .fulfilled v => some (.ok v)
  | .rejected v _ => some (.error v)

def Status.finish (s : Status) (result : Except Val Val) : Status :=
  match s with
  | .pending rs => match result with
    | .ok v => .fulfilled v
    | .error v => .rejected v (!rs.isEmpty)
  | _ => s

def Status.attach (s : Status) (r : Reaction) : Status :=
  match s with
  | .pending rs => .pending (r :: rs)
  | .rejected v _ => .rejected v true
  | .fulfilled v => .fulfilled v

private def status (id : Nat) : Eval Status := do
  let some (.promise s) ← getSlot id | fault .typeError
  return s

/-- Inspect a Promise without calling any user property. A non-Promise
receiver fails the brand check. The outer none denotes a pending Promise. -/
def outcome (id : Nat) : Eval (Option (Except Val Val)) := do return (← status id).outcome

private def settle (id : Nat) (result : Except Val Val) : Eval Unit := do
  let s ← status id
  if let .pending reactions := s then
    putSlot id (.promise (s.finish result))
    editWorld fun w => { w with promiseJobs := w.promiseJobs.notify reactions result }

def subscribe (id : Nat) (r : Reaction) : Eval Unit := do
  let s ← status id
  putSlot id (.promise (s.attach r))
  if let some result := s.outcome then
    editWorld fun w => { w with promiseJobs := w.promiseJobs.enqueue (.reaction r result) }

/-- Capture only JavaScript throws. A fault not yet materialized by the
machine creates the same branded error here. Model limits stay blocked. -/
def capture {α : Type} (body : Eval α) : Eval (Except Val α) := do
  try
    return .ok (← body)
  catch e =>
    match e with
    | .abrupt (.thrown reason) => return .error reason
    | .fault f =>
      let name := faultName f
      return .error (.obj (← make name (some (.error name))))
    | _ => throw e

private def Callback.arity : Callback → Nat
  | .executor .. => 2
  | .restore .. => 0
  | _ => 1

-- IDs are fresh and increasing. Pad only as far as the newest hidden
-- function, keeping lookup independent of the number of earlier callbacks.
private def newCallback (kind : Callback) : Eval Nat := do
  let id ← alloc { proto := (← world).proto "Function", properties := [
    (.length, .data (.nat kind.arity) false false true),
    (.name "name", .data (.str "") false false true)] }
    (some (.function (.native "%PromiseCallback%")))
  editWorld fun w =>
    let table := w.promiseCallbacks
    let gap := id - table.size
    let filled := if gap == 0 then table else table ++ Array.replicate gap none
    { w with promiseCallbacks := filled.push (some kind) }
  return id

private def callbackAt (id : Nat) : Eval Callback := do
  let some cb := (← world).promiseCallbacks[id]?.join | block "missing Promise callback"
  return cb

private def setCallback (id : Nat) (kind : Callback) : Eval Unit :=
  editWorld fun w => { w with promiseCallbacks := w.promiseCallbacks.setIfInBounds id (some kind) }

/-- Each thenable job gets a new pair. Either member consumes its pair
before the first potentially reentrant property access. -/
def resolvingFunctions (id : Nat) : Eval Capability := do
  let resolve ← newCallback (.resolve id false)
  let reject ← newCallback (.reject resolve)
  return ⟨.obj id, .obj resolve, .obj reject⟩

def newCapability : Eval Capability := do
  resolvingFunctions (← make "Promise" (some (.promise (.pending []))))

/-- For the intrinsic constructor, the executor only stores a fresh pair
and the constructor's prototype is immutable. Other constructors can
observe the executor and must supply both functions synchronously. -/
def capabilityFor (ctor : Val) : Eval Capability := do
  if ctor == .obj (← getIntrinsic "Promise") then return ← newCapability
  ensure (← isConstructor ctor)
  let executor ← newCallback (.executor .undefined .undefined)
  let promise ← construct ctor [.obj executor]
  let .executor resolve reject ← callbackAt executor | block "invalid Promise executor"
  ensure (← callable resolve)
  ensure (← callable reject)
  return ⟨promise, resolve, reject⟩

def deliver (cap : Capability) (result : Except Val Val) : Eval Val :=
  match result with
  | .ok value => call cap.resolve .undefined [value]
  | .error reason => call cap.reject .undefined [reason]

private def resolveValue (id : Nat) (value : Val) : Eval Unit := do
  let .obj target := value | settle id (.ok value)
  if target == id then
    let err ← make "TypeError" (some (.error "TypeError"))
    return ← settle id (.error (.obj err))
  match ← capture (getName target "then") with
  | .error reason => settle id (.error reason)
  | .ok method =>
    if ← callable method then
      editWorld fun w => { w with promiseJobs := w.promiseJobs.enqueue (.thenable id value method) }
    else settle id (.ok value)

private def resolveOnce (resolveId : Nat) (reject : Bool) (value : Val) : Eval Val := do
  let .resolve id used ← callbackAt resolveId | block "invalid Promise resolver"
  if used then return .undefined
  setCallback resolveId (.resolve id true)
  if reject then settle id (.error value) else resolveValue id value
  return .undefined

def promiseResolve (ctor value : Val) : Eval Val := do
  if let .obj id := value then
    if let some (.promise _) ← getSlot id then
      if (← getName id "constructor").sameValue ctor then return value
  let cap ← capabilityFor ctor
  discard <| call cap.resolve .undefined [value]
  return cap.promise

/-- Await performs intrinsic PromiseResolve. The subsequent registration
step bypasses the resulting promise's public then method. -/
def awaitValue (v : Val) (contextId : Nat) : Eval Unit := do
  let p ← promiseResolve (.obj (← getIntrinsic "Promise")) v
  subscribe (← requireObject p) (.resume contextId)

def invokeThen (target : Val) (args : List Val) : Eval Val := do
  call (← readKey target (.name "then")) target args

def finallyHandlers (ctor handler : Val) : Eval (Val × Val) := do
  if !(← callable handler) then return (handler, handler)
  let f ← newCallback (.onFinally ctor handler false)
  let r ← newCallback (.onFinally ctor handler true)
  return (.obj f, .obj r)

private def runReaction (resumeAsync : Nat → Bool → Val → Eval Unit)
    (r : Reaction) (result : Except Val Val) : Eval Unit := do
  match r with
  | .moduleBody index => discard <| request (.moduleComplete index result)
  | .disposeJob cap state => discard <| request (.disposeJob cap state result)
  | .resume contextId =>
    match result with
    | .ok value => resumeAsync contextId false value
    | .error reason => resumeAsync contextId true reason
  | .fromArray k => discard <| request (.fromArray k result)
  | .fromSync cap done closeOnReject =>
    match result with
    | .ok value => discard <| deliver cap (← capture (iteratorResult value done))
    | .error reason =>
      if let some it := closeOnReject then discard <| capture it.close
      discard <| deliver cap (.error reason)
  | .handlers cap onFulfilled onRejected =>
    let (selected, value) := match result with
      | .ok v => (onFulfilled, v)
      | .error v => (onRejected, v)
    let completion ← match selected with
      | none => pure result
      | some handler => capture (call handler .undefined [value])
    discard <| deliver cap completion

/-- Dequeue before invoking any callbacks. New work is appended behind
everything still pending, even when a handler settles another promise. -/
def runJob (resumeAsync : Nat → Bool → Val → Eval Unit) : Eval Bool := do
  let some (job, q) := (← world).promiseJobs.pop | return false
  editWorld fun w => { w with promiseJobs := q }
  match job with
  | .thenable id target method =>
    let pair ← resolvingFunctions id
    let completion ← capture (call method target [pair.resolve, pair.reject])
    if let .error reason := completion then
      discard <| call pair.reject .undefined [reason]
  | .reaction r result => runReaction resumeAsync r result
  | .loadModule index cap => discard <| request (.loadModule index cap)
  | .resolveImport cap result => discard <| deliver cap result
  return true

/-! Promise.all, allSettled and any retain a shared list in iteration
order. Reactions can run synchronously during a custom then method, and
can run in any order once the iterator is exhausted. -/

def newGroup (kind : Kind) (capability : Capability) : Eval Nat := do
  let id := (← world).promiseGroups.size
  editWorld fun w => { w with promiseGroups := w.promiseGroups.push { kind, capability } }
  return id

private def groupAt (id : Nat) : Eval Group := do
  let some g := (← world).promiseGroups[id]? | block "missing Promise combinator"
  return g

private def setGroup (id : Nat) (g : Group) : Eval Unit :=
  editWorld fun w => { w with promiseGroups := w.promiseGroups.setIfInBounds id g }

def elementHandlers (id : Nat) : Eval (Val × Val) := do
  let g ← groupAt id
  let i := g.entries.size
  setGroup id { g with entries := g.entries.push none, remaining := g.remaining + 1 }
  match g.kind with
  | .all => return (.obj (← newCallback (.element id i false)), g.capability.reject)
  | .any => return (g.capability.resolve, .obj (← newCallback (.element id i true)))
  | .allSettled =>
    let f ← newCallback (.element id i false)
    let r ← newCallback (.element id i true)
    return (.obj f, .obj r)

private def settleRecord (v : Val) (rejected : Bool) : Eval Val := do
  let (label, key) := if rejected then ("rejected", "reason") else ("fulfilled", "value")
  let id ← alloc { proto := (← world).proto "Object", properties := [
    (.name "status", .data (.str label) true true true),
    (.name key, .data v true true true)] }
  return .obj id

private def decrement (id : Nat) (g : Group) (iteratorDone : Bool) : Eval Val := do
  let next := { g with remaining := g.remaining - 1 }
  setGroup id next
  if next.remaining != 0 then return .undefined
  let values := g.entries.toList.map (·.getD .undefined)
  let result := Val.obj (← arrayOf values)
  if g.kind == .any then
    let error ← alloc { proto := (← world).proto "AggregateError", properties := [
      (.name "errors", .data result true false true)] } (some (.error "AggregateError"))
    -- At iterator completion the caller handles the throw. An element
    -- callback calls the reject function directly, returning its result.
    if iteratorDone then abrupt (.thrown (.obj error))
    return ← call g.capability.reject .undefined [.obj error]
  call g.capability.resolve .undefined [result]

def finishGroup (id : Nat) : Eval Unit := do
  discard <| decrement id (← groupAt id) true

private def element (id index : Nat) (rejected : Bool) (value : Val) : Eval Val := do
  let g ← groupAt id
  let some old := g.entries[index]? | block "missing Promise element"
  if old.isSome then return .undefined
  let recorded ← if g.kind == .allSettled then settleRecord value rejected else pure value
  decrement id { g with entries := g.entries.setIfInBounds index (some recorded) } false

/-- Dispatched using the identity of the hidden function. No property on
the receiver or function can replace its captured slots. -/
def callback (id : Nat) (_receiver : Val) (args : List Val) : Eval Val := do
  let v := arg args
  match ← callbackAt id with
  | .resolve .. => resolveOnce id false v
  | .reject resolveId => resolveOnce resolveId true v
  | .executor resolve reject =>
    if resolve != .undefined || reject != .undefined then fault .typeError
    setCallback id (.executor v (arg args 1))
    return .undefined
  | .element group index rejected => element group index rejected v
  | .onFinally ctor handler rejected =>
    let value ← call handler .undefined
    let p ← promiseResolve ctor value
    let thunk ← newCallback (.restore v rejected)
    invokeThen p [.obj thunk]
  | .restore value rejected =>
    if rejected then abrupt (.thrown value)
    return value

/-! Scheduling and settlement laws. -/

theorem Jobs.enqueue_toList (q : Jobs) (j : Job) :
    (q.enqueue j).toList = q.toList ++ [j] := by
  simp [Jobs.enqueue, Jobs.toList]

theorem Jobs.notify_toList (q : Jobs) (rs : List Reaction) (result : Except Val Val) :
    (q.notify rs result).toList =
      q.toList ++ rs.reverse.map (fun r => Job.reaction r result) := by
  simp [Jobs.notify, Jobs.toList]

theorem Jobs.pop_fifo {q rest : Jobs} {job : Job} (h : q.pop = some (job, rest)) :
    q.toList = job :: rest.toList := by
  cases q with
  | mk front back =>
    cases front with
    | nil =>
      cases hb : back.reverse with
      | nil => simp [Jobs.pop, hb] at h
      | cons j js =>
        simp [Jobs.pop, hb] at h
        rcases h with ⟨rfl, rfl⟩
        simp [Jobs.toList, hb]
    | cons j js =>
      simp [Jobs.pop] at h
      rcases h with ⟨rfl, rfl⟩
      rfl

theorem Status.finish_once (s : Status) (first second : Except Val Val) :
    (s.finish first).finish second = s.finish first := by
  cases s <;> cases first <;> rfl

theorem Status.pending_result (rs : List Reaction) (result : Except Val Val) :
    ((Status.pending rs).finish result).outcome = some result := by
  cases result <;> rfl

theorem Status.attach_preserves_outcome (s : Status) (r : Reaction) :
    (s.attach r).outcome = s.outcome := by
  cases s <;> rfl

theorem subscribe_pending (id : Nat) (r : Reaction) (rs : List Reaction) (c : Context)
    (pending : c.world.slot id = some (.promise (.pending rs))) :
    subscribe id r c = .ok () { c with
      world := c.world.update id (.promise (.pending (r :: rs))) } := by
  simp only [subscribe, status, getSlot, world, Bind.bind, instMonadEval, Progress.bind, pending]
  rfl

theorem subscribe_rejected (id : Nat) (r : Reaction) (reason : Val) (handled : Bool)
    (c : Context) (rejected : c.world.slot id = some (.promise (.rejected reason handled))) :
    let marked := c.world.update id (.promise (.rejected reason true))
    subscribe id r c = .ok () { c with world := { marked with
      promiseJobs := c.world.promiseJobs.enqueue (.reaction r (.error reason)) } } := by
  simp only [subscribe, status, getSlot, world, Bind.bind, instMonadEval, Progress.bind, rejected]
  rfl

theorem capture_blocked (reason : String) (c : Context) :
    capture (block reason : Eval Val) c = .error (.blocked reason) c := rfl

theorem runJob_empty (resume : Nat → Bool → Val → Eval Unit) (c : Context)
    (empty : c.world.promiseJobs.pop = none) : runJob resume c = .ok false c := by
  simp only [runJob, world, Bind.bind, instMonadEval, Progress.bind, empty]

theorem resolution_is_single_use (resolver promise : Nat) (value receiver : Val) (c : Context)
    (used : c.world.promiseCallbacks[resolver]?.join = some (.resolve promise true)) :
    callback resolver receiver [value] c = .ok .undefined c := by
  simp only [callback, callbackAt, resolveOnce, world, Bind.bind, instMonadEval,
    Progress.bind, used]
  rfl

theorem rejecting_after_resolution (rejecter resolver promise : Nat) (reason receiver : Val)
    (c : Context) (pair : c.world.promiseCallbacks[rejecter]?.join = some (.reject resolver))
    (used : c.world.promiseCallbacks[resolver]?.join = some (.resolve promise true)) :
    callback rejecter receiver [reason] c = .ok .undefined c := by
  simp only [callback, callbackAt, resolveOnce, world, Bind.bind, instMonadEval,
    Progress.bind, pair, used]
  rfl

theorem mark_before_then_getter (resolver promise target : Nat) (receiver : Val) (c : Context)
    (fresh : c.world.promiseCallbacks[resolver]?.join = some (.resolve promise false))
    (other : target ≠ promise) :
    let table := c.world.promiseCallbacks.setIfInBounds resolver (some (.resolve promise true))
    ∃ k, callback resolver receiver [.obj target] c =
      .suspend (.get target (.name "then") (.obj target)) { c with world.promiseCallbacks := table } k := by
  simp only [callback, callbackAt, resolveOnce, world, Bind.bind, instMonadEval, Progress.bind,
    fresh, resolveValue, arg, List.getElem?_cons_zero, Option.getD_some, beq_iff_eq, other]
  exact ⟨_, rfl⟩

/-- A custom constructor may supply a resolver whose return value is
observable. The final Promise.all element forwards it (§27.2.4.1.3). -/
theorem last_element_returns_result (cap : Capability) (value result : Val) (a b : Context) :
    let init := { a with
      world.promiseGroups := #[{ kind := .all, capability := cap, remaining := 1, entries := #[none] }]
      world.promiseCallbacks := #[some (.element 0 0 false)] }
    ∃ c k, callback 0 .undefined [value] init =
      .suspend (.call cap.resolve .undefined [.obj a.world.store.objects.size] none) c k ∧
      k (.ok (.value result)) b = .ok result b := by
  exact ⟨_, _, rfl, rfl⟩

theorem repeated_element_ignored (id group index : Nat) (rejected : Bool) (value old : Val)
    (c : Context) (g : Group)
    (cb : c.world.promiseCallbacks[id]?.join = some (.element group index rejected))
    (entry : c.world.promiseGroups[group]? = some g)
    (recorded : g.entries[index]? = some (some old)) :
    callback id .undefined [value] c = .ok .undefined c := by
  simp only [callback, callbackAt, element, groupAt, world, Bind.bind, instMonadEval,
    Progress.bind, cb, entry, recorded]
  rfl

example :
    let c : Context := { program := { code := #[], exports := [] }, world := {} }
    ∃ a b, newCapability c = .ok ⟨.obj 0, .obj 1, .obj 2⟩ a ∧
      callback 1 .undefined [.str "first"] a = .ok .undefined b ∧
      callback 2 .undefined [.str "second"] b = .ok .undefined b ∧
      outcome 0 b = .ok (some (.ok (.str "first"))) b := by
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

end Leaner.Source.Heap.Promises
