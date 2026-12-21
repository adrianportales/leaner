import Leaner.Source.Heap.Realm

/-!
Explicit resource management, ECMA-262 draft §§7.5, 20.5.8, 27.1–27.4.
Both stack objects and lexical scopes can use the same registration and
unwinding operations. A step stops at the first real await, carrying the
unprocessed resources and any pending abrupt completion into the next job.
-/
namespace Leaner.Source.Heap.Disposal
open Promises

/-- Error.isError (ECMA-262 2026 §20.5.2.1) checks only [[ErrorData]].
Neither the prototype chain nor proxy targets participate. -/
def isError (w : World) : Val → Bool
  | .obj id => match w.slot id with
    | some (.error _) => true
    | _ => false
  | _ => false

private def suppressedError (args : List Val) (newTarget : Option Val) : Eval Val := do
  let ctor := newTarget.getD (.obj (← getIntrinsic "SuppressedError"))
  let id ← makeFrom ctor "SuppressedError" (some (.error "SuppressedError"))
  let message := arg args 2
  if message != .undefined then defineValue id "message" (.string (← toUnits message)) true
  defineValue id "error" (arg args) true
  defineValue id "suppressed" (arg args 1) true
  return .obj id

def errorObject (w : World) (error suppressed : Val) : Object :=
  { proto := w.proto "SuppressedError", properties := [
    (.name "error", .data error true false true),
    (.name "suppressed", .data suppressed true false true)] }

/-- A disposal failure replaces a normal completion, return or jump.
Only a second throw creates a SuppressedError. Allocation uses the
intrinsic prototype directly, ignoring global or prototype overrides. -/
def failure (pending : Option Abrupt) (reason : Val) : Eval (Option Abrupt) := do
  let some (.thrown prior) := pending | return some (.thrown reason)
  let id ← alloc (errorObject (← world) reason prior) (some (.error "SuppressedError"))
  return some (.thrown (.obj id))

/-- Look up the method once. Primitive values other than null and
undefined are invalid even if a boxed prototype supplies a method. -/
def acquire (value : Val) (isAsync : Bool) : Eval (Option Resource) := do
  if value.nullish then return if isAsync then some .empty else none
  discard <| requireObject value
  if isAsync then
    if let some f ← getMethod value (← wellKnown "asyncDispose") then
      return some (.call true f value [])
  let some f ← getMethod value (← wellKnown "dispose") | fault .typeError
  return some (if isAsync then .fromSync f value else .call false f value [])

/-- Register one initialized binding. The resulting list is already in
disposal order. If registration throws, the caller retains the old list. -/
def add (resources : List Resource) (value : Val) (isAsync : Bool) : Eval (List Resource) := do
  let some r ← acquire value isAsync | return resources
  return r :: resources

def Resource.isAsync : Resource → Bool
  | .call kind .. => kind
  | _ => true

private def invoke : Resource → Eval Val
  | .call _ method receiver args => call (.obj method) receiver args
  | .fromSync method receiver => do
    -- GetDisposeMethod's private adapter ignores even a thenable return
    -- value, but turns a synchronous exception into a rejected Promise.
    let cap ← newCapability
    let result ← capture (call (.obj method) receiver)
    discard <| deliver cap (result.map fun _ => .undefined)
    return cap.promise
  | .empty => block "empty disposable has no method"

inductive Step where
  | done (pending : Option Abrupt)
  | awaiting (promise : Nat) (next : State)
  deriving Repr, DecidableEq

private def resolve (value : Val) : Eval Nat := do
  requireObject (← promiseResolve (.obj (← getIntrinsic "Promise")) value)

-- The await for an empty async record is deferred until the next sync
-- resource or the end of the list. It clears needsAwait alone. Another
-- empty record after a sync resource can require a second such await.
private def pause (remaining : List Resource) (pending : Option Abrupt) : Eval Step := do
  return .awaiting (← resolve .undefined) { remaining, pending }

private def visit (remaining : List Resource) (pending : Option Abrupt)
    (needsAwait hasAwaited : Bool) : Eval Step := do
  match remaining with
  | [] =>
    if needsAwait && !hasAwaited then return ← pause [] pending
    return .done pending
  | .empty :: rest => visit rest pending true hasAwaited
  | resource :: rest =>
    if !resource.isAsync && needsAwait && !hasAwaited then
      return ← pause (resource :: rest) pending
    match ← capture (invoke resource) with
    | .error reason => visit rest (← failure pending reason) needsAwait hasAwaited
    | .ok value =>
      if !resource.isAsync then return ← visit rest pending needsAwait hasAwaited
      -- PromiseResolve can itself throw, e.g. a getter on constructor.
      -- An attempted Await counts even in that case.
      match ← capture (resolve value) with
      | .error reason => visit rest (← failure pending reason) needsAwait true
      | .ok promise =>
        return .awaiting promise { remaining := rest, pending, needsAwait, hasAwaited := true }
termination_by structural remaining

/-- Dispose through the next suspension or completion. On resumption supply
the result of the preceding await. The promise returned by awaiting has
already passed through the intrinsic PromiseResolve operation exactly once. -/
def step (s : State) (result : Except Val Val := .ok .undefined) : Eval Step := do
  let pending ← match result with
    | .ok _ => pure s.pending
    | .error reason => failure s.pending reason
  visit s.remaining pending s.needsAwait s.hasAwaited

/-- Lexical scopes save the next disposal state in the frame before this
call. Subscribe directly so a promise constructor getter is not repeated. -/
def suspend (promise : Nat) : Eval Unit := do
  let f ← frame
  let some id := f.asyncId | block "async disposal outside async context"
  subscribe promise (.resume id)
  AsyncTasks.save id (some { (← AsyncTasks.context id) with suspended := some f })
  AsyncTasks.detach .undefined

private def schedule (cap : Capability) : Step → Eval Unit
  | .awaiting promise next => subscribe promise (.disposeJob cap next)
  | .done none => discard <| deliver cap (.ok .undefined)
  | .done (some (.thrown reason)) => discard <| deliver cap (.error reason)
  | .done _ => block "unexpected control transfer from disposal method"

/-- Resume a built-in disposal reaction. Lexical scopes call step directly
to retain return and jump completions for their enclosing function. -/
def resume (cap : Capability) (state : State) (result : Except Val Val) : Eval Unit := do
  schedule cap (← step state result)

private def asyncMethod (body : Eval Step) : Eval Val := do
  let cap ← newCapability
  match ← capture body with
  | .ok next => schedule cap next
  | .error reason => discard <| deliver cap (.error reason)
  return cap.promise

-- Unlike IteratorClose, the prototype hooks never check the type of the
-- returned value. Async iteration waits for it, then discards it.
private def iteratorDispose (receiver : Val) : Eval Val := do
  if let some method ← getMethod receiver (.name "return") then
    discard <| call (.obj method) receiver
  return .undefined

private def asyncIteratorDispose (receiver : Val) : Eval Step := do
  let some method ← getMethod receiver (.name "return") | return .done none
  return .awaiting (← resolve (← call (.obj method) receiver)) {}

private def className (isAsync : Bool) : String :=
  if isAsync then "AsyncDisposableStack" else "DisposableStack"

private def constructStack (isAsync : Bool) (newTarget : Option Val) : Eval Val := do
  let some ctor := newTarget | fault .typeError
  return .obj (← makeFrom ctor (className isAsync) (some (.disposable isAsync (.pending []))))

private def stack (receiver : Val) (isAsync : Bool) : Eval (Nat × Stack) := do
  let id ← requireObject receiver
  let some (.disposable kind state) ← getSlot id | fault .typeError
  ensure (kind == isAsync)
  return (id, state)

/-- The getter for a disposer can register other resources, consume the
stack or transfer its list. Append to that list in the post-getter world.
Every transfer points to a fresh object, so its chain fits the slot table. -/
private def register (id : Nat) (r : Resource) : Eval Unit := do
  let mut current := id
  for _ in steps (← world).slots.size do
    let some (.disposable kind state) ← getSlot current | block "missing disposable stack"
    match state with
    | .pending resources =>
      putSlot current (.disposable kind (.pending (r :: resources)))
      return
    | .moved dest => current := dest
    | .disposed => return
  block "cyclic disposable stack move"

private def dispose (receiver : Val) (isAsync : Bool) : Eval Step := do
  let (id, state) ← stack receiver isAsync
  let .pending resources := state | return .done none
  putSlot id (.disposable isAsync .disposed)
  step { remaining := resources }

private def disposeSync (receiver : Val) : Eval Val := do
  match ← dispose receiver false with
  | .done none => return .undefined
  | .done (some reason) => abrupt reason
  | .awaiting .. => block "async resource in synchronous disposable stack"

private def stackMethod (method : String) (isAsync : Bool) (receiver : Val)
    (args : List Val) : Eval Val := do
  let (id, state) ← stack receiver isAsync
  let .pending resources := state | do
    if method == "get disposed" then return .bool true
    fault .referenceError
  match method with
  | "get disposed" => return .bool false
  | "move" =>
    let dest ← make (className isAsync) (some (.disposable isAsync (.pending resources)))
    putSlot id (.disposable isAsync (.moved dest))
    return .obj dest
  | "use" =>
    if let some r ← acquire (arg args) isAsync then register id r
    return arg args
  | "adopt" =>
    let f ← requireCallable (arg args 1)
    register id (.call isAsync f .undefined [arg args])
    return arg args
  | "defer" =>
    let f ← requireCallable (arg args)
    register id (.call isAsync f .undefined [])
    return .undefined
  | _ => block ("unknown disposable stack method " ++ method)

private def installStack (isAsync : Bool) : Realm.Setup Unit := do
  let name := className isAsync
  let proto := name ++ ".prototype"
  let disposeName := if isAsync then "disposeAsync" else "dispose"
  let symbol := if isAsync then "asyncDispose" else "dispose"
  discard <| Realm.constructor name 0
  Realm.methods proto [("use", 1), (disposeName, 0), ("adopt", 2), ("defer", 1), ("move", 0)]
  Realm.getter proto "disposed"
  Realm.symbolAlias proto symbol (proto ++ "." ++ disposeName)
  Realm.tag proto name

def setup : Realm.Setup Unit := do
  Realm.methods "Error" [("isError", 1)]
  discard <| Realm.constructor "SuppressedError" 3 true "Error.prototype" "Error"
  let proto ← Realm.ref "SuppressedError.prototype"
  Realm.value proto "name" (.str "SuppressedError")
  Realm.value proto "message" (.str "")
  installStack false
  installStack true
  Realm.symbolMethod "Iterator.prototype" "dispose" 0
  Realm.symbolMethod "AsyncIterator.prototype" "asyncDispose" 0

def handles (name : String) : Bool :=
  name == "Error.isError" || name == "SuppressedError" || name == "Iterator.prototype.@@dispose" ||
  name == "AsyncIterator.prototype.@@asyncDispose" ||
  "DisposableStack".toList.isPrefixOf name.toList ||
  "AsyncDisposableStack".toList.isPrefixOf name.toList

def run : Native := fun name receiver args newTarget =>
  match name with
  | "SuppressedError" => suppressedError args newTarget
  | "DisposableStack" => constructStack false newTarget
  | "AsyncDisposableStack" => constructStack true newTarget
  | _ =>
    if newTarget.isSome then fault .typeError
    else match name with
    | "Error.isError" => do return .bool (isError (← world) (arg args))
    | "Iterator.prototype.@@dispose" => iteratorDispose receiver
    | "AsyncIterator.prototype.@@asyncDispose" => asyncMethod (asyncIteratorDispose receiver)
    | "DisposableStack.prototype.dispose" => disposeSync receiver
    | "AsyncDisposableStack.prototype.disposeAsync" => asyncMethod (dispose receiver true)
    | _ =>
      let isAsync := "Async".toList.isPrefixOf name.toList
      let owner := className isAsync ++ ".prototype."
      stackMethod (String.mk (name.toList.drop owner.toList.length)) isAsync receiver args

theorem isError_branded {w : World} {id : Nat} {name : String}
    (h : w.slot id = some (.error name)) : isError w (.obj id) = true := by
  simp only [isError, h]

theorem isError_proxy {w : World} {id : Nat} {refs : Option (Nat × Nat)} {a b : Bool}
    (h : w.slot id = some (.proxy refs a b)) : isError w (.obj id) = false := by
  simp only [isError, h]

theorem add_nullish (rs : List Resource) (c : Context) :
    add rs .null false c = .ok rs c ∧
    add rs .undefined false c = .ok rs c ∧
    add rs .null true c = .ok (.empty :: rs) c ∧
    add rs .undefined true c = .ok (.empty :: rs) c :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem failure_replaces_control (reason result : Val) (pc n : Nat) (c : Context) :
    failure none reason c = .ok (some (.thrown reason)) c ∧
    failure (some (.returned result)) reason c = .ok (some (.thrown reason)) c ∧
    failure (some (.jump pc n)) reason c = .ok (some (.thrown reason)) c :=
  ⟨rfl, rfl, rfl⟩

/-- Suppression preserves both thrown values, using a fresh branded error
with ordinary non-enumerable properties even if the values are identical. -/
theorem failure_suppresses (newer prior : Val) (c : Context)
    (h : c.world.store.objects.size = c.world.slots.size) :
    let id := c.world.store.objects.size
    ∃ d, failure (some (.thrown prior)) newer c = .ok (some (.thrown (.obj id))) d ∧
      isError d.world (.obj id) = true ∧
      d.world.store.getOwn id (.name "error") = some (.data newer true false true) ∧
      d.world.store.getOwn id (.name "suppressed") = some (.data prior true false true) := by
  let o := errorObject c.world newer prior
  let w := (c.world.alloc o (some (.error "SuppressedError"))).1
  have get : w.store.get? c.world.store.objects.size = some o := Store.get_alloc _ o
  refine ⟨{ c with world := w }, rfl,
    isError_branded (c.world.alloc_slot o (some (.error "SuppressedError")) h), ?_⟩
  simp only [Store.getOwn, get]
  exact ⟨rfl, rfl⟩

theorem step_empty (pending : Option Abrupt) (c : Context) :
    step { pending } (.ok .undefined) c = .ok (.done pending) c := rfl

theorem empty_records_coalesce (s : State) (c : Context) :
    step { s with remaining := .empty :: .empty :: s.remaining } (.ok .undefined) c =
      step { s with needsAwait := true } (.ok .undefined) c := rfl

theorem already_awaited (pending : Option Abrupt) (c : Context) :
    step { remaining := [.empty, .empty], pending, hasAwaited := true }
        (.ok .undefined) c = .ok (.done pending) c := rfl

/-- Calling a synchronous disposer never awaits its return value. Use the
world left by that call to invoke the older resource with its captured args. -/
theorem synchronous_order (f g : Nat) (x y : Val) (xs ys : List Val) (c : Context) :
    ∃ next, step { remaining := [.call false f x xs, .call false g y ys] }
        (.ok .undefined) c = .suspend (.call (.obj f) x xs none) c next ∧
      ∀ result d, ∃ finish, next (.ok (.value result)) d =
        .suspend (.call (.obj g) y ys none) d finish :=
  ⟨_, rfl, fun _ _ => ⟨_, rfl⟩⟩

/-- A directly throwing async method has already been consumed, even
when the empty record above it still requires an await before a sync call. -/
theorem no_retry (f : Nat) (x : Val) (rest : List Resource) (c : Context) :
    ∃ next, step { remaining := .empty :: .call true f x [] :: rest } (.ok .undefined) c =
        .suspend (.call (.obj f) x [] none) c next ∧
      ∀ reason d, next (.error (.abrupt (.thrown reason))) d =
        step { remaining := rest, pending := some (.thrown reason), needsAwait := true }
          (.ok .undefined) d :=
  ⟨_, rfl, fun _ _ => rfl⟩

theorem disposed_once {id : Nat} {c : Context}
    (h : c.world.slot id = some (.disposable false .disposed)) :
    run "DisposableStack.prototype.dispose" (.obj id) [] none c = .ok .undefined c := by
  change disposeSync (.obj id) c = _
  simp only [disposeSync, dispose, stack, requireObject, getSlot, world, Bind.bind,
    instMonadEval, Progress.bind, h]
  rfl

/-- Suspending lexical disposal preserves the complete frame, including
its remaining handlers, and subscribes to the very same promise. -/
theorem suspend_pending {promise id : Nat} {c : Context} {a : AsyncActivation}
    {rs : List Reaction} (active : c.frame.asyncId = some id)
    (context : c.world.asyncContexts[id]?.join = some a)
    (pending : c.world.slot promise = some (.promise (.pending rs))) :
    let w := c.world.update promise (.promise (.pending (.resume id :: rs)))
    let saved := c.world.asyncContexts.setIfInBounds id
      (some { a with suspended := some c.frame })
    suspend promise c = .error (.abrupt (.returned .undefined))
      { c with frame.handlers := [], world := { w with asyncContexts := saved } } := by
  dsimp only
  conv =>
    lhs
    simp only [suspend, frame, Bind.bind, instMonadEval, Progress.bind, active,
      subscribe_pending promise (.resume id) rs c pending, AsyncTasks.context, world,
      World.update, context]
  rfl

theorem runJob_dispatch (resumeAsync : Nat → Bool → Val → Eval Unit)
    {c : Context} {cap : Capability} {s : State} {result : Except Val Val} {q : Jobs}
    (h : c.world.promiseJobs.pop = some (.reaction (.disposeJob cap s) result, q)) :
    ∃ next, runJob resumeAsync c =
        .suspend (.disposeJob cap s result) { c with world.promiseJobs := q } next ∧
      ∀ v d, next (.ok (.value v)) d = .ok true d := by
  simp only [runJob, world, Bind.bind, instMonadEval, Progress.bind, h]
  exact ⟨_, rfl, fun _ _ => rfl⟩

theorem resume_final_failure (cap : Capability) (reason : Val) (c : Context) :
    ∃ next, resume cap {} (.error reason) c =
      .suspend (.call cap.reject .undefined [reason] none) c next :=
  ⟨_, rfl⟩

end Leaner.Source.Heap.Disposal
