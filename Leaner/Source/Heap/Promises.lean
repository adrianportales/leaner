import Leaner.Source.Heap.Promises.Core
import Leaner.Source.Heap.Realm

/-!
Promise constructor, static methods and prototype (ECMA-262 2025 §27.2).
The host chooses when to drain jobs with Promises.runJob. Calling a static
method or registering a reaction never drains the queue implicitly.
-/
namespace Leaner.Source.Heap.Promises

def setup : Realm.Setup Unit := do
  discard <| Realm.constructor "Promise" 1
  Realm.methods "Promise" [("all", 1), ("allSettled", 1), ("any", 1), ("race", 1),
    ("resolve", 1), ("reject", 1), ("withResolvers", 0), ("try", 1)]
  Realm.species "Promise"
  Realm.methods "Promise.prototype" [("then", 2), ("catch", 1), ("finally", 1)]
  Realm.tag "Promise.prototype" "Promise"

def handles (name : String) : Bool :=
  name == "Promise" || "Promise.".toList.isPrefixOf name.toList

private def constructPromise (executor : Val) (newTarget : Option Val) : Eval Val := do
  let some ctor := newTarget | fault .typeError
  ensure (← callable executor)
  let id ← makeFrom ctor "Promise" (some (.promise (.pending [])))
  let pair ← resolvingFunctions id
  let completion ← capture (call executor .undefined [pair.resolve, pair.reject])
  if let .error reason := completion then
    discard <| call pair.reject .undefined [reason]
  return pair.promise

private def species (id : Nat) : Eval Val := do
  let ctor ← getName id "constructor"
  if ctor != .undefined then
    let owner ← requireObject ctor
    let selected ← getKey owner (← wellKnown "species")
    if !selected.nullish then
      ensure (← isConstructor selected)
      return selected
  return .obj (← getIntrinsic "Promise")

private def thenMethod (receiver fulfilled rejected : Val) : Eval Val := do
  let id ← requireObject receiver
  let some (.promise _) ← getSlot id | fault .typeError
  let cap ← capabilityFor (← species id)
  let f := if ← callable fulfilled then some fulfilled else none
  let r := if ← callable rejected then some rejected else none
  -- A species getter or constructor may have settled the promise.
  subscribe id (.handlers cap f r)
  return cap.promise

private def finallyMethod (receiver handler : Val) : Eval Val := do
  let ctor ← species (← requireObject receiver)
  let (f, r) ← finallyHandlers ctor handler
  invokeThen receiver [f, r]

private def withResolvers (ctor : Val) : Eval Val := do
  let cap ← capabilityFor ctor
  let id ← alloc { proto := (← world).proto "Object", properties := [
    (.name "promise", .data cap.promise true true true),
    (.name "resolve", .data cap.resolve true true true),
    (.name "reject", .data cap.reject true true true)] }
  return .obj id

-- Iterator.fold closes only on an abrupt consumer step. A next, done or
-- value failure propagates directly. The constructor's resolve function
-- is read once, before any request to the iterable.
private def combine (ctor iterable : Val) (kind : Option Kind) : Eval Val := do
  let cap ← capabilityFor ctor
  let result ← capture do
    let resolve ← readKey ctor (.name "resolve")
    ensure (← callable resolve)
    let it ← iterator iterable
    let group ← kind.mapM (fun k => newGroup k cap)
    it.fold () fun _ value _ => do
      let next ← call resolve ctor [value]
      let (f, r) ← match group with
        | some id => elementHandlers id
        | none => pure (cap.resolve, cap.reject)
      discard <| invokeThen next [f, r]
    if let some id := group then finishGroup id
  if let .error reason := result then
    discard <| call cap.reject .undefined [reason]
  return cap.promise

def run : Native := fun name receiver args newTarget => do
  let first := arg args
  if name == "Promise" then return ← constructPromise first newTarget
  if newTarget.isSome then fault .typeError
  match name with
  | "Promise.get @@species" => return receiver
  | "Promise.prototype.then" => thenMethod receiver first (arg args 1)
  | "Promise.prototype.catch" => invokeThen receiver [.undefined, first]
  | "Promise.prototype.finally" => finallyMethod receiver first
  | "Promise.resolve" =>
    discard <| requireObject receiver
    promiseResolve receiver first
  | "Promise.reject" =>
    let cap ← capabilityFor receiver
    discard <| call cap.reject .undefined [first]
    return cap.promise
  | "Promise.try" =>
    let cap ← capabilityFor receiver
    let result ← capture (call first .undefined (args.drop 1))
    discard <| deliver cap result
    return cap.promise
  | "Promise.withResolvers" => withResolvers receiver
  | "Promise.all" => combine receiver first (some .all)
  | "Promise.allSettled" => combine receiver first (some .allSettled)
  | "Promise.any" => combine receiver first (some .any)
  | "Promise.race" => combine receiver first none
  | _ => block ("unknown Promise method " ++ name)

theorem constructor_requires_new (receiver : Val) (args : List Val) (c : Context) :
    run "Promise" receiver args none c = .error (.fault .typeError) c := rfl

theorem then_requires_promise (id : Nat) (args : List Val) (c : Context)
    (missing : c.world.slot id = none) :
    run "Promise.prototype.then" (.obj id) args none c = .error (.fault .typeError) c := by
  change thenMethod (.obj id) (arg args) (arg args 1) c = _
  simp only [thenMethod, requireObject, getSlot, world, Bind.bind, instMonadEval,
    Progress.bind, missing]
  rfl

/-- Catch is generic. It retrieves then from the original receiver and
calls the result without consulting Promise species or internal slots. -/
theorem catch_invokes_then (id : Nat) (handler method : Val) (a b : Context) :
    ∃ k l, run "Promise.prototype.catch" (.obj id) [handler] none a =
      .suspend (.get id (.name "then") (.obj id)) a k ∧
      k (.ok (.value method)) b =
        .suspend (.call method (.obj id) [.undefined, handler] none) b l := by
  exact ⟨_, _, rfl, rfl⟩

theorem finally_reads_constructor_first (id : Nat) (handler : Val) (a b : Context) :
    ∃ k, run "Promise.prototype.finally" (.obj id) [handler] none a =
      .suspend (.get id (.name "constructor") (.obj id)) a k ∧
      k (.ok (.value .null)) b = .error (.fault .typeError) b := by
  exact ⟨_, rfl, rfl⟩

example : handles "Promise.withResolvers" = true := by decide +kernel
example : handles "PromiseLike.then" = false := by decide +kernel

end Leaner.Source.Heap.Promises
