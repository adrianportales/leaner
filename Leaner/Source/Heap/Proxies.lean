import Leaner.Source.Heap.Realm
import Leaner.Source.Heap.Properties
import Leaner.Source.Heap.Objects

/-!
ECMA-262 2025 §§10.5 and 28.2. The machine dispatches every internal
method on the original object. Proxy operations retain the target and
handler during a trap lookup and its invocation. Subsequent queries use
the heap left by that code, including any nested proxies.
-/
namespace Leaner.Source.Heap.Proxies

/-- Proxy has no prototype property. -/
def setup : Realm.Setup Unit := do
  let ctor ← Realm.native "Proxy" "Proxy" 2 true
  Realm.global "Proxy" (.obj ctor)
  Realm.methods "Proxy" [("revocable", 2)]

private def create (target handler : Val) : Eval Nat := do
  let t ← requireObject target
  let h ← requireObject handler
  let canCall ← callable target
  let canConstruct ← isConstructor target
  alloc {} (some (.proxy (some (t, h)) canCall canConstruct))

private def revocable (target handler : Val) : Eval Val := do
  let proxy ← create target handler
  let fn ← namedFunction (.native "%ProxyRevoker%") ((← world).proto "Function") [] .zero
  putSlot fn (.revoker (some proxy))
  let result ← make
  createData result (.name "proxy") (.obj proxy)
  createData result (.name "revoke") (.obj fn)
  return .obj result

private def revoke (fn : Nat) (proxy : Option Nat) : Eval Val := do
  let some id := proxy | return .undefined
  putSlot fn (.revoker none)
  let some (.proxy _ canCall canConstruct) ← getSlot id | block "invalid revoker target"
  putSlot id (.proxy none canCall canConstruct)
  return .undefined

def run : Native := fun name _ args newTarget => do
  match name with
  | "Proxy" =>
    ensure newTarget.isSome
    return .obj (← create (arg args) (arg args 1))
  | "Proxy.revocable" =>
    ensure newTarget.isNone
    revocable (arg args) (arg args 1)
  | _ => block ("unknown Proxy intrinsic " ++ name)

private abbrev Trap := List Val → Eval Val

private def dispatch {α : Type} (refs : Option (Nat × Nat)) (name : String)
    (forward : Nat → Eval α) (trapped : Nat → Trap → Eval α) : Eval α := do
  let some (target, handler) := refs | fault .typeError
  let some trap ← getMethod (.obj handler) (.name name) | forward target
  trapped target (fun args => call (.obj trap) (.obj handler) (.obj target :: args))

/-- A forwarded construction retains the original newTarget. A construct
trap receives a fresh arguments array and must return an object. -/
def invoke (native : Native) (fn receiver : Val) (args : List Val)
    (newTarget : Option Val) : Eval Val := do
  let id ← requireObject fn
  match ← getSlot id with
  | some (.revoker proxy) =>
    ensure newTarget.isNone
    revoke id proxy
  | some (.proxy refs canCall canConstruct) =>
    ensure canCall
    match newTarget with
    | none =>
      dispatch refs "apply" (fun target => call (.obj target) receiver args)
        fun _ trap => do trap [receiver, .obj (← arrayOf args)]
    | some ctor =>
      ensure canConstruct
      dispatch refs "construct" (fun target => construct (.obj target) args (some ctor))
        fun _ trap => do
          let result ← trap [.obj (← arrayOf args), ctor]
          ensure result.isObject
          return result
  | _ => Heap.invoke native fn receiver args newTarget

private def flag (v : Bool) : Reply := .value (.bool v)

private def extensible (id : Nat) : Eval Bool := askBool (.extensible id)

private def checkPrototype (target : Nat) (reported : Option Nat) : Eval Unit := do
  if !(← extensible target) then ensure ((← prototype target) == reported)

/-- A successful deletion, a negative has trap and a missing descriptor
obey the same invariants. A missing target property ends the check. -/
private def checkAbsent (target : Nat) (current : Option Property) : Eval Unit := do
  if let some p := current then
    ensure p.configurable
    ensure (← extensible target)

/-- In addition to ordinary descriptor compatibility, a proxy cannot
claim that a configurable property has been locked or that a writable
non-configurable property has become read-only. Check the actual target
after the trap. A missing field in defineProperty makes no such claim. -/
private def compatible (ext : Bool) (current : Option Property) (d : Descriptor) : Bool :=
  (d.apply ext current).isSome &&
    match current with
    | none => d.configurable != some false
    | some p =>
      if p.configurable then d.configurable != some false
      else !(p.writable && d.writable == some false)

private def getOwn (key : Key) (target : Nat) (trap : Trap) : Eval Reply := do
  let result ← trap [key.value]
  ensure (result.isObject || result == .undefined)
  let current ← own target key
  if result == .undefined then
    checkAbsent target current
    return .own none
  -- Snapshot extensibility before the result's descriptor getters run.
  let ext ← extensible target
  let desc ← Objects.toDescriptor result
  let some completed := desc.apply true none | fault .typeError
  ensure (compatible ext current completed.descriptor)
  return .own (some completed)

private def defineOwn (key : Key) (d : Descriptor) (target : Nat) (trap : Trap) :
    Eval Reply := do
  let obj ← Objects.fromDescriptor d
  if !(← trap [key.value, obj]).truthy then return flag false
  let current ← own target key
  let ext ← extensible target
  ensure (compatible ext current d)
  return flag true

private def permitsGet (value : Val) : Option Property → Bool
  | some (.data v false _ false) => value.sameValue v
  | some (.accessor none _ _ false) => value == .undefined
  | _ => true

private def permitsSet (value : Val) : Option Property → Bool
  | some (.data v false _ false) => value.sameValue v
  | some (.accessor _ none _ false) => false
  | _ => true

/-- CreateListFromArrayLike with property-key elements. A bad element
throws before looking up the next index. Duplicate checks are later. -/
private def keyList (v : Val) : Eval (List Key) := do
  let id ← requireObject v
  let n ← lengthOf id
  if n > 1048576 then block "large proxy key list"
  let mut result := []
  for i in steps n do
    match ← getKey id (.index i) with
    | .sym k => result := Key.sym k :: result
    | .prim (.string s) => result := Key.str s :: result
    | _ => fault .typeError
  let ks := result.reverse
  ensure (decide ks.Nodup)
  return ks

private def ownKeys (target : Nat) (trap : Trap) : Eval Reply := do
  let reported ← keyList (← trap [])
  let ext ← extensible target
  let actual ← keys target
  -- Query every descriptor before rejecting a missing key. A nested
  -- trap on a later key can throw or mutate the target.
  let mut required := []
  for k in actual do
    let p ← own target k
    if !ext || p.any (fun d => !d.configurable) then required := k :: required
  ensure (required.all reported.contains)
  -- Both internal key lists are duplicate-free, so equal cardinality
  -- rules out extra keys once all required keys have been found.
  ensure (ext || reported.length == actual.length)
  return .keys reported

private def handle (q : Request) (id : Nat) (name : String) (forward : Nat → Request)
    (trapped : Nat → Trap → Eval Reply) : Eval Reply := do
  let some (.proxy refs ..) ← getSlot id | Properties.action q
  dispatch refs name (fun target => request (forward target)) trapped

/-- Forwarding always re-enters the machine. The target itself may be a
proxy, and an inherited getter or setter must see the original receiver. -/
def action (q : Request) : Eval Reply :=
  match q with
  | .prototype id =>
    handle q id "getPrototypeOf" .prototype fun target trap => do
      let v ← trap []
      checkPrototype target (← requireProto v)
      return .value v
  | .setPrototype id p =>
    handle q id "setPrototypeOf" (fun t => .setPrototype t p) fun target trap => do
      let ok := (← trap [protoValue p]).truthy
      if ok then checkPrototype target p
      return flag ok
  | .extensible id =>
    handle q id "isExtensible" .extensible fun target trap => do
      let reported := (← trap []).truthy
      ensure ((← extensible target) == reported)
      return flag reported
  | .preventExtensions id =>
    handle q id "preventExtensions" .preventExtensions fun target trap => do
      let ok := (← trap []).truthy
      if ok then ensure (!(← extensible target))
      return flag ok
  | .own id k =>
    handle q id "getOwnPropertyDescriptor" (fun t => .own t k) (getOwn k)
  | .define id k d =>
    handle q id "defineProperty" (fun t => .define t k d) (defineOwn k d)
  | .has id k =>
    handle q id "has" (fun t => .has t k) fun target trap => do
      let present := (← trap [k.value]).truthy
      if !present then checkAbsent target (← own target k)
      return flag present
  | .get id k receiver =>
    handle q id "get" (fun t => .get t k receiver) fun target trap => do
      let value ← trap [k.value, receiver]
      ensure (permitsGet value (← own target k))
      return .value value
  | .set id k v receiver =>
    handle q id "set" (fun t => .set t k v receiver) fun target trap => do
      let ok := (← trap [k.value, v, receiver]).truthy
      if ok then ensure (permitsSet v (← own target k))
      return flag ok
  | .delete id k =>
    handle q id "deleteProperty" (fun t => .delete t k) fun target trap => do
      let ok := (← trap [k.value]).truthy
      if ok then checkAbsent target (← own target k)
      return flag ok
  | .keys id => handle q id "ownKeys" .keys ownKeys
  | _ => Properties.action q

/-- For DefineProperty an omitted configurable flag is allowed on an
extensible target. Reporting the completed descriptor with the default
false flag would instead assert a new non-configurable property. -/
example (v : Val) : compatible true none { value := some v } = true ∧
    compatible true none (Property.data v false false false).descriptor = false := by
  exact ⟨rfl, rfl⟩

example (v : Val) (e ext : Bool) :
    compatible ext (some (.data v true e false)) { writable := some false } = false := by
  simp [compatible, Property.configurable, Property.writable]

/-- Revocation does not remove the proxy's internal call and construct
methods. An actual call still fails before any handler access. -/
theorem revoked_callable {id : Nat} {ctor : Bool} {c : Context}
    (h : c.world.slot id = some (.proxy none true ctor))
    (native : Native) (recv : Val) (args : List Val) :
    c.world.typeName (.obj id) = "function" ∧
    isConstructor (.obj id) c = .ok ctor c ∧
    invoke native (.obj id) recv args none c = .error (.fault .typeError) c := by
  refine ⟨?_, ?_, ?_⟩
  · simp [World.typeName, World.hasCall, World.callable, h]
  · simp only [isConstructor, World.callable, world, Bind.bind, Pure.pure, instMonadEval,
      Progress.bind, h]
  · unfold invoke
    simp only [requireObject, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
    rfl

theorem revoked_get {id : Nat} {a b : Bool} {c : Context}
    (h : c.world.slot id = some (.proxy none a b)) (k : Key) (recv : Val) :
    action (.get id k recv) c = .error (.fault .typeError) c := by
  simp only [action, handle, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  rfl

theorem revoke_once {id proxy : Nat} {refs : Option (Nat × Nat)} {a b : Bool} {c : Context}
    (h : c.world.slot id = some (.revoker (some proxy)))
    (p : c.world.slot proxy = some (.proxy refs a b))
    (native : Native) (recv : Val) (args : List Val) :
    invoke native (.obj id) recv args none c = .ok .undefined
      { c with world := (c.world.update id (.revoker none)).update proxy (.proxy none a b) } := by
  have diff : id ≠ proxy := by
    rintro rfl
    simp [h] at p
  have preserved : (c.world.update id (.revoker none)).slot proxy = some (.proxy refs a b) := by
    rw [← p]
    simp only [World.slot, World.update, Array.setIfInBounds]
    split <;> simp [diff, Ne.symm diff]
  unfold invoke
  simp only [requireObject, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  change revoke id (some proxy) c = _
  unfold revoke
  simp only [putSlot, getSlot, world, editWorld, modify, modifyGet, instMonadStateOfContextEval,
    Pure.pure, instMonadEval, Bind.bind, Progress.bind]
  rw [preserved]

theorem revoke_again {id : Nat} {c : Context} (h : c.world.slot id = some (.revoker none))
    (native : Native) (recv : Val) (args : List Val) :
    invoke native (.obj id) recv args none c = .ok .undefined c := by
  unfold invoke
  simp only [requireObject, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  rfl

theorem forward_get {id target handler : Nat} {a b : Bool} {c : Context}
    (h : c.world.slot id = some (.proxy (some (target, handler)) a b))
    (k : Key) (recv : Val) (after : Context) :
    ∃ resume, action (.get id k recv) c =
      .suspend (.get handler (.name "get") (.obj handler)) c resume ∧
      resume (.ok (.value .undefined)) after = request (.get target k recv) after := by
  simp only [action, handle, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  exact ⟨_, rfl, rfl⟩

/-- Successful replies to each suspension may pass back a different heap.
The final progress can be an exception, a result, or another request. -/
inductive Exchange {α : Type} : Progress α → List (Request × Reply × Context) → Progress α → Prop
  | done {p} : Exchange p [] p
  | step {q c k r c' rest p} : Exchange (k (.ok r) c') rest p →
      Exchange (.suspend q c k) ((q, r, c') :: rest) p

/-- The trap and its lookup may revoke the proxy. The captured target's
*post-trap* descriptor still governs the result, using SameValue. -/
theorem get_locked {id target handler trap : Nat} {a b : Bool} {c c₁ : Context}
    (h : c.world.slot id = some (.proxy (some (target, handler)) a b))
    (fn : c₁.world.hasCall (.obj trap) = true)
    (k : Key) (recv value actual : Val) (enumerable : Bool) (c₂ c₃ : Context) :
    Exchange (action (.get id k recv) c)
      [(.get handler (.name "get") (.obj handler), .value (.obj trap), c₁),
       (.call (.obj trap) (.obj handler) [.obj target, k.value, recv] none, .value value, c₂),
       (.own target k, .own (some (.data actual false enumerable false)), c₃)]
      (if value = actual then .ok (.value value) c₃ else .error (.fault .typeError) c₃) := by
  simp only [action, handle, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  apply Exchange.step
  simp only [Progress.bind, Pure.pure, Bind.bind, instMonadEval, requireCallable,
    callable, world, fn, Val.nullish, Bool.false_eq_true, if_false, Bool.not_true]
  apply Exchange.step
  apply Exchange.step
  change Exchange (Progress.bind _ (ensure (value.sameValue actual) c₃)) _ _
  by_cases e : value = actual <;> simp [e, Val.sameValue, ensure] <;> exact .done

theorem set_locked {id target handler trap : Nat} {a b : Bool} {c c₁ : Context}
    (h : c.world.slot id = some (.proxy (some (target, handler)) a b))
    (fn : c₁.world.hasCall (.obj trap) = true)
    (k : Key) (recv value actual : Val) (enumerable : Bool) (c₂ c₃ : Context) :
    Exchange (action (.set id k value recv) c)
      [(.get handler (.name "set") (.obj handler), .value (.obj trap), c₁),
       (.call (.obj trap) (.obj handler) [.obj target, k.value, value, recv] none,
         .value (.bool true), c₂),
       (.own target k, .own (some (.data actual false enumerable false)), c₃)]
      (if value = actual then .ok (.value (.bool true)) c₃ else .error (.fault .typeError) c₃) := by
  simp only [action, handle, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  apply Exchange.step
  simp only [Progress.bind, Pure.pure, Bind.bind, instMonadEval, requireCallable,
    callable, world, fn, Val.nullish, Bool.false_eq_true, if_false, Bool.not_true]
  apply Exchange.step
  apply Exchange.step
  change Exchange (Progress.bind _ (ensure (value.sameValue actual) c₃)) _ _
  by_cases e : value = actual <;> simp [e, Val.sameValue, ensure] <;> exact .done

theorem forward_construct {id target handler : Nat} {c : Context}
    (h : c.world.slot id = some (.proxy (some (target, handler)) true true))
    (native : Native) (ctor : Val) (args : List Val) (after : Context) :
    Exchange (invoke native (.obj id) .undefined args (some ctor) c)
      [(.get handler (.name "construct") (.obj handler), .value .null, after)]
      (construct (.obj target) args (some ctor) after) := by
  unfold invoke
  simp only [requireObject, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  exact .step .done

/-- An empty ownKeys result cannot omit a locked key, but the target's
other descriptor queries still occur before the error. -/
theorem keys_missing {id target handler trap : Nat} {a b : Bool} {c c₁ : Context}
    (h : c.world.slot id = some (.proxy (some (target, handler)) a b))
    (fn : c₁.world.hasCall (.obj trap) = true)
    (list : Nat) (first second : Key) (value : Val) (c₂ c₃ c₄ c₅ c₆ c₇ : Context) :
    Exchange (action (.keys id) c)
      [(.get handler (.name "ownKeys") (.obj handler), .value (.obj trap), c₁),
       (.call (.obj trap) (.obj handler) [.obj target] none, .value (.obj list), c₂),
       (.get list .length (.obj list), .value (.nat 0), c₃),
       (.extensible target, .value (.bool true), c₄),
       (.keys target, .keys [first, second], c₅),
       (.own target first, .own (some (.data value true true false)), c₆),
       (.own target second, .own none, c₇)]
      (.error (.fault .typeError) c₇) := by
  simp only [action, handle, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind, h]
  apply Exchange.step
  simp only [Progress.bind, Pure.pure, Bind.bind, instMonadEval, requireCallable,
    callable, world, fn, Val.nullish, Bool.false_eq_true, if_false, Bool.not_true]
  iterate 6 apply Exchange.step
  exact .done

/-- After a prototype lookup, a fallback must reject a revoked proxy
even under a bound constructor. An explicit object skips the fallback. -/
private def revokedBound : Context := {
  program := { code := #[], exports := [] }
  world := {
    slots := #[some (.proxy none true true), some (.function (.bound (.obj 0) .undefined [] true))]
    store.objects := #[{}, {}] } }

example (c : Context) (fallback : String) :
    ∃ k, constructorProto (.obj 1) fallback c =
      .suspend (.get 1 (.name "prototype") (.obj 1)) c k ∧
    k (.ok (.value .undefined)) revokedBound = .error (.fault .typeError) revokedBound ∧
    k (.ok (.value (.obj 0))) revokedBound = .ok (some 0) revokedBound := by
  exact ⟨_, rfl, rfl, rfl⟩

example : isArray (.obj 0) revokedBound = .error (.fault .typeError) revokedBound := rfl

end Leaner.Source.Heap.Proxies
