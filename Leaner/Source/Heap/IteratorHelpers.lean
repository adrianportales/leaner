import Leaner.Source.Heap.Realm

/-!
Synchronous iterator helpers, ECMA-262 2026 §§27.1.2–27.1.4.
The helper slot records exactly what a suspended generator will need at
its next yield. The source's next method is captured once. Its return
method is looked up at close time, including on early validation errors.
-/
namespace Leaner.Source.Heap.IteratorHelpers

private inductive Consumer where
  | reduce | forEach | some | every | find

private inductive Method where
  | toArray | consume (op : Consumer)
  | transform (init : Val → IteratorMode)
  | limit (init : Option Nat → IteratorMode)

private def rows : List (String × Nat × Method) :=
  [("reduce", 1, .consume .reduce), ("toArray", 0, .toArray),
   ("forEach", 1, .consume .forEach), ("some", 1, .consume .some),
   ("every", 1, .consume .every), ("find", 1, .consume .find),
   ("map", 1, .transform (fun fn => .map fn 0)),
   ("filter", 1, .transform (fun fn => .filter fn 0)),
   ("take", 1, .limit .take), ("drop", 1, .limit .drop),
   ("flatMap", 1, .transform (fun fn => .flatMap fn 0 none))]

private def dispatch := rows.map fun (key, _, op) => ("Iterator.prototype." ++ key, op)

/-- Realm.core has already created Iterator.prototype and @@iterator.
Install the constructor property as an accessor. -/
def setup : Realm.Setup Unit := do
  let proto ← Realm.ref "Iterator.prototype"
  let ctor ← Realm.native "Iterator" "Iterator" 0 true
  Realm.global "Iterator" (.obj ctor)
  Realm.value ctor "prototype" (.obj proto) false false
  Realm.methods "Iterator" [("from", 1), ("concat", 0)]
  Realm.getter "Iterator.prototype" "constructor" true
  Realm.methods "Iterator.prototype" (rows.map fun (key, n, _) => (key, n))
  let read ← Realm.native "Iterator.prototype.get @@toStringTag" "get [Symbol.toStringTag]" 0
  let write ← Realm.native "Iterator.prototype.set @@toStringTag" "set [Symbol.toStringTag]" 1
  Realm.install proto (.sym (← Realm.sym "toStringTag"))
    (.accessor (some read) (some write) false true)
  for name in ["IteratorHelper.prototype", "WrapForValidIterator.prototype"] do
    discard <| Realm.literal name "Iterator.prototype"
    Realm.methods name [("next", 0), ("return", 0)]
  Realm.tag "IteratorHelper.prototype" "Iterator Helper"

def handles (name : String) : Bool :=
  name == "Iterator" || "Iterator.".toList.isPrefixOf name.toList ||
  "IteratorHelper.prototype.".toList.isPrefixOf name.toList ||
  "WrapForValidIterator.prototype.".toList.isPrefixOf name.toList

/-! Construction, wrapping and the two special prototype setters -/

private def constructIterator (newTarget : Option Val) : Eval Val := do
  let some target := newTarget | fault .typeError
  if target == .obj (← getIntrinsic "Iterator") then fault .typeError
  return .obj (← makeFrom target "Iterator")

private def setIgnoringPrototype (receiver : Val) (key : Key) (value : Val) : Eval Val := do
  let id ← requireObject receiver
  if id == (← getIntrinsic "Iterator.prototype") then fault .typeError
  if (← own id key).isSome then setKey id key value else createData id key value
  return .undefined

private def direct (id : Nat) : Eval Iterator := do return ⟨id, ← getName id "next"⟩

private def flattenable (v : Val) (allowString : Bool) : Eval Iterator := do
  match v with
  | .obj _ => pure ()
  | .prim (.string _) => ensure allowString
  | _ => fault .typeError
  if let some method ← getMethod v (← wellKnown "iterator") then
    return ← iteratorFrom v (.obj method)
  direct (← requireObject v)

private def fromValue (v : Val) : Eval Val := do
  let it ← flattenable v true
  if ← ordinaryHasInstance (.obj (← getIntrinsic "Iterator")) (.obj it.id) then
    return .obj it.id
  return .obj (← make "WrapForValidIterator" (some (.wrappedIterator it)))

-- Wrappers forward the exact result, even a primitive. They ignore
-- extra arguments and do not acquire a completed state.
private def forward (receiver : Val) (closing : Bool) : Eval Val := do
  let id ← requireObject receiver
  let some (.wrappedIterator it) ← getSlot id | fault .typeError
  if !closing then return ← call it.next (.obj it.id)
  let some method ← getMethod (.obj it.id) (.name "return") |
    return ← iteratorResult .undefined true
  call (.obj method) (.obj it.id)

/-! Helper closures. A source step failure propagates directly. A
consumer failure closes the source while preserving the original throw.
The machine's blocked state cannot be caught. -/

private def closeOnError {α : Type} (it : Iterator) (action : Eval α) : Eval α := do
  try action catch e => it.closeAbrupt e

private def invoke (it : Iterator) (fn x : Val) (index : Nat) : Eval Val :=
  closeOnError it (call fn .undefined [x, .nat index])

private def limit (v : Val) : Eval (Option Nat) := do
  let n ← toNumber v
  if n.isNaN || n == .negInf || n.truncInt < 0 then fault .rangeError
  return if n == .posInf then none else some n.truncInt.toNat

-- As in Iterator.fold, unbounded scans have an explicit model limit per
-- invocation. Hitting it cannot produce normal exhaustion or a JS throw.
private def scanLimit := 0x1fffffffffffff

private abbrev Yield := Option (Val × IteratorMode)

private def skip (it : Iterator) (remaining : Option Nat) : Eval Yield := do
  for _ in steps (remaining.getD scanLimit) do
    -- IteratorStep, without observing the skipped result's value getter.
    let result ← requireObject (← call it.next (.obj it.id))
    if (← getName result "done").truthy then return none
  if remaining.isNone then block "infinite iterator drop scan limit"
  let some x ← it.step | return none
  return some (x, .drop (some 0))

private def flatten (it : Iterator) (fn : Val) (index : Nat) (inner : Option Iterator) :
    Eval Yield := do
  if let some cursor := inner then
    if let some x ← closeOnError it cursor.step then
      return some (x, .flatMap fn index inner)
  for i in steps scanLimit do
    let some x ← it.step | return none
    let mapped ← invoke it fn x (index + i)
    let cursor ← closeOnError it (flattenable mapped false)
    if let some y ← closeOnError it cursor.step then
      return some (y, .flatMap fn (index + i + 1) (some cursor))
  block "iterator flatMap scan limit"

private def advance (it : Iterator) (mode : IteratorMode) : Eval Yield := do
  match mode with
  | .map fn index =>
    let some x ← it.step | return none
    return some (← invoke it fn x index, .map fn (index + 1))
  | .filter fn index =>
    for i in steps scanLimit do
      let some x ← it.step | return none
      if (← invoke it fn x (index + i)).truthy then
        return some (x, .filter fn (index + i + 1))
    block "iterator filter scan limit"
  | .flatMap fn index inner => flatten it fn index inner
  | .drop remaining => skip it remaining
  | .take remaining =>
    if remaining == some 0 then
      it.close
      return none
    let some x ← it.step | return none
    return some (x, .take (remaining.map Nat.pred))

private def finish (it : Iterator) (mode : IteratorMode) : Eval Yield := do
  if let .flatMap _ _ (some inner) := mode then closeOnError it inner.close
  it.close
  return none

/-- Get each @@iterator method at construction. Open the corresponding
iterator only when all earlier inputs have finished. -/
private def concat (args : List Val) : Eval Val := do
  let mut pending := []
  for item in args do
    let id ← requireObject item
    let some method ← getMethod item (← wellKnown "iterator") | fault .typeError
    pending := (id, method) :: pending
  return .obj (← make "IteratorHelper" (some (.iteratorHelper (.concat pending.reverse none))))

private abbrev Iteration := Option (Val × IteratorState)

private def nextConcat (pending : List (Nat × Nat)) (current : Option Iterator)
    (closing : Bool) : Eval Iteration := do
  if closing then
    if let some it := current then it.close
    return none
  if let some it := current then
    if let some value ← it.step then return some (value, .concat pending current)
  let mut todo := pending
  for _ in steps pending.length do
    let (id, method) :: rest := todo | block "invalid concat iterator"
    let it ← iteratorFrom (.obj id) (.obj method)
    if let some value ← it.step then return some (value, .concat rest (some it))
    todo := rest
  return none

private def segment (id : Nat) (action : Eval Iteration) : Eval Val := do
  putSlot id (.iteratorHelper .executing)
  let result ← try action catch e =>
    putSlot id (.iteratorHelper .completed)
    throw e
  match result with
  | none =>
    putSlot id (.iteratorHelper .completed)
    iteratorResult .undefined true
  | some (x, next) =>
    putSlot id (.iteratorHelper next)
    iteratorResult x false

private def resume (receiver : Val) (closing : Bool) : Eval Val := do
  let id ← requireObject receiver
  let some (.iteratorHelper state) ← getSlot id | fault .typeError
  match state with
  | .executing => fault .typeError
  | .completed => iteratorResult .undefined true
  | .concat pending current => segment id (nextConcat pending current closing)
  | .suspended it mode started =>
    -- An initial return completes *before* looking up the source's
    -- return method. A return from a yield is executing during close.
    if closing && !started then
      putSlot id (.iteratorHelper .completed)
      it.close
      return ← iteratorResult .undefined true
    segment id do
      let result ← if closing then finish it mode else advance it mode
      return result.map fun (x, next) => (x, .suspended it next true)

/-! Eager consumers and prototype dispatch -/

private def consume (op : Consumer) (it : Iterator) (fn : Val) (initial : Option Val) :
    Eval Val := do
  let mut acc := initial
  for i in steps scanLimit do
    let some x ← it.step | match op with
      | .every => return .bool true
      | .some => return .bool false
      | .reduce =>
        let some result := acc | fault .typeError
        return result
      | _ => return .undefined
    if let .reduce := op then
      match acc with
      | none => acc := some x
      | some a => acc := some (← closeOnError it (call fn .undefined [a, x, .nat i]))
      continue
    let result ← invoke it fn x i
    match op with
    | .some => if result.truthy then
      it.close
      return .bool true
    | .every => if !result.truthy then
      it.close
      return .bool false
    | .find => if result.truthy then
      it.close
      return x
    | _ => pure ()
  block "iterator consumer scan limit"

private def suspendHelper (id : Nat) (mode : IteratorMode) : Eval Val := do
  let it ← direct id
  return .obj (← make "IteratorHelper" (some (.iteratorHelper (.suspended it mode false))))

private def checkCallback (it : Iterator) (fn : Val) : Eval Unit := do
  if !(← callable fn) then it.closeAbrupt (.fault .typeError)

private def method (op : Method) (receiver : Val) (args : List Val) : Eval Val := do
  let id ← requireObject receiver
  -- Capture next only *after* validating callbacks and converting limits.
  -- Earlier errors still close the receiver, even if it has no next method.
  let early : Iterator := ⟨id, .undefined⟩
  let first := arg args
  match op with
  | .toArray => return .obj (← arrayOf (← (← direct id).toList))
  | .limit init => suspendHelper id (init (← closeOnError early (limit first)))
  | .transform init =>
    checkCallback early first
    suspendHelper id (init first)
  | .consume action =>
    checkCallback early first
    consume action (← direct id) first args[1]?

def run : Native := fun name receiver args newTarget => do
  if name == "Iterator" then return ← constructIterator newTarget
  if newTarget.isSome then fault .typeError
  match name with
  | "Iterator.from" => fromValue (arg args)
  | "Iterator.concat" => concat args
  | "Iterator.prototype.@@iterator" => return receiver
  | "Iterator.prototype.get constructor" => return .obj (← getIntrinsic "Iterator")
  | "Iterator.prototype.get @@toStringTag" => return .str "Iterator"
  | "Iterator.prototype.set constructor" =>
    setIgnoringPrototype receiver (.name "constructor") (arg args)
  | "Iterator.prototype.set @@toStringTag" =>
    setIgnoringPrototype receiver (← wellKnown "toStringTag") (arg args)
  | "WrapForValidIterator.prototype.next" => forward receiver false
  | "WrapForValidIterator.prototype.return" => forward receiver true
  | "IteratorHelper.prototype.next" => resume receiver false
  | "IteratorHelper.prototype.return" => resume receiver true
  | _ =>
    let some op := dispatch.lookup name | block ("unknown iterator method " ++ name)
    method op receiver args

/-! The following statements expose the suspension points where a
getter, a callback or the iterator's return method can affect control. -/

theorem abstract_constructor (receiver : Val) (args : List Val) (c : Context) :
    run "Iterator" receiver args none c = .error (.fault .typeError) c := rfl

theorem iterator_identity (receiver : Val) (args : List Val) :
    run "Iterator.prototype.@@iterator" receiver args none = pure receiver := rfl

theorem map_captures_next (id : Nat) (fn next : Val) (a b : Context)
    (active : a.world.hasCall fn = true)
    (aligned : b.world.store.objects.size = b.world.slots.size) :
    ∃ k d, run "Iterator.prototype.map" (.obj id) [fn] none a =
      .suspend (.get id (.name "next") (.obj id)) a k ∧
      k (.ok (.value next)) b = .ok (.obj b.world.store.objects.size) d ∧
      d.world.slot b.world.store.objects.size =
        some (.iteratorHelper (.suspended ⟨id, next⟩ (.map fn 0) false)) := by
  change ∃ k d, method (.transform (fun f => .map f 0)) (.obj id) [fn] a = _ ∧ _ ∧ _
  simp only [method, checkCallback, requireObject, callable, arg, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, List.getElem?_cons_zero, Option.getD_some, active]
  refine ⟨_, _, rfl, rfl, ?_⟩
  exact b.world.alloc_slot _ _ aligned

theorem map_arguments (id result index : Nat) (it : Iterator) (fn x : Val) (a b c d : Context)
    (h : a.world.slot id = some (.iteratorHelper (.suspended it (.map fn index) true))) :
    ∃ k l m n, run "IteratorHelper.prototype.next" (.obj id) [] none a =
      .suspend (.call it.next (.obj it.id) [] none)
        { a with world := a.world.update id (.iteratorHelper .executing) } k ∧
      k (.ok (.value (.obj result))) b = .suspend (.get result (.name "done") (.obj result)) b l ∧
      l (.ok (.value (.bool false))) c =
        .suspend (.get result (.name "value") (.obj result)) c m ∧
      m (.ok (.value x)) d = .suspend (.call fn .undefined [x, .nat index] none) d n := by
  change ∃ k l m n, resume (.obj id) false a = _ ∧ _ ∧ _ ∧ _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩

theorem reject_mapper_closes (id : Nat) (a b : Context) (v : Val) :
    ∃ k, run "Iterator.prototype.map" (.obj id) [.null] none a =
      .suspend (.get id (.name "return") (.obj id)) a k ∧
      k (.error (.abrupt (.thrown v))) b = .error (.fault .typeError) b := by
  exact ⟨_, rfl, rfl⟩

theorem limit_failure_closes (id argument : Nat) (a b c : Context) (x y : Val) :
    ∃ k l, run "Iterator.prototype.take" (.obj id) [.obj argument] none a =
      .suspend (.primitive (.obj argument) .number) a k ∧
      k (.error (.abrupt (.thrown x))) b = .suspend (.get id (.name "return") (.obj id)) b l ∧
      l (.error (.abrupt (.thrown y))) c = .error (.abrupt (.thrown x)) c := by
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem reentry (id : Nat) (args : List Val) (c : Context)
    (h : c.world.slot id = some (.iteratorHelper .executing)) :
    run "IteratorHelper.prototype.next" (.obj id) args none c = .error (.fault .typeError) c ∧
    run "IteratorHelper.prototype.return" (.obj id) args none c = .error (.fault .typeError) c := by
  change resume (.obj id) false c = _ ∧ resume (.obj id) true c = _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨rfl, rfl⟩

theorem close_before_start (id : Nat) (it : Iterator) (mode : IteratorMode) (c : Context)
    (h : c.world.slot id = some (.iteratorHelper (.suspended it mode false))) :
    ∃ k, run "IteratorHelper.prototype.return" (.obj id) [] none c =
      .suspend (.get it.id (.name "return") (.obj it.id))
        { c with world := c.world.update id (.iteratorHelper .completed) } k := by
  change ∃ k, resume (.obj id) true c = _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨_, rfl⟩

theorem concat_close (id : Nat) (pending : List (Nat × Nat)) (it : Iterator) (c : Context)
    (h : c.world.slot id = some (.iteratorHelper (.concat pending (some it)))) :
    ∃ k, run "IteratorHelper.prototype.return" (.obj id) [] none c =
      .suspend (.get it.id (.name "return") (.obj it.id))
        { c with world := c.world.update id (.iteratorHelper .executing) } k := by
  change ∃ k, resume (.obj id) true c = _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨_, rfl⟩

theorem concat_unopened (id : Nat) (pending : List (Nat × Nat)) (c : Context)
    (h : c.world.slot id = some (.iteratorHelper (.concat pending none))) :
    run "IteratorHelper.prototype.return" (.obj id) [] none c =
      iteratorResult .undefined true { c with world :=
        (c.world.update id (.iteratorHelper .executing)).update id (.iteratorHelper .completed) } := by
  change resume (.obj id) true c = _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  rfl

theorem close_nested (id : Nat) (it inner : Iterator) (fn : Val) (index : Nat)
    (a b c : Context) (x y : Val)
    (h : a.world.slot id = some (.iteratorHelper
      (.suspended it (.flatMap fn index (some inner)) true))) :
    ∃ k l, run "IteratorHelper.prototype.return" (.obj id) [] none a =
      .suspend (.get inner.id (.name "return") (.obj inner.id))
        { a with world := a.world.update id (.iteratorHelper .executing) } k ∧
      k (.error (.abrupt (.thrown x))) b =
        .suspend (.get it.id (.name "return") (.obj it.id)) b l ∧
      l (.error (.abrupt (.thrown y))) c =
        .error (.abrupt (.thrown x))
          { c with world := c.world.update id (.iteratorHelper .completed) } := by
  change ∃ k l, resume (.obj id) true a = _ ∧ _ ∧ _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem drop_skips_value (id result : Nat) (it : Iterator) (a b c : Context)
    (h : a.world.slot id = some (.iteratorHelper (.suspended it (.drop (some 1)) false))) :
    ∃ k l, run "IteratorHelper.prototype.next" (.obj id) [] none a =
      .suspend (.call it.next (.obj it.id) [] none)
        { a with world := a.world.update id (.iteratorHelper .executing) } k ∧
      k (.ok (.value (.obj result))) b = .suspend (.get result (.name "done") (.obj result)) b l ∧
      ∃ m, l (.ok (.value (.bool false))) c =
        .suspend (.call it.next (.obj it.id) [] none) c m := by
  change ∃ k l, resume (.obj id) false a = _ ∧ _ ∧ _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨_, _, rfl, rfl, _, rfl⟩

theorem forward_next (id : Nat) (it : Iterator) (args : List Val) (a b : Context) (x : Val)
    (h : a.world.slot id = some (.wrappedIterator it)) :
    ∃ k, run "WrapForValidIterator.prototype.next" (.obj id) args none a =
      .suspend (.call it.next (.obj it.id) [] none) a k ∧
      k (.ok (.value x)) b = .ok x b := by
  change ∃ k, forward (.obj id) false a = _ ∧ _
  simp only [forward, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨_, rfl, rfl⟩

theorem next_failure_completes (id : Nat) (it : Iterator) (fn : Val) (i : Nat)
    (a b : Context) (x : Val)
    (h : a.world.slot id = some (.iteratorHelper (.suspended it (.map fn i) true))) :
    ∃ k, run "IteratorHelper.prototype.next" (.obj id) [] none a =
      .suspend (.call it.next (.obj it.id) [] none)
        { a with world := a.world.update id (.iteratorHelper .executing) } k ∧
      k (.error (.abrupt (.thrown x))) b =
        .error (.abrupt (.thrown x))
          { b with world := b.world.update id (.iteratorHelper .completed) } := by
  change ∃ k, resume (.obj id) false a = _ ∧ _
  simp only [resume, requireObject, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  exact ⟨_, rfl, rfl⟩

theorem set_constructor_own (id home : Nat) (v : Val) (p : Property) (a b : Context)
    (h : a.world.intrinsic "Iterator.prototype" = some home) (other : id ≠ home) :
    let key := Key.name "constructor"
    ∃ k, run "Iterator.prototype.set constructor" (.obj id) [v] none a =
      .suspend (.own id key) a k ∧
      (∃ create, k (.ok (.own none)) b = .suspend (.define id key (.data v)) b create) ∧
      ∃ update, k (.ok (.own (some p))) b = .suspend (.set id key v (.obj id)) b update := by
  intro key
  change ∃ k, setIgnoringPrototype (.obj id) key v a = _ ∧ _ ∧ _
  simp only [setIgnoringPrototype, requireObject, getIntrinsic, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  simp [other]
  exact ⟨_, rfl, ⟨_, rfl⟩, _, rfl⟩

end Leaner.Source.Heap.IteratorHelpers
