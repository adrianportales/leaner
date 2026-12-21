import Leaner.Source.Heap.Realm

/-!
ECMA-262 2026 §24. Internal slots hold the brand and live table. Calls
through an arbitrary adder, callback or set-like operand may mutate a
collection while iteration is in progress. Its cursor stays at the next
physical slot across deletions, reinsertions and clear.

Weak collections model executions without forced garbage collection.
Their data is accessible to ECMAScript only through weak-key operations.
-/
namespace Leaner.Source.Heap.Maps

def setup : Realm.Setup Unit := do
  discard <| Realm.constructor "Map" 0
  Realm.methods "Map" [("groupBy", 2)]
  Realm.species "Map"
  Realm.methods "Map.prototype"
    [("get", 1), ("set", 2), ("has", 1), ("delete", 1), ("clear", 0),
     ("entries", 0), ("forEach", 1), ("keys", 0)]
  Realm.getter "Map.prototype" "size"
  Realm.methods "Map.prototype" [("values", 0)]
  Realm.methods "Map.prototype" [("getOrInsert", 2), ("getOrInsertComputed", 2)]
  Realm.tag "Map.prototype" "Map"
  Realm.symbolAlias "Map.prototype" "iterator" "Map.prototype.entries"
  Realm.iteratorPrototype "Map"

  discard <| Realm.constructor "Set" 0
  Realm.species "Set"
  Realm.methods "Set.prototype"
    [("has", 1), ("add", 1), ("delete", 1), ("clear", 0), ("entries", 0), ("forEach", 1)]
  Realm.getter "Set.prototype" "size"
  Realm.methods "Set.prototype" [("values", 0)]
  Realm.alias "Set.prototype" "keys" "Set.prototype.values"
  Realm.methods "Set.prototype"
    [("union", 1), ("intersection", 1), ("difference", 1), ("symmetricDifference", 1),
     ("isSubsetOf", 1), ("isSupersetOf", 1), ("isDisjointFrom", 1)]
  Realm.tag "Set.prototype" "Set"
  Realm.symbolAlias "Set.prototype" "iterator" "Set.prototype.values"
  Realm.iteratorPrototype "Set"

  discard <| Realm.constructor "WeakMap" 0
  Realm.methods "WeakMap.prototype" [("delete", 1), ("get", 1), ("set", 2), ("has", 1)]
  Realm.methods "WeakMap.prototype" [("getOrInsert", 2), ("getOrInsertComputed", 2)]
  Realm.tag "WeakMap.prototype" "WeakMap"
  discard <| Realm.constructor "WeakSet" 0
  Realm.methods "WeakSet.prototype" [("delete", 1), ("has", 1), ("add", 1)]
  Realm.tag "WeakSet.prototype" "WeakSet"

/-- CanBeHeldWeakly includes non-registered symbols. Equal descriptions
alone do not establish a registry entry. -/
def weakKey (w : World) : Val → Bool
  | .obj _ => true
  | .sym i => w.symbols[i]?.any (fun info => !info.registered)
  | .prim _ => false

private def readTable (id : Nat) (brand : String) : Eval Table := do
  let some (.collection actual table) ← getSlot id | fault .typeError
  ensure (actual == brand)
  return table

private def constructCollection (brand : String) (newTarget : Option Val) (items : Val) :
    Eval Val := do
  let some ctor := newTarget | fault .typeError
  let id ← makeFrom ctor brand (some (.collection brand .empty))
  if items.nullish then return .obj id
  let pairs := brand == "Map" || brand == "WeakMap"
  -- Get the possibly overridden adder once, before looking up @@iterator.
  let adder ← getName id (if pairs then "set" else "add")
  discard <| requireCallable adder
  let it ← iterator items
  it.fold () fun _ entry _ => do
    if pairs then
      let pair ← requireObject entry
      let key ← getKey pair (.index 0)
      let value ← getKey pair (.index 1)
      discard <| call adder (.obj id) [key, value]
    else
      discard <| call adder (.obj id) [entry]
  return .obj id

private def newIterator (id : Nat) (brand : String) (kind : IterKind) : Eval Val := do
  let slot := Slot.collectionIterator id kind (some 0)
  return .obj (← make (brand ++ "Iterator") (some slot))

private def iteratorNext (brand : String) (receiver : Val) : Eval Val := do
  let id ← requireObject receiver
  let some (.collectionIterator target kind cursor) ← getSlot id | fault .typeError
  -- The target's brand is stable even after a change of prototype.
  let t ← readTable target brand
  let (next, entry) := t.step cursor
  putSlot id (.collectionIterator target kind next)
  let some (k, v) := entry | iteratorResult .undefined true
  match kind with
  | .keys => iteratorResult k false
  | .values => iteratorResult v false
  | .entries => iteratorResult (.obj (← arrayOf [k, v])) false

/-- Resume from the next physical index in the current table after
every callback. Hitting the traversal limit blocks the execution. -/
private def foldLive {α : Type} (id : Nat) (brand : String) (init : α)
    (f : α → Val → Val → Eval (ForInStep α)) : Eval α := do
  let mut cursor := 0
  let mut acc := init
  for _ in steps 9007199254740991 do
    let some (next, k, v) := (← readTable id brand).next? cursor | return acc
    cursor := next
    match ← f acc k v with
    | .done result => return result
    | .yield rest => acc := rest
  block "collection traversal exceeds model limit"

private def forEach (id : Nat) (brand : String) (callback thisArg : Val) : Eval Val := do
  discard <| requireCallable callback
  foldLive id brand .undefined fun _ key value => do
    discard <| call callback thisArg [value, key, .obj id]
    return .yield .undefined

-- Groups stay in first-encounter order. Values are accumulated in reverse.
private def addGroup (key value : Val) : List (Val × List Val) → List (Val × List Val)
  | [] => [(Table.canonical key, [value])]
  | (k, vs) :: rest =>
    if k.sameValueZero key then (k, value :: vs) :: rest
    else (k, vs) :: addGroup key value rest

private def groups (items callback : Val) : Eval (List (Val × List Val)) := do
  ensure (!items.nullish)
  discard <| requireCallable callback
  let it ← iterator items
  let mut acc := []
  for i in steps 9007199254740991 do
    let some value ← it.step | return acc
    try
      let key ← call callback .undefined [value, .nat i]
      acc := addGroup key value acc
    catch e => it.closeAbrupt e
  it.closeAbrupt (.fault .typeError)

private def groupBy (items callback : Val) : Eval Val := do
  let grouped ← groups items callback
  -- Bypass overridden constructors and adders when building the result.
  let result ← construct (.obj (← getIntrinsic "Map"))
  let id ← requireObject result
  let mut t ← readTable id "Map"
  for (key, vs) in grouped do
    t := t.set key (.obj (← arrayOf vs.reverse))
  putSlot id (.collection "Map" t)
  return result

/-- GetSetRecord captures all three properties once, in order. An absent
finite size here represents positive infinity. -/
private structure SetRecord where
  object : Val
  size : Option Nat
  has : Val
  keys : Val

private def getSetRecord (other : Val) : Eval SetRecord := do
  let id ← requireObject other
  let n ← toNumber (← getName id "size")
  if n.isNaN then fault .typeError
  if n == .negInf || n.truncInt < 0 then fault .rangeError
  let size := if n == .posInf then none else some n.truncInt.toNat
  let has ← getName id "has"
  discard <| requireCallable has
  let keys ← getName id "keys"
  discard <| requireCallable keys
  return { object := other, size, has, keys }

private def SetRecord.contains (r : SetRecord) (k : Val) : Eval Bool := do
  return (← call r.has r.object [k]).truthy

private def SetRecord.iterator (r : SetRecord) : Eval Iterator :=
  iteratorFrom r.object r.keys

private def SetRecord.atLeast (r : SetRecord) (n : Nat) : Bool :=
  r.size.all (n ≤ ·)

private def SetRecord.atMost (r : SetRecord) (n : Nat) : Bool :=
  r.size.any (· ≤ n)

/-- Difference examines a snapshot on both paths. In particular, additions
to the receiver during a call to other.has must never extend this walk. -/
private def difference (snapshot : Table) (other : SetRecord) : Eval Table := do
  if other.atLeast snapshot.size then
    let mut result := snapshot
    for (key, _) in snapshot.entries do
      if ← other.contains key then result := result.delete key
    return result
  let it ← other.iterator
  it.fold snapshot fun t k _ => pure (t.delete k)

/-- Both operands can supply duplicate keys. In the first branch other.has
can delete and reinsert an element of the receiver. -/
private def intersection (id : Nat) (size : Nat) (other : SetRecord) : Eval Table := do
  if other.atLeast size then
    return ← foldLive id "Set" Table.empty fun t key _ => do
      if ← other.contains key then return .yield (t.add key)
      return .yield t
  let it ← other.iterator
  it.fold Table.empty fun t key _ => do
    if (← readTable id "Set").has key then return t.add key
    return t

/-- Union and symmetric difference copy the receiver after acquiring
the iterator, including the lookup of its next method. Symmetric difference
still tests the live receiver after each step, even on a repeated key. -/
private def unionOrSymmetric (id : Nat) (other : SetRecord) (symmetric : Bool) : Eval Table := do
  let it ← other.iterator
  let snapshot ← readTable id "Set"
  it.fold snapshot fun t key _ => do
    if symmetric then
      if (← readTable id "Set").has key then return t.delete key
    return t.add key

private def testReceiver (id : Nat) (other : SetRecord) (expected : Bool) : Eval Bool :=
  foldLive id "Set" true fun _ key _ => do
    if (← other.contains key) != expected then return .done false
    return .yield true

/-- False is a normal early exit. An error from the iterator's return
method must escape, without a second attempt at closing. -/
private def testKeys (id : Nat) (other : SetRecord) (expected : Bool) : Eval Bool := do
  let it ← other.iterator
  for _ in steps 9007199254740991 do
    let some key ← it.step | return true
    if (← readTable id "Set").has key != expected then
      it.close
      return false
  block "set-like iterator exceeds model limit"

private def setResult (t : Table) : Eval Val := do
  return .obj (← make "Set" (some (.collection "Set" t)))

private def setOperation (method : String) (id : Nat) (operand : Val) : Eval Val := do
  let other ← getSetRecord operand
  -- The size, has and keys getters can all change the receiver.
  let current ← readTable id "Set"
  match method with
  | "difference" => setResult (← difference current other)
  | "intersection" => setResult (← intersection id current.size other)
  | "union" => setResult (← unionOrSymmetric id other false)
  | "symmetricDifference" => setResult (← unionOrSymmetric id other true)
  | "isSubsetOf" =>
    if !other.atLeast current.size then return .bool false
    return .bool (← testReceiver id other true)
  | "isSupersetOf" =>
    if !other.atMost current.size then return .bool false
    return .bool (← testKeys id other true)
  | "isDisjointFrom" =>
    if other.atLeast current.size then return .bool (← testReceiver id other false)
    return .bool (← testKeys id other false)
  | _ => block ("unknown Set operation " ++ method)

/-- Presence is distinct from storing undefined. A computed default can
clear the map, insert the requested key or otherwise change iteration
order, so its return value is stored in the latest table. -/
private def insert (id : Nat) (brand : String) (t : Table) (key value : Val) : Eval Val := do
  putSlot id (.collection brand (t.set key value))
  return value

private def getOrInsert (id : Nat) (brand : String) (t : Table) (key value : Val) :
    Eval Val := do
  if let some present := t.get? key then return present
  insert id brand t key value

private def method (brand name : String) (receiver : Val) (args : List Val) : Eval Val := do
  let id ← requireObject receiver
  let t ← readTable id brand
  let key := arg args
  let weak := brand == "WeakMap" || brand == "WeakSet"
  let pairs := brand == "Map" || brand == "WeakMap"
  let allowed := !weak || weakKey (← world) key
  match name with
  | "has" => return .bool (allowed && t.has key)
  | "delete" =>
    if !allowed || !t.has key then return .bool false
    putSlot id (.collection brand (t.delete key))
    return .bool true
  | "get" =>
    if !pairs then block "unexpected get on a Set"
    if !allowed then return .undefined
    return t.get key
  | "getOrInsert" =>
    if !pairs then block "unexpected insertion on a Set"
    ensure allowed
    getOrInsert id brand t key (arg args 1)
  | "getOrInsertComputed" =>
    if !pairs then block "unexpected insertion on a Set"
    ensure allowed
    let value := arg args 1
    discard <| requireCallable value
    if let some present := t.get? key then return present
    let computed ← call value .undefined [Table.canonical key]
    insert id brand (← readTable id brand) key computed
  | "set" | "add" =>
    if (name == "set") != pairs then block "invalid collection adder"
    ensure allowed
    let next := if pairs then t.set key (arg args 1) else t.add key
    putSlot id (.collection brand next)
    return receiver
  | _ =>
    if weak then block ("unknown " ++ brand ++ " method " ++ name)
    match name with
    | "clear" =>
      putSlot id (.collection brand t.clear)
      return .undefined
    | "get size" => return .nat t.size
    | "forEach" => forEach id brand key (arg args 1)
    | "entries" => newIterator id brand .entries
    | "keys" => newIterator id brand (if pairs then .keys else .values)
    | "values" => newIterator id brand .values
    | "@@iterator" => newIterator id brand (if pairs then .entries else .values)
    | "union" | "intersection" | "difference" | "symmetricDifference"
    | "isSubsetOf" | "isSupersetOf" | "isDisjointFrom" =>
      if pairs then block ("unexpected Map operation " ++ name)
      setOperation name id key
    | _ => block ("unknown " ++ brand ++ " method " ++ name)

-- Literal intrinsic paths reduce in the kernel.
private def suffixOf (owner path : String) : Option String :=
  if owner.toList.isPrefixOf path.toList then some (path.drop owner.length) else none

def run : Native := fun name receiver args newTarget =>
  match name with
  | "Map" | "Set" | "WeakMap" | "WeakSet" => constructCollection name newTarget (arg args)
  | _ =>
    if newTarget.isSome then fault .typeError
    else match name with
    | "Map.get @@species" | "Set.get @@species" => pure receiver
    | "Map.groupBy" => groupBy (arg args) (arg args 1)
    | "MapIterator.prototype.next" => iteratorNext "Map" receiver
    | "SetIterator.prototype.next" => iteratorNext "Set" receiver
    | _ =>
      if let some key := suffixOf "Map.prototype." name then method "Map" key receiver args
      else if let some key := suffixOf "Set.prototype." name then method "Set" key receiver args
      else if let some key := suffixOf "WeakMap.prototype." name then
        method "WeakMap" key receiver args
      else if let some key := suffixOf "WeakSet.prototype." name then
        method "WeakSet" key receiver args
      else block ("unknown collection intrinsic " ++ name)

theorem weakKey_symbol {w : World} {i : Nat} {s : SymbolInfo}
    (h : w.symbols[i]? = some s) : weakKey w (.sym i) = !s.registered := by
  simp [weakKey, h]

private theorem readTable_ok {c : Context} {id : Nat} {t : Table} {brand : String}
    (h : c.world.slot id = some (.collection brand t)) :
    readTable id brand c = .ok t c := by
  unfold readTable
  change Progress.bind _ (.ok (c.world.slot id) c) = _
  rw [h]
  simp only [Progress.bind, beq_self_eq_true]
  rfl

theorem map_get {c : Context} {id : Nat} {t : Table}
    (h : c.world.slot id = some (.collection "Map" t)) (key : Val) :
    run "Map.prototype.get" (.obj id) [key] none c = .ok (t.get key) c := by
  change Progress.bind _ (readTable id "Map" c) = _
  rw [readTable_ok h]
  rfl

theorem map_set {c : Context} {id : Nat} {t : Table}
    (h : c.world.slot id = some (.collection "Map" t)) (k v : Val) :
    run "Map.prototype.set" (.obj id) [k, v] none c =
      .ok (.obj id) { c with world := c.world.update id (.collection "Map" (t.set k v)) } := by
  change Progress.bind _ (readTable id "Map" c) = _
  rw [readTable_ok h]
  rfl

theorem map_hit {c : Context} {id : Nat} {t : Table} {key value : Val}
    (h : c.world.slot id = some (.collection "Map" t))
    (present : t.get? key = some value) (fallback : Val) :
    run "Map.prototype.getOrInsert" (.obj id) [key, fallback] none c = .ok value c := by
  change Progress.bind _ (readTable id "Map" c) = _
  rw [readTable_ok h]
  change getOrInsert id "Map" t key fallback c = _
  simp [getOrInsert, present, pure]

theorem map_miss {c : Context} {id : Nat} {t : Table} {key : Val}
    (h : c.world.slot id = some (.collection "Map" t))
    (missing : t.get? key = none) (fallback : Val) :
    run "Map.prototype.getOrInsert" (.obj id) [key, fallback] none c =
      .ok fallback { c with world := c.world.update id (.collection "Map" (t.set key fallback)) } := by
  change Progress.bind _ (readTable id "Map" c) = _
  rw [readTable_ok h]
  change getOrInsert id "Map" t key fallback c = _
  simp only [getOrInsert, missing]
  rfl

theorem set_add {c : Context} {id : Nat} {t : Table}
    (h : c.world.slot id = some (.collection "Set" t)) (k : Val) :
    run "Set.prototype.add" (.obj id) [k] none c =
      .ok (.obj id) { c with world := c.world.update id (.collection "Set" (t.add k)) } := by
  change Progress.bind _ (readTable id "Set" c) = _
  rw [readTable_ok h]
  rfl

theorem weakMap_rejects {c : Context} {id : Nat} {t : Table} {k : Val}
    (h : c.world.slot id = some (.collection "WeakMap" t)) (bad : weakKey c.world k = false)
    (v : Val) :
    run "WeakMap.prototype.set" (.obj id) [k, v] none c = .error (.fault .typeError) c := by
  change Progress.bind _ (readTable id "WeakMap" c) = _
  rw [readTable_ok h]
  change Progress.bind _ (ensure (weakKey c.world k) c) = _
  rw [bad]
  rfl

theorem weakSet_rejects {c : Context} {id : Nat} {t : Table} {k : Val}
    (h : c.world.slot id = some (.collection "WeakSet" t)) (bad : weakKey c.world k = false) :
    run "WeakSet.prototype.add" (.obj id) [k] none c = .error (.fault .typeError) c := by
  change Progress.bind _ (readTable id "WeakSet" c) = _
  rw [readTable_ok h]
  change Progress.bind _ (ensure (weakKey c.world k) c) = _
  rw [bad]
  rfl

private theorem bind_ok {α β : Type} {m : Eval α} {c c' : Context} {v : α}
    (h : m c = .ok v c') (f : α → Eval β) : (m >>= f) c = f v c' := by
  change Progress.bind f (m c) = _
  rw [h]
  rfl

/-- A chained set/get uses SameValueZero for the query and keeps every
other key's value, with the updated heap visible to the caller. -/
theorem map_get_after_set {c : Context} {id : Nat} {t : Table}
    (h : c.world.slot id = some (.collection "Map" t)) (k v query : Val) :
    (run "Map.prototype.set" (.obj id) [k, v] none >>= fun r =>
      run "Map.prototype.get" r [query] none) c =
      .ok (if query.sameValueZero k then v else t.get query)
        { c with world := c.world.update id (.collection "Map" (t.set k v)) } := by
  let next := Slot.collection "Map" (t.set k v)
  have updated := World.update_here h next
  rw [bind_ok (map_set h k v)]
  rw [map_get (c := { c with world := c.world.update id next }) updated]
  rw [Table.get_set]

theorem setIterator_next {c : Context} {id target i j : Nat} {t : Table} {k v : Val}
    (iter : c.world.slot id = some (.collectionIterator target .values (some i)))
    (live : c.world.slot target = some (.collection "Set" t))
    (step : t.next? i = some (j, k, v)) :
    run "SetIterator.prototype.next" (.obj id) [] none c =
      iteratorResult v false { c with
        world := c.world.update id (.collectionIterator target .values (some j)) } := by
  change iteratorNext "Set" (.obj id) c = _
  have hi : getSlot id c = .ok (some (.collectionIterator target .values (some i))) c := by
    change Progress.ok (c.world.slot id) c = _
    rw [iter]
  unfold iteratorNext
  rw [bind_ok (show requireObject (.obj id) c = .ok id c from rfl)]
  simp only [bind_ok hi, bind_ok (readTable_ok live), Table.step, Option.bind, step]
  rfl

/- Regression checks for snapshot timing. Three independent tables model
the effects of acquiring a keys iterator, getting next and invoking next. -/
namespace Snapshot

private inductive Replies : Progress Val → List (Request × Reply × Context) → Progress Val → Prop
  | done {p} : Replies p [] p
  | step {q c k r c' rest p} : Replies (k (.ok r) c') rest p →
      Replies (.suspend q c k) ((q, r, c') :: rest) p

private def sample (t : Table) : Context := {
  program := { code := #[], exports := [] }
  world := {
    slots := HeapArray.ofArray #[some (.collection "Set" t), none, some (.function (.native "has")),
      some (.function (.native "keys")), none, some (.function (.native "next")), none, none, none]
    store.objects := HeapArray.ofArray #[{}, {}, {}, {}, {}, {}, {}, {}, {}] } }

private def expected (t : Table) (ctx : Context) : Progress Val :=
  let (w, id) := ctx.world.alloc {} (some (.collection "Set" t))
  .ok (.obj id) { ctx with world := w }

private def setRecord (t : Table) : List (Request × Reply × Context) :=
  [(.get 1 (.name "size") (.obj 1), .value (.prim (.number .posInf)), sample t),
   (.get 1 (.name "has") (.obj 1), .value (.obj 2), sample t),
   (.get 1 (.name "keys") (.obj 1), .value (.obj 3), sample t)]

private theorem union_acquires_before_copy (before during after : Table) :
    Replies (run "Set.prototype.union" (.obj 0) [.obj 1] none (sample before))
      (setRecord before ++ [
        (.call (.obj 3) (.obj 1) [] none, .value (.obj 4), sample before),
        (.get 4 (.name "next") (.obj 4), .value (.obj 5), sample during),
        (.call (.obj 5) (.obj 4) [] none, .value (.obj 6), sample after),
        (.get 6 (.name "done") (.obj 6), .value (.bool true), sample after)])
      (expected during (sample after)) := by
  iterate 7 apply Replies.step
  exact .done

private def beforeSet := Table.ofKeys [.obj 7, .obj 8]

private theorem difference_snapshot (mutated : Table) :
    Replies (run "Set.prototype.difference" (.obj 0) [.obj 1] none (sample beforeSet))
      (setRecord beforeSet ++ [
        (.call (.obj 2) (.obj 1) [.obj 7] none, .value (.bool true), sample mutated),
        (.call (.obj 2) (.obj 1) [.obj 8] none, .value (.bool false), sample mutated)])
      (expected (beforeSet.delete (.obj 7)) (sample mutated)) := by
  iterate 5 apply Replies.step
  exact .done

end Snapshot

end Leaner.Source.Heap.Maps
