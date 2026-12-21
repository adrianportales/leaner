import Leaner.Source.Heap.Iterator

/-!
ECMA-262 2025 §§6.2.6, 7.3, 20.1 and 28.1. Property operations go through
internal method requests, even for integrity checks and descriptor conversion.
A suspended action resumes in the state left by the getter, trap or callback.
Only key lists are snapshots. Each descriptor is fetched at its point of use.
-/
namespace Leaner.Source.Heap.Objects

def statics : List (String × Nat) :=
  [("assign", 2), ("getOwnPropertyDescriptor", 2), ("getOwnPropertyDescriptors", 1),
   ("getOwnPropertyNames", 1), ("getOwnPropertySymbols", 1), ("hasOwn", 2), ("is", 2),
   ("preventExtensions", 1), ("seal", 1), ("create", 2), ("defineProperties", 2),
   ("defineProperty", 3), ("freeze", 1), ("getPrototypeOf", 1), ("setPrototypeOf", 2),
   ("isExtensible", 1), ("isFrozen", 1), ("isSealed", 1), ("keys", 1), ("entries", 1),
   ("fromEntries", 1), ("values", 1), ("groupBy", 2)]

/-- The realm installs constructor and the __proto__ accessor separately. -/
def methods : List (String × Nat) :=
  [("__defineGetter__", 2), ("__defineSetter__", 2), ("hasOwnProperty", 1),
   ("__lookupGetter__", 1), ("__lookupSetter__", 1), ("isPrototypeOf", 1),
   ("propertyIsEnumerable", 1), ("toString", 0), ("valueOf", 0), ("toLocaleString", 0)]

def reflectMethods : List (String × Nat) :=
  [("defineProperty", 3), ("deleteProperty", 2), ("apply", 3), ("construct", 2),
   ("get", 2), ("getOwnPropertyDescriptor", 2), ("getPrototypeOf", 1), ("has", 2),
   ("isExtensible", 1), ("ownKeys", 1), ("preventExtensions", 1), ("set", 3),
   ("setPrototypeOf", 2)]

private def field (id : Nat) (name : String) : Eval (Option Val) := do
  let key := Key.name name
  if ← hasKey id key then return some (← getKey id key)
  return none

private def accessorField (id : Nat) (name : String) : Eval (Option (Option Nat)) := do
  let some v ← field id name | return none
  if v == .undefined then return some none
  return some (some (← requireCallable v))

/-- ToPropertyDescriptor includes inherited fields. Each accessor must be
validated before examining the next field. The mixed-kind check comes last. -/
def toDescriptor (v : Val) : Eval Descriptor := do
  let id ← requireObject v
  let enumerable := (← field id "enumerable").map Val.truthy
  let configurable := (← field id "configurable").map Val.truthy
  let value ← field id "value"
  let writable := (← field id "writable").map Val.truthy
  let getter ← accessorField id "get"
  let setter ← accessorField id "set"
  let desc : Descriptor := { value, writable, getter, setter, enumerable, configurable }
  ensure desc.valid
  return desc

private def accessorValue (fn : Option Nat) : Val := (fn.map Val.obj).getD .undefined

/-- FromPropertyDescriptor for a present record. Proxy traps can observe
both omitted fields and explicitly undefined getters and setters. -/
def fromDescriptor (d : Descriptor) : Eval Val := do
  let id ← make
  if let some v := d.value then createData id (.name "value") v
  if let some w := d.writable then createData id (.name "writable") (.bool w)
  if let some g := d.getter then createData id (.name "get") (accessorValue g)
  if let some s := d.setter then createData id (.name "set") (accessorValue s)
  if let some e := d.enumerable then createData id (.name "enumerable") (.bool e)
  if let some c := d.configurable then createData id (.name "configurable") (.bool c)
  return .obj id

private def getDescriptor (id : Nat) (key : Val) : Eval Val := do
  let some p ← own id (← toKey key) | return .undefined
  fromDescriptor p.descriptor

private def descriptors (v : Val) : Eval Val := do
  let id ← toObject v
  let names ← keys id
  let result ← make
  for key in names do
    if let some p ← own id key then
      createData result key (← fromDescriptor p.descriptor)
  return .obj result

private def defineProperty (id : Nat) (key attributes : Val) : Eval Bool := do
  let k ← toKey key
  let desc ← toDescriptor attributes
  define id k desc

/-- Collect and validate every descriptor before starting any definition.
A refusal in the second phase leaves earlier definitions in place. -/
private def defineProperties (target : Nat) (properties : Val) : Eval Val := do
  let id ← toObject properties
  let mut pending := []
  for k in ← keys id do
    if (← own id k).any Property.enumerable then
      let desc ← toDescriptor (← getKey id k)
      pending := (k, desc) :: pending
  for (k, desc) in pending.reverse do
    ensure (← define target k desc)
  return .obj target

private def copyEnumerable (source : Val) (excluded : List Key)
    (write : Key → Val → Eval Unit) : Eval Unit := do
  if source.nullish then return
  let id ← toObject source
  for k in ← keys id do
    if excluded.contains k then continue
    if (← own id k).any Property.enumerable then
      write k (← getKey id k)

/-- CopyDataProperties for rest and spread. Excluded names skip even
the descriptor query. CreateDataProperty bypasses inherited setters. -/
def copyData (target : Nat) (source : Val) (excluded : List Key) : Eval Unit :=
  copyEnumerable source excluded (createData target)

private def assign (target : Val) (sources : List Val) : Eval Val := do
  let id ← toObject target
  for source in sources do
    copyEnumerable source [] (fun k v => setKey id k v)
  return .obj id

private def ownKeys (id : Nat) (keep : Key → Bool := fun _ => true) : Eval Val := do
  return .obj (← arrayOf (((← keys id).filter keep).map Key.value))

private def enumerableProperties (v : Val) (kind : IterKind) : Eval Val := do
  let id ← toObject v
  let mut xs := []
  for k in ← keys id do
    if let .sym _ := k then continue
    if (← own id k).any Property.enumerable then
      let item ← match kind with
        | .keys => pure k.value
        | .values => getKey id k
        | .entries => do
          let value ← getKey id k
          pure (.obj (← arrayOf [k.value, value]))
      xs := item :: xs
  return .obj (← arrayOf xs.reverse)

private def setIntegrity (v : Val) (frozen : Bool) : Eval Val := do
  let .obj id := v | return v
  ensure (← askBool (.preventExtensions id))
  for k in ← keys id do
    let mut desc : Descriptor := { configurable := some false }
    if frozen then
      let some p ← own id k | continue
      if let .data .. := p then desc := { desc with writable := some false }
    ensure (← define id k desc)
  return v

private def testIntegrity (v : Val) (frozen : Bool) : Eval Val := do
  let .obj id := v | return .bool true
  if ← askBool (.extensible id) then return .bool false
  for k in ← keys id do
    if let some p ← own id k then
      if p.configurable || (frozen && p.writable) then return .bool false
  return .bool true

-- AddEntriesFromIterable only closes on consumer errors. Errors raised
-- by IteratorStepValue propagate directly (§24.1.1.2).
private def fromEntries (items : Val) : Eval Val := do
  ensure (!items.nullish)
  let result ← make
  let it ← iterator items
  it.fold () fun _ entry _ => do
    let id ← requireObject entry
    let first ← getKey id (.index 0)
    let second ← getKey id (.index 1)
    createData result (← toKey first) second
  return .obj result

/-- First encounter determines group order. Values accumulate in reverse. -/
private def addToGroup (key : Key) (v : Val) :
    List (Key × List Val) → List (Key × List Val)
  | [] => [(key, [v])]
  | (k, vs) :: rest =>
    if k == key then (k, v :: vs) :: rest else (k, vs) :: addToGroup key v rest

private def groups (items callback : Val) : Eval (List (Key × List Val)) := do
  ensure (!items.nullish)
  discard <| requireCallable callback
  let it ← iterator items
  let mut acc := []
  for i in steps 9007199254740991 do
    let some v ← it.step | return acc
    try
      let key ← toKey (← call callback .undefined [v, .nat i])
      acc := addToGroup key v acc
    catch e => it.closeAbrupt e
  it.closeAbrupt (.fault .typeError)

private def groupBy (items callback : Val) : Eval Val := do
  let grouped ← groups items callback
  let result ← alloc { proto := none }
  for (k, vs) in grouped do
    createData result k (.obj (← arrayOf vs.reverse))
  return .obj result

private def objectConstructor (value : Val) (newTarget : Option Val) : Eval Val := do
  if let some ctor := newTarget then
    if ctor != .obj (← getIntrinsic "Object") then return .obj (← makeFrom ctor "Object")
  if value.nullish then return .obj (← make)
  return .obj (← toObject value)

private def objectStatic (name : String) (args : List Val) : Eval Val := do
  let target := arg args
  let second := arg args 1
  match name with
  | "assign" => assign target args.tail
  | "create" =>
    let id ← alloc { proto := ← requireProto target }
    if second == .undefined then return .obj id
    defineProperties id second
  | "defineProperties" => defineProperties (← requireObject target) second
  | "defineProperty" =>
    let id ← requireObject target
    ensure (← defineProperty id second (arg args 2))
    return target
  | "entries" => enumerableProperties target .entries
  | "freeze" => setIntegrity target true
  | "fromEntries" => fromEntries target
  | "getOwnPropertyDescriptor" => getDescriptor (← toObject target) second
  | "getOwnPropertyDescriptors" => descriptors target
  | "getOwnPropertyNames" => ownKeys (← toObject target) (fun k => !k.value.isSymbol)
  | "getOwnPropertySymbols" => ownKeys (← toObject target) (fun k => k.value.isSymbol)
  | "getPrototypeOf" => return protoValue (← prototype (← toObject target))
  | "groupBy" => groupBy target second
  | "hasOwn" =>
    let id ← toObject target
    return .bool (← own id (← toKey second)).isSome
  | "is" => return .bool (target.sameValue second)
  | "isExtensible" =>
    let .obj id := target | return .bool false
    return .bool (← askBool (.extensible id))
  | "isFrozen" => testIntegrity target true
  | "isSealed" => testIntegrity target false
  | "keys" => enumerableProperties target .keys
  | "preventExtensions" =>
    if let .obj id := target then ensure (← askBool (.preventExtensions id))
    return target
  | "seal" => setIntegrity target false
  | "setPrototypeOf" =>
    ensure (!target.nullish)
    let proto ← requireProto second
    if let .obj id := target then ensure (← askBool (.setPrototype id proto))
    return target
  | "values" => enumerableProperties target .values
  | _ => block ("unknown Object method " ++ name)

/-- A proxy may return a different prototype at each invocation. A visited
set or a bound from the initial heap size would prematurely end such a walk.
Exceeding the model's traversal guard blocks the execution. -/
private def walkPrototypes (start : Nat) (check : Nat → Eval (Option Val))
    (absent : Val) : Eval Val := do
  let mut current := start
  for _ in steps 9007199254740991 do
    if let some v ← check current then return v
    let some next ← prototype current | return absent
    current := next
  block "prototype traversal exceeds model limit"

private def isPrototypeOf (receiver target : Val) : Eval Val := do
  let .obj id := target | return .bool false
  let expected ← toObject receiver
  let some first ← prototype id | return .bool false
  walkPrototypes first (fun p => pure (if p == expected then some (.bool true) else none))
    (.bool false)

private def lookupAccessor (receiver key : Val) (getter : Bool) : Eval Val := do
  let id ← toObject receiver
  let k ← toKey key
  walkPrototypes id (fun current => do
    match ← own current k with
    | none => return none
    | some (.data ..) => return some .undefined
    | some (.accessor g s ..) => return some (accessorValue (if getter then g else s)))
    .undefined

private def defineAccessor (receiver key fn : Val) (getter : Bool) : Eval Val := do
  let id ← toObject receiver
  let method ← requireCallable fn
  let base : Descriptor := { enumerable := some true, configurable := some true }
  let desc := if getter then { base with getter := some (some method) }
              else { base with setter := some (some method) }
  ensure (← define id (← toKey key) desc)
  return .undefined

private def builtinTag (id : Nat) : Eval String := do
  if ← isArray (.obj id) then return "Array"
  let slot ← getSlot id
  if let some .arguments := slot then return "Arguments"
  if let some (.mappedArguments _) := slot then return "Arguments"
  if ← callable (.obj id) then return "Function"
  match slot with
  | some (.error _) => return "Error"
  | some (.box (.prim (.bool _))) => return "Boolean"
  | some (.box (.prim (.number _))) => return "Number"
  | some (.box (.prim (.string _))) => return "String"
  | some (.date _) => return "Date"
  | some (.regexp _) => return "RegExp"
  | _ => return "Object"

private def objectToString (receiver : Val) : Eval Val := do
  if receiver == .undefined then return .str "[object Undefined]"
  if receiver == .null then return .str "[object Null]"
  let id ← toObject receiver
  let fallback ← builtinTag id
  let tag := match ← getKey id (← wellKnown "toStringTag") with
    | .prim (.string units) => units
    | _ => utf16 fallback
  return .string (utf16 "[object " ++ tag ++ utf16 "]")

private def objectPrototype (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  let first := arg args
  match name with
  | "hasOwnProperty" | "propertyIsEnumerable" =>
    -- Both methods coerce the key before checking for a nullish receiver.
    let key ← toKey first
    let p ← own (← toObject receiver) key
    return .bool (if name == "hasOwnProperty" then p.isSome else p.any Property.enumerable)
  | "isPrototypeOf" => isPrototypeOf receiver first
  | "toLocaleString" => call (← readKey receiver (.name "toString")) receiver
  | "toString" => objectToString receiver
  | "valueOf" => return .obj (← toObject receiver)
  | "get __proto__" => return protoValue (← prototype (← toObject receiver))
  | "set __proto__" =>
    ensure (!receiver.nullish)
    if !first.isObject && first != .null then return .undefined
    if let .obj id := receiver then
      ensure (← askBool (.setPrototype id (← requireProto first)))
    return .undefined
  | "__defineGetter__" => defineAccessor receiver first (arg args 1) true
  | "__defineSetter__" => defineAccessor receiver first (arg args 1) false
  | "__lookupGetter__" => lookupAccessor receiver first true
  | "__lookupSetter__" => lookupAccessor receiver first false
  | _ => block ("unknown Object.prototype method " ++ name)

private def reflect (name : String) (args : List Val) : Eval Val := do
  let target := arg args
  let id ← requireObject target
  let second := arg args 1
  match name with
  | "apply" =>
    discard <| requireCallable target
    call target second (← listLike (arg args 2))
  | "construct" =>
    ensure (← isConstructor target)
    if let some newTarget := args[2]? then ensure (← isConstructor newTarget)
    construct target (← listLike second) args[2]?
  | "defineProperty" => return .bool (← defineProperty id second (arg args 2))
  | "deleteProperty" => return .bool (← askBool (.delete id (← toKey second)))
  | "get" => getKey id (← toKey second) args[2]?
  | "getOwnPropertyDescriptor" => getDescriptor id second
  | "getPrototypeOf" => return protoValue (← prototype id)
  | "has" => return .bool (← hasKey id (← toKey second))
  | "isExtensible" => return .bool (← askBool (.extensible id))
  | "ownKeys" => ownKeys id
  | "preventExtensions" => return .bool (← askBool (.preventExtensions id))
  | "set" =>
    let key ← toKey second
    return .bool (← askBool (.set id key (arg args 2) (args[3]?.getD target)))
  | "setPrototypeOf" => return .bool (← askBool (.setPrototype id (← requireProto second)))
  | _ => block ("unknown Reflect method " ++ name)

-- List.isPrefixOf reduces in the kernel when the intrinsic name is literal.
private def unqualify (owner name : String) : Option String :=
  if owner.toList.isPrefixOf name.toList then some (name.drop owner.length) else none

/-- Dispatch by the intrinsic name recorded on a native function. -/
def run (name : String) (receiver : Val) (args : List Val) (newTarget : Option Val) : Eval Val :=
  if name == "Object" then objectConstructor (arg args) newTarget
  else if newTarget.isSome then fault .typeError
  else if let some method := unqualify "Object.prototype." name then
    objectPrototype method receiver args
  else if let some method := unqualify "Object." name then objectStatic method args
  else if let some method := unqualify "Reflect." name then reflect method args
  else block ("unknown object builtin " ++ name)

/-- Postcondition on all successful results, quantifying over every reply
and resumed state. No assumptions about the implementation of traps. -/
def onSuccess {α : Type} (post : α → Prop) : Progress α → Prop
  | .ok v _ => post v
  | .error _ _ => True
  | .suspend _ _ k => ∀ r c, onSuccess post (k r c)

private theorem onSuccess_bind {α β : Type} {x : Eval α} {f : α → Eval β} {post : β → Prop}
    (c : Context) (h : ∀ a ctx, onSuccess post (f a ctx)) : onSuccess post ((x >>= f) c) := by
  change onSuccess post ((x c).bind f)
  induction x c with
  | ok a ctx => exact h a ctx
  | error e ctx => trivial
  | suspend q ctx k ih => exact ih

theorem toDescriptor_valid (v : Val) (c : Context) :
    onSuccess (fun d => d.valid = true) (toDescriptor v c) := by
  unfold toDescriptor
  iterate 7 (apply onSuccess_bind; intro _ _)
  unfold ensure
  split
  · assumption
  · trivial

theorem object_is (receiver a b : Val) (rest : List Val) (c : Context) :
    run "Object.is" receiver (a :: b :: rest) none c = .ok (.bool (a.sameValue b)) c := rfl

theorem copyData_nullish {source : Val} (h : source.nullish = true)
    (target : Nat) (ks : List Key) (c : Context) :
    copyData target source ks c = .ok () c := by
  unfold copyData copyEnumerable
  rw [if_pos h]
  rfl

theorem reflect_get (receiver : Val) (id : Nat) (k : Key) (rest : List Val) :
    run "Reflect.get" receiver (.obj id :: k.value :: rest) none =
      getKey id k rest.head? := by
  cases k <;> cases rest <;> rfl

theorem reflect_set (receiver : Val) (id : Nat) (k : Key) (v : Val) (rest : List Val) :
    run "Reflect.set" receiver (.obj id :: k.value :: v :: rest) none =
      (do return .bool (← askBool (.set id k v (rest.head?.getD (.obj id))))) := by
  cases k <;> cases rest <;> rfl

/-- A prefix of a successful exchange with internal methods. Replies may
supply updated contexts, allowing intervening mutation of the object. -/
inductive Sends {α : Type} : Progress α → List (Request × Reply × Context) → Request → Prop
  | now {q c k} : Sends (.suspend q c k) [] q
  | next {req c k r c' qs q} : Sends (k (.ok r) c') qs q →
      Sends (.suspend req c k) ((req, r, c') :: qs) q

/-- Assign invokes [[Set]] with the target as receiver. -/
theorem assign_set (receiver : Val) (target source : Nat) (k : Key) (rest : List Key)
    (v : Val) (p : Property) (h : p.enumerable = true) (c c₁ c₂ c₃ : Context) :
    Sends (run "Object.assign" receiver [.obj target, .obj source] none c)
      [(.keys source, .keys (k :: rest), c₁), (.own source k, .own (some p), c₂),
       (.get source k (.obj source), .value v, c₃)]
      (.set target k v (.obj target)) := by
  cases p <;> simp only [Property.enumerable] at h <;> subst_vars
  all_goals exact .next (.next (.next .now))

/-- Spread creates an own data property even when a setter is inherited. -/
theorem copyData_define (target source : Nat) (k : Key) (rest : List Key)
    (v : Val) (p : Property) (h : p.enumerable = true) (c c₁ c₂ c₃ : Context) :
    Sends (copyData target (.obj source) [] c)
      [(.keys source, .keys (k :: rest), c₁), (.own source k, .own (some p), c₂),
       (.get source k (.obj source), .value v, c₃)]
      (.define target k (.data v)) := by
  cases p <;> simp only [Property.enumerable] at h <;> subst_vars
  all_goals exact .next (.next (.next .now))

theorem entries_next (receiver : Val) (id : Nat) (first second : Units) (rest : List Key)
    (v : Val) (p : Property) (h : p.enumerable = true) (c c₁ c₂ c₃ : Context) :
    Sends (run "Object.entries" receiver [.obj id] none c)
      [(.keys id, .keys (.str first :: .str second :: rest), c₁),
       (.own id (.str first), .own (some p), c₂),
       (.get id (.str first) (.obj id), .value v, c₃)]
      (.own id (.str second)) := by
  cases p <;> simp only [Property.enumerable] at h <;> subst_vars
  all_goals exact .next (.next (.next .now))

theorem seal_first (receiver : Val) (id : Nat) (k : Key) (rest : List Key)
    (c c₁ c₂ : Context) :
    Sends (run "Object.seal" receiver [.obj id] none c)
      [(.preventExtensions id, .value (.bool true), c₁), (.keys id, .keys (k :: rest), c₂)]
      (.define id k { configurable := some false }) := .next (.next .now)

theorem freeze_first (receiver : Val) (id : Nat) (k : Key) (rest : List Key)
    (p : Property) (c c₁ c₂ c₃ : Context) :
    Sends (run "Object.freeze" receiver [.obj id] none c)
      [(.preventExtensions id, .value (.bool true), c₁), (.keys id, .keys (k :: rest), c₂),
       (.own id k, .own (some p), c₃)]
      (.define id k { configurable := some false,
                      writable := if p.descriptor.isData then some false else none }) := by
  cases p <;> exact .next (.next (.next .now))

/-- Even with all fields absent, the first descriptor remains pending
while the second property is queried. -/
theorem defineProperties_pending (receiver : Val) (id props entry : Nat) (k l : Key)
    (rest : List Key) (p : Property) (h : p.enumerable = true)
    (c c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ : Context) :
    Sends (run "Object.defineProperties" receiver [.obj id, .obj props] none c)
      [(.keys props, .keys (k :: l :: rest), c₁), (.own props k, .own (some p), c₂),
       (.get props k (.obj props), .value (.obj entry), c₃),
       (.has entry (.name "enumerable"), .value (.bool false), c₄),
       (.has entry (.name "configurable"), .value (.bool false), c₅),
       (.has entry (.name "value"), .value (.bool false), c₆),
       (.has entry (.name "writable"), .value (.bool false), c₇),
       (.has entry (.name "get"), .value (.bool false), c₈),
       (.has entry (.name "set"), .value (.bool false), c₉)]
      (.own props l) := by
  cases p <;> simp only [Property.enumerable] at h <;> subst_vars
  all_goals
    iterate 9 apply Sends.next
    exact .now

end Leaner.Source.Heap.Objects
