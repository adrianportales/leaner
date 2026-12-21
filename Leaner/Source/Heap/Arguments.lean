import Leaner.Source.Heap.Action

/-!
ECMA-262 2025 §10.4.4. Each live entry of [[ParameterMap]] keeps the
binding captured by MakeArgGetter and MakeArgSetter. These functions are
internal, never exposed to JavaScript. Accesses use the current cell
store, including when an arguments object outlives its activation.

Only writable own data properties can be mapped. The ordinary property
holds the attributes and may hold an old value while mapped. A successful
transition to non-writable data must leave the latest value in that slot.
-/
namespace Leaner.Source.Heap.Arguments

/-- Visit all formals from the right. An absent actual argument still
shadows earlier occurrences of its formal parameter. -/
def parameterMap (names : List String) (count : Nat) (scope : Lexical) :
    Option (List (Key × Binding)) := do
  let mut seen := []
  let mut entries := []
  for (name, index) in names.zipIdx.reverse do
    unless seen.contains name do
      seen := name :: seen
      if index < count then
        let binding ← scope.resolve name
        entries := (Key.index index, binding) :: entries
  return entries

/-- CreateMappedArgumentsObject for a non-strict function with simple
parameters. The caller supplies every formal name in source order and
the scope with its initialized, writable parameter bindings. -/
def mapped (callee : Val) (names : List String) (args : List Val) (scope : Lexical) :
    Eval Val := do
  let some entries := parameterMap names args.length scope
    | block "missing mapped parameter binding"
  let values ← getIntrinsic "Array.prototype.values"
  let indices := args.zipIdx.map fun (v, i) => (Key.index i, Property.data v true true true)
  let id ← alloc { proto := (← world).proto "Object", properties := indices ++ [
    (.length, .data (.nat args.length) true false true),
    (← wellKnown "iterator", .data (.obj values) true false true),
    (.name "callee", .data callee true false true)] } (some (.mappedArguments entries))
  return .obj id

private def binding (id : Nat) (k : Key) : Eval (Option Binding) := do
  let some (.mappedArguments entries) ← getSlot id | return none
  return entries.lookup k

private def load (b : Binding) : Eval Val := do
  let .ok v := (← world).cells.readAt b | block "uninitialized mapped parameter"
  return v

private def write (b : Binding) (v : Val) : Eval Unit := do
  let .ok cells := (← world).cells.writeAt b v | block "invalid mapped parameter write"
  editWorld fun w => { w with cells }

private def disconnect (id : Nat) (k : Key) : Eval Unit := do
  if let some (.mappedArguments entries) ← getSlot id then
    putSlot id (.mappedArguments (entries.filter fun e => e.1 != k))

/-- Both [[GetOwnProperty]] and [[Get]] consult the same live value.
Unmapped descriptors, including accessors, use ordinary behavior. -/
def getOwn (id : Nat) (k : Key) : Eval (Option Property) := do
  let raw := (← world).store.getOwn id k
  let some (.data _ w e c) := raw | return raw
  let some b ← binding id k | return raw
  return some (.data (← load b) w e c)

/-- A different receiver (including a forwarding proxy) may implement
its own [[DefineOwnProperty]]. Only direct [[Set]] writes the parameter
before OrdinarySet runs. -/
def beforeSet (id : Nat) (k : Key) (value receiver : Val) : Eval Unit := do
  if receiver == .obj id then
    if let some b ← binding id k then write b value

/-- A rejected definition preserves the mapping. On success, update the
cell from the requested value before severing a non-writable link. -/
def defineOwn (id : Nat) (k : Key) (d : Descriptor) : Eval Bool := do
  let some b ← binding id k | return ← editStore (·.define id k d)
  let lock := d.writable == some false
  let mut applied := d
  if lock && d.value.isNone then
    applied := { d with value := some (← load b) }
  unless ← editStore (·.define id k applied) do return false
  if d.isAccessor then disconnect id k
  else
    if let some v := d.value then write b v
    if lock then disconnect id k
  return true

/-- OrdinaryDelete never calls user code. Only a successful deletion
removes the entry, and defining that key again cannot restore it. -/
def remove (id : Nat) (k : Key) : Eval Bool := do
  unless ← editStore (·.delete id k) do return false
  disconnect id k
  return true

/-- Reassignment through any lexical path that resolves to this cell
is reflected by the next property read, retaining its attributes. -/
theorem getOwn_after_write {c : Context} {id : Nat} {k : Key}
    {entries : List (Key × Binding)} {b : Binding} {old v : Val} {e a : Bool}
    {scope : Lexical} {name : String} {next : Cells}
    (slot : c.world.slot id = some (.mappedArguments entries))
    (linked : entries.lookup k = some b)
    (raw : c.world.store.getOwn id k = some (.data old true e a))
    (found : scope.resolve name = some b)
    (changed : c.world.cells.write scope name v = .ok next) :
    getOwn id k { c with world.cells := next } =
      .ok (some (.data v true e a)) { c with world.cells := next } := by
  rw [Cells.write_resolved _ found] at changed
  have read := Cells.readAt_writeAt changed
  have preserved : ({ c.world with cells := next } : World).slot id =
      some (.mappedArguments entries) := slot
  simp only [getOwn, binding, getSlot, load, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, raw, preserved, linked, read]

theorem beforeSet_other (c : Context) (id : Nat) (k : Key) (v receiver : Val)
    (other : receiver ≠ .obj id) : beforeSet id k v receiver c = .ok () c := by
  simp only [beforeSet, beq_eq_false_iff_ne.mpr other, Bool.false_eq_true, if_false]
  rfl

theorem beforeSet_direct {c : Context} {id : Nat} {k : Key}
    {entries : List (Key × Binding)} {b : Binding} {v : Val} {next : Cells}
    (slot : c.world.slot id = some (.mappedArguments entries))
    (linked : entries.lookup k = some b)
    (changed : c.world.cells.writeAt b v = .ok next) :
    beforeSet id k v (.obj id) c = .ok () { c with world.cells := next } := by
  simp only [beforeSet, binding, getSlot, write, world, Bind.bind, Pure.pure, instMonadEval,
    Progress.bind, beq_self_eq_true, if_true, slot, linked, changed]
  rfl

/-- Removing one index severs only that link. -/
theorem lookup_disconnected (entries : List (Key × Binding)) (k q : Key) :
    (entries.filter fun e => e.1 != k).lookup q =
      if q = k then none else entries.lookup q := by
  induction entries with
  | nil => simp
  | cons pair tail ih =>
    obtain ⟨key, b⟩ := pair
    by_cases h : key = k
    · subst key
      rw [List.filter_cons_of_neg (by simp), ih]
      by_cases e : q = k
      · simp only [if_pos e]
      · simp only [if_neg e, List.lookup_cons, beq_eq_false_iff_ne.mpr e]
    · rw [List.filter_cons_of_pos (by simp [h]), List.lookup_cons, ih]
      by_cases e : q = k
      · subst q
        simp only [if_true, beq_eq_false_iff_ne.mpr (Ne.symm h)]
      · simp only [if_neg e, List.lookup_cons]

/-- Setting writable to false without supplying a new value snapshots
the current cell before dropping the link. -/
theorem lock_snapshot {c : Context} {id : Nat} {k : Key}
    {entries : List (Key × Binding)} {b : Binding} {v : Val} {next : Store}
    (slot : c.world.slot id = some (.mappedArguments entries))
    (linked : entries.lookup k = some b)
    (read : c.world.cells.readAt b = .ok v)
    (accepted : c.world.store.define id k { value := some v, writable := some false } =
      (next, true)) :
    defineOwn id k { writable := some false } c =
      .ok true { c with
        world := World.update { c.world with store := next } id
          (.mappedArguments (entries.filter fun e => e.1 != k)) } := by
  have preserved : ({ c.world with store := next } : World).slot id =
      some (.mappedArguments entries) := slot
  simp only [defineOwn, binding, getSlot, load, world, Bind.bind, Pure.pure, instMonadEval,
    Progress.bind, slot, linked, read, Option.isNone, beq_self_eq_true, Bool.and_self,
    if_true, editStore, modifyGet, instMonadStateOfContextEval, accepted, disconnect,
    Descriptor.isAccessor, Option.isSome, Bool.or_self, Bool.false_eq_true, if_false,
    preserved, putSlot, editWorld, modify]

/-- §10.4.4.2 step 7.b applies the explicit value to the parameter
before disconnecting it. This includes a successful change to a sealed,
writable index. The ordinary store has already validated the request. -/
theorem lock_replacement {c : Context} {id : Nat} {k : Key}
    {entries : List (Key × Binding)} {b : Binding} {v : Val} {next : Store} {cells : Cells}
    (slot : c.world.slot id = some (.mappedArguments entries))
    (linked : entries.lookup k = some b)
    (accepted : c.world.store.define id k { value := some v, writable := some false } =
      (next, true))
    (written : c.world.cells.writeAt b v = .ok cells) :
    defineOwn id k { value := some v, writable := some false } c =
      .ok true { c with
        world := World.update { c.world with store := next, cells } id
          (.mappedArguments (entries.filter fun e => e.1 != k)) } := by
  have preserved : ({ c.world with store := next, cells } : World).slot id =
      some (.mappedArguments entries) := slot
  simp only [defineOwn, binding, getSlot, write, world, Bind.bind, Pure.pure, instMonadEval,
    Progress.bind, slot, linked, written, Option.isNone, beq_self_eq_true, Bool.and_false,
    if_true, editStore, modifyGet, instMonadStateOfContextEval, accepted, disconnect,
    Descriptor.isAccessor, Option.isSome, Bool.or_self, Bool.false_eq_true, if_false,
    preserved, putSlot, editWorld, modify]

/-- Failure cannot update a parameter or disconnect it, even if the
descriptor requests both a new value and a non-writable property. -/
theorem define_rejected {c : Context} {id : Nat} {k : Key}
    {entries : List (Key × Binding)} {b : Binding} {v : Val} {next : Store}
    (slot : c.world.slot id = some (.mappedArguments entries))
    (linked : entries.lookup k = some b) (d : Descriptor) (value : d.value = some v)
    (denied : c.world.store.define id k d = (next, false)) :
    defineOwn id k d c = .ok false { c with world.store := next } := by
  simp only [defineOwn, binding, getSlot, world, Bind.bind, Pure.pure, instMonadEval,
    Progress.bind, slot, linked, value, Option.isNone, Bool.and_false, Bool.false_eq_true,
    if_false, editStore, modifyGet, instMonadStateOfContextEval, denied]

theorem delete_rejected {c : Context} {id : Nat} {k : Key} {next : Store}
    (denied : c.world.store.delete id k = (next, false)) :
    remove id k c = .ok false { c with world.store := next } := by
  simp only [remove, editStore, modifyGet, instMonadStateOfContextEval, Bind.bind,
    Pure.pure, instMonadEval, Progress.bind, denied]
  rfl

example (b : Binding) :
    parameterMap ["x", "x"] 1 [("x", b)] = some [] := rfl

example (b : Binding) :
    parameterMap ["x", "x"] 2 [("x", b)] = some [(.index 1, b)] := rfl

end Leaner.Source.Heap.Arguments
