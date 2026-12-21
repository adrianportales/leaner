import Leaner.Source.Heap.Base

/-!
Strict declarative environments with capture (ECMA-262 2025 §§9.1,
14.7.4.4). A closure saves a lexical environment of addresses. It uses
the current store when invoked, including after the caller has left the
defining block. Allocation appends a slot and never reuses an address.

The caller checks duplicate declarations in each frame, saves and restores
the outer environment, and initializes only its own declarations. Object
environments, deletion, module resolution and garbage collection are outside
this layer. A store and its environments belong to one execution.
-/
namespace Leaner.Source.Heap

/-- A direct binding and its read-only import may name the same slot.
The import itself is initialized even while its target is in the TDZ. -/
structure Binding where
  addr : Nat
  readOnly : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- Most recent binding first. Retaining a lexical environment does not
copy the current values of its bindings. -/
abbrev Lexical := List (String × Binding)

namespace Lexical

def resolve (scope : Lexical) (name : String) : Option Binding := scope.lookup name

@[simp] theorem resolve_nil (name : String) : resolve [] name = none := rfl

@[simp] theorem resolve_cons (scope : Lexical) (name : String) (b : Binding) (query : String) :
    resolve ((name, b) :: scope) query = if name = query then some b else resolve scope query := by
  by_cases eq : name = query
  · subst name; exact List.lookup_cons_self.trans (if_pos rfl).symm
  · simp [resolve, List.lookup_cons, eq, beq_eq_false_iff_ne.mpr (Ne.symm eq)]

/-- A new iteration replaces the visible binding, retaining the outer
scope and the length of the lookup path. Captured old paths stay intact. -/
def rebind : Lexical → String → Binding → Lexical
  | [], _, _ => []
  | (key, old) :: rest, name, b =>
    if key = name then (key, b) :: rest else (key, old) :: rebind rest name b

@[simp] theorem length_rebind (scope : Lexical) (name : String) (b : Binding) :
    (scope.rebind name b).length = scope.length := by
  induction scope with
  | nil => rfl
  | cons pair tail ih => cases pair; simp only [rebind]; split <;> simp [ih]

theorem resolve_rebind {scope : Lexical} {name : String} {old : Binding}
    (found : scope.resolve name = some old) (b : Binding) (query : String) :
    (scope.rebind name b).resolve query =
      if name = query then some b else scope.resolve query := by
  induction scope with
  | nil => cases found
  | cons pair rest ih =>
    obtain ⟨key, value⟩ := pair
    by_cases eq : key = name
    · subst key; by_cases same : name = query <;> simp [rebind, same]
    · simp [eq] at found
      by_cases same : name = query
      · subst name; simp [rebind, eq, ih found]
      · simp [rebind, eq, same, ih found]

end Lexical

/-- A missing value marks an uninitialized binding. An initialized cell
may hold the JavaScript value undefined, any primitive, or a reference. -/
structure Cell where
  writable : Bool
  value : Option Val
  deriving Repr, DecidableEq, Inhabited

structure Cells where
  slots : Array Cell := #[]
  deriving Repr, DecidableEq, Inhabited

namespace Cells

def Valid (c : Cells) (scope : Lexical) : Prop :=
  ∀ ⦃name b⦄, scope.resolve name = some b → b.addr < c.slots.size

def fresh (c : Cells) : Binding := ⟨c.slots.size, false⟩

private def alloc (c : Cells) (writable : Bool) (value : Option Val) : Cells :=
  ⟨c.slots.push ⟨writable, value⟩⟩

def bind (c : Cells) (scope : Lexical) (name : String) (writable : Bool)
    (value : Option Val) : Cells × Lexical :=
  (c.alloc writable value, (name, c.fresh) :: scope)

def readAt (c : Cells) (b : Binding) : Except Fault Val :=
  match c.slots[b.addr]? with
  | some ⟨_, some v⟩ => .ok v
  | _ => .error .referenceError

def read (c : Cells) (scope : Lexical) (name : String) : Except Fault Val :=
  match scope.resolve name with
  | some b => c.readAt b
  | none => .error .referenceError

private def store (c : Cells) (addr : Nat) (cell : Cell) (v : Val) : Cells :=
  ⟨c.slots.setIfInBounds addr { cell with value := some v }⟩

/-- Resolve the LHS before evaluating the RHS, then update that address
in the resulting store. Initialization is a separate, one-time operation.
An indirect binding never permits writes to the exporter. -/
def updateAt (c : Cells) (b : Binding) (v : Val) (initializing : Bool) : Except Fault Cells :=
  match c.slots[b.addr]? with
  | none => .error .referenceError
  | some cell =>
    if b.readOnly then .error .typeError else
      match cell.value, initializing with
      | none, false => .error .referenceError
      | some _, true => .error .typeError
      | none, true => .ok (c.store b.addr cell v)
      | some _, false =>
        if cell.writable then .ok (c.store b.addr cell v) else .error .typeError

def writeAt (c : Cells) (b : Binding) (v : Val) := c.updateAt b v false

def initAt (c : Cells) (b : Binding) (v : Val) := c.updateAt b v true

def update (c : Cells) (scope : Lexical) (name : String) (v : Val)
    (initializing : Bool) : Except Fault Cells :=
  match scope.resolve name with
  | some b => c.updateAt b v initializing
  | none => .error .referenceError

def write (c : Cells) (scope : Lexical) (name : String) (v : Val) := c.update scope name v false

def init (c : Cells) (scope : Lexical) (name : String) (v : Val) := c.update scope name v true

/-- Install a live import of an already resolved declaration. Linking
checks the location without reading the target before initialization. -/
def alias (c : Cells) (scope : Lexical) (name : String) (source : Lexical)
    (sourceName : String) : Except Fault Lexical :=
  match source.resolve sourceName with
  | some b =>
    if b.addr < c.slots.size then .ok ((name, { b with readOnly := true }) :: scope)
    else .error .referenceError
  | none => .error .referenceError

/-- Copy a loop-head let binding to a fresh mutable cell. Only direct,
initialized mutable bindings participate in per-iteration copying. -/
def copy (c : Cells) (scope : Lexical) (name : String) : Except Fault (Cells × Lexical) :=
  match scope.resolve name with
  | none => .error .referenceError
  | some b =>
    match c.slots[b.addr]? with
    | some ⟨w, some v⟩ =>
      if w && !b.readOnly then .ok (c.alloc true (some v), scope.rebind name c.fresh)
      else .error .typeError
    | _ => .error .referenceError

def copyMany (c : Cells) (scope : Lexical) (names : List String) : Except Fault (Cells × Lexical) :=
  names.foldlM (fun (s, env) name => s.copy env name) (c, scope)

variable {c next : Cells} {scope other : Lexical} {name query : String}
  {b ref : Binding} {v : Val} {initializing : Bool}

@[simp] theorem valid_nil (c : Cells) : c.Valid [] := by simp [Valid]

theorem Valid.extend (h : c.Valid scope) (size : c.slots.size ≤ next.slots.size) :
    next.Valid scope :=
  fun _ _ found => Nat.lt_of_lt_of_le (h found) size

theorem read_missing (c : Cells) (absent : scope.resolve name = none) :
    c.read scope name = .error .referenceError := by rw [read, absent]

theorem update_missing (c : Cells) (absent : scope.resolve name = none) (v : Val) (init : Bool) :
    c.update scope name v init = .error .referenceError := by rw [update, absent]

theorem read_resolved (c : Cells) (found : scope.resolve name = some b) :
    c.read scope name = c.readAt b := by rw [read, found]

theorem write_resolved (c : Cells) (found : scope.resolve name = some b) (v : Val) :
    c.write scope name v = c.writeAt b v := by rw [write, update, found]; rfl

theorem init_resolved (c : Cells) (found : scope.resolve name = some b) (v : Val) :
    c.init scope name v = c.initAt b v := by rw [init, update, found]; rfl

@[simp] theorem size_bind (c : Cells) (scope : Lexical) (name : String) (w : Bool) (x : Option Val) :
    (c.bind scope name w x).1.slots.size = c.slots.size + 1 := by simp [bind, alloc]

@[simp] theorem resolve_bind (c : Cells) (scope : Lexical) (name : String) (w : Bool)
    (x : Option Val) (query : String) :
    (c.bind scope name w x).2.resolve query =
      if name = query then some c.fresh else scope.resolve query := by simp [bind]

theorem Valid.bind (h : c.Valid scope) (name : String) (w : Bool) (x : Option Val) :
    (c.bind scope name w x).1.Valid (c.bind scope name w x).2 := by
  intro query b found
  rw [resolve_bind] at found
  rw [size_bind]
  split at found
  · cases found; exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (h found)

@[simp] theorem slot_bind (c : Cells) (scope : Lexical) (name : String) (w : Bool) (x : Option Val) :
    (c.bind scope name w x).1.slots[c.fresh.addr]? = some ⟨w, x⟩ := by
  simp [bind, alloc, fresh]

@[simp] theorem read_bind (c : Cells) (scope : Lexical) (name : String) (w : Bool) (v : Val) :
    (c.bind scope name w (some v)).1.read (c.bind scope name w (some v)).2 name = .ok v := by
  rw [read, resolve_bind, if_pos rfl]
  simp [readAt]

@[simp] theorem read_tdz (c : Cells) (scope : Lexical) (name : String) (w : Bool) :
    (c.bind scope name w none).1.read (c.bind scope name w none).2 name = .error .referenceError := by
  rw [read, resolve_bind, if_pos rfl]
  simp [readAt]

@[simp] theorem write_tdz (c : Cells) (scope : Lexical) (name : String) (w : Bool) (v : Val) :
    (c.bind scope name w none).1.write (c.bind scope name w none).2 name v = .error .referenceError := by
  rw [write, update, resolve_bind, if_pos rfl]
  simp [updateAt, slot_bind, fresh, bind, alloc]

@[simp] theorem write_const (c : Cells) (scope : Lexical) (name : String) (v x : Val) :
    (c.bind scope name false (some x)).1.write (c.bind scope name false (some x)).2 name v =
      .error .typeError := by
  rw [write, update, resolve_bind, if_pos rfl]
  simp [updateAt, fresh, bind, alloc]

-- A constructive split at the fresh address keeps allocation proofs
-- independent of classical choice.
private theorem push_slot {xs : Array Cell} {i : Nat} {x : Cell} :
    (xs.push x)[i]? = if i = xs.size then some x else xs[i]? := by
  by_cases equal : i = xs.size
  · subst i; exact Array.getElem?_push_size.trans (if_pos rfl).symm
  rw [if_neg equal]
  by_cases live : i < xs.size
  · rw [Array.getElem?_push_lt live, Array.getElem?_eq_getElem live]
  rw [Array.getElem?_eq_none (by rw [Array.size_push]; omega), Array.getElem?_eq_none (by omega)]

private theorem readAt_alloc (w : Bool) (x : Option Val) (live : b.addr < c.slots.size) :
    (c.alloc w x).readAt b = c.readAt b := by
  simp only [alloc, readAt, push_slot, if_neg (Nat.ne_of_lt live)]

/-- Allocating a shadow leaves every earlier capture unchanged. -/
theorem read_captured (valid : c.Valid other) (scope : Lexical) (name : String) (w : Bool)
    (x : Option Val) (query : String) :
    (c.bind scope name w x).1.read other query = c.read other query := by
  cases found : other.resolve query with
  | none => rw [read_missing _ found, read_missing _ found]
  | some ref =>
    rw [read_resolved _ found, read_resolved _ found]
    exact readAt_alloc w x (valid found)

theorem read_bind_other (valid : c.Valid scope) (different : name ≠ query) (w : Bool) (x : Option Val) :
    (c.bind scope name w x).1.read (c.bind scope name w x).2 query = c.read scope query := by
  rw [← read_captured valid scope name w x query, read, resolve_bind, if_neg different]
  rfl

private theorem live_of_slot {cell : Cell} (slot : c.slots[b.addr]? = some cell) :
    b.addr < c.slots.size := by
  obtain ⟨h, _⟩ := Array.getElem?_eq_some_iff.mp slot
  exact h

private theorem updateAt_iff :
    c.updateAt b v initializing = .ok next ↔
      ∃ cell, c.slots[b.addr]? = some cell ∧ b.readOnly = false ∧
        (if initializing then cell.value = none else cell.writable = true ∧ cell.value.isSome) ∧
        c.store b.addr cell v = next := by
  cases slot : c.slots[b.addr]? with
  | none => simp [updateAt, slot]
  | some cell =>
    obtain ⟨w, x⟩ := cell
    cases ro : b.readOnly <;> cases x <;> cases initializing <;> cases w <;>
      simp [updateAt, slot, ro]

theorem update_iff :
    c.update scope name v initializing = .ok next ↔
      ∃ b, scope.resolve name = some b ∧ c.updateAt b v initializing = .ok next := by
  cases h : scope.resolve name <;> simp [update, h]

/-- ECMA-262 2025 §9.1.1.1.5 checks initialization before mutability.
This applies equally to a direct const binding in a module (§9.1.1.5).
An import refers to that cell indirectly and has its own write check. -/
theorem direct_tdz {w : Bool} (direct : b.readOnly = false)
    (uninit : c.slots[b.addr]? = some ⟨w, none⟩) (v : Val) :
    c.readAt b = .error .referenceError ∧ c.writeAt b v = .error .referenceError ∧
      ∃ next, c.initAt b v = .ok next := by
  refine ⟨?_, ?_, _, updateAt_iff.mpr ⟨_, uninit, direct, rfl, rfl⟩⟩
  · rw [readAt, uninit]
  · simp [writeAt, updateAt, direct, uninit]

theorem immutable {x : Val} (slot : c.slots[b.addr]? = some ⟨false, some x⟩) (v : Val) :
    c.writeAt b v = .error .typeError := by
  simp [writeAt, updateAt, slot]

theorem size_updateAt (changed : c.updateAt b v initializing = .ok next) :
    next.slots.size = c.slots.size := by
  obtain ⟨_, _, _, _, rfl⟩ := updateAt_iff.mp changed
  simp [store]

theorem Valid.updateAt (valid : c.Valid scope) (changed : c.updateAt b v initializing = .ok next) :
    next.Valid scope := valid.extend (Nat.le_of_eq (size_updateAt changed).symm)

theorem Valid.update (valid : c.Valid other) (changed : c.update scope name v initializing = .ok next) :
    next.Valid other := by
  obtain ⟨_, _, h⟩ := update_iff.mp changed
  exact valid.updateAt h

theorem readAt_updateAt (changed : c.updateAt b v initializing = .ok next) (ref : Binding) :
    next.readAt ref = if b.addr = ref.addr then .ok v else c.readAt ref := by
  obtain ⟨cell, slot, _, _, rfl⟩ := updateAt_iff.mp changed
  have live := live_of_slot slot
  by_cases same : b.addr = ref.addr
  · simp [readAt, store, Array.getElem?_setIfInBounds, ← same, live]
  · simp [readAt, store, Array.getElem?_setIfInBounds, same]

theorem readAt_writeAt (h : c.writeAt b v = .ok next) : next.readAt b = .ok v := by
  simpa using readAt_updateAt h b

theorem readAt_initAt (h : c.initAt b v = .ok next) : next.readAt b = .ok v := by
  simpa using readAt_updateAt h b

/-- Two different closure environments, possibly with different local
names and permissions, observe the same change exactly at the shared
address. Comparing just the source names would be insufficient. -/
theorem read_update (changed : c.update scope name v initializing = .ok next)
    (lhs : scope.resolve name = some b) (rhs : other.resolve query = some ref) :
    next.read other query = if b.addr = ref.addr then .ok v else c.read other query := by
  rw [update, lhs] at changed
  rw [read_resolved _ rhs, read_resolved _ rhs]
  exact readAt_updateAt changed ref

theorem read_write (changed : c.write scope name v = .ok next) :
    next.read scope name = .ok v := by
  obtain ⟨b, lhs, _⟩ := update_iff.mp changed
  simpa using read_update changed lhs lhs

theorem read_init (changed : c.init scope name v = .ok next) :
    next.read scope name = .ok v := by
  obtain ⟨b, lhs, _⟩ := update_iff.mp changed
  simpa using read_update changed lhs lhs

theorem captured_write (changed : c.write scope name v = .ok next)
    (lhs : scope.resolve name = some b) (rhs : other.resolve query = some ref)
    (shared : b.addr = ref.addr) : next.read other query = .ok v := by
  rw [read_update changed lhs rhs, if_pos shared]

theorem disjoint_write (changed : c.write scope name v = .ok next)
    (lhs : scope.resolve name = some b) (rhs : other.resolve query = some ref)
    (apart : b.addr ≠ ref.addr) : next.read other query = c.read other query := by
  rw [read_update changed lhs rhs, if_neg apart]

/-- Initialization is permitted once, even for mutable cells. -/
theorem init_once (changed : c.init scope name v = .ok next) (x : Val) :
    next.init scope name x = .error .typeError := by
  obtain ⟨b, lhs, op⟩ := update_iff.mp changed
  obtain ⟨cell, slot, direct, _, rfl⟩ := updateAt_iff.mp op
  have live := live_of_slot slot
  simp [init, update, lhs, updateAt, store, Array.getElem?_setIfInBounds, direct, live]

private theorem store_fresh (c : Cells) (w : Bool) (x : Option Val) (v : Val) :
    (c.alloc w x).store c.fresh.addr ⟨w, x⟩ v = c.alloc w (some v) := by
  simp only [store, alloc, fresh, Cells.mk.injEq]
  apply Array.ext_getElem?
  intro i
  by_cases eq : i = c.slots.size
  · subst i; simp
  · simp [Array.getElem?_setIfInBounds, push_slot, eq, Ne.symm eq]

@[simp] theorem init_bind (c : Cells) (scope : Lexical) (name : String) (w : Bool) (v : Val) :
    (c.bind scope name w none).1.init (c.bind scope name w none).2 name v =
      .ok (c.bind scope name w (some v)).1 := by
  rw [init, update, resolve_bind, if_pos rfl]
  exact updateAt_iff.mpr ⟨_, slot_bind _ _ _ _ _, rfl, rfl, store_fresh _ _ _ _⟩

@[simp] theorem write_bind (c : Cells) (scope : Lexical) (name : String) (x v : Val) :
    (c.bind scope name true (some x)).1.write (c.bind scope name true (some x)).2 name v =
      .ok (c.bind scope name true (some v)).1 := by
  rw [write, update, resolve_bind, if_pos rfl]
  exact updateAt_iff.mpr ⟨_, slot_bind _ _ _ _ _, rfl, ⟨rfl, rfl⟩, store_fresh _ _ _ _⟩

private theorem store_alloc {cell : Cell} (live : b.addr < c.slots.size) (v : Val)
    (w : Bool) (x : Option Val) :
    (c.alloc w x).store b.addr cell v = (c.store b.addr cell v).alloc w x := by
  simp only [store, alloc, Cells.mk.injEq]
  apply Array.ext_getElem?
  intro i
  by_cases eq : i = c.slots.size
  · subst i
    simp only [Array.getElem?_setIfInBounds, push_slot, Array.size_setIfInBounds,
      if_pos rfl, if_neg (Nat.ne_of_lt live)]
  · simp [Array.getElem?_setIfInBounds, push_slot, eq, live, Nat.lt_succ_of_lt live]

/-- Even if evaluating a right-hand side allocates a shadow of the same
name, writing a saved reference still changes the original cell. -/
theorem updateAt_bind (changed : c.updateAt b v initializing = .ok next)
    (scope : Lexical) (name : String) (w : Bool) (x : Option Val) :
    (c.bind scope name w x).1.updateAt b v initializing = .ok (next.bind scope name w x).1 := by
  obtain ⟨cell, slot, direct, allowed, rfl⟩ := updateAt_iff.mp changed
  have live := live_of_slot slot
  refine updateAt_iff.mpr ⟨cell, ?_, direct, allowed, store_alloc live v w x⟩
  simpa only [bind, alloc, push_slot, if_neg (Nat.ne_of_lt live)] using slot

theorem writeAt_bind (changed : c.writeAt b v = .ok next)
    (scope : Lexical) (name : String) (w : Bool) (x : Option Val) :
    (c.bind scope name w x).1.writeAt b v = .ok (next.bind scope name w x).1 :=
  updateAt_bind changed scope name w x

section Alias

variable {source : Lexical} {sourceName : String}

theorem alias_iff :
    c.alias scope name source sourceName = .ok other ↔
      ∃ b, source.resolve sourceName = some b ∧ b.addr < c.slots.size ∧
        (name, { b with readOnly := true }) :: scope = other := by
  cases h : source.resolve sourceName with
  | none => simp [alias, h]
  | some b => by_cases live : b.addr < c.slots.size <;> simp [alias, h, live]

theorem Valid.alias (valid : c.Valid scope) (linked : c.alias scope name source sourceName = .ok other) :
    c.Valid other := by
  obtain ⟨b, _, live, rfl⟩ := alias_iff.mp linked
  intro key ref found
  rw [Lexical.resolve_cons] at found
  split at found
  · cases found; exact live
  · exact valid found

/-- The identity is independent of subsequent store contents. It covers
module cycles where the target exists but is not yet initialized. -/
theorem read_alias (linked : c.alias scope name source sourceName = .ok other) (future : Cells) :
    future.read other name = future.read source sourceName := by
  obtain ⟨b, rhs, _, rfl⟩ := alias_iff.mp linked
  rw [read, Lexical.resolve_cons, if_pos rfl, read_resolved _ rhs]
  rfl

theorem alias_live (linked : c.alias scope name source sourceName = .ok other)
    {later : Cells} (changed : later.update source sourceName v initializing = .ok next) :
    next.read other name = .ok v := by
  rw [read_alias linked]
  obtain ⟨b, found, operation⟩ := update_iff.mp changed
  rw [read_resolved _ found, readAt_updateAt operation, if_pos rfl]

theorem alias_readOnly (linked : c.alias scope name source sourceName = .ok other)
    (live : c.slots.size ≤ next.slots.size) (v : Val) :
    next.write other name v = .error .typeError ∧ next.init other name v = .error .typeError := by
  obtain ⟨b, rhs, valid, rfl⟩ := alias_iff.mp linked
  have slot := Array.getElem?_eq_getElem (xs := next.slots) (Nat.lt_of_lt_of_le valid live)
  simp [write, init, update, updateAt, slot]

end Alias

private theorem copy_iff : c.copy scope name = .ok (next, other) ↔
    ∃ b v, scope.resolve name = some b ∧ c.slots[b.addr]? = some ⟨true, some v⟩ ∧
      b.readOnly = false ∧ c.alloc true (some v) = next ∧ scope.rebind name c.fresh = other := by
  cases found : scope.resolve name with
  | none => simp [copy, found]
  | some b =>
    cases slot : c.slots[b.addr]? with
    | none => simp [copy, found, slot]
    | some cell =>
      obtain ⟨w, x⟩ := cell
      cases w <;> cases x <;> cases ro : b.readOnly <;> simp [copy, found, slot, ro]

/-- A completed per-iteration copy preserves all older locations. Entries
outside the loop head keep their addresses. Each loop binding starts with
the old value at a fresh, initialized, writable location. -/
structure Copied (c : Cells) (scope : Lexical) (names : List String)
    (next : Cells) (other : Lexical) : Prop where
  valid : next.Valid other
  size : next.slots.size = c.slots.size + names.length
  length : other.length = scope.length
  stable : ∀ i, i < c.slots.size → next.slots[i]? = c.slots[i]?
  untouched : ∀ key, key ∉ names → other.resolve key = scope.resolve key
  fresh : ∀ key, key ∈ names → ∃ ref v, other.resolve key = some ref ∧
    c.slots.size ≤ ref.addr ∧ ref.readOnly = false ∧ next.slots[ref.addr]? = some ⟨true, some v⟩
  equal : ∀ key, next.read other key = c.read scope key
  separate : ∀ ⦃x y lhs rhs⦄, x ∈ names → x ≠ y → other.resolve x = some lhs →
    other.resolve y = some rhs → lhs.addr ≠ rhs.addr

theorem copied (valid : c.Valid scope) (done : c.copy scope name = .ok (next, other)) :
    c.Copied scope [name] next other := by
  obtain ⟨b, x, found, slot, _, rfl, rfl⟩ := copy_iff.mp done
  constructor
  · intro key ref h
    rw [Lexical.resolve_rebind found] at h
    simp only [alloc, Array.size_push]
    split at h
    · cases h; exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (valid h)
  · simp [alloc]
  · simp
  · intro i live
    simp only [alloc, push_slot, if_neg (Nat.ne_of_lt live)]
  · intro key ne
    rw [Lexical.resolve_rebind found, if_neg (by simpa [eq_comm] using ne)]
  · intro key member
    obtain rfl : key = name := by simpa using member
    exact ⟨c.fresh, x, by rw [Lexical.resolve_rebind found, if_pos rfl], Nat.le_refl _, rfl,
      Array.getElem?_push_size⟩
  · intro key
    by_cases same : name = key
    · subst key
      rw [read, Lexical.resolve_rebind found, if_pos rfl, read_resolved _ found]
      simp [readAt, alloc, fresh, slot]
    · rw [read, Lexical.resolve_rebind found, if_neg same, read]
      cases old : scope.resolve key with
      | none => rfl
      | some ref => exact readAt_alloc _ _ (valid old)
  · intro x y lhs rhs member apart left right
    obtain rfl : x = name := by simpa using member
    rw [Lexical.resolve_rebind found, if_pos rfl] at left
    rw [Lexical.resolve_rebind found, if_neg apart] at right
    cases left
    exact Nat.ne_of_gt (valid right)

variable {names : List String} {later : Cells} {current : Lexical}

theorem Copied.nil (valid : c.Valid scope) : c.Copied scope [] c scope :=
  ⟨valid, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, (fun _ h => nomatch h), fun _ => rfl,
    fun _ _ _ _ h => nomatch h⟩

theorem Copied.cons (first : c.Copied scope [name] next other)
    (tail : next.Copied other names later current) :
    c.Copied scope (name :: names) later current := by
  have inc : next.slots.size = c.slots.size + 1 := first.size
  refine ⟨tail.valid, ?_, tail.length.trans first.length, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tail.size, inc, List.length_cons]; omega
  · intro i live
    rw [tail.stable i (by omega), first.stable i live]
  · intro key absent
    simp only [List.mem_cons, not_or] at absent
    rw [tail.untouched key absent.2, first.untouched key (by simp [absent.1])]
  · intro key member
    by_cases laterKey : key ∈ names
    · obtain ⟨ref, v, found, lower, direct, slot⟩ := tail.fresh key laterKey
      exact ⟨ref, v, found, by omega, direct, slot⟩
    · have same : key = name := (List.mem_cons.mp member).resolve_right laterKey
      obtain ⟨ref, v, found, lower, direct, slot⟩ := first.fresh key (by simp [same])
      exact ⟨ref, v, (tail.untouched key laterKey).trans found, lower, direct,
        (tail.stable ref.addr (first.valid found)).trans slot⟩
  · intro key
    rw [tail.equal, first.equal]
  · intro x y lhs rhs member apart left right
    by_cases hx : x ∈ names
    · exact tail.separate hx apart left right
    by_cases hy : y ∈ names
    · exact Ne.symm (tail.separate hy (Ne.symm apart) right left)
    rw [tail.untouched x hx] at left
    rw [tail.untouched y hy] at right
    exact first.separate (by simp [(List.mem_cons.mp member).resolve_right hx]) apart left right

theorem copied_many (valid : c.Valid scope) (done : c.copyMany scope names = .ok (next, other)) :
    c.Copied scope names next other := by
  induction names generalizing c scope with
  | nil =>
    change Except.ok (c, scope) = _ at done
    cases done
    exact Copied.nil valid
  | cons name names ih =>
    rw [copyMany, List.foldlM_cons] at done
    cases h : c.copy scope name with
    | error => simp only [h] at done; cases done
    | ok pair =>
      obtain ⟨s, env⟩ := pair
      simp only [h] at done
      have first := copied valid h
      exact first.cons (ih first.valid done)

/-- Existing captures remain valid in every new iteration. -/
theorem Copied.preserve (h : c.Copied scope names next other) (valid : c.Valid current) :
    next.Valid current := valid.extend (by rw [h.size]; omega)

theorem Copied.read_old (h : c.Copied scope names next other) (valid : c.Valid current)
    (query : String) : next.read current query = c.read current query := by
  cases old : current.resolve query with
  | none => rw [read_missing _ old, read_missing _ old]
  | some ref =>
    rw [read_resolved _ old, read_resolved _ old]
    simp only [readAt, h.stable ref.addr (valid old)]

/-- Writing the new iteration cannot change what an earlier closure sees,
even when both closures refer to an identically named loop variable. -/
theorem Copied.write_new (h : c.Copied scope names next other) (valid : c.Valid current)
    (member : name ∈ names) (changed : next.write other name v = .ok later) (query : String) :
    later.read current query = c.read current query := by
  obtain ⟨b, _, lhs, fresh, _, _⟩ := h.fresh name member
  cases old : current.resolve query with
  | none => rw [read_missing _ old, read_missing _ old]
  | some ref =>
    have different := Nat.ne_of_gt (Nat.lt_of_lt_of_le (valid old) fresh)
    rw [disjoint_write changed lhs old different, h.read_old valid]

/-- Conversely, a write through a retained closure cannot change the new
iteration's independently allocated binding. -/
theorem Copied.write_old (h : c.Copied scope names next other) (valid : c.Valid current)
    (member : name ∈ names) (changed : next.write current query v = .ok later) :
    later.read other name = c.read scope name := by
  obtain ⟨b, _, rhs, fresh, _, _⟩ := h.fresh name member
  obtain ⟨_, lhs, _⟩ := update_iff.mp changed
  have different := Nat.ne_of_lt (Nat.lt_of_lt_of_le (valid lhs) fresh)
  rw [disjoint_write changed lhs rhs different, h.equal]

theorem Copied.writable (h : c.Copied scope names next other) (member : name ∈ names) (v : Val) :
    ∃ updated, next.write other name v = .ok updated := by
  obtain ⟨ref, x, found, _, direct, slot⟩ := h.fresh name member
  refine ⟨_, update_iff.mpr ⟨ref, found, updateAt_iff.mpr ⟨_, slot, direct, ⟨rfl, rfl⟩, rfl⟩⟩⟩

theorem Copied.write_other (h : c.Copied scope names next other) (member : name ∈ names)
    (changed : next.write other name v = .ok later) (different : name ≠ query) :
    later.read other query = c.read scope query := by
  obtain ⟨b, lhs, _⟩ := update_iff.mp changed
  rw [← h.equal query]
  cases rhs : other.resolve query with
  | none => rw [read_missing _ rhs, read_missing _ rhs]
  | some ref =>
    exact disjoint_write changed lhs rhs (h.separate member different lhs rhs)

/-- The names copied in a standard for-loop come from an initialized let
declaration. They are direct bindings that permit assignment. -/
def Mutable (c : Cells) (scope : Lexical) (name : String) : Prop :=
  ∃ b v, scope.resolve name = some b ∧ c.slots[b.addr]? = some ⟨true, some v⟩ ∧ b.readOnly = false

theorem copy_exists (ready : c.Mutable scope name) :
    ∃ next other, c.copy scope name = .ok (next, other) := by
  obtain ⟨b, x, found, slot, direct⟩ := ready
  exact ⟨_, _, copy_iff.mpr ⟨b, x, found, slot, direct, rfl, rfl⟩⟩

theorem Copied.mutable (h : c.Copied scope names next other) (ready : c.Mutable scope name) :
    next.Mutable other name := by
  by_cases mem : name ∈ names
  · obtain ⟨b, v, found, _, direct, slot⟩ := h.fresh name mem
    exact ⟨b, v, found, slot, direct⟩
  · obtain ⟨b, v, found, slot, direct⟩ := ready
    exact ⟨b, v, (h.untouched _ mem).trans found, (h.stable _ (live_of_slot slot)).trans slot, direct⟩

theorem copyMany_exists (valid : c.Valid scope) (ready : ∀ key ∈ names, c.Mutable scope key) :
    ∃ next other, c.copyMany scope names = .ok (next, other) := by
  induction names generalizing c scope with
  | nil => exact ⟨_, _, rfl⟩
  | cons name names ih =>
    obtain ⟨s, env, step⟩ := copy_exists (ready name (by simp))
    have first := copied valid step
    obtain ⟨last, result, rest⟩ := ih first.valid
      (fun key mem => first.mutable (ready key (List.mem_cons_of_mem _ mem)))
    refine ⟨last, result, ?_⟩
    rw [copyMany, List.foldlM_cons]
    simp only [step]
    exact rest

end Cells

-- A closure can see a TDZ, then an initialized undefined, then a write
-- from a second closure. A shadow of the same name has a different cell.
private def captured : Except Fault (Except Fault Val × Val × Val × Val) := do
  let (c, outer) := ({} : Cells).bind [] "x" true none
  let early := c.read outer "x"
  let c ← c.init outer "x" .undefined
  let initial ← c.read outer "x"
  let (c, inner) := c.bind outer "x" false (some (.obj 7))
  let c ← c.write outer "x" (.sym 4)
  return (early, initial, ← c.read outer "x", ← c.read inner "x")

example : captured = .ok (.error .referenceError, .undefined, .sym 4, .obj 7) := rfl

-- A live alias can be linked before the exporting module initializes x.
private def linked : Except Fault (Except Fault Val × Except Fault Cells × Val × Val) := do
  let (c, exporter) := ({} : Cells).bind [] "x" true none
  let importer ← c.alias [] "local" exporter "x"
  let early := c.read importer "local"
  let write := c.write importer "local" .undefined
  let c ← c.init exporter "x" (.obj 2)
  let initial ← c.read importer "local"
  let c ← c.write exporter "x" (.obj 3)
  return (early, write, initial, ← c.read importer "local")

example : linked = .ok (.error .referenceError, .error .typeError, .obj 2, .obj 3) := rfl

private def iterations : Except Fault (Val × Val × Val × Val) := do
  let (c, scope) := ({} : Cells).bind [] "i" true (some (.nat 1))
  let (c, scope) := c.bind scope "j" true (some (.nat 2))
  let (c, next) ← c.copyMany scope ["i", "j"]
  let c ← c.write next "i" (.nat 3)
  let c ← c.write scope "j" (.nat 4)
  return (← c.read scope "i", ← c.read scope "j", ← c.read next "i", ← c.read next "j")

example : iterations = .ok (.nat 1, .nat 4, .nat 3, .nat 2) := rfl

end Leaner.Source.Heap
