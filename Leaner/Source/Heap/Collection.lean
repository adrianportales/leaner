import Leaner.Source.Heap.Base
import Leaner.Source.Collection

/-!
Ordered Map and Set data with live iteration (ECMA-262 2025 §§24.1,
24.2, 24.5.1). Keys use SameValueZero, including identity for objects and
symbols from the same execution. Only keys normalize negative zero.
A Set stores its canonical key as the value as well.

The enclosing machine keeps the brand, the identity of the collection,
and each iterator's cursor and exhaustion state. It fetches the current
table at every step, including after callbacks. Set algebra here assumes
pristine Sets or Maps, with no observable user-defined hooks.
-/
namespace Leaner.Source.Heap

/-- A deleted record leaves a tombstone. New keys always append, even
after clear, because iterators can still refer to old positions. -/
structure Table where
  slots : Array (Option (Val × Val)) := #[]
  deriving Repr, DecidableEq, Inhabited

namespace Table

abbrev Entry := Val × Val
private abbrev Slot := Option Entry

def empty : Table := {}

def canonical : Val → Val
  | .prim x => .prim (Collection.canonical x)
  | x => x

@[simp] theorem canonical_idem (k : Val) : canonical (canonical k) = canonical k := by
  cases k <;> simp [canonical]

theorem same_iff (x y : Val) : x.sameValueZero y = true ↔ canonical x = canonical y := by
  cases x <;> cases y <;> simp [Val.sameValueZero, Val.sameValue, canonical, Collection.same_iff]

@[simp] theorem same_canonical (x y : Val) : x.sameValueZero (canonical y) = x.sameValueZero y := by
  rw [Bool.eq_iff_iff]
  simp [same_iff]

private theorem same_right {x y : Val} (eq : x.sameValueZero y = true) (q : Val) :
    q.sameValueZero x = q.sameValueZero y := by
  rw [Bool.eq_iff_iff]
  simp [same_iff, (same_iff x y).mp eq]

/-- The remaining live records at this instant. A cursor counts all
positions including tombstones, while size counts live records. -/
def pending (t : Table) (cursor : Nat) : List Entry :=
  (t.slots.toList.drop cursor).filterMap id

def entries (t : Table) : List Entry := t.pending 0
def keys (t : Table) := t.entries.map Prod.fst
def values (t : Table) := t.entries.map Prod.snd
def size (t : Table) := t.entries.length

def get? (t : Table) (key : Val) : Option Val :=
  t.slots.findSome? fun slot => do
    let (k, v) ← slot
    if key.sameValueZero k then some v else none

def get (t : Table) (key : Val) : Val := (t.get? key).getD .undefined

def has (t : Table) (key : Val) : Bool := (t.get? key).isSome

private def append (t : Table) (key value : Val) : Table :=
  ⟨t.slots.push (some (canonical key, value))⟩

def overwrite (key value : Val) (e : Entry) : Entry :=
  if key.sameValueZero e.1 then (e.1, value) else e

def set (t : Table) (key value : Val) : Table :=
  if t.has key then ⟨t.slots.map (Option.map (overwrite key value))⟩ else t.append key value

def add (t : Table) (key : Val) : Table :=
  if t.has key then t else t.append key (canonical key)

/-- The caller returns the Boolean t.has key from before this edit. -/
def delete (t : Table) (key : Val) : Table :=
  ⟨t.slots.map (Option.filter fun e => !key.sameValueZero e.1)⟩

def clear (t : Table) : Table := ⟨Array.replicate t.slots.size none⟩

def ofKeys (xs : List Val) := xs.foldl add empty
def ofEntries (xs : List Entry) := xs.foldl (fun t e => t.set e.1 e.2) empty

private def scan (a : Array Slot) : Nat → Nat → Option (Nat × Entry)
  | 0, _ => none
  | n + 1, cursor =>
    match a[cursor]? with
    | none => none
    | some none => scan a n (cursor + 1)
    | some (some entry) => some (cursor + 1, entry)

/-- The returned index is one past the yielded record. Mark the iterator
exhausted on none. A later insertion can affect suspended iterators only. -/
def next? (t : Table) (cursor : Nat) : Option (Nat × Val × Val) :=
  scan t.slots (t.slots.size - cursor) cursor

/-- Exhaustion is permanent, even if a later table has more records. -/
def step (t : Table) (cursor : Option Nat) : Option Nat × Option Entry :=
  match cursor.bind t.next? with
  | none => (none, none)
  | some (i, e) => (some i, some e)

def resultKeys (t : Table) (op : Collection.Algebra) (other : Table) : List Val :=
  match op with
  | .union => t.keys ++ other.keys.filter fun k => !t.has k
  | .intersection =>
    if t.size ≤ other.size then t.keys.filter other.has else other.keys.filter t.has
  | .difference => t.keys.filter fun k => !other.has k
  | .symmetricDifference =>
    (t.keys.filter fun k => !other.has k) ++ (other.keys.filter fun k => !t.has k)

/-- Set methods return a distinct collection. Map operands supply their
keys. Intersection follows the smaller collection, receiver first on ties. -/
def combine (t : Table) (op : Collection.Algebra) (other : Table) : Table :=
  ⟨((t.resultKeys op other).map fun k => some (k, k)).toArray⟩

def relate (t : Table) (op : Collection.Relation) (other : Table) : Bool :=
  match op with
  | .isSubsetOf => t.keys.all other.has
  | .isSupersetOf => other.keys.all t.has
  | .isDisjointFrom => !(t.keys.any other.has)

/-- The next record comes from the first live position at or after the
cursor. The rest of the live view begins at the returned index. -/
private theorem scan_spec (t : Table) (n cursor : Nat) (fuel : n = t.slots.size - cursor) :
    match scan t.slots n cursor with
    | none => t.pending cursor = []
    | some (j, e) => cursor < j ∧ j ≤ t.slots.size ∧ t.slots[j-1]? = some (some e) ∧
        t.pending cursor = e :: t.pending j := by
  induction n generalizing cursor with
  | zero =>
    have done : t.slots.toList.length ≤ cursor := by rw [Array.length_toList]; omega
    simp [scan, pending, List.drop_eq_nil_of_le done]
  | succ n ih =>
    have valid : cursor < t.slots.size := by omega
    have head : t.pending cursor =
        match t.slots[cursor] with
        | none => t.pending (cursor + 1)
        | some e => e :: t.pending (cursor + 1) := by
      rw [pending, List.drop_eq_getElem_cons (by simpa using valid)]
      simp only [Array.getElem_toList, List.filterMap_cons, id, pending]
      cases t.slots[cursor] <;> rfl
    rw [scan, Array.getElem?_eq_getElem valid, head]
    cases current : t.slots[cursor] with
    | some e =>
      simp [Array.getElem?_eq_getElem valid, current]
      exact valid
    | none =>
      have rest := ih (cursor + 1) (by omega)
      generalize scan t.slots n (cursor + 1) = result at rest ⊢
      cases result with
      | none => exact rest
      | some step =>
        obtain ⟨j, e⟩ := step
        exact ⟨Nat.lt_trans (Nat.lt_succ_self _) rest.1, rest.2⟩

variable {t : Table} {i j : Nat} {k v : Val}

theorem next_some (h : t.next? i = some (j, k, v)) :
    i < j ∧ j ≤ t.slots.size ∧ t.slots[j-1]? = some (some (k, v)) ∧
      t.pending i = (k, v) :: t.pending j := by
  have spec := scan_spec t _ i rfl
  unfold next? at h
  rw [h] at spec
  exact spec

theorem next_none : t.next? i = none ↔ t.pending i = [] := by
  constructor
  · intro h
    have spec := scan_spec t _ i rfl
    unfold next? at h
    rw [h] at spec
    exact spec
  · intro empty
    cases h : t.next? i with
    | none => rfl
    | some step =>
      obtain ⟨j, k, v⟩ := step
      rw [(next_some h).2.2.2] at empty
      contradiction

@[simp] theorem exhausted (t : Table) : t.step none = (none, none) := rfl

theorem stop (h : t.pending i = []) : t.step (some i) = (none, none) := by
  simp [step, next_none.mpr h]

/-- In the absence of edits, repeated cursor steps enumerate precisely
the ordered entries once. With edits, use next_some on each current table. -/
inductive Walk (t : Table) : Nat → List Entry → Prop where
  | done {i} (stop : t.next? i = none) : Walk t i []
  | yield {i j k v xs} (step : t.next? i = some (j, k, v)) (rest : Walk t j xs) :
      Walk t i ((k, v) :: xs)

theorem walk_iff {xs} : Walk t i xs ↔ xs = t.pending i := by
  constructor
  · intro h
    induction h with
    | done stop => exact (next_none.mp stop).symm
    | yield step _ ih => rw [(next_some step).2.2.2, ih]
  · intro view
    induction xs generalizing i with
    | nil => exact .done (next_none.mpr view.symm)
    | cons e xs ih =>
      cases h : t.next? i with
      | none => rw [next_none.mp h] at view; contradiction
      | some result =>
        obtain ⟨j, k, v⟩ := result
        rw [(next_some h).2.2.2] at view
        obtain ⟨rfl, tail⟩ := List.cons.inj view
        exact .yield h (ih tail)

theorem walk_entries (t : Table) : Walk t 0 t.entries := walk_iff.mpr rfl

@[simp] theorem pending_empty (i : Nat) : empty.pending i = [] := by
  simp [empty, pending]

@[simp] theorem pending_clear (t : Table) (i : Nat) : t.clear.pending i = [] := by
  simp [clear, pending, List.drop_replicate, List.filterMap_replicate]

@[simp] theorem slots_clear (t : Table) : t.clear.slots.size = t.slots.size := by simp [clear]

@[simp] theorem slots_delete (t : Table) (k : Val) :
    (t.delete k).slots.size = t.slots.size := by simp [delete]

private theorem pending_append (t : Table) (i : Nat) (bound : i ≤ t.slots.size) (k v : Val) :
    (t.append k v).pending i = t.pending i ++ [(canonical k, v)] := by
  have h : i ≤ t.slots.toList.length := by simpa using bound
  simp [pending, append, List.drop_append_of_le_length h, List.filterMap_append]

/-- An overwrite affects the value at its existing position. An insertion
appends, so even a cursor just beyond the last live key can observe it. -/
theorem pending_set (bound : i ≤ t.slots.size) (k v : Val) :
    (t.set k v).pending i =
      if t.has k then (t.pending i).map (overwrite k v) else t.pending i ++ [(canonical k, v)] := by
  rw [set]
  split
  · simp only [pending, Array.toList_map, ← List.map_drop, List.filterMap_map, List.map_filterMap]
    rfl
  · exact pending_append _ _ bound _ _

theorem pending_add (bound : i ≤ t.slots.size) (k : Val) :
    (t.add k).pending i =
      if t.has k then t.pending i else t.pending i ++ [(canonical k, canonical k)] := by
  rw [add]
  split
  · rfl
  · exact pending_append _ _ bound _ _

theorem pending_delete (t : Table) (i : Nat) (k : Val) :
    (t.delete k).pending i = (t.pending i).filter fun e => !k.sameValueZero e.1 := by
  simp only [delete, pending, Array.toList_map, ← List.map_drop, List.filterMap_map,
    List.filter_filterMap]
  rfl

theorem slots_set (t : Table) (k v : Val) :
    (t.set k v).slots.size = if t.has k then t.slots.size else t.slots.size + 1 := by
  rw [set]
  split <;> simp [append]

theorem slots_add (t : Table) (k : Val) :
    (t.add k).slots.size = if t.has k then t.slots.size else t.slots.size + 1 := by
  rw [add]
  split <;> simp [append]

theorem entries_set (t : Table) (k v : Val) :
    (t.set k v).entries =
      if t.has k then t.entries.map (overwrite k v) else t.entries ++ [(canonical k, v)] :=
  pending_set (Nat.zero_le _) k v

theorem entries_add (t : Table) (k : Val) :
    (t.add k).entries =
      if t.has k then t.entries else t.entries ++ [(canonical k, canonical k)] :=
  pending_add (Nat.zero_le _) k

theorem entries_delete (t : Table) (k : Val) :
    (t.delete k).entries = t.entries.filter fun e => !k.sameValueZero e.1 := pending_delete t 0 k

theorem keys_set (t : Table) (k v : Val) :
    (t.set k v).keys = if t.has k then t.keys else t.keys ++ [canonical k] := by
  rw [keys, entries_set]
  split
  · rw [List.map_map]
    apply List.map_congr_left
    intros
    simp only [Function.comp_apply, overwrite]
    split <;> rfl
  · simp [keys]

theorem keys_add (t : Table) (k : Val) :
    (t.add k).keys = if t.has k then t.keys else t.keys ++ [canonical k] := by
  rw [keys, entries_add]
  split <;> simp [keys]

theorem keys_delete (t : Table) (k : Val) :
    (t.delete k).keys = t.keys.filter fun x => !k.sameValueZero x := by
  simp only [keys, entries_delete, List.filter_map, Function.comp_def]

@[simp] theorem keys_clear (t : Table) : t.clear.keys = [] := by simp [keys, entries]

theorem size_set (t : Table) (k v : Val) :
    (t.set k v).size = if t.has k then t.size else t.size + 1 := by
  rw [size, entries_set]
  split <;> simp [size]

theorem size_add (t : Table) (k : Val) :
    (t.add k).size = if t.has k then t.size else t.size + 1 := by
  rw [size, entries_add]
  split <;> simp [size]

@[simp] theorem size_clear (t : Table) : t.clear.size = 0 := by simp [size, entries]

private def lookup : List Entry → Val → Option Val
  | [], _ => none
  | (k, v) :: xs, q => if q.sameValueZero k then some v else lookup xs q

private theorem get_entries (t : Table) (q : Val) : t.get? q = lookup t.entries q := by
  rw [get?, entries, pending, ← Array.findSome?_toList, List.drop_zero]
  generalize t.slots.toList = xs
  induction xs with
  | nil => rfl
  | cons slot tail ih =>
    cases slot with
    | none => exact ih
    | some e =>
      obtain ⟨k, v⟩ := e
      cases h : q.sameValueZero k <;> simp [lookup, h, ih]
      exact ih

theorem has_keys (t : Table) (q : Val) : t.has q = t.keys.any q.sameValueZero := by
  rw [has, get_entries, keys]
  generalize t.entries = xs
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨k, v⟩ := e
    cases h : q.sameValueZero k <;> simp [lookup, h, ih]

theorem has_of_mem (h : k ∈ t.keys) : t.has k = true := by
  rw [has_keys]
  exact List.any_eq_true.mpr ⟨k, h, k.sameValueZero_self⟩

theorem get_congr {q : Val} (same : q.sameValueZero k = true) (t : Table) :
    t.get? q = t.get? k := by
  rw [get_entries, get_entries]
  generalize t.entries = xs
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨a, b⟩ := e
    have eq : q.sameValueZero a = k.sameValueZero a := by
      rw [Bool.eq_iff_iff]
      simp [same_iff, (same_iff _ _).mp same]
    simp [lookup, eq, ih]

theorem has_congr {q : Val} (same : q.sameValueZero k = true) (t : Table) :
    t.has q = t.has k := congrArg Option.isSome (get_congr same t)

private theorem lookup_append (xs : List Entry) (q k v : Val) :
    lookup (xs ++ [(canonical k, v)]) q =
      (lookup xs q).or (if q.sameValueZero k then some v else none) := by
  induction xs with
  | nil => simp [lookup]
  | cons e tail ih =>
    obtain ⟨a, b⟩ := e
    cases h : q.sameValueZero a <;> simp [lookup, h, ih]

private theorem lookup_overwrite (xs : List Entry) (q k v : Val) :
    lookup (xs.map (overwrite k v)) q =
      (lookup xs q).map (fun old => if q.sameValueZero k then v else old) := by
  induction xs with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨a, b⟩ := e
    by_cases same : q.sameValueZero a = true
    · have eq : q.sameValueZero k = k.sameValueZero a := by
        rw [Bool.eq_iff_iff, same_iff, same_iff, (same_iff _ _).mp same, eq_comm]
      cases h : k.sameValueZero a <;> simp [overwrite, lookup, h, eq, same]
    · cases h : k.sameValueZero a <;> simp [overwrite, lookup, h, same, ih]

/-- Presence and value are separate. In particular storing undefined
still creates an entry, and storing negative zero as a value keeps its sign. -/
theorem get?_set (t : Table) (k v q : Val) :
    (t.set k v).get? q = if q.sameValueZero k then some v else t.get? q := by
  rw [get_entries, entries_set]
  by_cases same : q.sameValueZero k = true
  · have eq := get_congr same t
    split
    next present =>
      rw [lookup_overwrite, ← get_entries, eq]
      rw [has] at present
      cases h : t.get? k <;> simp [h, same] at *
    next absent =>
      rw [lookup_append, ← get_entries, eq]
      rw [has] at absent
      cases h : t.get? k <;> simp [h, same] at *
  · split
    · simp [lookup_overwrite, same, get_entries]
    · simp [lookup_append, same, get_entries]

theorem get_set (t : Table) (k v q : Val) :
    (t.set k v).get q = if q.sameValueZero k then v else t.get q := by
  rw [get, get?_set]; split <;> rfl

@[simp] theorem get_set_self (t : Table) (k v : Val) : (t.set k v).get k = v := by simp [get_set]

theorem has_set (t : Table) (k v q : Val) :
    (t.set k v).has q = (t.has q || q.sameValueZero k) := by
  cases h : q.sameValueZero k <;> simp [has, get?_set, h]

theorem has_add (t : Table) (k q : Val) :
    (t.add k).has q = (t.has q || q.sameValueZero k) := by
  rw [← has_set t k (canonical k), has_keys, has_keys, keys_set, keys_add]

private theorem lookup_delete (xs : List Entry) (q k : Val) :
    lookup (xs.filter fun e => !k.sameValueZero e.1) q =
      if k.sameValueZero q then none else lookup xs q := by
  induction xs with
  | nil => simp [lookup]
  | cons e tail ih =>
    obtain ⟨a, b⟩ := e
    by_cases same : q.sameValueZero a = true
    · cases h : k.sameValueZero a <;> simp [lookup, h, same, same_right same, ih]
    · cases h : k.sameValueZero a <;> simp [lookup, h, same, ih]

theorem get?_delete (t : Table) (k q : Val) :
    (t.delete k).get? q = if k.sameValueZero q then none else t.get? q := by
  rw [get_entries, entries_delete, lookup_delete, ← get_entries]

theorem get_delete (t : Table) (k q : Val) :
    (t.delete k).get q = if k.sameValueZero q then .undefined else t.get q := by
  rw [get, get?_delete]; split <;> rfl

theorem has_delete (t : Table) (k q : Val) :
    (t.delete k).has q = (t.has q && !k.sameValueZero q) := by
  cases h : k.sameValueZero q <;> simp [has, get?_delete, h]

@[simp] theorem has_delete_self (t : Table) (k : Val) : (t.delete k).has k = false := by
  simp [has_delete]

@[simp] theorem get?_clear (t : Table) (k : Val) : t.clear.get? k = none := by
  simp [get_entries, entries, lookup]

@[simp] theorem has_clear (t : Table) (k : Val) : t.clear.has k = false := by simp [has]

theorem pending_reinsert (bound : i ≤ t.slots.size) (k v : Val) :
    ((t.delete k).set k v).pending i =
      ((t.pending i).filter fun e => !k.sameValueZero e.1) ++ [(canonical k, v)] := by
  rw [pending_set (by simpa using bound), pending_delete]
  simp

theorem keys_reinsert (t : Table) (k v : Val) :
    ((t.delete k).set k v).keys = (t.delete k).keys ++ [canonical k] := by
  simp [keys_set]

theorem pending_clear_set (bound : i ≤ t.slots.size) (k v : Val) :
    (t.clear.set k v).pending i = [(canonical k, v)] := by
  rw [pending_set (by simpa using bound)]
  simp

/-- A suspended iterator sees a fresh insertion after clear even when
its previous index was greater than the current number of live records. -/
theorem next_clear_set (bound : i ≤ t.slots.size) (k v : Val) :
    (t.clear.set k v).next? i = some (t.slots.size + 1, canonical k, v) := by
  have view := pending_clear_set bound k v
  cases h : (t.clear.set k v).next? i with
  | none => rw [next_none.mp h] at view; contradiction
  | some result =>
    obtain ⟨j, key, value⟩ := result
    obtain ⟨pos, stop, slot, tail⟩ := next_some h
    rw [view] at tail
    have entry := (List.cons.inj tail).1
    simp [slots_set] at stop
    have index : j = t.slots.size + 1 := by
      by_cases ok : j = t.slots.size + 1
      · exact ok
      have lt : j-1 < t.clear.slots.size := by rw [slots_clear]; omega
      simp only [set, has_clear, Bool.false_eq_true, if_false, append, Array.getElem?_push_lt lt] at slot
      rw [← Array.getElem?_eq_getElem lt] at slot
      rw [clear, Array.getElem?_replicate] at slot
      split at slot <;> cases slot
    rw [entry, index]

theorem next_clear_add (bound : i ≤ t.slots.size) (k : Val) :
    (t.clear.add k).next? i = some (t.slots.size + 1, canonical k, canonical k) := by
  have eq : t.clear.add k = t.clear.set k (canonical k) := by simp [add, set]
  rw [eq, next_clear_set bound]

theorem entries_combine (t : Table) (op : Collection.Algebra) (other : Table) :
    (t.combine op other).entries = (t.resultKeys op other).map fun k => (k, k) := by
  simp only [combine, entries, pending, List.toList_toArray, List.drop_zero, List.filterMap_map]
  exact congrFun (List.filterMap_eq_map (f := fun k => (k, k))) _

theorem keys_combine (t : Table) (op : Collection.Algebra) (other : Table) :
    (t.combine op other).keys = t.resultKeys op other := by
  simp [keys, entries_combine, Function.comp_def]

theorem values_combine (t : Table) (op : Collection.Algebra) (other : Table) :
    (t.combine op other).values = t.resultKeys op other := by
  simp [values, entries_combine, Function.comp_def]

private theorem has_filter (t : Table) (q : Val) (p : Val → Bool)
    (stable : ∀ k, q.sameValueZero k = true → p q = p k) :
    (t.keys.filter p).any q.sameValueZero = (t.has q && p q) := by
  rw [has_keys, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨k, ⟨h, e⟩, eq⟩
    exact ⟨⟨k, h, eq⟩, (stable k eq).trans e⟩
  · rintro ⟨⟨k, h, eq⟩, e⟩
    exact ⟨k, ⟨h, (stable k eq).symm.trans e⟩, eq⟩

private theorem has_keep (t u : Table) (q : Val) :
    (t.keys.filter u.has).any q.sameValueZero = (t.has q && u.has q) :=
  has_filter t q _ (fun _ eq => has_congr eq u)

private theorem has_skip (t u : Table) (q : Val) :
    (t.keys.filter fun x => !u.has x).any q.sameValueZero = (t.has q && !u.has q) :=
  has_filter t q _ (fun _ eq => congrArg Bool.not (has_congr eq u))

theorem has_combine (t : Table) (op : Collection.Algebra) (u : Table) (q : Val) :
    (t.combine op u).has q =
      match op with
      | .union => t.has q || u.has q
      | .intersection => t.has q && u.has q
      | .difference => t.has q && !u.has q
      | .symmetricDifference => t.has q != u.has q := by
  rw [has_keys, keys_combine]
  cases op <;> simp only [resultKeys]
  · rw [List.any_append, has_skip, ← has_keys]
    cases t.has q <;> simp
  · split
    · exact has_keep t u q
    · rw [has_keep, Bool.and_comm]
  · exact has_skip t u q
  · rw [List.any_append, has_skip, has_skip]
    cases t.has q <;> cases u.has q <;> rfl

theorem subset_iff (t u : Table) :
    t.relate .isSubsetOf u = true ↔ ∀ q, t.has q = true → u.has q = true := by
  rw [relate, List.all_eq_true]
  constructor
  · intro h q hit
    rw [has_keys] at hit
    obtain ⟨k, mem, eq⟩ := List.any_eq_true.mp hit
    exact (has_congr eq u).trans (h k mem)
  · exact fun h k mem => h k (has_of_mem mem)

theorem superset_iff (t u : Table) :
    t.relate .isSupersetOf u = true ↔ ∀ q, u.has q = true → t.has q = true :=
  subset_iff u t

theorem disjoint_iff (t u : Table) :
    t.relate .isDisjointFrom u = true ↔ ∀ q, t.has q = true → u.has q = false := by
  simp only [relate, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true]
  constructor
  · intro h q hit
    rw [has_keys] at hit
    obtain ⟨k, mem, eq⟩ := List.any_eq_true.mp hit
    exact (has_congr eq u).trans (h k mem)
  · exact fun h k mem => h k (has_of_mem mem)

/-- All tables obtained through the public operations have unique,
canonical live keys. Tombstones are omitted from this invariant. -/
def ValidKeys (xs : List Val) : Prop := xs.Nodup ∧ ∀ k ∈ xs, canonical k = k

def Valid (t : Table) : Prop := ValidKeys t.keys

@[simp] theorem valid_empty : empty.Valid := by simp [Valid, ValidKeys, keys, entries]

@[simp] theorem valid_clear (t : Table) : t.clear.Valid := by simp [Valid, ValidKeys]

theorem Valid.has_iff (h : t.Valid) (q : Val) : t.has q = true ↔ canonical q ∈ t.keys := by
  rw [has_keys, List.any_eq_true]
  constructor
  · rintro ⟨k, mem, eq⟩
    rw [(same_iff _ _).mp eq, h.2 _ mem]
    exact mem
  · exact fun mem => ⟨canonical q, mem, by simp⟩

private theorem valid_insert (h : t.Valid) (k : Val) :
    ValidKeys (if t.has k then t.keys else t.keys ++ [canonical k]) := by
  split
  · exact h
  next miss =>
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨h.1, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy eq
      apply miss
      apply (h.has_iff k).mpr
      rw [← List.mem_singleton.mp hy, ← eq]
      exact hx
    · intro x mem
      rcases List.mem_append.mp mem with left | right
      · exact h.2 x left
      · rw [List.mem_singleton.mp right, canonical_idem]

theorem Valid.set (h : t.Valid) (k v : Val) : (t.set k v).Valid := by
  rw [Valid, keys_set]
  exact valid_insert h k

theorem Valid.add (h : t.Valid) (k : Val) : (t.add k).Valid := by
  rw [Valid, keys_add]
  exact valid_insert h k

theorem ValidKeys.filter {xs : List Val} (h : ValidKeys xs) (p : Val → Bool) :
    ValidKeys (xs.filter p) :=
  ⟨h.1.filter p, fun k mem => h.2 k (List.mem_filter.mp mem).1⟩

theorem Valid.delete (h : t.Valid) (k : Val) : (t.delete k).Valid := by
  rw [Valid, keys_delete]
  exact ValidKeys.filter h _

private theorem valid_join {xs : List Val} {u : Table}
    (left : ValidKeys xs) (right : u.Valid) (t : Table)
    (seen : ∀ k ∈ xs, k ∈ t.keys) :
    ValidKeys (xs ++ u.keys.filter fun k => !t.has k) := by
  have extra := ValidKeys.filter right (fun k => !t.has k)
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨left.1, extra.1, ?_⟩
    rintro x hx y hy rfl
    have miss := (List.mem_filter.mp hy).2
    simp [has_of_mem (seen x hx)] at miss
  · intro k mem
    exact (List.mem_append.mp mem).elim (left.2 k) (extra.2 k)

theorem Valid.combine {u : Table} (h : t.Valid) (op : Collection.Algebra)
    (other : u.Valid) : (t.combine op u).Valid := by
  rw [Valid, keys_combine]
  cases op with
  | union => exact valid_join h other t (fun _ mem => mem)
  | difference => exact ValidKeys.filter h _
  | intersection =>
    rw [resultKeys]
    split
    · exact ValidKeys.filter h _
    · exact ValidKeys.filter other _
  | symmetricDifference =>
    exact valid_join (ValidKeys.filter h _) other t (fun _ mem => (List.mem_filter.mp mem).1)

theorem valid_ofKeys (xs : List Val) : (ofKeys xs).Valid := by
  have go (l : List Val) (t : Table) (h : t.Valid) : (l.foldl add t).Valid := by
    induction l generalizing t with
    | nil => exact h
    | cons k _ ih => exact ih _ (h.add k)
  exact go xs empty valid_empty

theorem valid_ofEntries (xs : List Entry) : (ofEntries xs).Valid := by
  have go (l : List Entry) (t : Table) (h : t.Valid) :
      (l.foldl (fun acc e => acc.set e.1 e.2) t).Valid := by
    induction l generalizing t with
    | nil => exact h
    | cons e _ ih => exact ih _ (h.set e.1 e.2)
  exact go xs empty valid_empty

/-- Duplicate Map keys retain the same first-insertion order as Set
construction from the input keys. -/
theorem keys_ofEntries (xs : List Entry) :
    (ofEntries xs).keys = (ofKeys (xs.map Prod.fst)).keys := by
  have go (l : List Entry) (a b : Table) (same : a.keys = b.keys) :
      (l.foldl (fun acc e => acc.set e.1 e.2) a).keys =
        ((l.map Prod.fst).foldl add b).keys := by
    induction l generalizing a b with
    | nil => exact same
    | cons e tail ih =>
      rw [List.foldl_cons, List.map_cons, List.foldl_cons]
      apply ih
      rw [keys_set, keys_add, has_keys, has_keys, same]
  exact go xs empty empty rfl

def SetForm (t : Table) : Prop := ∀ e ∈ t.entries, e.1 = e.2

@[simp] theorem set_empty : empty.SetForm := by simp [SetForm, entries]

@[simp] theorem set_clear (t : Table) : t.clear.SetForm := by simp [SetForm, entries]

theorem SetForm.add (h : t.SetForm) (k : Val) : (t.add k).SetForm := by
  rw [SetForm, entries_add]
  split
  · exact h
  · intro e mem
    rcases List.mem_append.mp mem with old | fresh
    · exact h e old
    · rw [List.mem_singleton.mp fresh]

theorem SetForm.delete (h : t.SetForm) (k : Val) : (t.delete k).SetForm := by
  intro e mem
  rw [entries_delete] at mem
  exact h e (List.mem_filter.mp mem).1

theorem set_combine (t : Table) (op : Collection.Algebra) (u : Table) :
    (t.combine op u).SetForm := by
  intro e mem
  rw [entries_combine] at mem
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
  rfl

theorem set_ofKeys (xs : List Val) : (ofKeys xs).SetForm := by
  have go (l : List Val) (t : Table) (h : t.SetForm) : (l.foldl add t).SetForm := by
    induction l generalizing t with
    | nil => exact h
    | cons k _ ih => exact ih _ (h.add k)
  exact go xs empty set_empty

theorem SetForm.values (h : t.SetForm) : t.values = t.keys :=
  List.map_congr_left (fun e mem => (h e mem).symm)

theorem SetForm.next (h : t.SetForm) (step : t.next? i = some (j, k, v)) : k = v := by
  apply h (k, v)
  obtain ⟨_, _, slot, _⟩ := next_some step
  simp only [entries, pending, List.drop_zero]
  apply List.mem_filterMap.mpr
  exact ⟨some (k, v), List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact slot), rfl⟩

theorem size_keys (t : Table) : t.size = t.keys.length := by simp [size, keys]

private theorem filter_size {xs : List Val} (unique : xs.Nodup) (k : Val) :
    (xs.filter fun x => x != k).length + (if k ∈ xs then 1 else 0) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨new, tail⟩ := List.nodup_cons.mp unique
    specialize ih tail
    by_cases eq : x = k
    · subst x
      rw [if_neg new, Nat.add_zero] at ih
      simp [ih]
    · simp [eq, Ne.symm eq]
      omega

theorem Valid.size_delete (h : t.Valid) (k : Val) :
    (t.delete k).size = if t.has k then t.size - 1 else t.size := by
  have erased : (t.delete k).keys = t.keys.filter fun x => x != canonical k := by
    rw [keys_delete]
    apply List.filter_congr
    intro x mem
    rw [Bool.eq_iff_iff]
    simp [← Bool.not_eq_true, same_iff, h.2 x mem]
    exact ne_comm
  have count := filter_size h.1 (canonical k)
  rw [size_keys, erased, size_keys]
  simp only [h.has_iff]
  by_cases present : canonical k ∈ t.keys <;> simp only [present, if_true, if_false] at count ⊢ <;> omega

private theorem scan_map (a : Array Slot) (f : Entry → Entry) (n i : Nat) :
    scan (a.map (Option.map f)) n i =
      (scan a n i).map (fun result => (result.1, f result.2)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scan, scan, Array.getElem?_map]
    cases a[i]? with
    | none => rfl
    | some slot =>
      cases slot with
      | none => exact ih _
      | some => rfl

/-- A value change at a pending key is immediately visible at its original
position. No other pending key moves, and no visited key is yielded again. -/
theorem next_overwrite (present : t.has k = true) (v : Val) (i : Nat) :
    (t.set k v).next? i =
      (t.next? i).map (fun result => (result.1, overwrite k v result.2)) := by
  simp only [set, present, if_true, next?, Array.size_map, scan_map]

theorem pending_sublist (t : Table) (i : Nat) : (t.pending i).Sublist t.entries := by
  simp only [entries, pending, List.drop_zero]
  exact (List.drop_sublist i _).filterMap _

theorem next_present (step : t.next? i = some (j, k, v)) : k ∈ t.keys := by
  have view := (t.pending_sublist i).map Prod.fst
  rw [(next_some step).2.2.2] at view
  exact view.subset (by simp)

theorem Valid.visited (h : t.Valid) (step : t.next? i = some (j, k, v)) :
    ∀ e ∈ t.pending j, k.sameValueZero e.1 = false := by
  have nodup := ((t.pending_sublist i).map Prod.fst).nodup h.1
  rw [(next_some step).2.2.2, List.map_cons, List.nodup_cons] at nodup
  intro e mem
  have different : k ≠ e.1 := fun eq => nodup.1 (List.mem_map.mpr ⟨_, mem, eq.symm⟩)
  have old : e.1 ∈ t.keys := List.mem_map.mpr ⟨e, (t.pending_sublist j).subset mem, rfl⟩
  simp [← Bool.not_eq_true, same_iff, h.2 k (next_present step), h.2 _ old, different]

/-- During a callback, replacing the entry just yielded leaves the
remaining iteration unchanged. Deleting and reinserting the very same
object, symbol or primitive causes one more visit at the end. -/
theorem Valid.edit_current (h : t.Valid) (step : t.next? i = some (j, k, v)) (x : Val) :
    (t.set k x).pending j = t.pending j ∧
    ((t.delete k).set k x).pending j = t.pending j ++ [(k, x)] := by
  have bound := (next_some step).2.1
  have key := next_present step
  rw [pending_set bound, if_pos (has_of_mem key), pending_reinsert bound, h.2 k key]
  constructor
  · apply Eq.trans _ (List.map_id _)
    exact List.map_congr_left (fun e mem => by simp [overwrite, h.visited step e mem])
  · have skip : (t.pending j).filter (fun e => !k.sameValueZero e.1) = t.pending j :=
      List.filter_eq_self.mpr (fun e mem => by simp [h.visited step e mem])
    rw [skip]

-- Distinct object and symbol identities, even with the same numeric id.
example : (ofKeys [.obj 1, .sym 1, .obj 2, .obj 1, .sym 1]).keys = [.obj 1, .sym 1, .obj 2] :=
  by decide +kernel

-- Both signs denote one key. The last value retains the original sign.
example : ((empty.set (.prim (.number .negZero)) .undefined).set
    (.prim (.number .zero)) (.prim (.number .negZero))).entries =
    [(.prim (.number .zero), .prim (.number .negZero))] := by decide +kernel

example : (ofKeys [.prim (.number .nan), .prim (.number .nan)]).size = 1 := by decide +kernel
example : (empty.set .null .undefined).get? .null = some .undefined := by decide +kernel

private def sample := ofEntries [(.obj 1, .null), (.obj 2, .undefined), (.sym 3, .sym 4)]

example : sample.next? 0 = some (1, .obj 1, .null) := by decide +kernel
example : ((sample.delete (.obj 2)).set (.obj 2) (.obj 5)).next? 1 =
    some (3, .sym 3, .sym 4) := by decide +kernel
example : ((sample.delete (.obj 2)).set (.obj 2) (.obj 5)).next? 3 =
    some (4, .obj 2, .obj 5) := by decide +kernel
example : (sample.clear.set .null .undefined).next? 2 = some (4, .null, .undefined) :=
  by decide +kernel
example : (sample.clear.set .null .undefined).step (sample.step (some 3)).1 = (none, none) :=
  by decide +kernel

example : ((ofKeys [.sym 3, .obj 1, .obj 2]).combine .intersection sample).keys =
    [.sym 3, .obj 1, .obj 2] := by decide +kernel
example : ((ofKeys [.sym 3, .obj 1, .obj 2, .null]).combine .intersection sample).keys =
    [.obj 1, .obj 2, .sym 3] := by decide +kernel

end Table
end Leaner.Source.Heap
