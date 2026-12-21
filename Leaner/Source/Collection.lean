import Leaner.Source.ArrayOps

/-!
ECMA-262 2025 §§24.1, 24.2 and 24.5.1 on local collections of primitives
with pristine intrinsics. A private Set slot stores keys in insertion order.
A private Map slot alternates key, value, key, value. Only keys normalize
negative zero. An undefined Map value still belongs to a present entry.

The caller evaluates arguments, consumes iterables and manages object identity.
The ordered views below are snapshots. Compacting a deleted entry assumes no
live iterator can observe its old position. Set operations receive two valid
ordered sets, where the second may be the keys of a Map.
-/
namespace Leaner.Source.Collection

inductive Kind where
  | set | map
  deriving Repr, DecidableEq

inductive Algebra where
  | union | intersection | difference | symmetricDifference
  deriving Repr, DecidableEq

inductive Relation where
  | isSubsetOf | isSupersetOf | isDisjointFrom
  deriving Repr, DecidableEq

private abbrev Entry := Value × Value

/-- CanonicalizeKeyedCollectionKey. The sign of zero is observable when
a key is enumerated, even though lookup uses SameValueZero. -/
def canonical : Value → Value
  | .number n => .number (if n.isZero then .zero else n)
  | v => v

private def pairs : List Value → List Entry
  | [] => []
  | [k] => [(k, .undefined)]
  | k :: v :: xs => (k, v) :: pairs xs

private def flatten (entries : List Entry) : List Value :=
  entries.flatMap fun e => [e.1, e.2]

def keys (kind : Kind) (xs : List Value) : List Value :=
  match kind with
  | .set => xs
  | .map => (pairs xs).map Prod.fst

def values (kind : Kind) (xs : List Value) : List Value :=
  match kind with
  | .set => xs
  | .map => (pairs xs).map Prod.snd

def size (kind : Kind) (xs : List Value) : Value :=
  .number (.ofNat (match kind with
    | .set => xs.length
    | .map => (xs.length + 1) / 2))

def has (kind : Kind) (xs : List Value) (key : Value) : Bool :=
  (keys kind xs).any key.sameValueZero

private def lookup : List Entry → Value → Option Value
  | [], _ => none
  | (k, v) :: rest, key => if key.sameValueZero k then some v else lookup rest key

def get (xs : List Value) (key : Value) : Value :=
  (lookup (pairs xs) key).getD .undefined

def clear (_ : List Value) : List Value := []

/-- The Boolean result of delete is `has kind xs key` before this edit. -/
def delete (kind : Kind) (xs : List Value) (key : Value) : List Value :=
  match kind with
  | .set => xs.filter (fun k => !key.sameValueZero k)
  | .map => flatten ((pairs xs).filter fun e => !key.sameValueZero e.1)

def add (xs : List Value) (key : Value) : List Value :=
  if has .set xs key then xs else xs ++ [canonical key]

-- An overwrite updates only the value at the first insertion position.
private def put : List Entry → Entry → List Entry
  | [], (k, v) => [(canonical k, v)]
  | (old, w) :: rest, (k, v) =>
    if k.sameValueZero old then (old, v) :: rest else (old, w) :: put rest (k, v)

def set (xs : List Value) (key value : Value) : List Value :=
  flatten (put (pairs xs) (key, value))

/-- For Map construction the caller supplies [key₁, value₁, key₂, value₂, …],
padding each short entry with undefined after evaluating all its expressions.
A final unpaired key also receives undefined. -/
def ofList (kind : Kind) (xs : List Value) : List Value :=
  match kind with
  | .set => xs.foldl add []
  | .map => flatten ((pairs xs).foldl put [])

/-- Only intersection chooses the smaller collection's iteration order,
using the receiver's order on ties. No user-defined set-like hooks run. -/
def combine (op : Algebra) (left right : List Value) : List Value :=
  match op with
  | .union => left ++ right.filter (fun x => !has .set left x)
  | .intersection =>
    if left.length ≤ right.length then left.filter (has .set right)
    else right.filter (has .set left)
  | .difference => left.filter (fun x => !has .set right x)
  | .symmetricDifference =>
    left.filter (fun x => !has .set right x) ++ right.filter (fun x => !has .set left x)

def relate (op : Relation) (left right : List Value) : Bool :=
  match op with
  | .isSubsetOf => left.all (has .set right)
  | .isSupersetOf => right.all (has .set left)
  | .isDisjointFrom => !(left.any (has .set right))

@[simp] theorem canonical_idem (x : Value) : canonical (canonical x) = canonical x := by
  cases x with
  | number n =>
    by_cases h : n.isZero <;> simp [canonical, h]
  | _ => rfl

/-- Lean equality on canonicalized primitive keys implements SameValueZero,
including NaN and both signs of zero. -/
theorem same_iff (x y : Value) :
    x.sameValueZero y = true ↔ canonical x = canonical y := by
  cases x <;> cases y <;> simp [Value.sameValueZero, Value.strictEq, canonical]
  rename_i m n
  cases m <;> cases n <;>
    simp [JS.Number.strictEq, JS.Number.sameValue, JS.Number.isNaN, JS.Number.isZero,
      JS.Number.zero] <;> split <;> simp_all [Fin.ext_iff]
  all_goals split <;> simp_all [Fin.ext_iff]
  omega

@[simp] theorem same_canonical (q k : Value) :
    q.sameValueZero (canonical k) = q.sameValueZero k := by
  rw [Bool.eq_iff_iff]
  simp [same_iff]

private theorem same_right {x y : Value} (h : x.sameValueZero y = true) (q : Value) :
    q.sameValueZero x = q.sameValueZero y := by
  rw [Bool.eq_iff_iff]
  simp [same_iff, (same_iff x y).mp h]

theorem has_congr {q k : Value} (h : q.sameValueZero k = true)
    (kind : Kind) (xs : List Value) :
    has kind xs q = has kind xs k := by
  rw [Bool.eq_iff_iff]
  simp [has, same_iff, (same_iff q k).mp h]

private theorem pairs_flatten (entries : List Entry) :
    pairs (flatten entries) = entries := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    change (e.1, e.2) :: pairs (flatten rest) = e :: rest
    rw [ih]

private theorem pairs_length (xs : List Value) : (pairs xs).length = (xs.length + 1) / 2 := by
  match xs with
  | [] | [_] => simp [pairs]
  | _ :: _ :: rest =>
    rw [pairs, List.length_cons, pairs_length rest]
    simp only [List.length_cons]
    omega

theorem size_keys (kind : Kind) (xs : List Value) :
    size kind xs = .number (.ofNat (keys kind xs).length) := by
  cases kind <;> simp [size, keys, pairs_length]

theorem values_length (kind : Kind) (xs : List Value) :
    (values kind xs).length = (keys kind xs).length := by
  cases kind <;> simp [keys, values]

theorem has_add (xs : List Value) (k q : Value) :
    has .set (add xs k) q = (has .set xs q || q.sameValueZero k) := by
  unfold add
  split
  next h =>
    cases e : q.sameValueZero k
    · simp
    · simp [has_congr e, h]
  next => simp [has, keys]

private theorem add_cons (x : Value) (xs : List Value) (k : Value) :
    add (x :: xs) k = x :: (if k.sameValueZero x then xs else add xs k) := by
  cases h : k.sameValueZero x <;> simp [add, has, keys, h]
  split <;> rfl

private theorem keys_put (entries : List Entry) (k v : Value) :
    (put entries (k, v)).map Prod.fst = add (entries.map Prod.fst) k := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨old, w⟩ := e
    cases h : k.sameValueZero old <;> simp [put, h, add_cons, ih]

/-- Writing to a Map only appends a key on its first insertion. -/
theorem keys_set (xs : List Value) (k v : Value) :
    keys .map (set xs k v) = add (keys .map xs) k := by
  simp [keys, set, pairs_flatten, keys_put]

theorem has_set (xs : List Value) (k v q : Value) :
    has .map (set xs k v) q = (has .map xs q || q.sameValueZero k) := by
  change has .set (keys .map (set xs k v)) q = _
  rw [keys_set, has_add]
  rfl

private theorem lookup_put (entries : List Entry) (k v q : Value) :
    lookup (put entries (k, v)) q =
      if q.sameValueZero k then some v else lookup entries q := by
  induction entries with
  | nil => simp [put, lookup]
  | cons e rest ih =>
    obtain ⟨old, w⟩ := e
    by_cases h : k.sameValueZero old = true
    · simp [put, h, lookup, same_right h]
      split <;> rfl
    · by_cases seen : q.sameValueZero old = true
      · have miss : ¬q.sameValueZero k = true := by
          rw [same_iff] at *
          exact fun e => h (e.symm.trans seen)
        simp [put, h, lookup, seen, miss]
      · simp [put, h, lookup, seen, ih]

/-- The value survives exactly, even when it is undefined or negative zero. -/
theorem get_set (xs : List Value) (k v q : Value) :
    get (set xs k v) q = if q.sameValueZero k then v else get xs q := by
  simp only [get, set, pairs_flatten, lookup_put]
  split <;> rfl

theorem get_set_self (xs : List Value) (k v : Value) :
    get (set xs k v) k = v := by simp [get_set, Value.sameValueZero_self]

private theorem keys_fold (entries acc : List Entry) :
    (entries.foldl put acc).map Prod.fst =
      (entries.map Prod.fst).foldl add (acc.map Prod.fst) := by
  induction entries generalizing acc with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨k, v⟩ := e
    simp [ih, keys_put]

/-- Both constructors retain the position of each key's first occurrence. -/
theorem keys_ofList (kind : Kind) (xs : List Value) :
    keys kind (ofList kind xs) = ofList .set (keys kind xs) := by
  cases kind <;> simp [keys, ofList, pairs_flatten, keys_fold]

theorem has_ofList (kind : Kind) (xs : List Value) (q : Value) :
    has kind (ofList kind xs) q = has kind xs q := by
  have fold (ys acc : List Value) :
      has .set (ys.foldl add acc) q = (has .set acc q || has .set ys q) := by
    induction ys generalizing acc with
    | nil => simp [has, keys]
    | cons y ys ih =>
      rw [List.foldl_cons, ih, has_add, Bool.or_assoc]
      rfl
  change has .set (keys kind (ofList kind xs)) q = _
  rw [keys_ofList, ofList, fold]
  rfl

private theorem pairs_append (xs ys : List Value) (even : xs.length % 2 = 0) :
    pairs (xs ++ ys) = pairs xs ++ pairs ys := by
  match xs with
  | [] => rfl
  | [_] => simp at even
  | k :: v :: rest =>
    simp only [List.length_cons] at even
    simp only [List.cons_append, pairs]
    rw [pairs_append rest ys (by omega)]

/-- Each new pair during construction acts exactly like Map.prototype.set. -/
theorem ofList_map_append (xs : List Value) (k v : Value) (even : xs.length % 2 = 0) :
    ofList .map (xs ++ [k, v]) = set (ofList .map xs) k v := by
  simp [ofList, pairs_append xs _ even, List.foldl_append, pairs, set, pairs_flatten]

theorem keys_delete (kind : Kind) (xs : List Value) (k : Value) :
    keys kind (delete kind xs k) = (keys kind xs).filter (fun x => !k.sameValueZero x) := by
  cases kind with
  | set => rfl
  | map =>
    simp only [keys, delete, pairs_flatten, List.filter_map, Function.comp_def]

private theorem has_filter (xs : List Value) (q : Value) (p : Value → Bool)
    (stable : ∀ k, q.sameValueZero k = true → p q = p k) :
    has .set (xs.filter p) q = (has .set xs q && p q) := by
  rw [Bool.eq_iff_iff]
  simp only [has, keys, List.any_eq_true, List.mem_filter, Bool.and_eq_true]
  constructor
  · rintro ⟨k, ⟨h, e⟩, eq⟩
    exact ⟨⟨k, h, eq⟩, (stable k eq).trans e⟩
  · rintro ⟨⟨k, h, eq⟩, e⟩
    exact ⟨k, ⟨h, (stable k eq).symm.trans e⟩, eq⟩

theorem has_delete (kind : Kind) (xs : List Value) (k q : Value) :
    has kind (delete kind xs k) q = (has kind xs q && !k.sameValueZero q) := by
  change has .set (keys kind (delete kind xs k)) q = _
  rw [keys_delete, has_filter]
  · rfl
  · intro key eq
    simp [same_right eq]

@[simp] theorem has_delete_self (kind : Kind) (xs : List Value) (k : Value) :
    has kind (delete kind xs k) k = false := by simp [has_delete, Value.sameValueZero_self]

/-- Reinsertion after deleting a key places it last. -/
theorem keys_reinsert (xs : List Value) (k v : Value) :
    keys .map (set (delete .map xs k) k v) = keys .map (delete .map xs k) ++ [canonical k] := by
  rw [keys_set, add]
  change (if has .map (delete .map xs k) k then _ else _) = _
  simp

private theorem has_append (xs ys : List Value) (q : Value) :
    has .set (xs ++ ys) q = (has .set xs q || has .set ys q) := by
  simp [has, keys]

private theorem has_keep (xs ys : List Value) (q : Value) :
    has .set (xs.filter (has .set ys)) q = (has .set xs q && has .set ys q) :=
  has_filter xs q _ (fun _ eq => has_congr eq .set ys)

private theorem has_skip (xs ys : List Value) (q : Value) :
    has .set (xs.filter fun x => !has .set ys x) q = (has .set xs q && !has .set ys q) :=
  has_filter xs q _ (fun _ eq => congrArg Bool.not (has_congr eq .set ys))

/-- Membership in every result depends only on membership in the two
operands. This holds whichever operand determines intersection order. -/
theorem has_combine (op : Algebra) (left right : List Value) (q : Value) :
    has .set (combine op left right) q =
      match op with
      | .union => has .set left q || has .set right q
      | .intersection => has .set left q && has .set right q
      | .difference => has .set left q && !has .set right q
      | .symmetricDifference => has .set left q != has .set right q := by
  cases op <;> simp only [combine]
  · rw [has_append, has_skip]
    cases has .set left q <;> simp
  · split <;> simp [has_keep, Bool.and_comm]
  · exact has_skip left right q
  · rw [has_append, has_skip, has_skip]
    cases has .set left q <;> cases has .set right q <;> rfl

theorem has_of_mem {xs : List Value} {k : Value} (h : k ∈ xs) :
    has .set xs k = true :=
  List.any_eq_true.mpr ⟨k, h, k.sameValueZero_self⟩

theorem subset_iff (xs ys : List Value) :
    relate .isSubsetOf xs ys = true ↔
      ∀ q, has .set xs q = true → has .set ys q = true := by
  rw [relate, List.all_eq_true]
  constructor
  · intro h q hit
    obtain ⟨k, mem, eq⟩ := List.any_eq_true.mp hit
    exact (has_congr eq .set ys).trans (h k mem)
  · exact fun h k mem => h k (has_of_mem mem)

theorem superset_iff (xs ys : List Value) :
    relate .isSupersetOf xs ys = true ↔
      ∀ q, has .set ys q = true → has .set xs q = true := subset_iff ys xs

theorem disjoint_iff (xs ys : List Value) :
    relate .isDisjointFrom xs ys = true ↔
      ∀ q, has .set xs q = true → has .set ys q = false := by
  simp only [relate, Bool.not_eq_true', List.any_eq_false, Bool.not_eq_true]
  constructor
  · intro h q hit
    obtain ⟨k, mem, eq⟩ := List.any_eq_true.mp hit
    exact (has_congr eq .set ys).trans (h k mem)
  · exact fun h k mem => h k (has_of_mem mem)

/-- Storage invariant on the ordered keys of both Set and Map. -/
def ValidKeys (xs : List Value) : Prop :=
  xs.Nodup ∧ ∀ k ∈ xs, canonical k = k

theorem ValidKeys.add {xs : List Value} (valid : ValidKeys xs) (k : Value) :
    ValidKeys (Collection.add xs k) := by
  unfold Collection.add
  split
  · exact valid
  next miss =>
    constructor
    · apply List.pairwise_append.mpr
      refine ⟨valid.1, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy eq
      have e := eq.trans (List.mem_singleton.mp hy)
      apply miss
      apply List.any_eq_true.mpr
      refine ⟨x, hx, ?_⟩
      rw [same_iff, valid.2 x hx]
      exact e.symm
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact valid.2 x h
      · rw [List.mem_singleton.mp h, canonical_idem]

theorem valid_ofList (kind : Kind) (xs : List Value) :
    ValidKeys (keys kind (ofList kind xs)) := by
  have go (ys acc : List Value) (h : ValidKeys acc) : ValidKeys (ys.foldl add acc) := by
    induction ys generalizing acc with
    | nil => exact h
    | cons k rest ih => exact ih _ (h.add k)
  rw [keys_ofList]
  exact go _ [] (by simp [ValidKeys])

theorem ValidKeys.filter {xs : List Value} (valid : ValidKeys xs) (p : Value → Bool) :
    ValidKeys (xs.filter p) :=
  ⟨valid.1.filter p, fun k h => valid.2 k (List.mem_filter.mp h).1⟩

theorem valid_delete {kind : Kind} {xs : List Value} (valid : ValidKeys (keys kind xs))
    (k : Value) : ValidKeys (keys kind (delete kind xs k)) := by
  rw [keys_delete]
  exact valid.filter _

theorem valid_set {xs : List Value} (valid : ValidKeys (keys .map xs)) (k v : Value) :
    ValidKeys (keys .map (set xs k v)) := by
  rw [keys_set]
  exact valid.add _

private theorem append_new {xs ys : List Value} (left : ValidKeys xs)
    (right : ValidKeys ys) (seen : List Value) (subset : ∀ x ∈ xs, x ∈ seen) :
    ValidKeys (xs ++ ys.filter (fun k => !has .set seen k)) := by
  have extra := right.filter (fun k => !has .set seen k)
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨left.1, extra.1, ?_⟩
    rintro x hx y hy rfl
    have hit := has_of_mem (subset x hx)
    have miss := (List.mem_filter.mp hy).2
    simp [hit] at miss
  · intro x h
    exact (List.mem_append.mp h).elim (left.2 x) (extra.2 x)

theorem valid_combine {xs ys : List Value} (op : Algebra)
    (left : ValidKeys xs) (right : ValidKeys ys) :
    ValidKeys (combine op xs ys) := by
  cases op with
  | union => exact append_new left right xs (fun _ h => h)
  | difference => exact left.filter _
  | intersection =>
    rw [combine]
    split
    · exact left.filter _
    · exact right.filter _
  | symmetricDifference =>
    exact append_new (left.filter _) right xs (fun _ h => (List.mem_filter.mp h).1)

private theorem lookup_has (entries : List Entry) (k : Value) :
    (lookup entries k).isSome = (entries.map Prod.fst).any k.sameValueZero := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨key, value⟩ := e
    cases h : k.sameValueZero key <;> simp [lookup, h, ih]

theorem get_miss (xs : List Value) (k : Value) (miss : has .map xs k = false) :
    get xs k = .undefined := by
  have h : (lookup (pairs xs) k).isSome = false := (lookup_has _ _).trans miss
  simp at h
  simp [get, h]

theorem get_delete (xs : List Value) (k q : Value) :
    get (delete .map xs k) q = if k.sameValueZero q then .undefined else get xs q := by
  split
  next hit => exact get_miss _ _ (by simp [has_delete, hit])
  next miss =>
    have keep (entries : List Entry) :
        lookup (entries.filter fun e => !k.sameValueZero e.1) q = lookup entries q := by
      induction entries with
      | nil => rfl
      | cons e rest ih =>
        obtain ⟨key, value⟩ := e
        by_cases eq : q.sameValueZero key = true
        · have other : ¬ k.sameValueZero key = true := by rw [← same_right eq]; exact miss
          simp [lookup, eq, other]
        · cases h : k.sameValueZero key <;> simp [h, eq, lookup, ih]
    simp [get, delete, pairs_flatten, keep]

theorem clear_empty (kind : Kind) (xs : List Value) (k : Value) :
    keys kind (clear xs) = [] ∧ values kind (clear xs) = [] ∧
    has kind (clear xs) k = false ∧ size kind (clear xs) = .number .zero := by
  have zero : JS.Number.ofNat 0 = .zero := by decide +kernel
  rw [size_keys]
  cases kind <;> simp [keys, values, has, clear, pairs, zero]

-- SameValueZero never merges different primitive types.
example : ofList .set [.number .negZero, .bigint 0, .number .zero, .bool false,
    .number .nan, .number .nan, .null, .undefined] =
    [.number .zero, .bigint 0, .bool false, .number .nan, .null, .undefined] :=
  by decide +kernel

-- Keep the first position and latest value, including negative zero as a value.
example : ofList .map [.number .negZero, .undefined, .string [0xd800], .bigint 1,
    .number .zero, .number .negZero] =
    [.number .zero, .number .negZero, .string [0xd800], .bigint 1] := by decide +kernel
example : has .map (ofList .map [.number .nan]) (.number .nan) = true := by decide +kernel
example : get (ofList .map [.number .nan]) (.number .nan) = .undefined := by decide +kernel
example : has .map [.null, .bigint 1] (.bigint 1) = false := rfl
example : keys .map (set (delete .map [.null, .undefined, .bigint 1, .null] .null)
    .null (.bool true)) = [.bigint 1, .null] := by decide +kernel

-- Equal sets can have distinct orders. A smaller argument supplies its order.
example : combine .intersection [.null, .undefined] [.undefined, .null] =
    [.null, .undefined] := by decide +kernel
example : combine .intersection [.null, .undefined, .bigint 0] [.undefined, .null] =
    [.undefined, .null] := by decide +kernel
example : combine .symmetricDifference [.null, .undefined] [.undefined, .bigint 0] =
    [.null, .bigint 0] := by decide +kernel

end Leaner.Source.Collection
