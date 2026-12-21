import Leaner.Source.ArrayOps

/-!
ECMA-262 2025 §§23.1.3 and 22.1.3.23 on ordinary dense arrays of
primitives and direct string split calls. Inputs have valid array lengths
and pristine prototypes. Arguments have already been evaluated in order.
The caller handles identity and stores the new contents for mutating
operations. A splice here produces the modified array, discarding the
removed elements.
-/
namespace Leaner.Source.Dense

inductive Op where
  | reverse | slice | fill | copyWithin | «with» | toSpliced | splice | sort
  deriving Repr, DecidableEq

private abbrev Units := List UInt16

-- Sentinels outside the index range suffice for both infinities.
-- NaN and both signs of zero become the integer zero.
private def integer (len : Nat) (v : Value) : Except Fault Int := do
  let .number x ← unary .plus v | throw .typeError
  if let .infinity neg := x then return if neg then -(len : Int) - 1 else len
  return x.truncInt

private def relative (len : Nat) (v : Value) : Except Fault Int := do
  let i ← integer len v
  return if i < 0 then len + i else i

private def endpoint (len : Nat) (v : Value) (fallback : Nat := 0) : Except Fault Nat := do
  if v == .undefined then return fallback
  return min len (← relative len v).toNat

private def arg (args : List Value) (i : Nat) : Value := args[i]?.getD .undefined

-- Take the source segment from the original array before the write so
-- overlapping copyWithin ranges are independent of the direction of travel.
private def overwrite (xs : List Value) (start : Nat) (ys : List Value) : List Value :=
  xs.take start ++ ys.take (xs.length - start) ++ xs.drop (start + ys.length)

private def spliceRange (len : Nat) (args : List Value) : Except Fault (Nat × Nat × List Value) := do
  let start :: rest := args | return (0, 0, [])
  let a ← endpoint len start
  let count :: items := rest | return (a, len - a, [])
  let delete := min (len - a) (← integer len count).toNat
  return (a, delete, items)

def removed (xs args : List Value) : Except Fault (List Value) := do
  let (a, delete, _) ← spliceRange xs.length args
  return (xs.drop a).take delete

private def spliced (xs args : List Value) : Except Fault (List Value) := do
  let len := xs.length
  let (a, delete, items) ← spliceRange len args
  let size := len - delete + items.length
  if size > 0x1fffffffffffff then throw .typeError
  if size > 0xffffffff then throw .rangeError
  return xs.take a ++ items ++ xs.drop (a + delete)

/-- The default comparator orders undefined after every string, even a
string with the spelling "undefined". Compare all other keys as UTF-16. -/
def sortKey : Value → Option (List UInt16)
  | .undefined => none
  | v => some v.text

private def keyLE : Option Units → Option Units → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

def ordered (x y : Value) : Bool := keyLE (sortKey x) (sortKey y)

-- Cache every ToString result once. The sort is stable because ties
-- select the left element during a merge.
private def decorate (x : Value) := (sortKey x, x)
private def byKey (a b : Option Units × Value) := keyLE a.1 b.1

-- List.mergeSort uses well-founded recursion. Use a structural depth
-- bound so the kernel can also check concrete translated executions.
private def mergeBounded {α : Type} (le : α → α → Bool) : Nat → List α → List α → List α
  | 0, l, r => l ++ r
  | _+1, [], r => r
  | _+1, l, [] => l
  | k+1, a::l, b::r =>
    if le a b then a :: mergeBounded le k l (b::r)
    else b :: mergeBounded le k (a::l) r

private theorem mergeBounded_eq {α : Type} (le : α → α → Bool) (k : Nat) (l r : List α)
    (h : l.length + r.length ≤ k) : mergeBounded le k l r = List.merge l r le := by
  induction k generalizing l r with
  | zero => cases l <;> cases r <;> simp_all [mergeBounded]
  | succ k ih =>
    cases l with
    | nil => simp [mergeBounded]
    | cons a l =>
      cases r with
      | nil => simp [mergeBounded]
      | cons b r =>
        rw [mergeBounded, List.merge]
        split <;> congr 1 <;> apply ih <;> simp only [List.length_cons] at * <;> omega

private def sortBounded {α : Type} (le : α → α → Bool) : Nat → List α → List α
  | 0, l => l
  | _+1, [] => []
  | _+1, [a] => [a]
  | k+1, a::b::l =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨a::b::l, rfl⟩
    mergeBounded le (k+1) (sortBounded le k lr.1) (sortBounded le k lr.2)

private theorem sortBounded_eq {α : Type} (le : α → α → Bool) (k : Nat) (l : List α)
    (h : l.length ≤ k) : sortBounded le k l = l.mergeSort le := by
  induction k generalizing l with
  | zero => cases l <;> simp_all [sortBounded]
  | succ k ih =>
    match l with
    | [] | [_] => simp [sortBounded]
    | a::b::xs =>
      let lr := List.MergeSort.Internal.splitInTwo ⟨a::b::xs, rfl⟩
      have h₁ := lr.1.2
      have h₂ := lr.2.2
      simp only [List.length_cons] at h h₁ h₂
      rw [sortBounded, List.mergeSort]
      rw [ih lr.1 (by omega), ih lr.2 (by omega)]
      apply mergeBounded_eq
      simp only [List.length_mergeSort]
      omega

def defaultSort (xs : List Value) : List Value :=
  (sortBounded byKey xs.length (xs.map decorate)).map Prod.snd

example : defaultSort [.string [50], .undefined, .string [49,48]] =
    [.string [49,48], .string [50], .undefined] := by decide +kernel

/-- reverse and sort also supply the contents of toReversed and toSorted.
Omit the comparator or pass undefined to select the default ordering. -/
def apply (op : Op) (xs args : List Value) : Except Fault (List Value) := do
  let len := xs.length
  match op with
  | .reverse => return xs.reverse
  | .slice =>
    let a ← endpoint len (arg args 0)
    let b ← endpoint len (arg args 1) len
    return (xs.drop a).take (b - a)
  | .fill =>
    let a ← endpoint len (arg args 1)
    let b ← endpoint len (arg args 2) len
    return overwrite xs a (List.replicate (b - a) (arg args 0))
  | .copyWithin =>
    let target ← endpoint len (arg args 0)
    let a ← endpoint len (arg args 1)
    let b ← endpoint len (arg args 2) len
    return overwrite xs target ((xs.drop a).take (b - a))
  | .with =>
    let i ← relative len (arg args 0)
    if i < 0 || i ≥ len then throw .rangeError
    return xs.set i.toNat (arg args 1)
  | .toSpliced | .splice => spliced xs args
  | .sort =>
    if arg args 0 != .undefined then throw .typeError
    return defaultSort xs

-- Knuth–Morris–Pratt search for a nonempty literal separator. A mismatch
-- reuses the longest proper prefix that could end immediately before c.
private def advance (sep : Array UInt16) (table : Array Nat) (c : UInt16) (matched : Nat) :
    Nat := go matched matched (Nat.le_refl _)
where go : (fuel k : Nat) → k ≤ fuel → Nat
  | _, 0, _ => if sep[0]? == some c then 1 else 0
  | 0, _ + 1, h => False.elim (by omega)
  | fuel + 1, k + 1, h =>
    if sep[k+1]? == some c then k + 2
    else go fuel (min k (table[k]?.getD 0))
      (Nat.le_trans (Nat.min_le_left _ _) (Nat.le_of_succ_le_succ h))

private def failures (sep : Array UInt16) : Units → Nat → Array Nat → Array Nat
  | [], _, table => table
  | c :: rest, matched, table =>
    let n := advance sep table c matched
    failures sep rest n (table.push n)

-- Accumulate the current field in reverse order. At a match, remove the
-- separator and restart at zero so successive matches never overlap.
private def fields (sep : Array UInt16) (table : Array Nat) :
    Units → Nat → Nat → Units → List Value → List Value
  | _, 0, _, _, out => out.reverse
  | [], _ + 1, _, part, out => (.string part.reverse :: out).reverse
  | c :: cs, limit + 1, matched, part, out =>
    let n := advance sep table c matched
    if n == sep.size then
      let field := (part.drop (sep.size - 1)).reverse
      fields sep table cs limit 0 [] (.string field :: out)
    else fields sep table cs (limit + 1) n (c :: part) out

private def splitLimit : Value → Except Fault Nat
  | .undefined => .ok 0xffffffff
  | v => do
    let .number n ← unary .plus v | throw .typeError
    return n.toUint32

private def splitFields (input : Units) (separator : Value) (count : Nat) : List Value :=
  if count = 0 then [] else
  if separator == .undefined then [.string input] else
  let sep := separator.text
  if sep.isEmpty then (input.take count).map (fun c => .string [c]) else
  let units := sep.toArray
  fields units (failures units sep.tail 0 #[0]) input count 0 [] []

/-- Direct method call on a string primitive, with no Symbol.split
overrides. An empty separator divides a surrogate pair into two strings. -/
def split (s separator limit : Value) : Except Fault (List Value) := do
  let .string input := s | throw .typeError
  return splitFields input separator (← splitLimit limit)

/-! Caching sort keys preserves the exact order of a stable sort on the
values themselves, even when different types have the same spelling. -/

theorem defaultSort_eq (xs : List Value) : defaultSort xs = xs.mergeSort ordered := by
  have cached : (xs.mergeSort ordered).map decorate = (xs.map decorate).mergeSort byKey :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  rw [defaultSort, sortBounded_eq _ _ _ (by simp), ← cached, List.map_map]
  exact List.map_id _

theorem defaultSort_perm (xs : List Value) : (defaultSort xs).Perm xs := by
  rw [defaultSort_eq]
  exact List.mergeSort_perm _ _

section

-- Order instances for the lexicographic comparison of UTF-16 units.
local instance : Std.Irrefl (fun a b : UInt16 => a < b) := ⟨UInt16.lt_irrefl⟩
local instance : Std.Asymm (fun a b : UInt16 => a < b) := ⟨fun _ _ => UInt16.lt_asymm⟩
local instance : Std.Antisymm (fun a b : UInt16 => ¬ a < b) :=
  ⟨fun _ _ h g => UInt16.le_antisymm (UInt16.not_lt.mp g) (UInt16.not_lt.mp h)⟩
local instance : Trans (α := UInt16) (β := UInt16) (γ := UInt16)
    (fun a b => ¬ a < b) (fun a b => ¬ a < b) (fun a b => ¬ a < b) :=
  ⟨fun h g => UInt16.not_lt.mpr (UInt16.le_trans (UInt16.not_lt.mp g) (UInt16.not_lt.mp h))⟩
local instance : Std.Total (fun a b : UInt16 => ¬ a < b) :=
  ⟨fun a b => (UInt16.le_total b a).imp UInt16.not_lt.mpr UInt16.not_lt.mpr⟩

private theorem ordered_trans (a b c : Value) :
    ordered a b → ordered b c → ordered a c := by
  unfold ordered
  cases sortKey a <;> cases sortKey b <;> cases sortKey c <;> simp [keyLE]
  exact List.le_trans

private theorem ordered_total (a b : Value) : (ordered a b || ordered b a) = true := by
  unfold ordered
  cases sortKey a <;> cases sortKey b <;> simp [keyLE]
  exact List.le_total _ _

theorem defaultSort_ordered (xs : List Value) :
    (defaultSort xs).Pairwise (fun x y => ordered x y = true) := by
  rw [defaultSort_eq]
  exact List.sorted_mergeSort ordered_trans ordered_total xs

/-- Ties preserve their original order, including mixed Number/BigInt/string ties. -/
theorem defaultSort_stable {xs : List Value} {a b : Value}
    (equal : sortKey a = sortKey b) (before : [a, b].Sublist xs) :
    [a, b].Sublist (defaultSort xs) := by
  rw [defaultSort_eq]
  apply List.pair_sublist_mergeSort ordered_trans ordered_total _ before
  unfold ordered
  rw [equal]
  cases sortKey b <;> simp [keyLE, List.le_refl]

theorem defaultSort_idempotent (xs : List Value) :
    defaultSort (defaultSort xs) = defaultSort xs := by
  rw [defaultSort_eq (defaultSort xs)]
  exact List.mergeSort_of_sorted (defaultSort_ordered xs)

end

private theorem overwrite_length (xs ys : List Value) (start : Nat) :
    (overwrite xs start ys).length = xs.length := by
  simp only [overwrite, List.length_append, List.length_drop, List.length_take]
  omega

private theorem bind_ok {α β : Type} {x : Except Fault α} {f : α → Except Fault β} {y : β} :
    (x >>= f) = .ok y ↔ ∃ z, x = .ok z ∧ f z = .ok y := by
  cases x <;> simp [bind, Except.bind]

theorem reverse_twice (xs first second : List Value) :
    (apply .reverse xs first >>= fun ys => apply .reverse ys second) = .ok xs := by
  change Except.ok (ε := Fault) xs.reverse.reverse = _
  rw [List.reverse_reverse]

theorem slice_sublist {xs args ys : List Value} (h : apply .slice xs args = .ok ys) :
    ys.Sublist xs := by
  simp only [apply, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, _, _, _, rfl⟩ := h
  exact (List.take_sublist _ _).trans (List.drop_sublist _ _)

def Op.preservesLength : Op → Bool
  | .reverse | .fill | .copyWithin | .with | .sort => true
  | _ => false

theorem length_preserved {op : Op} {xs args ys : List Value} (fixed : op.preservesLength)
    (h : apply op xs args = .ok ys) : ys.length = xs.length := by
  cases op <;> try contradiction
  all_goals simp only [apply, bind_ok, pure, Except.pure, Except.ok.injEq] at h
  case reverse => subst ys; exact List.length_reverse
  case fill =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    exact overwrite_length _ _ _
  case copyWithin =>
    obtain ⟨_, _, _, _, _, _, rfl⟩ := h
    exact overwrite_length _ _ _
  case «with» =>
    obtain ⟨_, _, h⟩ := h
    split at h
    · contradiction
    · obtain rfl := Except.ok.inj h
      exact List.length_set
  case sort =>
    split at h
    · contradiction
    · obtain rfl := Except.ok.inj h
      exact (defaultSort_perm _).length_eq

theorem splice_contents (xs args : List Value) :
    apply .splice xs args = apply .toSpliced xs args := rfl

private theorem fields_bound (sep : Array UInt16) (table : Array Nat) (input : Units)
    (count matched : Nat) (part : Units) (out : List Value) :
    (fields sep table input count matched part out).length ≤ out.length + count := by
  induction input generalizing count matched part out with
  | nil => cases count <;> simp [fields]
  | cons c cs ih =>
    cases count with
    | zero => simp [fields]
    | succ k =>
      rw [fields]
      split
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih k 0 [] (.string (part.drop (sep.size - 1)).reverse :: out)
      · exact ih _ _ _ _

theorem split_bound {input : List UInt16} {sep : Value} {limit : JS.Number} {ys : List Value}
    (h : split (.string input) sep (.number limit) = .ok ys) : ys.length ≤ limit.toUint32 := by
  change Except.ok (ε := Fault) (splitFields input sep limit.toUint32) = .ok ys at h
  obtain rfl := Except.ok.inj h
  rw [splitFields]
  split
  · exact Nat.zero_le _
  split
  · simp only [List.length_singleton]; omega
  dsimp only
  split
  · simpa using Nat.min_le_left limit.toUint32 input.length
  · simpa using fields_bound sep.text.toArray
      (failures sep.text.toArray sep.text.tail 0 #[0]) input limit.toUint32 0 [] []

theorem split_empty_separator (input : List UInt16) (h : input.length ≤ 0xffffffff) :
    split (.string input) (.string []) .undefined =
      .ok (input.map fun c => .string [c]) := by
  change Except.ok (ε := Fault)
    ((input.take 0xffffffff).map fun c => Value.string [c]) = _
  rw [List.take_of_length_le h]

/-- A split on the empty string followed by an empty join recovers every
code unit, including unpaired surrogates, when the default limit suffices. -/
theorem join_split_units (input : List UInt16) (h : input.length ≤ 0xffffffff) :
    (split (.string input) (.string []) .undefined >>= fun parts =>
      ArrayOp.apply .join parts (.string []) .undefined false) = .ok (.string input) := by
  rw [split_empty_separator input h]
  have recovered (s : List UInt16) : List.intercalate [] (s.map fun x => [x]) = s := by
    induction s with
    | nil => rfl
    | cons c rest ih =>
      cases rest
      · rfl
      · exact congrArg (List.cons c) ih
  simp [bind, Except.bind, ArrayOp.apply, Function.comp_def, Value.nullish, Value.text, recovered]
  rfl

theorem split_zero (input : List UInt16) (sep : Value) :
    split (.string input) sep (.number .zero) = .ok [] := rfl

theorem split_undefined (input : List UInt16) :
    split (.string input) .undefined .undefined = .ok [.string input] := rfl

-- Argument presence, conversion errors and overlap.
example : apply .toSpliced [.null] [] = .ok [.null] := rfl
example : apply .toSpliced [.null] [.undefined] = .ok [] := rfl
example : apply .toSpliced [.null] [.undefined, .undefined, .bigint 3] =
    .ok [.bigint 3, .null] := rfl
example : apply .copyWithin [.bigint 1, .bigint 2, .bigint 3] [.number (.ofNat 1)] =
    .ok [.bigint 1, .bigint 1, .bigint 2] := rfl
example : apply .with [.null, .undefined] [.number (.ofInt (-1)), .bigint 2] =
    .ok [.null, .bigint 2] := rfl
example : apply .with [] [] = .error .rangeError := rfl
example : apply .fill [] [.undefined, .bigint 1] = .error .typeError := rfl
example : apply .sort [] [.null] = .error .typeError := rfl
example : apply .sort [.undefined, .bigint 2, .string [49], .bigint 1, .bigint 11] [] =
    .ok [.string [49], .bigint 1, .bigint 11, .bigint 2, .undefined] := by
  change Except.ok (ε := Fault) (defaultSort _) = _
  rw [defaultSort_eq]
  simp +decide [List.mergeSort, List.merge, ordered, keyLE, sortKey]

-- A repeated separator does not share code units with the next match.
example : split (.string [97, 97, 97]) (.string [97, 97]) .undefined =
    .ok [.string [], .string [97]] := rfl
example : split (.string [97, 97, 97, 98]) (.string [97, 97, 98]) .undefined =
    .ok [.string [97], .string []] := rfl
example : split (.string [0xd800, 0xdc00]) (.string []) (.number (.ofNat 1)) =
    .ok [.string [0xd800]] := rfl
example : split (.string []) .undefined (.bigint 0) = .error .typeError := rfl
example : split (.bigint 123) .undefined .undefined = .error .typeError := rfl

end Leaner.Source.Dense
