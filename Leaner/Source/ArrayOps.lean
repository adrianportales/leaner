import Leaner.Source.Operators

/-!
ECMA-262 2025 §23.1.3 on dense local arrays of primitives. Every index
below the length is present, including cells whose value is undefined.
The caller evaluates the receiver and arguments before invoking a method.
-/
namespace Leaner.Source

/-- Strict equality already identifies the two signs of zero. SameValueZero
additionally identifies NaN with itself. -/
def Value.sameValueZero (x y : Value) : Bool :=
  x.strictEq y || (x == .number .nan && y == .number .nan)

theorem Value.sameValueZero_self (x : Value) : x.sameValueZero x = true := by
  by_cases h : x = .number .nan
  · subst x
    rfl
  · have h' := mt (Value.strictEq_self x).mp h
    simp at h'
    simp [sameValueZero, h']

inductive ArrayOp where
  | join | includes | indexOf | lastIndexOf | «at»
  deriving Repr, DecidableEq

namespace ArrayOp

/-- Apply ToIntegerOrInfinity, then count negative indices from the end.
Infinities map just outside the array. Keep negative results signed so
that at and lastIndexOf can distinguish them from element zero. -/
private def relative (len : Nat) (v : Value) : Except Fault Int := do
  let .number n ← unary .plus v | throw .typeError
  if let .infinity negative := n then return if negative then -1 else len
  let i := n.truncInt
  return if i < 0 then len + i else i

/-- Convert an index in the searched slice back to the original array. -/
private def findIndex (xs : List Value) (target : Value) (original : Nat → Nat) : Value :=
  match xs.findIdx? target.strictEq with
  | none => .number (.ofInt (-1))
  | some i => .number (.ofNat (original i))

/-- Omitted arguments are undefined. The caller also records the presence
of fromIndex, as lastIndexOf distinguishes omission from explicit undefined.
An empty search returns before converting fromIndex. -/
def apply (op : ArrayOp) (values : List Value) (first second : Value)
    (secondSupplied : Bool) : Except Fault Value := do
  match op with
  | .join =>
    let sep := if first == .undefined then [0x2c] else first.text
    let fields := values.map fun x => if x.nullish then [] else x.text
    return .string (List.intercalate sep fields)
  | .at =>
    let i ← relative values.length first
    if i < 0 then return .undefined
    return values[i.toNat]?.getD .undefined
  | .includes | .indexOf =>
    let start ← if secondSupplied && !values.isEmpty then relative values.length second
      else pure 0
    let rest := values.drop start.toNat
    if op == .includes then return .bool (rest.any first.sameValueZero)
    return findIndex rest first (start.toNat + ·)
  | .lastIndexOf =>
    let xs ← if secondSupplied && !values.isEmpty then do
        let i ← relative values.length second
        pure (values.take (i + 1).toNat)
      else pure values
    return findIndex xs.reverse first (xs.length - 1 - ·)

theorem includes_iff (values : List Value) (target : Value) :
    apply .includes values target .undefined false = .ok (.bool true) ↔
      ∃ x ∈ values, target.sameValueZero x = true := by
  change Except.ok (ε := Fault) (Value.bool (values.any target.sameValueZero)) = _ ↔ _
  simp

theorem includes_of_mem {target : Value} {values : List Value} (h : target ∈ values) :
    apply .includes values target .undefined false = .ok (.bool true) :=
  (includes_iff values target).mpr ⟨target, h, target.sameValueZero_self⟩

private theorem first_match (xs ys : List Value) (target x : Value)
    (before : ∀ y ∈ xs, target.strictEq y = false) (hit : target.strictEq x = true) :
    (xs ++ x :: ys).findIdx? target.strictEq = some xs.length := by
  rw [List.findIdx?_append, List.findIdx?_eq_none_iff.mpr before]
  simp [hit]

theorem indexOf_first (xs ys : List Value) (target x : Value)
    (before : ∀ y ∈ xs, target.strictEq y = false) (hit : target.strictEq x = true) :
    apply .indexOf (xs ++ x :: ys) target .undefined false = .ok (.number (.ofNat xs.length)) := by
  change Except.ok (ε := Fault) (findIndex (xs ++ x :: ys) target (0 + ·)) = _
  rw [findIndex, first_match xs ys target x before hit]
  simp

theorem lastIndexOf_last (xs ys : List Value) (target x : Value)
    (after : ∀ y ∈ ys, target.strictEq y = false) (hit : target.strictEq x = true) :
    apply .lastIndexOf (xs ++ x :: ys) target .undefined false =
      .ok (.number (.ofNat xs.length)) := by
  have rev : (xs ++ x :: ys).reverse = ys.reverse ++ x :: xs.reverse := by simp
  have miss : ∀ y ∈ ys.reverse, target.strictEq y = false := by simpa using after
  change Except.ok (ε := Fault)
    (findIndex (xs ++ x :: ys).reverse target ((xs ++ x :: ys).length - 1 - ·)) = _
  rw [findIndex, rev, first_match ys.reverse xs.reverse target x miss hit]
  simp [← Nat.add_assoc]

theorem strict_miss (values : List Value) (target : Value)
    (miss : ∀ y ∈ values, target.strictEq y = false) :
    apply .indexOf values target .undefined false = .ok (.number (.ofInt (-1))) ∧
    apply .lastIndexOf values target .undefined false = .ok (.number (.ofInt (-1))) := by
  have rev : ∀ y ∈ values.reverse, target.strictEq y = false := by simpa using miss
  constructor
  · change Except.ok (ε := Fault) (findIndex values target (0 + ·)) = _
    rw [findIndex, List.findIdx?_eq_none_iff.mpr miss]
  · change Except.ok (ε := Fault)
      (findIndex values.reverse target (values.length - 1 - ·)) = _
    rw [findIndex, List.findIdx?_eq_none_iff.mpr rev]

theorem strict_nan (values : List Value) :
    apply .indexOf values (.number .nan) .undefined false = .ok (.number (.ofInt (-1))) ∧
    apply .lastIndexOf values (.number .nan) .undefined false = .ok (.number (.ofInt (-1))) := by
  apply strict_miss
  intro x _
  cases x <;> rfl

theorem at_neg_one (xs : List Value) (x : Value) :
    apply .at (xs ++ [x]) (.number (.ofInt (-1))) .undefined false = .ok x := by
  have h : relative (xs ++ [x]).length (.number (.ofInt (-1))) = .ok (↑xs.length) := by
    change Except.ok (ε := Fault) (((xs ++ [x]).length : Int) + (-1)) = _
    simp [Int.add_assoc]
  rw [apply, h]
  change (if (↑xs.length : Int) < 0 then Except.ok (ε := Fault) Value.undefined
    else .ok ((xs ++ [x])[(↑xs.length : Int).toNat]?.getD .undefined)) = _
  rw [if_neg (by omega)]
  simp

theorem empty_search (target fromIdx : Value) (supplied : Bool) :
    apply .includes [] target fromIdx supplied = .ok (.bool false) ∧
    apply .indexOf [] target fromIdx supplied = .ok (.number (.ofInt (-1))) ∧
    apply .lastIndexOf [] target fromIdx supplied = .ok (.number (.ofInt (-1))) := by
  cases supplied <;> exact ⟨rfl, rfl, rfl⟩

-- Search equality and fromIndex conversion.
example : apply .includes [.number .nan] (.number .nan) .undefined false = .ok (.bool true) := rfl
example : apply .indexOf [.number .nan] (.number .nan) .undefined false =
    .ok (.number (.ofInt (-1))) := rfl
example : apply .indexOf [.bigint 0, .number .negZero] (.number .zero) (.number .negInf) true =
    .ok (.number (.ofNat 1)) := rfl
example : apply .lastIndexOf [.null, .null] .null .undefined false =
    .ok (.number (.ofNat 1)) := rfl
example : apply .lastIndexOf [.null, .null] .null .undefined true =
    .ok (.number .zero) := rfl
example : apply .lastIndexOf [.null, .null] .null (.number (.ofInt (-3))) true =
    .ok (.number (.ofInt (-1))) := rfl
example : apply .indexOf [.null] .null (.bigint 0) true = .error .typeError := rfl
example : apply .at [] (.bigint 0) .undefined false = .error .typeError := rfl
example : apply .at [.bigint 1, .bigint 2] (.string [0x2d, 0x31, 0x2e, 0x39]) .undefined false =
    .ok (.bigint 2) := rfl

-- Join keeps nullish cells as empty fields and preserves raw UTF-16.
example : apply .join [.null, .undefined, .bigint (-1)] .undefined .undefined false =
    .ok (.string [0x2c, 0x2c, 0x2d, 0x31]) := rfl
example : apply .join [.string [0xd800], .string [0xdc00]] (.string []) .undefined false =
    .ok (.string [0xd800, 0xdc00]) := rfl
example : apply .includes [.string [0xd800, 0xdc00]] (.string [0xd800]) .undefined false =
    .ok (.bool false) := rfl

end ArrayOp
end Leaner.Source
