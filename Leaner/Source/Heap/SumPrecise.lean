import Leaner.Source.Heap.Iterator

/-!
Math.sumPrecise, ECMA-262 2026 §21.3.2.34. The exact sum of any finite
list of binary64 numbers is an integer times 2⁻¹⁰⁷⁴. Retain that integer
until the iterator finishes. This also handles cancellation after an
intermediate sum exceeds the largest representable finite number.
-/
namespace Leaner.Source.Heap.SumPrecise

inductive Acc where
  | minusZero
  | finite (units : Int)
  | infinity (negative : Bool)
  | nan
  deriving Repr, DecidableEq

def add : Acc → JS.Number → Acc
  | .nan, _ | _, .nan => .nan
  | .infinity s, .infinity t => if s == t then .infinity s else .nan
  | .infinity s, _ | _, .infinity s => .infinity s
  | .minusZero, .finite sign m =>
    if sign && m.val == 0 then .minusZero
    else .finite (JS.Number.signed sign (JS.Number.units m.val))
  | .finite n, .finite sign m =>
    .finite (n + JS.Number.signed sign (JS.Number.units m.val))

def finish : Acc → JS.Number
  | .minusZero => .negZero
  | .finite n => .fromUnits n
  | .infinity s => .infinity s
  | .nan => .nan

def run (items : Val) : Eval Val := do
  let it ← iterator items
  let mut acc := Acc.minusZero
  for i in steps 0x20000000000000 do
    let some item ← it.step | return .prim (.number (finish acc))
    if i ≥ 0x1fffffffffffff then return ← it.closeAbrupt (.fault .rangeError)
    let .prim (.number n) := item | it.closeAbrupt (.fault .typeError)
    acc := add acc n
  block "invalid precise sum index"

/-- Reference sum over the exact integer units of finite inputs. -/
def total : List JS.Number → Option Int
  | [] => some 0
  | .finite s m :: xs => do
    return JS.Number.signed s (JS.Number.units m.val) + (← total xs)
  | _ => none

theorem exact_finite (xs : List JS.Number) (a b : Int) (h : total xs = some b) :
    xs.foldl add (.finite a) = .finite (a + b) := by
  induction xs generalizing a b with
  | nil => simp [total] at h; simp [← h]
  | cons n rest ih =>
    cases n with
    | nan | infinity => simp [total] at h
    | finite s m =>
      cases ht : total rest with
      | none => simp [total, ht] at h
      | some t =>
        simp [total, ht] at h
        rw [List.foldl_cons, add, ih _ t ht, Int.add_assoc, h]

theorem only_negative_zero (n : Nat) :
    finish ((List.replicate n JS.Number.negZero).foldl add .minusZero) = JS.Number.negZero := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons]
    exact ih

theorem opposing_infinities (s : Bool) :
    finish (add (.infinity s) (.infinity (!s))) = .nan := by
  cases s <;> rfl

end Leaner.Source.Heap.SumPrecise
