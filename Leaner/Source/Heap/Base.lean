import Leaner.Source.ArrayOps

/-!
Values for executions with reachable objects. A reference names a location in
a particular store. The symbol registry and descriptions live in the realm,
so comparing references never invokes user code or inspects a description.
-/
namespace Leaner.Source.Heap

abbrev Units := List UInt16

/-- Intrinsic names and source identifiers are scalar strings. Literal values
and computed property names may also contain isolated surrogate code units. -/
def utf16 (s : String) : Units :=
  s.toList.flatMap fun c =>
    let n := c.toNat
    if n < 65536 then [n.toUInt16]
    else [(0xd800 + (n - 65536) / 1024).toUInt16,
          (0xdc00 + (n - 65536) % 1024).toUInt16]

inductive Val where
  | prim (v : Value)
  | obj (id : Nat)
  | sym (id : Nat)
  deriving Repr, DecidableEq, Inhabited

inductive Key where
  | str (units : Units)
  | sym (id : Nat)
  deriving Repr, DecidableEq, Inhabited

def Key.name (s : String) : Key := .str (utf16 s)

def Key.value : Key → Val
  | .str units => .prim (.string units)
  | .sym id => .sym id

namespace Val

@[match_pattern] abbrev undefined : Val := .prim .undefined
@[match_pattern] abbrev null : Val := .prim .null
def bool (b : Bool) : Val := .prim (.bool b)
def nat (n : Nat) : Val := .prim (.number (.ofNat n))
def str (s : String) : Val := .prim (.string (utf16 s))

def truthy : Val → Bool
  | .prim v => v.truthy
  | _ => true

def nullish : Val → Bool
  | .prim v => v.nullish
  | _ => false

/-- SameValue keeps both zero signs distinct. -/
def sameValue (a b : Val) : Bool := decide (a = b)

def strictEq : Val → Val → Bool
  | .prim a, .prim b => a.strictEq b
  | x, y => x.sameValue y

def sameValueZero : Val → Val → Bool
  | .prim a, .prim b => a.sameValueZero b
  | x, y => x.sameValue y

/-- The object case needs an effectful ToPrimitive with a string hint.
The caller performs that operation before requesting a key. -/
def primitiveKey : Val → Option Key
  | .sym id => some (.sym id)
  | .prim v => some (.str v.text)
  | .obj _ => none

@[simp] theorem strictEq_self (v : Val) : v.strictEq v = false ↔ v = .prim (.number .nan) := by
  cases v <;> simp [strictEq, sameValue, Value.strictEq_self]

@[simp] theorem sameValueZero_self (v : Val) : v.sameValueZero v = true := by
  cases v <;> simp [sameValueZero, sameValue, Value.sameValueZero_self]

theorem obj_identity (x y : Nat) : strictEq (.obj x) (.obj y) = true ↔ x = y := by
  simp [strictEq, sameValue]

theorem symbol_identity (x y : Nat) : strictEq (.sym x) (.sym y) = true ↔ x = y := by
  simp [strictEq, sameValue]

end Val

@[simp] theorem Key.roundtrip (k : Key) : k.value.primitiveKey = some k := by
  cases k <;> rfl

example : utf16 "A🚀" = [65, 0xd83d, 0xde80] := by decide +kernel
example : Val.strictEq (.obj 0) (.sym 0) = false := rfl
example : Val.sameValue (.prim (.number .zero)) (.prim (.number (.finite true 0))) = false := by
  decide +kernel

end Leaner.Source.Heap
