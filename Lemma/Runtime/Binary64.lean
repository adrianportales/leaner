/-!
The ECMAScript Number value set. A finite magnitude stores the binary64
exponent and fraction as one bounded natural. The sign of zero survives.
There is only one NaN at the ECMAScript language level.

All definitions reduce in the kernel. In particular, operations never use
Lean's opaque floating-point primitives or an external evaluation oracle.
-/
namespace JS

inductive Number where
  | nan
  | infinity (negative : Bool)
  | finite (negative : Bool) (magnitude : Fin 0x7ff0000000000000)
  deriving DecidableEq, Repr, Inhabited

namespace Number

def zero : Number := .finite false 0
def negZero : Number := .finite true 0
def posInf : Number := .infinity false
def negInf : Number := .infinity true

def signBit : Number → Bool
  | .nan => false
  | .infinity s | .finite s _ => s

def isNaN : Number → Bool
  | .nan => true
  | _ => false

def isFinite : Number → Bool
  | .finite .. => true
  | _ => false

def isZero : Number → Bool
  | .finite _ m => m.val == 0
  | _ => false

/-- Decode the low 64 bits. All signaling and quiet NaNs collapse to one value. -/
def ofBits (bits : Nat) : Number :=
  let s := decide (bits % 0x10000000000000000 ≥ 0x8000000000000000)
  let m := bits % 0x8000000000000000
  if h : m < 0x7ff0000000000000 then .finite s ⟨m, h⟩
  else if m = 0x7ff0000000000000 then .infinity s else .nan

/-- Canonical interchange encoding. NaN payloads are intentionally unobservable. -/
def toBits : Number → Nat
  | .nan => 0x7ff8000000000000
  | .infinity s => if s then 0xfff0000000000000 else 0x7ff0000000000000
  | .finite s m => if s then 0x8000000000000000 + m.val else m.val

def pow2 (k : Nat) : Nat := 1 <<< k
def width : Nat := 0x10000000000000  -- 2^52
def scale : Nat := pow2 1074

/-- Absolute value measured in units of the smallest positive subnormal.
A normal significand includes the implicit leading bit. -/
def units (mag : Nat) : Nat :=
  let e := mag / width
  if e = 0 then mag else (width + mag % width) * pow2 (e - 1)

def signed (s : Bool) (n : Nat) : Int := if s then -(n : Int) else n

/-- Truncate toward zero. The nonfinite case follows the bitwise coercions. -/
def truncInt : Number → Int
  | .finite s m => signed s (units m.val / scale)
  | _ => 0

def isInteger : Number → Bool
  | .finite _ m => units m.val % scale == 0
  | _ => false

def isSafeInteger (x : Number) : Bool :=
  x.isInteger && decide (x.truncInt.natAbs < 0x20000000000000)

/-- A bounded binary search for the top bit. Twelve steps cover even the
largest finite binary64 magnitude in subnormal units (2098 bits). -/
def topBit : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, n =>
    let step := pow2 k
    if n ≥ pow2 step then topBit k (n / pow2 step) + step else topBit k n

/-- Round an exact nonnegative quotient to nearest, breaking ties toward even. -/
def roundEven (n d : Nat) : Nat :=
  let q := n / d
  let twice := 2 * (n % d)
  if twice > d ∨ (twice = d ∧ q % 2 = 1) then q + 1 else q

/-- Convert a signed ratio of subnormal units to binary64. All callers use
a positive denominator. Select the spacing from the exact quotient, then
round once. The significand includes the hidden bit, so a carry naturally
advances to the next exponent, including the overflow boundary. -/
def roundUnits (s : Bool) (n d : Nat) : Number :=
  let shift := topBit 12 (n / d) - 52
  let mag := shift * width + roundEven n (d * pow2 shift)
  if h : mag < 0x7ff0000000000000 then .finite s ⟨mag, h⟩ else .infinity s

def fromUnits (n : Int) : Number := roundUnits (decide (n < 0)) n.natAbs 1

def ofInt (n : Int) : Number := fromUnits (n * (scale : Int))

def ofNat (n : Nat) : Number := ofInt n

end Number
end JS
