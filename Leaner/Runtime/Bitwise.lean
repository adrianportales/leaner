import Leaner.Runtime.Binary64

namespace JS.Number

set_option autoImplicit false

-- ECMA-262 ToInt32 and ToUint32 share the same low 32 bits. The truncation
-- maps NaN, infinities and either zero to zero before reduction modulo 2^32.
private def word (x : JS.Number) : BitVec 32 :=
  BitVec.ofInt 32 (truncInt x)

def toUint32 (x : JS.Number) : Nat := (word x).toNat

def toInt32 (x : JS.Number) : Int := (word x).toInt

def bitNot (x : JS.Number) : JS.Number := ofInt (~~~(word x)).toInt

def bitAnd (x y : JS.Number) : JS.Number := ofInt (word x &&& word y).toInt

def bitOr (x y : JS.Number) : JS.Number := ofInt (word x ||| word y).toInt

def bitXor (x y : JS.Number) : JS.Number := ofInt (word x ^^^ word y).toInt

-- Only the low five bits of the shift count are used, including for
-- negative counts. Unsigned right shift alone returns an unsigned value.
private def shiftCount (y : JS.Number) : Nat := toUint32 y % 32

def shl (x y : JS.Number) : JS.Number := ofInt (word x <<< shiftCount y).toInt

def shr (x y : JS.Number) : JS.Number :=
  ofInt ((word x).sshiftRight (shiftCount y)).toInt

def ushr (x y : JS.Number) : JS.Number := ofNat (word x >>> shiftCount y).toNat

theorem toUint32_lt (x : JS.Number) : toUint32 x < 2^32 :=
  (word x).isLt

theorem toInt32_bounds (x : JS.Number) : -(2^31) ≤ toInt32 x ∧ toInt32 x < 2^31 :=
  ⟨BitVec.le_toInt (word x), BitVec.toInt_lt⟩

theorem toInt32_of_bounds (x : JS.Number)
    (lo : -(2^31) ≤ truncInt x) (hi : truncInt x < 2^31) :
    toInt32 x = truncInt x :=
  BitVec.toInt_ofInt_eq_self (w := 32) (by decide) lo hi

@[simp] theorem bitAnd_self (x : JS.Number) : bitAnd x x = ofInt (toInt32 x) := by
  simp only [bitAnd, BitVec.and_self, toInt32]

@[simp] theorem bitOr_self (x : JS.Number) : bitOr x x = ofInt (toInt32 x) := by
  simp only [bitOr, BitVec.or_self, toInt32]

@[simp] theorem bitXor_self (x : JS.Number) : bitXor x x = ofInt 0 := by
  simp only [bitXor, BitVec.xor_self, BitVec.toInt_zero]

end JS.Number
