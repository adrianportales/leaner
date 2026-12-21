import Leaner.Source.Operators

/-!
ECMA-262 2025 §§7.1.6–7.1.16, 10.4.5.17–18, 25.1.3.17 and Table 73.
Model the value read back from one typed array element after a successful
write. The caller supplies an evaluated primitive and handles indexing,
storage and the expression result. Conversion can throw even on a write
to an invalid index. There are no aliased views, observable NaN payloads,
detached buffers or concurrent agents in this model.
-/
namespace Leaner.Source.TypedArray

open JS.Number

inductive Kind where
  | int8 | uint8 | uint8Clamped | int16 | uint16 | int32 | uint32
  | bigInt64 | bigUint64 | float16 | float32 | float64
  deriving Repr, DecidableEq

-- Truncation maps both zeros, infinities and NaN to zero. Taking low
-- bits then selects the two's complement or unsigned interpretation.
private def signedWord (width : Nat) (x : JS.Number) : JS.Number :=
  ofInt (BitVec.ofInt width x.truncInt).toInt

private def unsignedWord (width : Nat) (x : JS.Number) : JS.Number :=
  ofNat (BitVec.ofInt width x.truncInt).toNat

/-- Round nonnegative finite inputs to the nearest integer, breaking
ties toward even. Capping the result at 255 handles overflow. -/
def clamp : JS.Number → Nat
  | .nan | .infinity true | .finite true _ => 0
  | .infinity false => 255
  | .finite false m => min 255 (roundEven (units m.val) scale)

private def viaNumber (f : JS.Number → JS.Number) (v : Value) : Except Fault Value := do
  let .number n ← unary .plus v | throw .typeError
  return .number (f n)

/-- Unary plus performs ToNumber, while narrowBigInt uses ToBigInt.
Binary16 and binary32 round directly from the original binary64 value. -/
def convert (kind : Kind) (v : Value) : Except Fault Value :=
  match kind with
  | .int8 => viaNumber (signedWord 8) v
  | .uint8 => viaNumber (unsignedWord 8) v
  | .uint8Clamped => viaNumber (fun n => ofNat (clamp n)) v
  | .int16 => viaNumber (signedWord 16) v
  | .uint16 => viaNumber (unsignedWord 16) v
  | .int32 => viaNumber (signedWord 32) v
  | .uint32 => viaNumber (unsignedWord 32) v
  | .bigInt64 => narrowBigInt true 64 v
  | .bigUint64 => narrowBigInt false 64 v
  | .float16 => viaNumber Precision.f16round v
  | .float32 => viaNumber Precision.fround v
  | .float64 => unary .plus v

private theorem viaNumber_ok {v result : Value} {f : JS.Number → JS.Number}
    (h : viaNumber f v = .ok result) : ∃ n, result = .number (f n) := by
  unfold viaNumber at h
  cases h' : unary .plus v with
  | error e => rw [h'] at h; contradiction
  | ok x =>
    rw [h'] at h
    cases x <;> try contradiction
    exact ⟨_, (Except.ok.inj h).symm⟩

theorem int8_bounds {v result : Value} (h : convert .int8 v = .ok result) :
    ∃ i : Int, result = .number (ofInt i) ∧ -128 ≤ i ∧ i < 128 := by
  obtain ⟨x, rfl⟩ := viaNumber_ok (f := signedWord 8) h
  let w := BitVec.ofInt 8 x.truncInt
  exact ⟨w.toInt, rfl, BitVec.le_toInt w, BitVec.toInt_lt⟩

theorem clamp_le (x : JS.Number) : clamp x ≤ 255 := by
  cases x with
  | finite s m =>
    cases s
    · exact Nat.min_le_left _ _
    · exact Nat.zero_le _
  | infinity s => cases s <;> decide
  | nan => decide

theorem uint8_bounds {v result : Value} {k : Kind} (kind : k = .uint8 ∨ k = .uint8Clamped)
    (h : convert k v = .ok result) : ∃ i : Nat, result = .number (ofNat i) ∧ i < 256 := by
  rcases kind with rfl | rfl
  · obtain ⟨x, rfl⟩ := viaNumber_ok (f := unsignedWord 8) h
    let w := BitVec.ofInt 8 x.truncInt
    exact ⟨w.toNat, rfl, w.isLt⟩
  · obtain ⟨x, rfl⟩ := viaNumber_ok (f := fun n => ofNat (clamp n)) h
    exact ⟨clamp x, rfl, Nat.lt_succ_of_le (clamp_le x)⟩

private theorem roundEven_midpoint (n d q : Nat) (hd : 0 < d)
    (mid : 2 * n = (2 * q + 1) * d) : roundEven n d = q + q % 2 := by
  rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at mid
  have lower : q ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by omega)
  have upper : n / d < q + 1 := (Nat.div_lt_iff_lt_mul hd).mpr (by
    rw [Nat.add_mul, Nat.one_mul]
    omega)
  have quotient : n / d = q := by omega
  have remainder := Nat.mod_add_div n d
  rw [quotient, Nat.mul_comm] at remainder
  have tie : 2 * (n % d) = d := by omega
  simp [roundEven, quotient, tie]
  split <;> omega

/-- Every exact half-integer between zero and 255 rounds to its even
neighbor. Magnitudes are measured in binary64 subnormal units. -/
theorem uint8Clamped_midpoint (m : Fin 0x7ff0000000000000) (q : Nat) (hq : q < 255)
    (mid : 2 * units m.val = (2 * q + 1) * scale) :
    convert .uint8Clamped (.number (.finite false m)) = .ok (.number (ofNat (q + q % 2))) := by
  change Except.ok (ε := Fault) (Value.number (ofNat (clamp (.finite false m)))) = _
  rw [clamp, roundEven_midpoint _ _ _ (by decide) mid, Nat.min_eq_right (by omega)]

theorem bigInt64_wrap (i : Int) :
    convert .bigInt64 (.bigint i) = .ok (.bigint (i.bmod (2^64))) := by
  change Except.ok (ε := Fault) (Value.bigint
    (if true && 2 * (i % (2^64)) ≥ (2^64 : Int) then i % (2^64) - 2^64 else i % (2^64))) = _
  simp only [Bool.true_and, decide_eq_true_eq, Int.bmod, Int.natCast_pow]
  split <;> split <;> first | rfl | omega

theorem bigUint64_wrap (i : Int) :
    convert .bigUint64 (.bigint i) = .ok (.bigint (i % 2^64)) := rfl

/-- Writing back a stored BigInt leaves both 64-bit representations stable. -/
theorem bigInt64_idempotent (i : Int) :
    (convert .bigInt64 (.bigint i) >>= convert .bigInt64) = convert .bigInt64 (.bigint i) ∧
    (convert .bigUint64 (.bigint i) >>= convert .bigUint64) = convert .bigUint64 (.bigint i) := by
  rw [bigInt64_wrap, bigUint64_wrap]
  change convert .bigInt64 (.bigint _) = _ ∧ convert .bigUint64 (.bigint _) = _
  rw [bigInt64_wrap, bigUint64_wrap, Int.bmod_bmod, Int.emod_emod]
  exact ⟨rfl, rfl⟩

theorem floating_zero (s : Bool) :
    let z := Value.number (.finite s 0)
    convert .float16 z = .ok z ∧ convert .float32 z = .ok z ∧ convert .float64 z = .ok z := by
  obtain ⟨single, half, _⟩ := Precision.signed_zero s
  let f := fun x => Except.ok (ε := Fault) (Value.number x)
  exact ⟨congrArg f half, congrArg f single, rfl⟩

example : convert .int8 (.string [50, 53, 53]) = .ok (.number (ofInt (-1))) := rfl
example : convert .uint16 (.number (ofBits 0xbffc000000000000)) =
    .ok (.number (ofNat 65535)) := rfl
example : convert .uint8Clamped (.number (ofBits 0x4004000000000000)) =
    .ok (.number (ofNat 2)) := rfl
example : convert .uint8Clamped (.number (ofBits 0x400c000000000000)) =
    .ok (.number (ofNat 4)) := rfl
example : convert .uint8Clamped (.number .nan) = .ok (.number zero) := rfl
example : convert .uint8Clamped (.number posInf) = .ok (.number (ofNat 255)) := rfl
example : convert .float16 (.number (ofBits 0x3ff0020000000001)) =
    .ok (.number (ofBits 0x3ff0040000000000)) := by
  exact congrArg (fun x => Except.ok (ε := Fault) (Value.number x))
    (show Precision.f16round (ofBits 0x3ff0020000000001) = ofBits 0x3ff0040000000000 by
      decide +kernel)
example : convert .float32 (.bigint 1) = .error .typeError := rfl
example : convert .bigInt64 (.number zero) = .error .typeError := rfl
example : convert .bigUint64 (.string [45, 49]) = .ok (.bigint (2^64 - 1)) := rfl
example : convert .bigUint64 (.string [49, 46, 53]) = .error .syntaxError := rfl

end Leaner.Source.TypedArray
