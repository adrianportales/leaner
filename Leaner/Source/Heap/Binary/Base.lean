import Leaner.Source.Heap.Arrays
import Leaner.Source.Heap.Properties
import Leaner.Source.Heap.Scalar

/-!
Shared operations for unshared ArrayBuffers, DataViews and TypedArrays.
Every view carries an immutable description and the identity of its
buffer. Coercions, constructors and callbacks can change the buffer, so
a captured length is distinct from the length at the next access.
-/
namespace Leaner.Source.Heap.Binary

open TypedArray

-- This order also determines DataView's method keys. In the reference
-- engine the Float16 pair follows the original numeric methods.
def kinds : List Kind :=
  [.int8, .uint8, .uint8Clamped, .int16, .uint16, .int32, .uint32,
   .float32, .float64, .bigInt64, .bigUint64, .float16]

def elementName : Kind → String
  | .int8 => "Int8"
  | .uint8 => "Uint8"
  | .uint8Clamped => "Uint8Clamped"
  | .int16 => "Int16"
  | .uint16 => "Uint16"
  | .int32 => "Int32"
  | .uint32 => "Uint32"
  | .float16 => "Float16"
  | .float32 => "Float32"
  | .float64 => "Float64"
  | .bigInt64 => "BigInt64"
  | .bigUint64 => "BigUint64"

def typeName (kind : Kind) : String := elementName kind ++ "Array"

def isBig : Kind → Bool
  | .bigInt64 | .bigUint64 => true
  | _ => false

def constructors := kinds.map fun kind => (typeName kind, kind)

theorem lookup_constructor (k : Kind) : constructors.lookup (typeName k) = some k := by
  cases k <;> rfl

/-- Conversions happen in source order, even if a later bounds check
fails. ToBigInt rejects primitive Number values. -/
def elementInput (kind : Kind) (v : Val) : Eval Value := do
  let p ← scalar (← toPrimitive v .number)
  checked ((if isBig kind then Primitive.Coercion.bigint else .number).apply p)

def optionalIndex (v : Val) : Eval Value := do
  if v == .undefined then return .undefined
  return .number (.ofNat (← toIndex v))

/-- Resolve against the original length. Positive infinity remains out of
range even if a later user conversion grows a length-tracking view. -/
def relative (len : Nat) (v : Val) : Eval Int := do
  match ← toNumber v with
  | .infinity true => return -1
  | .infinity false => return 0x20000000000000
  | n =>
    let i := n.truncInt
    return if i < 0 then (len : Int) + i else i

def endpoint (len : Nat) (v : Val) (fallback : Nat := 0) : Eval Nat := do
  if v == .undefined then return fallback
  return min len (← relative len v).toNat

def speciesConstructor (id : Nat) (fallback : String) : Eval Val := do
  let ctor ← getName id "constructor"
  if ctor != .undefined then
    let owner ← requireObject ctor
    let choice ← getKey owner (← wellKnown "species")
    if !choice.nullish then
      ensure (← isConstructor choice)
      return choice
  return .obj (← getIntrinsic fallback)

structure View where
  id : Nat
  buffer : Nat
  spec : Bytes.TypedView
  deriving Repr, DecidableEq

def asView (v : Val) : Eval (Option View) := do
  let .obj id := v | return none
  let some (.typed buffer spec) ← getSlot id | return none
  return some ⟨id, buffer, spec⟩

def requireView (v : Val) : Eval View := do
  let some view ← asView v | fault .typeError
  return view

namespace View

def value (v : View) : Val := .obj v.id
def kind (v : View) : Kind := v.spec.kind
def size (v : View) : Nat := Bytes.bytesPerElement v.kind
def location (v : View) (index : Nat) : Nat := v.spec.offset + index * v.size
def current (v : View) : Eval Bytes.Buffer := readBuffer v.buffer
def length (v : View) : Eval Nat := do return Bytes.typedLength (← v.current) v.spec
def validate (v : View) : Eval Nat := do
  let some n := Bytes.typedLength? (← v.current) v.spec | fault .typeError
  return n

def read (v : View) (index : Nat) : Eval Val := getKey v.id (.index index)
def write (v : View) (index : Nat) (x : Val) : Eval Unit := setKey v.id (.index index) x

end View

/-! Raw byte transfers. The representation stores only explicitly written
runs in newest-first order. Replacing a window must clear the implicit
zero bytes too, including when a species constructor prefilled its result. -/

private def clip (start count dest : Nat) (block : Bytes.Block) : Bytes.Block :=
  let shift := block.start - start
  let bytes := (block.bytes.drop (start - block.start)).take (count - shift)
  ⟨dest + shift, bytes⟩

private def keep (block : Bytes.Block) : Option Bytes.Block :=
  if block.bytes.isEmpty then none else some block

private def region (b : Bytes.Buffer) (start count dest : Nat) : List Bytes.Block :=
  b.blocks.filterMap fun block => keep (clip start count dest block)

/-- The caller has already validated both windows. Use the original
source even when source and destination share a buffer. -/
def copyRaw (source target : Bytes.Buffer) (start dest count : Nat) : Bytes.Buffer :=
  if count = 0 then target else
    let stop := dest + count
    let runs := region target 0 dest 0 ++ region source start count dest ++
      region target stop (target.byteLength - stop) stop
    { target with blocks := runs }

theorem copyRaw_shape (s t : Bytes.Buffer) (a b n : Nat) :
    (copyRaw s t a b n).byteLength = t.byteLength ∧
    (copyRaw s t a b n).capacity = t.capacity ∧
    (copyRaw s t a b n).detached = t.detached := by
  unfold copyRaw
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- TypedArray.prototype.slice copies *forward*. A species constructor
can place the target inside the source. Each newly written prefix then
becomes available for the next read. Double the available span per step. -/
def copyForward (b : Bytes.Buffer) (start dest count : Nat) : Bytes.Buffer := Id.run do
  if dest ≤ start || dest ≥ start + count then return copyRaw b b start dest count
  let mut result := b
  let mut written := 0
  for _ in steps count do
    let n := min (count - written) (dest - start + written)
    result := copyRaw result result start (dest + written) n
    written := written + n
    if written == count then break
  return result

/-! Correctness of the sparse copy. A read selects the first covering
run and falls back to zero if no such run is present. -/

private def runAt (i : Nat) (p : Bytes.Block) : Option UInt8 :=
  if i < p.start then none else p.bytes[i - p.start]?

private def byte (i : Nat) (ps : List Bytes.Block) : UInt8 :=
  ((Bytes.Buffer.mk (i + 1) none false ps).byteAt? i).getD 0

private theorem byte_cons (i : Nat) (p : Bytes.Block) (ps : List Bytes.Block) :
    byte i (p :: ps) = if i < p.start then byte i ps else
      match p.bytes[i - p.start]? with
      | some x => x
      | none => byte i ps := by
  simp [byte, Bytes.Buffer.byteAt?, Nat.not_succ_le_self i]
  rfl

private theorem byte_find (i : Nat) (ps : List Bytes.Block) :
    byte i ps = (ps.findSome? (runAt i)).getD 0 := by
  induction ps with
  | nil =>
    simp [byte, Bytes.Buffer.byteAt?, Nat.not_succ_le_self i]
    rfl
  | cons p ps ih =>
    rw [byte_cons, List.findSome?_cons]
    by_cases h : i < p.start
    · simpa only [show runAt i p = none by simp [runAt, h], if_pos h] using ih
    · rw [show runAt i p = p.bytes[i - p.start]? by simp [runAt, h], if_neg h]
      cases p.bytes[i - p.start]? <;> first | rfl | exact ih

private theorem byteAt_eq (b : Bytes.Buffer) (i : Nat)
    (h : b.detached = false) (hi : i < b.byteLength) :
    b.byteAt? i = some ((b.blocks.findSome? (runAt i)).getD 0) := by
  rw [← byte_find]
  simp [byte, Bytes.Buffer.byteAt?, Nat.not_succ_le_self i, h, Nat.not_le.mpr hi]

private theorem clip_read (i start count dest : Nat) (p : Bytes.Block) :
    runAt i (clip start count dest p) =
      if dest ≤ i ∧ i < dest + count then runAt (start + (i - dest)) p else none := by
  simp only [runAt, clip, List.getElem?_take, List.getElem?_drop]
  repeat' first | rfl | split
  all_goals first | omega | congr 1 <;> omega

private theorem find_keep (i : Nat) (p : Bytes.Block) (ps : List Bytes.Block) :
    (match keep p with | none => ps | some b => b :: ps).findSome? (runAt i) =
      (runAt i p).or (ps.findSome? (runAt i)) := by
  by_cases h : p.bytes = []
  · simp [keep, runAt, h]
  · simp [keep, List.isEmpty_iff, h]
    rw [List.findSome?_cons]
    cases runAt i p <;> rfl

private theorem region_read (b : Bytes.Buffer) (i start count dest : Nat) :
    (region b start count dest).findSome? (runAt i) =
      if dest ≤ i ∧ i < dest + count then b.blocks.findSome? (runAt (start + (i - dest)))
      else none := by
  unfold region
  generalize b.blocks = ps
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.filterMap_cons]
    have hk := find_keep i (clip start count dest p)
      (ps.filterMap fun x => keep (clip start count dest x))
    rw [clip_read, ih] at hk
    rw [List.findSome?_cons]
    cases h : keep (clip start count dest p) <;> rw [h] at hk <;> refine hk.trans ?_ <;> split
    all_goals cases runAt (start + (i - dest)) p <;> rfl

/-- For valid windows every copied byte comes from the original source,
including implicit zeroes and bytes shared with the destination. Other
positions are unchanged. No disjointness or density premise is needed. -/
theorem copyRaw_byte (s t : Bytes.Buffer) (start dest count i : Nat)
    (hs : s.detached = false) (ht : t.detached = false)
    (hsrc : start + count ≤ s.byteLength) (hdst : dest + count ≤ t.byteLength)
    (hi : i < t.byteLength) :
    (copyRaw s t start dest count).byteAt? i =
      if dest ≤ i ∧ i < dest + count then s.byteAt? (start + (i - dest)) else t.byteAt? i := by
  by_cases hz : count = 0
  · simp [copyRaw, hz, show ¬ (dest ≤ i ∧ i < dest) by omega]
  have h0 : (copyRaw s t start dest count).detached = false := by simp [copyRaw, hz, ht]
  have h1 : i < (copyRaw s t start dest count).byteLength := by simp [copyRaw, hz, hi]
  rw [byteAt_eq _ i h0 h1, byteAt_eq _ i ht hi]
  simp only [copyRaw, if_neg hz, List.findSome?_append, region_read]
  by_cases ha : i < dest
  · simp [ha, show ¬ dest ≤ i by omega, show ¬ dest + count ≤ i by omega]
  by_cases hb : i < dest + count
  · rw [byteAt_eq s _ hs (by omega)]
    simp [ha, hb, Nat.le_of_not_lt ha, show ¬ dest + count ≤ i by omega]
  simp [ha, hb, Nat.le_of_not_lt hb, Nat.add_sub_of_le hdst, hi,
    Nat.add_sub_of_le (Nat.le_of_not_lt hb)]

private def sample : Bytes.Buffer := ⟨6, none, false, [⟨0, [1, 2, 3, 4, 5, 6]⟩]⟩

example : (copyRaw sample sample 0 2 4).byteAt? 5 = some 4 := rfl
example : (copyForward sample 0 2 4).byteAt? 5 = some 2 := rfl
example : (copyRaw { sample with blocks := [] } sample 0 1 4).byteAt? 2 = some 0 := rfl

end Leaner.Source.Heap.Binary
