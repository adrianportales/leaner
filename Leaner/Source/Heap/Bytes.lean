import Leaner.Source.TypedArray

/-!
ECMA-262 2025 §§10.4.5, 23.2 and 25.1–25.3. Single-agent byte buffers
and views over evaluated primitive arguments, with ordinary intrinsic
constructors. The heap owns identities and fetches the current Buffer
for every access, so all views observe writes, resizes and detachment.
World.shared distinguishes the shared blocks and their growth rules.
No host memory, floating-point operations or native byte order are used.
-/
namespace Leaner.Source.Heap.Bytes

open JS.Number TypedArray

/-- A nonempty run of explicitly stored bytes. Newer runs appear first.
Other bytes are implicitly zero, even for very large logical lengths. -/
structure Block where
  start : Nat
  bytes : List UInt8
  deriving Repr, DecidableEq

structure Buffer where
  byteLength : Nat
  capacity : Option Nat
  detached : Bool
  blocks : List Block
  deriving Repr, DecidableEq

def Buffer.maxByteLength (b : Buffer) : Nat :=
  if b.detached then 0 else b.capacity.getD b.byteLength

def Buffer.resizable (b : Buffer) : Bool := b.capacity.isSome

private def lookup (i : Nat) : List Block → UInt8
  | [] => 0
  | block :: rest =>
    if i < block.start then lookup i rest else
      match block.bytes[i - block.start]? with
      | some x => x
      | none => lookup i rest

def Buffer.byteAt? (b : Buffer) (i : Nat) : Option UInt8 :=
  if b.detached || i ≥ b.byteLength then none else some (lookup i b.blocks)

private def read (b : Buffer) (offset count : Nat) : List UInt8 :=
  (List.range count).map fun i => lookup (offset + i) b.blocks

-- Precondition at each call site: the entire write fits the current view.
-- Drop completely shadowed runs on replacement.
private def write (b : Buffer) (offset : Nat) (bytes : List UInt8) : Buffer :=
  let keep := b.blocks.filter fun old =>
    old.start < offset || offset + bytes.length < old.start + old.bytes.length
  { b with blocks := ⟨offset, bytes⟩ :: keep }

private def crop (start size : Nat) (block : Block) : Option Block :=
  let target := block.start - start
  let bytes := (block.bytes.drop (start - block.start)).take (size - target)
  if bytes.isEmpty then none else some ⟨target, bytes⟩

/-- Restrict to the given window and rebase addresses at its start.
Shrinking discards bytes permanently and growing adds implicit zeros. -/
private def window (b : Buffer) (start size : Nat) : List Block :=
  b.blocks.filterMap (crop start (min size (b.byteLength - start)))

private def number (v : Value) : Except Fault JS.Number := do
  let .number n ← unary .plus v | throw .typeError
  return n

/-- ToIndex first truncates finite inputs, so values in (-1, 0) are valid.
NaN and undefined map to zero. Both infinities are rejected. -/
def toIndex (v : Value) : Except Fault Nat := do
  let n ← number v
  let i := n.truncInt
  if !n.isNaN && !n.isFinite || i < 0 || i ≥ 2^53 then throw .rangeError
  return i.toNat

private def optionalIndex (v : Value) : Except Fault (Option Nat) := do
  if v = .undefined then return none
  return some (← toIndex v)

/-- The caller supplies the already retrieved maxByteLength option or
undefined. Model successful reservation up to the ToIndex limit. -/
def allocate (length maxByteLength : Value) : Except Fault Buffer := do
  let n ← toIndex length
  let capacity ← optionalIndex maxByteLength
  if n > capacity.getD n then throw .rangeError
  return ⟨n, capacity, false, []⟩

def resize (b : Buffer) (length : Value) : Except Fault Buffer := do
  let some capacity := b.capacity | throw .typeError
  let n ← toIndex length
  if b.detached then throw .typeError
  if n > capacity then throw .rangeError
  return { b with byteLength := n, blocks := window b 0 n }

def detach (b : Buffer) : Buffer :=
  { b with byteLength := 0, detached := true, blocks := [] }

/-- The first result replaces the original buffer. The second receives
a fresh identity. A failing transfer leaves the original untouched. -/
def transfer (b : Buffer) (length : Value) (fixed : Bool) : Except Fault (Buffer × Buffer) := do
  let n := (← optionalIndex length).getD b.byteLength
  if b.detached then throw .typeError
  let capacity := if fixed then none else b.capacity
  if n > capacity.getD n then throw .rangeError
  return (detach b, ⟨n, capacity, false, window b 0 n⟩)

private def relative (size : Nat) (arg : Value) : Except Fault Nat := do
  let n ← number arg
  if let .infinity negative := n then return if negative then 0 else size
  let i := n.truncInt
  return if i < 0 then size - i.natAbs else min size i.toNat

private def bounds (size : Nat) (start stop : Value) : Except Fault (Nat × Nat) := do
  let first ← relative size start
  let last ← if stop = .undefined then pure size else relative size stop
  return (first, last - first)

def slice (b : Buffer) (start stop : Value) : Except Fault Buffer := do
  if b.detached then throw .typeError
  let (offset, size) ← bounds b.byteLength start stop
  return ⟨size, none, false, window b offset size⟩

def bytesPerElement : Kind → Nat
  | .int8 | .uint8 | .uint8Clamped => 1
  | .int16 | .uint16 | .float16 => 2
  | .int32 | .uint32 | .float32 => 4
  | .bigInt64 | .bigUint64 | .float64 => 8

private def littleBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, bits => bits.toUInt8 :: littleBytes n (bits / 256)

private def littleWord : List UInt8 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * littleWord xs

def wordBytes (size : Nat) (little : Bool) (bits : Nat) : List UInt8 :=
  let bytes := littleBytes size bits
  if little then bytes else bytes.reverse

def bytesWord (little : Bool) (bytes : List UInt8) : Nat :=
  littleWord (if little then bytes else bytes.reverse)

/-- The input is already rounded directly from binary64 by TypedArray.convert.
Normals only need a bias and fraction adjustment. Subnormals use the
format's smallest spacing. A language NaN always writes a positive quiet NaN. -/
private def narrowBits (fraction bias : Nat) (n : JS.Number) : Nat :=
  let unit := pow2 fraction
  let maxExp := 2 * bias + 1
  let sign := if n.signBit then (maxExp + 1) * unit else 0
  match n with
  | .nan => maxExp * unit + unit / 2
  | .infinity _ => sign + maxExp * unit
  | .finite _ m =>
    let exp := m.val / width + bias - 1023
    if exp = 0 then sign + units m.val / pow2 (1075 - bias - fraction)
    else sign + exp * unit + m.val % width / pow2 (52 - fraction)

private def widen (fraction bias bits : Nat) : JS.Number :=
  let unit := pow2 fraction
  let maxExp := 2 * bias + 1
  let high := (maxExp + 1) * unit
  let sign := decide (bits ≥ high)
  let exp := bits % high / unit
  let frac := bits % unit
  if exp = maxExp then
    if frac = 0 then .infinity sign else .nan
  else
    let sig := if exp = 0 then frac else unit + frac
    roundUnits sign (sig * pow2 (1074 + max 1 exp - bias - fraction)) 1

def encode (kind : Kind) (v : Value) : Except Fault Nat := do
  match ← TypedArray.convert kind v with
  | .bigint i => return (i % 2^64).toNat
  | .number n =>
    return match kind with
    | .float16 => narrowBits 10 15 n
    | .float32 => narrowBits 23 127 n
    | .float64 => n.toBits
    | _ => (n.truncInt % 256 ^ bytesPerElement kind).toNat
  | _ => throw .typeError

def decode (kind : Kind) (bits : Nat) : Value :=
  let n := bits % (256 ^ bytesPerElement kind)
  match kind with
  | .bigInt64 => .bigint (BitVec.ofNat 64 n).toInt
  | .bigUint64 => .bigint n
  | .float16 => .number (widen 10 15 n)
  | .float32 => .number (widen 23 127 n)
  | .float64 => .number (ofBits n)
  | .int8 | .int16 | .int32 => .number (ofInt (BitVec.ofNat (8 * bytesPerElement kind) n).toInt)
  | _ => .number (ofNat n)

private def loadValue (b : Buffer) (k : Kind) (i : Nat) (little : Bool) : Value :=
  decode k (bytesWord little (read b i (bytesPerElement k)))

private def storeValue (b : Buffer) (k : Kind) (i bits : Nat) (little : Bool) : Buffer :=
  write b i (wordBytes (bytesPerElement k) little bits)

/-- Offsets are in bytes. A missing length tracks a resizable buffer. -/
structure DataView where
  offset : Nat
  length : Option Nat
  deriving Repr, DecidableEq

/-- The optional length counts complete elements, excluding a trailing
partial element on a length-tracking view. The offset is in bytes. -/
structure TypedView where
  kind : Kind
  offset : Nat
  length : Option Nat
  deriving Repr, DecidableEq

def dataView (b : Buffer) (offset length : Value) : Except Fault DataView := do
  let i ← toIndex offset
  if b.detached then throw .typeError
  if i > b.byteLength then throw .rangeError
  match ← optionalIndex length with
  | none => return ⟨i, if b.resizable then none else some (b.byteLength - i)⟩
  | some size =>
    if i + size > b.byteLength then throw .rangeError
    return ⟨i, some size⟩

def typedView (b : Buffer) (kind : Kind) (offset length : Value) : Except Fault TypedView := do
  let i ← toIndex offset
  let size := bytesPerElement kind
  if i % size ≠ 0 then throw .rangeError
  let n ← optionalIndex length
  if b.detached then throw .typeError
  if i > b.byteLength then throw .rangeError
  match n with
  | none =>
    if b.resizable then return ⟨kind, i, none⟩
    if b.byteLength % size ≠ 0 then throw .rangeError
    return ⟨kind, i, some ((b.byteLength - i) / size)⟩
  | some count =>
    if i + count * size > b.byteLength then throw .rangeError
    return ⟨kind, i, some count⟩

private def currentLength (b : Buffer) (offset size : Nat) (length : Option Nat) : Option Nat :=
  if b.detached || offset > b.byteLength then none else
    let n := length.getD ((b.byteLength - offset) / size)
    if offset + n * size > b.byteLength then none else some n

def dataByteLength (b : Buffer) (view : DataView) : Except Fault Nat :=
  match currentLength b view.offset 1 view.length with
  | some n => .ok n
  | none => .error .typeError

def dataByteOffset (b : Buffer) (view : DataView) : Except Fault Nat := do
  let _ ← dataByteLength b view
  return view.offset

private def dataPosition (b : Buffer) (view : DataView) (k : Kind) (i : Nat) :
    Except Fault Nat := do
  let length ← dataByteLength b view
  if i + bytesPerElement k > length then throw .rangeError
  return view.offset + i

def dataGet (b : Buffer) (view : DataView) (kind : Kind) (offset littleEndian : Value) :
    Except Fault Value := do
  if kind = .uint8Clamped then throw .typeError
  let i ← toIndex offset
  let pos ← dataPosition b view kind i
  return loadValue b kind pos littleEndian.truthy

/-- SetViewValue coerces the offset, then the value, before checking the
view or the requested range. The caller returns undefined after storing. -/
def dataSet (b : Buffer) (view : DataView) (kind : Kind) (offset value littleEndian : Value) :
    Except Fault Buffer := do
  if kind = .uint8Clamped then throw .typeError
  let i ← toIndex offset
  let bits ← encode kind value
  let pos ← dataPosition b view kind i
  return storeValue b kind pos bits littleEndian.truthy

def typedLength? (b : Buffer) (view : TypedView) : Option Nat :=
  currentLength b view.offset (bytesPerElement view.kind) view.length

def typedLength (b : Buffer) (view : TypedView) : Nat :=
  (typedLength? b view).getD 0

def typedByteLength (b : Buffer) (view : TypedView) : Nat :=
  typedLength b view * bytesPerElement view.kind

def typedByteOffset (b : Buffer) (view : TypedView) : Nat :=
  if (typedLength? b view).isSome then view.offset else 0

/-- A primitive property key with no canonical numeric index belongs to
ordinary property handling. Number -0 becomes the key "0", whereas the
literal key "-0" is a canonical, invalid integer index. -/
def canonicalIndex (key : Value) : Option JS.Number :=
  if let .number x := key then some (if x.isZero then zero else x) else
    let s := key.text
    if s = [45, 48] then some negZero else
      let n := StringNumeric.toNumber s
      if (Value.number n).text = s then some n else none

private def typedPosition (b : Buffer) (view : TypedView) (index : JS.Number) : Option Nat := do
  guard (index.isInteger && !index.signBit)
  let i := index.truncInt.toNat
  guard (i < typedLength b view)
  return view.offset + i * bytesPerElement view.kind

/-- This unshared agent uses little-endian typed arrays. DataViews
select their order independently for each access. -/
def typedGet (b : Buffer) (view : TypedView) (index : JS.Number) : Value :=
  match typedPosition b view index with
  | none => .undefined
  | some i => loadValue b view.kind i true

/-- Integer-indexed writes first coerce the value, even when the index
is invalid. The assignment expression evaluates to the original value. -/
def typedSet (b : Buffer) (view : TypedView) (index : JS.Number) (value : Value) :
    Except Fault Buffer := do
  let bits ← encode view.kind value
  let some i := typedPosition b view index | return b
  return storeValue b view.kind i bits true

private def typedBlock (kind : Kind) (length : Nat) : Except Fault (Buffer × TypedView) := do
  let size := length * bytesPerElement kind
  if size ≥ 2^53 then throw .rangeError
  return (⟨size, none, false, []⟩, ⟨kind, 0, some length⟩)

def typedAllocate (kind : Kind) (length : Value) : Except Fault (Buffer × TypedView) := do
  typedBlock kind (← toIndex length)

def typedFromList (kind : Kind) (values : List Value) : Except Fault (Buffer × TypedView) := do
  let (b, view) ← typedBlock kind values.length
  let words ← values.mapM (encode kind)
  let bytes := words.flatMap (wordBytes (bytesPerElement kind) true)
  return (if bytes.isEmpty then b else write b 0 bytes, view)

/-- A subarray shares its original buffer. Omission of the end on an
auto-length source keeps the result length-tracking. -/
def typedSubarray (b : Buffer) (view : TypedView) (start stop : Value) :
    Except Fault TypedView := do
  let (first, n) ← bounds (typedLength b view) start stop
  let offset := view.offset + first * bytesPerElement view.kind
  let length := if view.length.isNone && stop = .undefined then .undefined else Value.number (ofNat n)
  typedView b view.kind (.number (ofNat offset)) length

/-- A slice creates a fixed buffer and copies raw bytes. NaN payloads
survive even though decoding them would yield a single language NaN. -/
def typedSlice (b : Buffer) (view : TypedView) (start stop : Value) :
    Except Fault (Buffer × TypedView) := do
  let some count := typedLength? b view | throw .typeError
  let (first, n) ← bounds count start stop
  let size := bytesPerElement view.kind
  let blocks := window b (view.offset + first * size) (n * size)
  return (⟨n * size, none, false, blocks⟩, ⟨view.kind, 0, some n⟩)

private theorem little_length (size bits : Nat) : (littleBytes size bits).length = size := by
  induction size generalizing bits with
  | zero => rfl
  | succ n ih => rw [littleBytes, List.length_cons, ih]

theorem wordBytes_length (size bits : Nat) (little : Bool) :
    (wordBytes size little bits).length = size := by
  cases little <;> simp [wordBytes, little_length]

private theorem little_roundtrip (size bits : Nat) :
    littleWord (littleBytes size bits) = bits % 256^size := by
  induction size generalizing bits with
  | zero => simp [littleBytes, littleWord, Nat.mod_one]
  | succ n ih =>
    rw [littleBytes, littleWord, ih, Nat.pow_succ', Nat.mod_mul]
    rfl

theorem bytesWord_wordBytes (size bits : Nat) (little : Bool) :
    bytesWord little (wordBytes size little bits) = bits % 256^size := by
  cases little <;> simp [bytesWord, wordBytes, little_roundtrip]

private theorem read_write (b : Buffer) (i : Nat) (xs : List UInt8) :
    read (write b i xs) i xs.length = xs := by
  apply List.ext_getElem (by simp [read])
  intro j _ hj
  simp only [read, List.getElem_map, List.getElem_range, write, lookup,
    Nat.not_lt.mpr (Nat.le_add_right i j), if_false, Nat.add_sub_cancel_left,
    List.getElem?_eq_getElem hj]

private theorem load_store (b : Buffer) (k : Kind) (i bits : Nat) (little : Bool) :
    loadValue (storeValue b k i bits little) k i little = decode k bits := by
  have h := read_write b i (wordBytes (bytesPerElement k) little bits)
  rw [wordBytes_length] at h
  rw [loadValue, storeValue, h, bytesWord_wordBytes]
  simp only [decode, Nat.mod_mod]

theorem dataSet_dataGet (b b' : Buffer) (view : DataView) (k : Kind)
    (offset value order : Value) (h : dataSet b view k offset value order = .ok b') :
    dataGet b' view k offset order = (encode k value).map (decode k) := by
  by_cases hk : k = .uint8Clamped
  · subst k
    contradiction
  cases hi : toIndex offset with
  | error e => simp [dataSet, hk, hi, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  | ok i =>
    cases he : encode k value with
    | error e => simp [dataSet, hk, hi, he, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    | ok bits =>
      cases hp : dataPosition b view k i with
      | error e => simp [dataSet, hk, hi, he, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
      | ok p =>
        simp [dataSet, hk, hi, he, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        subst b'
        have pos : dataPosition (storeValue b k p bits order.truthy) view k i = .ok p := hp
        simp [dataGet, hk, hi, pos, he, Bind.bind, Except.bind, load_store]
        rfl

theorem typedLength_fits (b : Buffer) (view : TypedView) (n : Nat)
    (h : typedLength? b view = some n) :
    b.detached = false ∧ view.offset + n * bytesPerElement view.kind ≤ b.byteLength := by
  unfold typedLength? currentLength at h
  split at h
  · contradiction
  · rename_i attached
    simp at attached
    dsimp only at h
    split at h
    · contradiction
    · rename_i fits
      cases h
      exact ⟨attached.1, Nat.le_of_not_gt fits⟩

theorem typedSet_read (b b' : Buffer) (view : TypedView) (index : JS.Number) (value : Value)
    (whole : index.isInteger = true) (plusSign : index.signBit = false)
    (inside : index.truncInt.toNat < typedLength b view)
    (h : typedSet b view index value = .ok b') :
    (encode view.kind value).map (decode view.kind) = .ok (typedGet b' view index) := by
  let p := view.offset + index.truncInt.toNat * bytesPerElement view.kind
  have hp : typedPosition b view index = some p := by
    simp [typedPosition, whole, plusSign, inside, guard, p]
  cases he : encode view.kind value with
  | error e => simp [typedSet, he, Bind.bind, Except.bind] at h
  | ok bits =>
    simp [typedSet, he, hp, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    subst b'
    have pos : typedPosition (storeValue b view.kind p bits true) view index = some p := hp
    rw [typedGet, pos]
    simp only [load_store]
    rfl

theorem detached_views (b : Buffer) (v : DataView) (t : TypedView) :
    dataByteLength (detach b) v = .error .typeError ∧
    typedLength? (detach b) t = none ∧ typedByteOffset (detach b) t = 0 := by
  exact ⟨rfl, rfl, rfl⟩

theorem typedSet_invalid (b : Buffer) (view : TypedView) (index : JS.Number) (value : Value)
    (outside : typedLength b view ≤ index.truncInt.toNat) :
    typedSet b view index value = (encode view.kind value).map (fun _ => b) := by
  have hp : typedPosition b view index = none := by
    unfold typedPosition
    cases index.isInteger <;> cases index.signBit <;> simp [guard, Nat.not_lt.mpr outside]
  unfold typedSet
  rw [hp]
  cases encode view.kind value <;> rfl

private def blockByte (i : Nat) (block : Block) : Option UInt8 :=
  if i < block.start then none else block.bytes[i - block.start]?

private theorem lookup_cons (i : Nat) (block : Block) (xs : List Block) :
    lookup i (block :: xs) = (blockByte i block).getD (lookup i xs) := by
  rw [lookup, blockByte]
  split
  · rfl
  · cases block.bytes[i - block.start]? <;> rfl

private theorem crop_byte (block : Block) (start size i : Nat) :
    (crop start size block).bind (blockByte i) =
      if i < size then blockByte (start + i) block else none := by
  let target := block.start - start
  let bytes := (block.bytes.drop (start - block.start)).take (size - target)
  have h : blockByte i ⟨target, bytes⟩ =
      if i < size then blockByte (start + i) block else none := by
    simp only [blockByte, bytes, target, List.getElem?_take, List.getElem?_drop]
    split
    · rw [if_pos (show start + i < block.start by omega)]
      split <;> rfl
    · rename_i hi
      rw [if_neg (show ¬ start + i < block.start by omega)]
      rw [show start - block.start + (i - (block.start - start)) = start + i - block.start by omega]
      split <;> split <;> first | rfl | omega
  rw [← h]
  change (if bytes.isEmpty then none else some (Block.mk target bytes)).bind _ = _
  split
  · rename_i empty
    simp [blockByte, List.isEmpty_iff.mp empty]
  · rfl

private theorem lookup_crop (xs : List Block) (start size i : Nat) :
    lookup i (xs.filterMap (crop start size)) =
      if i < size then lookup (start + i) xs else 0 := by
  induction xs with
  | nil => simp [lookup]
  | cons b bs ih =>
    have h := crop_byte b start size i
    rw [List.filterMap_cons, lookup_cons]
    cases hc : crop start size b <;> rw [hc] at h
    · rw [ih]
      split
      · rename_i hlt
        rw [if_pos hlt] at h
        change none = _ at h
        rw [← h]
        rfl
      · rfl
    · rw [lookup_cons, ih]
      split <;> simp_all

/-- A resize preserves every retained byte and fills new space with zero. -/
theorem resize_byte (b b' : Buffer) (length : Value) (i : Nat) (h : resize b length = .ok b') :
    b'.byteAt? i = if i < b'.byteLength then some ((b.byteAt? i).getD 0) else none := by
  cases hc : b.capacity with
  | none => simp [resize, hc] at h
  | some capacity =>
    cases hn : toIndex length with
    | error e => simp [resize, hc, hn, Bind.bind, Except.bind] at h
    | ok n =>
      cases hd : b.detached
      · by_cases hl : n > capacity
        · simp [resize, hc, hn, hd, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
        · simp [resize, hc, hn, hd, hl, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          subst b'
          simp only [Buffer.byteAt?, window, hd, lookup_crop, Nat.sub_zero, Nat.zero_add,
            Bool.false_or, decide_eq_true_eq, Nat.lt_min]
          by_cases hlt : i < n
          · by_cases hb : i < b.byteLength
            · simp [hlt, hb, Nat.not_le.mpr hlt, Nat.not_le.mpr hb]
            · simp [hlt, hb, Nat.not_le.mpr hlt, Nat.le_of_not_lt hb]
          · simp [hlt, Nat.le_of_not_lt hlt]
      · simp [resize, hc, hn, hd, Bind.bind, Except.bind] at h

example : canonicalIndex (.number negZero) = some zero := rfl
example : canonicalIndex (.string [45, 48]) = some negZero := rfl
example : canonicalIndex (.string [48, 49]) = none := by decide +kernel
example : allocate (.number posInf) (.bigint 1) = .error .rangeError := rfl
example : (encode .float16 (.number negZero)).toOption = some 0x8000 := by decide +kernel
example : encode .float32 (.number .nan) = .ok 0x7fc00000 := rfl
example : encode .float64 (.number negZero) = .ok 0x8000000000000000 := rfl
example : encode .bigInt64 (.bigint (-1)) = .ok 0xffffffffffffffff := rfl
example : decode .float16 1 = .number (ofBits 0x3e70000000000000) := by decide +kernel
example : decode .float16 0xffff = .number .nan := rfl
example : decode .float32 0x80000000 = .number negZero := by decide +kernel

-- DataView writes in big-endian order by default. Typed arrays observe
-- the same backing bytes through their own little-endian ordering.
example : (do
    let b ← allocate (.number (ofNat 8)) .undefined
    let d ← dataView b (.number (ofNat 1)) .undefined
    let t ← typedView b .uint16 (.number (ofNat 2)) .undefined
    let b ← dataSet b d .uint32 (.number (ofNat 1)) (.number (ofNat 0x01020304)) .undefined
    pure (typedGet b t zero) : Except Fault Value).toOption =
    some (.number (ofNat 0x0201)) := by decide +kernel

-- Fixed and tracking views can recover after a resize. Discarded
-- storage returns as zeroes, even when shrinkage split an element.
example : (do
    let b ← allocate (.number (ofNat 4)) (.number (ofNat 8))
    let fixed ← typedView b .uint16 .undefined (.number (ofNat 2))
    let auto ← typedView b .uint16 .undefined .undefined
    let b ← typedSet b auto zero (.number (ofNat 0xabcd))
    let b ← resize b (.number (ofNat 1))
    let b' ← resize b (.number (ofNat 7))
    pure (typedLength? b fixed, typedLength? b auto, typedLength b' fixed, typedLength b' auto,
      typedGet b' fixed zero) : Except Fault (Option Nat × Option Nat × Nat × Nat × Value)).toOption =
    some (none, some 0, 2, 3, .number (ofNat 0xcd)) := by decide +kernel

example : (do
    let b ← allocate (.number (ofNat 2)) (.number (ofNat 4))
    let f ← typedView b .float16 .undefined .undefined
    let u ← typedView b .uint16 .undefined .undefined
    let b ← typedSet b u zero (.number (ofNat 0x7ff8))
    let (copy, _) ← typedSlice b f .undefined .undefined
    let raw ← typedView copy .uint16 .undefined .undefined
    pure (typedGet copy raw zero) : Except Fault Value).toOption =
    some (.number (ofNat 0x7ff8)) := by decide +kernel

example : (do
    let b ← allocate (.number (ofNat (2^53 - 1))) .undefined
    let v ← typedView b .uint8 .undefined .undefined
    let b ← typedSet b v (ofNat (2^53 - 2)) (.number (ofNat 255))
    pure (typedGet b v (ofNat (2^53 - 2))) : Except Fault Value).toOption =
    some (.number (ofNat 255)) := by decide +kernel

end Leaner.Source.Heap.Bytes
