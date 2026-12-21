import Leaner.Source.Heap.Binary.Base

/-!
Uint8Array base64 and hexadecimal conversions, ECMA-262 2026 §23.3.
The decoders return a committed prefix even on a syntax error. This lets
setFromHex and setFromBase64 update the backing buffer before throwing.
All input positions count UTF-16 code units, including skipped whitespace.
-/
namespace Leaner.Source.Heap.Binary.Codecs

inductive LastChunk where
  | loose | strict | stop
  deriving Repr, DecidableEq

structure Decoded where
  read : Nat
  bytes : List UInt8
  invalid : Bool
  deriving Repr, DecidableEq

private structure Sink where
  room : Nat
  read : Nat := 0
  rev : List UInt8 := []

private def Sink.done (s : Sink) : Decoded := ⟨s.read, s.rev.reverse, false⟩
private def Sink.bad (s : Sink) : Decoded := ⟨s.read, s.rev.reverse, true⟩

private def hexDigit (u : UInt16) : Option Nat :=
  let n := u.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else none

private def hexChar (n : Nat) : UInt16 := (if n < 10 then 48 + n else 87 + n).toUInt16

def toHex (bytes : List UInt8) : Units :=
  bytes.flatMap fun b => [hexChar (b.toNat / 16), hexChar (b.toNat % 16)]

private def scanHex (input : Units) (s : Sink) : Decoded :=
  match input with
  | a :: b :: rest =>
    if s.room = 0 then s.done else
    match hexDigit a, hexDigit b with
    | some hi, some lo =>
      scanHex rest ⟨s.room - 1, s.read + 2, (hi * 16 + lo).toUInt8 :: s.rev⟩
    | _, _ => s.bad
  | _ => s.done

/-- The odd-length check precedes even the zero-capacity check. -/
def fromHex (input : Units) (limit := 0x1fffffffffffff) : Decoded :=
  if input.length % 2 ≠ 0 then ⟨0, [], true⟩ else scanHex input { room := limit }

private def digit (url : Bool) (u : UInt16) : Option Nat :=
  let n := u.toNat
  if 65 ≤ n ∧ n ≤ 90 then some (n - 65)
  else if 97 ≤ n ∧ n ≤ 122 then some (n - 71)
  else if 48 ≤ n ∧ n ≤ 57 then some (n + 4)
  else if n = (if url then 45 else 43) then some 62
  else if n = (if url then 95 else 47) then some 63
  else none

private def letter (url : Bool) (n : Nat) : UInt16 :=
  if n < 26 then (65 + n).toUInt16
  else if n < 52 then (71 + n).toUInt16
  else if n < 62 then (n - 4).toUInt16
  else if n = 62 then (if url then 45 else 43)
  else if url then 95 else 47

private def encode64 (url omitPadding : Bool) (bytes : List UInt8) (rev : Units) : Units :=
  let ch := letter url
  match bytes with
  | [] => rev.reverse
  | [x] =>
    let out := ch (x.toNat % 4 * 16) :: ch (x.toNat / 4) :: rev
    (if omitPadding then out else 61 :: 61 :: out).reverse
  | [x, y] =>
    let out := ch (y.toNat % 16 * 4) :: ch (x.toNat % 4 * 16 + y.toNat / 16) ::
      ch (x.toNat / 4) :: rev
    (if omitPadding then out else 61 :: out).reverse
  | x :: y :: z :: rest =>
    encode64 url omitPadding rest (ch (z.toNat % 64) :: ch (y.toNat % 16 * 4 + z.toNat / 64) ::
      ch (x.toNat % 4 * 16 + y.toNat / 16) :: ch (x.toNat / 4) :: rev)

def toBase64 (bytes : List UInt8) (url := false) (omitPadding := false) : Units :=
  encode64 url omitPadding bytes []

private def space (c : UInt16) : Bool :=
  c == 9 || c == 10 || c == 12 || c == 13 || c == 32

-- A pending quartet is kept separate from the committed prefix. Two
-- digits can end in one byte, three in two, four always yield three.
private inductive Chunk where
  | empty | one (a : Nat) | two (a b : Nat) | three (a b c : Nat)

private def first (a b : Nat) := (a * 4 + b / 16).toUInt8
private def second (b c : Nat) := (b % 16 * 16 + c / 4).toUInt8
private def third (c d : Nat) := (c % 4 * 64 + d).toUInt8

private def finish (strict : Bool) (length : Nat) (p : Chunk) (s : Sink) : Decoded :=
  match p with
  | .two a b =>
    if strict && b % 16 != 0 then s.bad else
    ⟨length, (first a b :: s.rev).reverse, false⟩
  | .three a b c =>
    if strict && c % 4 != 0 then s.bad else
    ⟨length, (second b c :: first a b :: s.rev).reverse, false⟩
  | _ => s.bad

private def unpadded (last : LastChunk) (length : Nat) (p : Chunk) (s : Sink) : Decoded :=
  match p with
  | .empty => ⟨length, s.rev.reverse, false⟩
  | _ => match last with
    | .stop => s.done
    | .strict => s.bad
    | .loose => finish false length p s

private def padded (last : LastChunk) (length : Nat) (suffix : Units) (p : Chunk)
    (s : Sink) : Decoded :=
  match p with
  | .two .. =>
    match suffix.dropWhile space with
    | [] => if last = .stop then s.done else s.bad
    | c :: rest =>
      if c == 61 && rest.all space then finish (last = .strict) length p s else s.bad
  | .three .. =>
    if suffix.all space then finish (last = .strict) length p s else s.bad
  | _ => s.bad

private def scan64 (url : Bool) (last : LastChunk) (input : Units) (i : Nat) (p : Chunk)
    (s : Sink) : Decoded :=
  if s.room = 0 then s.done else
  match input with
  | [] => unpadded last i p s
  | u :: rest =>
    if space u then scan64 url last rest (i + 1) p s
    else if u = 61 then padded last (i + 1 + rest.length) rest p s
    else match digit url u with
    | none => s.bad
    | some d =>
      -- A digit must be valid before it can justify stopping for lack
      -- of space. Padding and whitespace have their own rules above.
      match p with
      | .empty => scan64 url last rest (i + 1) (.one d) s
      | .one a => scan64 url last rest (i + 1) (.two a d) s
      | .two a b =>
        if s.room < 2 then s.done else scan64 url last rest (i + 1) (.three a b d) s
      | .three a b c =>
        if s.room < 3 then s.done else
        scan64 url last rest (i + 1) .empty
          ⟨s.room - 3, i + 1, third c d :: second b c :: first a b :: s.rev⟩

def fromBase64 (input : Units) (url := false) (last := LastChunk.loose)
    (limit := 0x1fffffffffffff) : Decoded :=
  scan64 url last input 0 .empty { room := limit }

/-! Typed array methods. The kind check precedes all user code. Options
getters can detach or resize the buffer, so validation of the byte window
and reading its contents must follow both property reads. -/

private def validate (receiver : Val) : Eval View := do
  let view ← requireView receiver
  ensure (view.kind == .uint8)
  return view

private def snapshot (view : View) : Eval (Bytes.Buffer × Nat) := do
  let b ← view.current
  let some n := Bytes.typedLength? b view.spec | fault .typeError
  return (b, n)

private def urlAlphabet (id : Nat) : Eval Bool := do
  let v ← getName id "alphabet"
  if v == .undefined || v == .str "base64" then return false
  if v == .str "base64url" then return true
  fault .typeError

private def decodeOptions (options : Val) : Eval (Bool × LastChunk) := do
  if options == .undefined then return (false, .loose)
  let id ← requireObject options
  let url ← urlAlphabet id
  let v ← getName id "lastChunkHandling"
  if v == .undefined || v == .str "loose" then return (url, .loose)
  if v == .str "strict" then return (url, .strict)
  if v == .str "stop-before-partial" then return (url, .stop)
  fault .typeError

private def encodeOptions (options : Val) : Eval (Bool × Bool) := do
  if options == .undefined then return (false, false)
  let id ← requireObject options
  let url ← urlAlphabet id
  return (url, (← getName id "omitPadding").truthy)

private def packed (bytes : List UInt8) : Bytes.Buffer :=
  ⟨bytes.length, none, false, if bytes.isEmpty then [] else [⟨0, bytes⟩]⟩

-- The static methods allocate the intrinsic Uint8Array even if inherited
-- or called with a custom receiver. There is no species lookup.
private def allocate (result : Decoded) : Eval Val := do
  if result.invalid then fault .syntaxError
  let id ← make "Uint8Array"
  let buffer ← make "ArrayBuffer" (some (.buffer (packed result.bytes)))
  putSlot id (.typed buffer ⟨.uint8, 0, some result.bytes.length⟩)
  return .obj id

private def commit (view : View) (b : Bytes.Buffer) (result : Decoded) : Eval Val := do
  let written := result.bytes.length
  if written ≠ 0 then
    putSlot view.buffer (.buffer (copyRaw (packed result.bytes) b 0 view.spec.offset written))
  if result.invalid then fault .syntaxError
  let id ← alloc { proto := (← world).proto "Object", properties := [
    (.name "read", .data (.nat result.read) true true true),
    (.name "written", .data (.nat written) true true true)] }
  return .obj id

private def decode (into : Option View) (base64 : Bool) (args : List Val) : Eval Val := do
  let .prim (.string input) := arg args | fault .typeError
  let (url, last) ← if base64 then decodeOptions (arg args 1) else pure (false, .loose)
  let parse n := if base64 then fromBase64 input url last n else fromHex input n
  match into with
  | none => allocate (parse 0x1fffffffffffff)
  | some view =>
    let (b, n) ← snapshot view
    commit view b (parse n)

-- Overlay oldest to newest to preserve shadowing. Copy only the window
-- being encoded, including implicit zeroes, and visit each run once.
private def materialize (b : Bytes.Buffer) (offset n : Nat) : List UInt8 := Id.run do
  let mut a := Array.replicate n (0 : UInt8)
  for run in b.blocks.reverse do
    let mut i := run.start - offset
    if i ≥ n then continue
    for x in run.bytes.drop (offset - run.start) do
      if i ≥ n then break
      a := a.setIfInBounds i x
      i := i + 1
  return a.toList

private def encodedLength (base64 omitPadding : Bool) (n : Nat) : Nat :=
  if !base64 then 2 * n else
    n / 3 * 4 + (if n % 3 = 0 then 0 else if omitPadding then n % 3 + 1 else 4)

private def encode (view : View) (base64 : Bool) (args : List Val) : Eval Val := do
  let (url, omitPadding) ← if base64 then encodeOptions (arg args) else pure (false, false)
  let (b, n) ← snapshot view
  -- Sparse buffers can represent much larger strings than we can
  -- materialize. Report a model limit before allocating any storage.
  if encodedLength base64 omitPadding n > 1048576 then block "large Uint8Array encoding"
  let bytes := materialize b view.spec.offset n
  return .prim (.string (if base64 then toBase64 bytes url omitPadding else toHex bytes))

def setup : Realm.Setup Unit := do
  Realm.methods "Uint8Array" [("fromBase64", 1), ("fromHex", 1)]
  Realm.methods "Uint8Array.prototype"
    [("toBase64", 0), ("setFromBase64", 1), ("toHex", 0), ("setFromHex", 1)]

def handles (name : String) : Bool := "Uint8Array.".toList.isPrefixOf name.toList

def run (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  match name with
  | "Uint8Array.fromBase64" => decode none true args
  | "Uint8Array.fromHex" => decode none false args
  | "Uint8Array.prototype.setFromBase64" => decode (some (← validate receiver)) true args
  | "Uint8Array.prototype.setFromHex" => decode (some (← validate receiver)) false args
  | "Uint8Array.prototype.toBase64" => encode (← validate receiver) true args
  | "Uint8Array.prototype.toHex" => encode (← validate receiver) false args
  | _ => block ("unknown Uint8Array method " ++ name)

/-! Read and write bounds hold even when decoding fails or stops with
a partially filled chunk. They justify committing the prefix without a
further capacity check after the last observable option lookup. -/

private def Bounded (s : Sink) (stop : Nat) (r : Decoded) : Prop :=
  r.read ≤ stop ∧ r.bytes.length ≤ s.rev.length + s.room

private theorem done_bound {s : Sink} {stop : Nat} (h : s.read ≤ stop) :
    Bounded s stop s.done := by
  simp [Bounded, Sink.done, h]

private theorem bad_bound {s : Sink} {stop : Nat} (h : s.read ≤ stop) :
    Bounded s stop s.bad := by
  simp [Bounded, Sink.bad, h]

private theorem scanHex_bounds (input : Units) (s : Sink) :
    Bounded s (s.read + input.length) (scanHex input s) := by
  match input with
  | [] => exact done_bound (Nat.le_refl _)
  | [_] => exact done_bound (Nat.le_add_right ..)
  | a :: b :: rest =>
    rw [scanHex]
    split
    · exact done_bound (Nat.le_add_right ..)
    · cases ha : hexDigit a with
      | none => exact bad_bound (Nat.le_add_right ..)
      | some hi =>
        cases hb : hexDigit b with
        | none => exact bad_bound (Nat.le_add_right ..)
        | some lo =>
          have ih := scanHex_bounds rest
            ⟨s.room - 1, s.read + 2, (hi * 16 + lo).toUInt8 :: s.rev⟩
          simp only [Bounded, List.length_cons] at ih ⊢
          omega

theorem fromHex_bounds (input : Units) (limit : Nat) :
    let r := fromHex input limit
    r.read ≤ input.length ∧ r.bytes.length ≤ limit := by
  simp only [fromHex]
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · simpa [Bounded] using scanHex_bounds input { room := limit }

private def Chunk.need : Chunk → Nat
  | .empty | .one .. => 0
  | .two .. => 1
  | .three .. => 2

private theorem finish_bound {s : Sink} {stop : Nat} (strict : Bool) {p : Chunk}
    (hp : p.need ≤ s.room) (h : s.read ≤ stop) :
    Bounded s stop (finish strict stop p s) := by
  cases p with
  | empty | one _ => exact bad_bound h
  | two a b | three a b c =>
    simp only [finish]
    split
    · exact bad_bound h
    · simp only [Chunk.need, Bounded, List.length_reverse, List.length_cons] at hp ⊢
      omega

private theorem unpadded_bound {s : Sink} {stop : Nat} (last : LastChunk) {p : Chunk}
    (hp : p.need ≤ s.room) (h : s.read ≤ stop) :
    Bounded s stop (unpadded last stop p s) := by
  cases p with
  | empty => simp [Bounded, unpadded]
  | one _ | two _ _ | three _ _ _ =>
    cases last with
    | loose => exact finish_bound false hp h
    | strict => exact bad_bound h
    | stop => exact done_bound h

private theorem padded_bound {s : Sink} {stop : Nat} (last : LastChunk)
    (suffix : Units) {p : Chunk} (hp : p.need ≤ s.room) (h : s.read ≤ stop) :
    Bounded s stop (padded last stop suffix p s) := by
  cases p with
  | empty | one _ => exact bad_bound h
  | two a b =>
    simp only [padded]
    split
    · split
      · exact done_bound h
      · exact bad_bound h
    · split
      · exact finish_bound _ hp h
      · exact bad_bound h
  | three a b c =>
    simp only [padded]
    split
    · exact finish_bound _ hp h
    · exact bad_bound h

private theorem scan64_bounds (url : Bool) (last : LastChunk) (input : Units) (i : Nat)
    (p : Chunk) (s : Sink) (hp : p.need ≤ s.room) (hr : s.read ≤ i) :
    Bounded s (i + input.length) (scan64 url last input i p s) := by
  induction input generalizing i p s with
  | nil =>
    rw [scan64]
    split
    · exact done_bound hr
    · exact unpadded_bound last hp hr
  | cons u rest ih =>
    rw [scan64, List.length_cons, show i + (rest.length + 1) = i + 1 + rest.length by omega]
    have h : s.read ≤ i + 1 + rest.length := by omega
    split
    · exact done_bound h
    · split
      · exact ih _ _ s hp (by omega)
      · split
        · exact padded_bound last rest hp h
        · cases hd : digit url u with
          | none => exact bad_bound h
          | some d =>
            cases p with
            | empty => exact ih _ (.one d) s (Nat.zero_le _) (by omega)
            | one a => exact ih _ (.two a d) s (by change 1 ≤ _; omega) (by omega)
            | two a b =>
              dsimp only
              split
              · exact done_bound h
              · exact ih _ (.three a b d) s (by change 2 ≤ _; omega) (by omega)
            | three a b c =>
              dsimp only
              split
              · exact done_bound h
              · have next := ih (i + 1) .empty
                  ⟨s.room - 3, i + 1, third c d :: second b c :: first a b :: s.rev⟩
                  (Nat.zero_le _) (Nat.le_refl _)
                simp only [Bounded, List.length_cons] at next ⊢
                omega

theorem fromBase64_bounds (input : Units) (url : Bool) (last : LastChunk) (limit : Nat) :
    let r := fromBase64 input url last limit
    r.read ≤ input.length ∧ r.bytes.length ≤ limit := by
  simpa [fromBase64, Bounded] using scan64_bounds url last input 0 .empty { room := limit }
    (Nat.zero_le _) (Nat.le_refl _)

/-! Hexadecimal round trips with arbitrary target capacity, including zero.
The length formulas also justify the encoding budget before reading the view. -/

private theorem hex_inverse (n : Nat) (hn : n < 16) : hexDigit (hexChar n) = some n := by
  simp only [hexDigit, hexChar, Nat.toUInt16, UInt16.toNat_ofNat']
  split
  · rw [if_pos (by omega)]
    congr 1
    omega
  · rw [if_neg (by omega), if_pos (by omega)]
    congr 1
    omega

theorem toHex_length (bytes : List UInt8) : (toHex bytes).length = 2 * bytes.length := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    change (hexChar _ :: hexChar _ :: toHex bs).length = _
    rw [List.length_cons, List.length_cons, ih, List.length_cons]
    omega

private theorem scanHex_roundtrip (bytes : List UInt8) (s : Sink) :
    scanHex (toHex bytes) s =
      ⟨s.read + 2 * (bytes.take s.room).length, s.rev.reverse ++ bytes.take s.room, false⟩ := by
  induction bytes generalizing s with
  | nil => simp [toHex, scanHex, Sink.done]
  | cons b bs ih =>
    change scanHex (hexChar (b.toNat / 16) :: hexChar (b.toNat % 16) :: toHex bs) s = _
    rw [scanHex]
    by_cases hz : s.room = 0
    · simp [hz, Sink.done]
    · have hb : b.toNat < 256 := b.toNat_lt_size
      have pack : (b.toNat / 16 * 16 + b.toNat % 16).toUInt8 = b := by
        rw [show b.toNat / 16 * 16 + b.toNat % 16 = b.toNat by omega]
        exact UInt8.ofNat_toNat
      have take : (b :: bs).take s.room = b :: bs.take (s.room - 1) := by
        cases he : s.room with
        | zero => contradiction
        | succ n => rfl
      rw [if_neg hz, hex_inverse _ (by omega), hex_inverse _ (by omega)]
      simp only [pack, ih, take, List.length_cons, List.reverse_cons, List.append_assoc,
        List.cons_append, List.nil_append, Decoded.mk.injEq, and_true]
      omega

theorem fromHex_toHex (bytes : List UInt8) (limit : Nat) :
    fromHex (toHex bytes) limit = ⟨2 * (bytes.take limit).length, bytes.take limit, false⟩ := by
  rw [fromHex, toHex_length, if_neg (by omega)]
  simpa using scanHex_roundtrip bytes { room := limit }

private theorem encode64_length (url omitPadding : Bool) (bytes : List UInt8) (rev : Units) :
    (encode64 url omitPadding bytes rev).length =
      rev.length + encodedLength true omitPadding bytes.length := by
  match bytes with
  | [] | [_] | [_, _] =>
    cases omitPadding <;>
      simp [encode64, encodedLength] <;> omega
  | x :: y :: z :: rest =>
    rw [encode64, encode64_length]
    simp only [List.length_cons, encodedLength, Bool.not_true, Bool.false_eq_true, if_false]
    rw [show (rest.length + 1 + 1 + 1) % 3 = rest.length % 3 by omega]
    omega

theorem toBase64_length (bytes : List UInt8) (url omitPadding : Bool) :
    (toBase64 bytes url omitPadding).length =
      bytes.length / 3 * 4 +
        (if bytes.length % 3 = 0 then 0 else if omitPadding then bytes.length % 3 + 1 else 4) := by
  simp [toBase64, encode64_length, encodedLength]

/-! RFC 4648 round trips. The alphabet check uses kernel computation on
64 indices per alphabet. The byte sequence and target capacity are arbitrary. -/

private theorem valid_letter (url : Bool) (n : Nat) (hn : n < 64) :
    space (letter url n) = false ∧ letter url n ≠ 61 ∧ digit url (letter url n) = some n := by
  have all : (List.range 64).all (fun i =>
      !space (letter url i) && letter url i != 61 && digit url (letter url i) == some i) = true := by
    cases url <;> decide +kernel
  simpa [and_assoc] using List.all_eq_true.mp all n (List.mem_range.mpr hn)

private theorem encode64_append (url omitPadding : Bool) (bytes : List UInt8) (rev : Units) :
    encode64 url omitPadding bytes rev = rev.reverse ++ toBase64 bytes url omitPadding := by
  unfold toBase64
  match bytes with
  | [] | [_] | [_, _] => cases omitPadding <;> simp [encode64, List.reverse_cons]
  | x :: y :: z :: rest =>
    rw [encode64, encode64, encode64_append, encode64_append url omitPadding rest _]
    simp [List.reverse_cons]

private theorem scan_letter (url : Bool) (last : LastChunk) (d : Nat) (rest : Units)
    (i : Nat) (p : Chunk) (s : Sink) (hd : d < 64) (hr : 0 < s.room) :
    scan64 url last (letter url d :: rest) i p s =
      match p with
      | .empty => scan64 url last rest (i + 1) (.one d) s
      | .one a => scan64 url last rest (i + 1) (.two a d) s
      | .two a b =>
        if s.room < 2 then s.done else scan64 url last rest (i + 1) (.three a b d) s
      | .three a b c =>
        if s.room < 3 then s.done else
        scan64 url last rest (i + 1) .empty
          ⟨s.room - 3, i + 1, third c d :: second b c :: first a b :: s.rev⟩ := by
  obtain ⟨h₀,h₁,h₂⟩ := valid_letter url d hd
  rw [scan64, if_neg (Nat.ne_of_gt hr)]
  simp only [h₀, h₁, h₂, Bool.false_eq_true, if_false]

private theorem scan64_roundtrip (url omitPadding : Bool) (last : LastChunk)
    (hlast : omitPadding → last = .loose) (bytes : List UInt8) (s : Sink)
    (hfit : bytes.length ≤ s.room) :
    scan64 url last (toBase64 bytes url omitPadding) s.read .empty s =
      ⟨s.read + (toBase64 bytes url omitPadding).length, s.rev.reverse ++ bytes, false⟩ := by
  match bytes with
  | [] => simp [toBase64, encode64, scan64, unpadded, Sink.done]
  | [x] =>
    let a := x.toNat / 4
    let b := x.toNat % 4 * 16
    have hx : x.toNat < 256 := x.toNat_lt_size
    have chars : toBase64 [x] url omitPadding =
        letter url a :: letter url b :: (if omitPadding then [] else [61, 61]) := by
      cases omitPadding <;> rfl
    have bits : first a b = x := by
      rw [first, show a * 4 + b / 16 = x.toNat by omega]
      exact UInt8.ofNat_toNat
    have h : 1 ≤ s.room := hfit
    rw [chars, scan_letter] <;> try omega
    dsimp only
    rw [scan_letter] <;> try omega
    have tail : b % 16 = 0 := by omega
    cases omitPadding <;> cases last <;>
      simp [scan64, unpadded, padded, space, finish, show s.room ≠ 0 by omega,
        tail, bits, List.reverse_cons] at hlast ⊢
  | [x, y] =>
    let a := x.toNat / 4
    let b := x.toNat % 4 * 16 + y.toNat / 16
    let c := y.toNat % 16 * 4
    have hx : x.toNat < 256 := x.toNat_lt_size
    have hy : y.toNat < 256 := y.toNat_lt_size
    have chars : toBase64 [x,y] url omitPadding =
        letter url a :: letter url b :: letter url c :: (if omitPadding then [] else [61]) := by
      cases omitPadding <;> rfl
    have bits : first a b = x := by
      rw [first, show a * 4 + b / 16 = x.toNat by omega]
      exact UInt8.ofNat_toNat
    have bits' : second b c = y := by
      rw [second, show b % 16 * 16 + c / 4 = y.toNat by omega]
      exact UInt8.ofNat_toNat
    have h : 2 ≤ s.room := hfit
    rw [chars, scan_letter] <;> try omega
    dsimp only
    rw [scan_letter] <;> try omega
    dsimp only
    rw [scan_letter] <;> try omega
    have tail : c % 4 = 0 := by omega
    cases omitPadding <;> cases last <;>
      simp [scan64, unpadded, padded, space, finish, show s.room ≠ 0 by omega,
        show ¬ s.room < 2 by omega, tail, bits, bits', List.reverse_cons] at hlast ⊢
  | x :: y :: z :: rest =>
    let a := x.toNat / 4
    let b := x.toNat % 4 * 16 + y.toNat / 16
    let c := y.toNat % 16 * 4 + z.toNat / 64
    let d := z.toNat % 64
    have hx : x.toNat < 256 := x.toNat_lt_size
    have hy : y.toNat < 256 := y.toNat_lt_size
    have hz : z.toNat < 256 := z.toNat_lt_size
    have chars : toBase64 (x :: y :: z :: rest) url omitPadding =
        letter url a :: letter url b :: letter url c :: letter url d :: toBase64 rest url omitPadding := by
      rw [toBase64, encode64, encode64_append]
      rfl
    have bits : first a b = x := by
      rw [first, show a * 4 + b / 16 = x.toNat by omega]
      exact UInt8.ofNat_toNat
    have bits' : second b c = y := by
      rw [second, show b % 16 * 16 + c / 4 = y.toNat by omega]
      exact UInt8.ofNat_toNat
    have bits'' : third c d = z := by
      rw [third, show c % 4 * 64 + d = z.toNat by omega]
      exact UInt8.ofNat_toNat
    simp only [List.length_cons] at hfit
    rw [chars, scan_letter] <;> try omega
    dsimp only
    rw [scan_letter] <;> try omega
    dsimp only
    rw [scan_letter] <;> try omega
    simp only [if_neg (show ¬ s.room < 2 by omega)]
    rw [scan_letter] <;> try omega
    simp only [if_neg (show ¬ s.room < 3 by omega), bits, bits', bits'']
    have ih := scan64_roundtrip url omitPadding last hlast rest
      ⟨s.room - 3, s.read + 4, z :: y :: x :: s.rev⟩ (by dsimp; omega)
    rw [ih]
    simp [List.reverse_cons]
    omega

/-- Padded output round-trips under every policy. Unpadded output
round-trips under the default loose policy. -/
theorem fromBase64_toBase64 (bytes : List UInt8) (url omitPadding : Bool) (last : LastChunk)
    (limit : Nat) (hlast : omitPadding → last = .loose) (hfit : bytes.length ≤ limit) :
    let input := toBase64 bytes url omitPadding
    fromBase64 input url last limit = ⟨input.length, bytes, false⟩ := by
  simpa [fromBase64] using scan64_roundtrip url omitPadding last hlast bytes { room := limit } hfit

-- A full sink stops at the fourth digit, before an invalid suffix or
-- trailing whitespace. With one spare byte, the next digit must be valid.
example : fromBase64 (utf16 "TWFu !") false .loose 3 = ⟨4, [77, 97, 110], false⟩ := rfl
example : fromBase64 (utf16 "TWFu AA!") false .loose 4 = ⟨4, [77, 97, 110], true⟩ := rfl
example : fromBase64 (utf16 "TWFu AAA") false .loose 4 = ⟨4, [77, 97, 110], false⟩ := rfl
example : fromBase64 (utf16 "TWFu AA= ") false .stop = ⟨4, [77, 97, 110], false⟩ := rfl
example : fromBase64 (utf16 "-_8=") true .strict = ⟨4, [251, 255], false⟩ := rfl
example : fromHex (utf16 "001") 0 = ⟨0, [], true⟩ := rfl

private def fixture (p : Program) (b : Bytes.Buffer) : Context :=
  { program := p, world := {
      store.objects := HeapArray.ofArray #[{}, {}, {}]
      slots := HeapArray.ofArray #[some (.typed 1 ⟨.uint8, 1, some 5⟩), some (.buffer b), none] } }

-- Nonzero trailing bits fail strict decoding. The prior quartet has
-- already replaced three bytes and neither adjacent region is touched.
example (p : Program) :
    let c := fixture p ⟨7, none, false, [⟨0, [7, 8, 9, 10, 11, 12, 13]⟩]⟩
    let after : Bytes.Buffer := ⟨7, none, false, [⟨0, [7]⟩, ⟨1, [77, 97, 110]⟩, ⟨4, [11, 12, 13]⟩]⟩
    ∃ k₀ k₁,
      run "Uint8Array.prototype.setFromBase64" (.obj 0) [.str "TWFuTR==", .obj 2] c =
        .suspend (.get 2 (.name "alphabet") (.obj 2)) c k₀ ∧
      k₀ (.ok (.value .undefined)) c =
        .suspend (.get 2 (.name "lastChunkHandling") (.obj 2)) c k₁ ∧
      k₁ (.ok (.value (.str "strict"))) c =
        .error (.fault .syntaxError) { c with world := c.world.update 1 (.buffer after) } := by
  intro c after
  exact ⟨_, _, rfl, rfl, rfl⟩

-- Either getter may invalidate the window. The second getter still
-- runs, and a restored window sees the new contents.
example (p : Program) :
    let b : Bytes.Buffer := ⟨6, some 8, false, []⟩
    let c := fixture p b
    let shrunk := fixture p { b with byteLength := 2 }
    let detached := fixture p (Bytes.detach b)
    let restored := fixture p { b with blocks := [⟨2, [1, 2]⟩] }
    ∃ k₀ k₁,
      run "Uint8Array.prototype.toBase64" (.obj 0) [.obj 2] c =
        .suspend (.get 2 (.name "alphabet") (.obj 2)) c k₀ ∧
      k₀ (.ok (.value .undefined)) shrunk =
        .suspend (.get 2 (.name "omitPadding") (.obj 2)) shrunk k₁ ∧
      k₁ (.ok (.value .undefined)) shrunk = .error (.fault .typeError) shrunk ∧
      k₁ (.ok (.value .undefined)) detached = .error (.fault .typeError) detached ∧
      k₁ (.ok (.value (.bool true))) restored = .ok (.str "AAECAAA") restored := by
  intro b c shrunk detached restored
  refine ⟨_, _, rfl, rfl, rfl, rfl, ?_⟩
  dsimp only [restored, b]
  rfl

end Leaner.Source.Heap.Binary.Codecs
