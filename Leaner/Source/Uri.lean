import Leaner.Source.Operators

/-!
ECMA-262 §19.2.6. Percent escapes are UTF-8 octets, while ECMAScript
strings are UTF-16 code units. An encoder rejects unpaired surrogates.
A decoder validates escaped sequences only and copies raw units verbatim.
-/
namespace Leaner.Source.Uri

inductive Op where
  | encodeURI | encodeURIComponent | decodeURI | decodeURIComponent
  deriving Repr, DecidableEq

private abbrev Units := List UInt16

private def ascii (s : String) : Units := s.toList.map (·.toNat.toUInt16)

/-- A whole URI preserves delimiters, including the fragment marker. -/
def reserved (c : UInt16) : Bool := (ascii ";/?:@&=+$,#").contains c

private def unescaped (whole : Bool) (c : UInt16) : Bool :=
  (48 ≤ c && c ≤ 57) || (65 ≤ c && c ≤ 90) || (97 ≤ c && c ≤ 122) ||
    (ascii "_-.!~*'()").contains c || (whole && reserved c)

private def hex (n : Nat) : UInt16 :=
  if n < 10 then (48 + n).toUInt16 else (55 + n).toUInt16

private def escape (b : Nat) : Units := [0x25, hex (b / 16), hex (b % 16)]

private def continuation (n : Nat) := 0x80 + n % 64

private def escapedPoint (n : Nat) : Units :=
  if n < 0x80 then escape n
  else if n < 0x800 then
    escape (0xc0 + n / 64) ++ escape (continuation n)
  else if n < 0x10000 then
    escape (0xe0 + n / 4096) ++ escape (continuation (n / 64)) ++ escape (continuation n)
  else
    escape (0xf0 + n / 262144) ++ escape (continuation (n / 4096)) ++
      escape (continuation (n / 64)) ++ escape (continuation n)

private def high (c : UInt16) : Bool := 0xd800 ≤ c && c < 0xdc00
private def low (c : UInt16) : Bool := 0xdc00 ≤ c && c < 0xe000

private def combine (hi lo : UInt16) : Nat :=
  0x10000 + (hi.toNat - 0xd800) * 1024 + (lo.toNat - 0xdc00)

private def encodeFrom (whole : Bool) : Units → Units → Except Fault Units
  | [], out => .ok out.reverse
  | c :: rest, out =>
    if high c then
      match rest with
      | [] => .error .uriError
      | d :: tail =>
        if low d then encodeFrom whole tail ((escapedPoint (combine c d)).reverseAux out)
        else .error .uriError
    else if low c then .error .uriError
    else if unescaped whole c then encodeFrom whole rest (c :: out)
    else encodeFrom whole rest ((escapedPoint c.toNat).reverseAux out)

private def digit (c : UInt16) : Option Nat :=
  let n := c.toNat
  if 48 ≤ n ∧ n ≤ 57 then some (n - 48)
  else if 65 ≤ n ∧ n ≤ 70 then some (n - 55)
  else if 97 ≤ n ∧ n ≤ 102 then some (n - 87)
  else none

def parseHexOctet (a b : UInt16) : Option Nat := do
  return 16 * (← digit a) + (← digit b)

-- The accumulated output is reversed, so a low surrogate goes first.
private def emitPoint (n : Nat) (out : Units) : Units :=
  if n < 0x10000 then n.toUInt16 :: out
  else
    let v := n - 0x10000
    (0xdc00 + v % 1024).toUInt16 :: (0xd800 + v / 1024).toUInt16 :: out

private inductive Pending where
  | ready
  /-- Remaining octets after the next one, accumulated payload, and minimum
  legal code point for this sequence length. -/
  | more (after payload minimum : Nat)

private def Pending.complete : Pending → Bool
  | .ready => true
  | .more .. => false

private def consume (whole : Bool) (a b : UInt16) (byte : Nat) :
    Pending → Units → Option (Pending × Units)
  | .ready, out =>
    if byte < 0x80 then
      let c := byte.toUInt16
      -- Preserve the source escape's hex case, including mixed case.
      some (.ready, if whole && reserved c then b :: a :: 0x25 :: out else c :: out)
    else if byte < 0xc2 then none
    else if byte < 0xe0 then some (.more 0 (byte - 0xc0) 0x80, out)
    else if byte < 0xf0 then some (.more 1 (byte - 0xe0) 0x800, out)
    else if byte < 0xf5 then some (.more 2 (byte - 0xf0) 0x10000, out)
    else none
  | .more after payload minimum, out =>
    if byte < 0x80 ∨ byte ≥ 0xc0 then none
    else
      let n := 64 * payload + (byte - 0x80)
      match after with
      | k + 1 => some (.more k n minimum, out)
      | 0 =>
        -- Reject overlong sequences, surrogates and values past U+10FFFF.
        if n < minimum ∨ (0xd800 ≤ n ∧ n < 0xe000) ∨ n ≥ 0x110000 then none
        else some (.ready, emitPoint n out)

private def decodeFrom (whole : Bool) : Units → Pending → Units → Except Fault Units
  | [], state, out => if state.complete then .ok out.reverse else .error .uriError
  | c :: rest, state, out =>
    if c = 0x25 then
      match rest with
      | a :: b :: tail =>
        match (parseHexOctet a b).bind (fun byte => consume whole a b byte state out) with
        | none => .error .uriError
        | some (next, acc) => decodeFrom whole tail next acc
      | _ => .error .uriError
    else if state.complete then decodeFrom whole rest .ready (c :: out)
    else .error .uriError

def apply (op : Op) (x : Value) : Except Fault Value :=
  Except.map Value.string (match op with
    | .encodeURI => encodeFrom true x.text []
    | .encodeURIComponent => encodeFrom false x.text []
    | .decodeURI => decodeFrom true x.text .ready []
    | .decodeURIComponent => decodeFrom false x.text .ready [])

-- Raw UTF-16 survives decoding, even for an unpaired surrogate.
private theorem decode_raw (whole : Bool) (s out : Units) (h : 0x25 ∉ s) :
    decodeFrom whole s .ready out = .ok (out.reverse ++ s) := by
  induction s generalizing out with
  | nil => simp [decodeFrom, Pending.complete]
  | cons c rest ih =>
    simp only [List.mem_cons, not_or] at h
    rw [decodeFrom.eq_def]
    simp only [if_neg (Ne.symm h.1), Pending.complete, ↓reduceIte, ih _ h.2]
    simp

theorem decode_without_escapes (s : List UInt16) (h : 0x25 ∉ s) :
    apply .decodeURI (.string s) = .ok (.string s) ∧
    apply .decodeURIComponent (.string s) = .ok (.string s) := by
  simp [apply, Value.text, decode_raw _ s [] h, Except.map]

/-- The two decoders differ on precisely the reserved ASCII escapes.
The whole-URI variant retains the original spelling of those escapes. -/
theorem decode_ascii_escape {a b : UInt16} {n : Nat} (parsed : parseHexOctet a b = some n)
    (small : n < 0x80) :
    apply .decodeURI (.string [0x25, a, b]) =
      .ok (.string (if reserved n.toUInt16 then [0x25, a, b] else [n.toUInt16])) ∧
    apply .decodeURIComponent (.string [0x25, a, b]) = .ok (.string [n.toUInt16]) := by
  have step (whole : Bool) : decodeFrom whole [0x25, a, b] .ready [] =
      .ok (if whole && reserved n.toUInt16 then [0x25, a, b] else [n.toUInt16]) := by
    rw [decodeFrom.eq_def]
    cases h : reserved n.toUInt16 <;> cases whole <;>
      simp [parsed, consume, small, h, decodeFrom, Pending.complete]
  simp [apply, Value.text, step, Except.map]

-- Reserved characters preserve the original hexadecimal spelling.
example : apply .decodeURI (.string (ascii "%2f%2F%23%41")) =
    .ok (.string (ascii "%2f%2F%23A")) := rfl
example : apply .decodeURIComponent (.string (ascii "%2f%2F%23%41")) =
    .ok (.string (ascii "//#A")) := rfl
example : apply .encodeURI (.string (ascii "/?x=a+b#%")) =
    .ok (.string (ascii "/?x=a+b#%25")) := rfl
example : (apply .encodeURIComponent (.string [0xd83d, 0xde80])).toOption =
    some (.string (ascii "%F0%9F%9A%80")) := by decide +kernel
example : apply .decodeURIComponent (.string (ascii "%f0%9f%9a%80")) =
    .ok (.string [0xd83d, 0xde80]) := rfl
example : apply .encodeURI (.string [0xd800, 65]) = .error .uriError := rfl
example : apply .encodeURIComponent (.string [0xdfff]) = .error .uriError := rfl
example : apply .decodeURI (.string (ascii "%C0%80")) = .error .uriError := rfl
example : apply .decodeURI (.string (ascii "%ED%A0%80")) = .error .uriError := rfl
example : apply .decodeURI (.string (ascii "%F4%90%80%80")) = .error .uriError := rfl
example : apply .decodeURIComponent (.string (ascii "%E2%82")) = .error .uriError := rfl
example : apply .decodeURIComponent (.string (ascii "%E2x%82")) = .error .uriError := rfl
example : apply .decodeURIComponent (.string (ascii "%2G")) = .error .uriError := rfl

private theorem digit_hex (n : Nat) (h : n < 16) : digit (hex n) = some n := by
  have table : ∀ u : Fin 16, digit (hex u.val) = some u.val := by decide +kernel
  exact table ⟨n, h⟩

private theorem parse_escape (n : Nat) (h : n < 256) :
    parseHexOctet (hex (n / 16)) (hex (n % 16)) = some n := by
  rw [parseHexOctet, digit_hex _ (by omega), digit_hex _ (by omega)]
  change some (16 * (n / 16) + n % 16) = _
  rw [Nat.div_add_mod]

private theorem decode_octet {whole : Bool} {n : Nat} {p q : Pending} {out result : Units}
    (small : n < 256) (rest : Units)
    (step : consume whole (hex (n / 16)) (hex (n % 16)) n p out = some (q, result)) :
    decodeFrom whole (escape n ++ rest) p out = decodeFrom whole rest q result := by
  change decodeFrom whole (0x25 :: hex (n / 16) :: hex (n % 16) :: rest) p out = _
  rw [decodeFrom.eq_def]
  simp only [↓reduceIte, parse_escape n small, Option.some_bind, step]

private theorem decode_more (whole : Bool) (n k minimum : Nat) (rest out : Units) :
    decodeFrom whole (escape (continuation n) ++ rest) (.more (k+1) (n / 64) minimum) out =
      decodeFrom whole rest (.more k n minimum) out := by
  apply decode_octet (by unfold continuation; omega)
  rw [consume, if_neg (by unfold continuation; omega)]
  simp only [continuation, Nat.add_sub_cancel_left, Nat.div_add_mod]

private theorem decode_final (whole : Bool) (n minimum : Nat) (rest out : Units)
    (ok : minimum ≤ n) (scalar : n < 0xd800 ∨ 0xe000 ≤ n) (upper : n < 0x110000) :
    decodeFrom whole (escape (continuation n) ++ rest) (.more 0 (n / 64) minimum) out =
      decodeFrom whole rest .ready (emitPoint n out) := by
  apply decode_octet (by unfold continuation; omega)
  rw [consume, if_neg (by unfold continuation; omega)]
  simp only [continuation, Nat.add_sub_cancel_left, Nat.div_add_mod]
  rw [if_neg (by omega)]

private theorem decode_point (whole : Bool) (n : Nat) (rest out : Units)
    (plain : n < 0x80 → ¬(whole && reserved n.toUInt16) = true)
    (scalar : n < 0xd800 ∨ 0xe000 ≤ n) (upper : n < 0x110000) :
    decodeFrom whole (escapedPoint n ++ rest) .ready out =
      decodeFrom whole rest .ready (emitPoint n out) := by
  unfold escapedPoint
  split
  · rename_i ascii
    apply decode_octet (by omega)
    simp only [consume, if_pos ascii, if_neg (plain ascii), emitPoint,
      if_pos (show n < 0x10000 by omega)]
  split
  · simp only [List.append_assoc]
    rw [← decode_final whole n 0x80 rest out (by omega) scalar upper]
    apply decode_octet (by omega)
    rw [consume, if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]
  split
  · simp only [List.append_assoc]
    rw [← decode_final whole n 0x800 rest out (by omega) scalar upper,
      ← decode_more whole (n / 64) 0, Nat.div_div_eq_div_mul]
    apply decode_octet (by omega)
    rw [consume, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega), Nat.add_sub_cancel_left]
  · simp only [List.append_assoc]
    rw [← decode_final whole n 0x10000 rest out (by omega) scalar upper,
      ← decode_more whole (n / 64) 0, Nat.div_div_eq_div_mul,
      ← decode_more whole (n / 4096) 1, Nat.div_div_eq_div_mul]
    apply decode_octet (by omega)
    rw [consume, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

private theorem high_iff (c : UInt16) :
    high c = true ↔ 0xd800 ≤ c.toNat ∧ c.toNat < 0xdc00 := by
  rw [high, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

private theorem low_iff (c : UInt16) :
    low c = true ↔ 0xdc00 ≤ c.toNat ∧ c.toNat < 0xe000 := by
  rw [low, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  rfl

private theorem decode_pair (whole : Bool) (a b : UInt16) (rest out : Units)
    (ha : high a = true) (hb : low b = true) :
    decodeFrom whole (escapedPoint (combine a b) ++ rest) .ready out =
      decodeFrom whole rest .ready (b :: a :: out) := by
  rw [high_iff] at ha
  rw [low_iff] at hb
  have lower : 0x10000 ≤ combine a b := by unfold combine; omega
  have upper : combine a b < 0x110000 := by unfold combine; omega
  rw [decode_point whole _ _ _ (by omega) (by omega) upper, emitPoint, if_neg (by omega)]
  simp only [show 0xdc00 + (combine a b - 0x10000) % 1024 = b.toNat by unfold combine; omega,
    show 0xd800 + (combine a b - 0x10000) / 1024 = a.toNat by unfold combine; omega,
    Nat.toUInt16, UInt16.ofNat_toNat]

private theorem decode_single (whole : Bool) (c : UInt16) (rest out : Units)
    (hi : ¬ high c = true) (lo : ¬ low c = true) (h : ¬ unescaped whole c = true) :
    decodeFrom whole (escapedPoint c.toNat ++ rest) .ready out =
      decodeFrom whole rest .ready (c :: out) := by
  rw [high_iff] at hi
  rw [low_iff] at lo
  have small : c.toNat < 0x10000 := c.toNat_lt
  have escaped : ¬ (whole && reserved c.toNat.toUInt16) = true := by
    intro hr
    simp only [Nat.toUInt16, UInt16.ofNat_toNat] at hr
    apply h
    rw [unescaped, hr, Bool.or_true]
  have scalar : c.toNat < 0xd800 ∨ 0xe000 ≤ c.toNat := by
    by_cases first : c.toNat < 0xd800
    · exact .inl first
    have mid := Nat.le_of_not_lt (fun mid => hi ⟨Nat.le_of_not_lt first, mid⟩)
    exact .inr (Nat.le_of_not_lt (fun last => lo ⟨mid, last⟩))
  rw [decode_point whole _ _ _ (fun _ => escaped) scalar (Nat.lt_trans small (by decide)),
    emitPoint, if_pos small, Nat.toUInt16, UInt16.ofNat_toNat]

private theorem decode_literal (whole : Bool) (c : UInt16) (rest out : Units)
    (h : unescaped whole c = true) :
    decodeFrom whole (c :: rest) .ready out =
      decodeFrom whole rest .ready (c :: out) := by
  have ne : c ≠ 0x25 := by
    rintro rfl
    cases whole <;> contradiction
  rw [decodeFrom.eq_def]
  simp [ne, Pending.complete]

-- The reversed encoder output decodes to the units consumed so far
-- and leaves the decoder ready to read any remaining suffix.
private def Prefix (whole : Bool) (out raw : Units) : Prop :=
  ∀ tail, decodeFrom whole (out.reverse ++ tail) .ready [] =
    decodeFrom whole tail .ready raw

private theorem inverse (whole : Bool) (s out : Units) :
    ∀ encoded, encodeFrom whole s out = .ok encoded →
      ∀ raw, Prefix whole out raw →
        decodeFrom whole encoded .ready [] = .ok (raw.reverse ++ s) := by
  induction s, out using encodeFrom.induct whole with
  | case1 out =>
    intro encoded h raw before
    simp only [encodeFrom, Except.ok.injEq] at h
    subst encoded
    simpa [decodeFrom, Pending.complete] using before []
  | case2 c out hi =>
    intro _ h
    rw [encodeFrom.eq_def] at h
    simp [hi] at h
  | case3 c out hi d tail lo ih =>
    intro encoded h raw before
    rw [encodeFrom.eq_def] at h
    simp only [hi, lo, ↓reduceIte] at h
    have step : Prefix whole ((escapedPoint (combine c d)).reverseAux out) (d :: c :: raw) := by
      intro rest
      rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse, List.append_assoc,
        before, decode_pair whole c d _ _ hi lo]
    simpa using ih encoded h _ step
  | case4 c out hi d tail lo =>
    intro _ h
    rw [encodeFrom.eq_def] at h
    simp [hi, lo] at h
  | case5 c rest out hi lo =>
    intro _ h
    rw [encodeFrom.eq_def] at h
    simp [hi, lo] at h
  | case6 c rest out hi lo plain ih =>
    intro encoded h raw before
    rw [encodeFrom.eq_def] at h
    simp only [hi, lo, plain, ↓reduceIte] at h
    have step : Prefix whole (c :: out) (c :: raw) := by
      intro tail
      rw [List.reverse_cons, List.append_assoc, before]
      exact decode_literal whole c tail raw plain
    simpa using ih encoded h _ step
  | case7 c rest out hi lo escaped ih =>
    intro encoded h raw before
    rw [encodeFrom.eq_def] at h
    simp only [hi, lo, escaped, ↓reduceIte] at h
    have step : Prefix whole ((escapedPoint c.toNat).reverseAux out) (c :: raw) := by
      intro tail
      rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse, List.append_assoc,
        before, decode_single whole c _ _ hi lo escaped]
    simpa using ih encoded h _ step

/-- Decoding a successful URI encoding restores the primitive's string value. -/
theorem decode_encodeURI {x encoded : Value} (h : apply .encodeURI x = .ok encoded) :
    apply .decodeURI encoded = .ok (.string x.text) := by
  cases enc : encodeFrom true x.text [] with
  | error f => simp [apply, Except.map, enc] at h
  | ok s =>
    simp [apply, Except.map, enc] at h
    subst encoded
    have inv := inverse true _ _ _ enc [] (fun _ => rfl)
    simp [apply, Value.text, inv, Except.map]

/-- The same round trip holds when delimiters are escaped too. -/
theorem decode_encodeURIComponent {x encoded : Value}
    (h : apply .encodeURIComponent x = .ok encoded) :
    apply .decodeURIComponent encoded = .ok (.string x.text) := by
  cases enc : encodeFrom false x.text [] with
  | error f => simp [apply, Except.map, enc] at h
  | ok s =>
    simp [apply, Except.map, enc] at h
    subst encoded
    have inv := inverse false _ _ _ enc [] (fun _ => rfl)
    simp [apply, Value.text, inv, Except.map]

end Leaner.Source.Uri
