import Leaner.Source.Operators

/-!
ECMA-262 §25.5.2. Compact JSON serialization for primitive values and
flat data with pristine prototypes, no replacer and no indentation.
The caller supplies evaluated properties in ECMAScript enumeration order.
-/
namespace Leaner.Source.Json

private abbrev Units := List UInt16
private abbrev Field := Units × Value

private def hex (n : Nat) : UInt16 :=
  if n < 10 then (48 + n).toUInt16 else (87 + n).toUInt16

private def unicodeEscape (c : UInt16) : Units :=
  let n := c.toNat
  [0x5c, 0x75, hex (n / 4096), hex (n / 256 % 16), hex (n / 16 % 16), hex (n % 16)]

-- Table 79. Other controls and unpaired surrogates use lowercase hex.
private def single (c : UInt16) : Units :=
  match c with
  | 8 => [0x5c, 0x62]
  | 9 => [0x5c, 0x74]
  | 10 => [0x5c, 0x6e]
  | 12 => [0x5c, 0x66]
  | 13 => [0x5c, 0x72]
  | 0x22 => [0x5c, 0x22]
  | 0x5c => [0x5c, 0x5c]
  | _ =>
    if c < 0x20 ∨ (0xd800 ≤ c ∧ c < 0xe000) then unicodeEscape c else [c]

private def pair (a b : UInt16) : Bool :=
  0xd800 ≤ a && a < 0xdc00 && 0xdc00 ≤ b && b < 0xe000

-- Append the escaped payload to reversed output. A valid surrogate pair
-- is copied together, otherwise only the first unit has been consumed.
private def quoteRev : Units → Units → Units
  | [], out => out
  | [a], out => (single a).reverseAux out
  | a :: b :: rest, out =>
    if pair a b then quoteRev rest (b :: a :: out)
    else quoteRev (b :: rest) ((single a).reverseAux out)

def quoteString (s : List UInt16) : List UInt16 :=
  (0x22 :: quoteRev s [0x22]).reverse

-- Undefined has this representation in an array only. The top-level and
-- record entry points handle it before asking for a token.
private def token : Value → Except Fault Units
  | .bigint _ => .error .typeError
  | .undefined => .ok Value.null.text
  | .number n => .ok (if n.isFinite then (Value.number n).text else Value.null.text)
  | .string s => .ok (quoteString s)
  | x => .ok x.text

def stringify (x : Value) : Except Fault Value :=
  match x with
  | .undefined => .ok .undefined
  | _ => Except.map Value.string (token x)

private def comma (first : Bool) (out : Units) : Units :=
  if first then out else 0x2c :: out

private def arrayRev : List Value → Bool → Units → Except Fault Value
  | [], _, out => .ok (.string ((0x5d :: out).reverse))
  | x :: rest, first, out =>
    match token x with
    | .error e => .error e
    | .ok t => arrayRev rest false (t.reverseAux (comma first out))

def array (values : List Value) : Except Fault Value := arrayRev values true [0x5b]

-- Overwriting a data property retains its original position. Resolve
-- duplicates before deciding whether to omit a value or reject a BigInt.
private def put : List Field → Field → List Field
  | [], f => [f]
  | old :: rest, f => if old.1 = f.1 then f :: rest else old :: put rest f

private def recordRev : List Field → Bool → Units → Except Fault Value
  | [], _, out => .ok (.string ((0x7d :: out).reverse))
  | (name, x) :: rest, first, out =>
    if x == .undefined then recordRev rest first out
    else
      match token x with
      | .error e => .error e
      | .ok t =>
        let key := quoteRev name (0x22 :: comma first out)
        recordRev rest false (t.reverseAux (0x3a :: 0x22 :: key))

/-- Keep the first position of each key and the last value written to it. -/
def visibleFields (fields : List (List UInt16 × Value)) : List (List UInt16 × Value) :=
  fields.foldl put []

/-- Fields must be in property order, including integer-index sorting. -/
def record (fields : List (List UInt16 × Value)) : Except Fault Value :=
  recordRev (visibleFields fields) true [0x7b]

private theorem lookup_put (fields : List Field) (k key : Units) (v : Value) :
    (put fields (k, v)).lookup key = ((k, v) :: fields).lookup key := by
  induction fields with
  | nil => rfl
  | cons f rest ih =>
    obtain ⟨name, old⟩ := f
    by_cases h : name = k
    · subst name
      simp [put, List.lookup_cons]
      cases key == k <;> rfl
    · by_cases eq : key = k
      · subst key
        simp [put, List.lookup_cons, h, beq_eq_false_iff_ne.mpr (Ne.symm h), ih]
      · simp [put, List.lookup_cons, h, beq_eq_false_iff_ne.mpr eq, ih]

/-- Reads observe the most recent write, even with other fields in between. -/
theorem visibleFields_lookup (fields : List (List UInt16 × Value)) (key : List UInt16) :
    (visibleFields fields).lookup key = fields.reverse.lookup key := by
  have go (acc : List Field) :
      (fields.foldl put acc).lookup key = (fields.reverse ++ acc).lookup key := by
    induction fields generalizing acc with
    | nil => rfl
    | cons f rest ih =>
      obtain ⟨k, v⟩ := f
      rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc,
        List.lookup_append, List.lookup_append, lookup_put]
      rfl
  simpa [visibleFields] using go []

private theorem put_put (fields : List Field) (key : Units) (x y : Value) :
    put (put fields (key, x)) (key, y) = put fields (key, y) := by
  induction fields with
  | nil => simp [put]
  | cons f rest ih => by_cases h : f.1 = key <;> simp [put, h, ih]

/-- The overwritten value can be any primitive, including a BigInt. -/
theorem record_overwrite (before after : List (List UInt16 × Value)) (key : List UInt16)
    (x y : Value) :
    record (before ++ (key, x) :: (key, y) :: after) =
      record (before ++ (key, y) :: after) := by
  simp [record, visibleFields, List.foldl_append, put_put]

private theorem arrayRev_error (xs : List Value) (first : Bool) (out : Units) :
    arrayRev xs first out = .error .typeError ↔ ∃ n, Value.bigint n ∈ xs := by
  induction xs generalizing first out with
  | nil => simp [arrayRev]
  | cons x rest ih => cases x <;> simp [arrayRev, token, ih]

theorem array_typeError_iff (values : List Value) :
    array values = .error .typeError ↔ ∃ n, Value.bigint n ∈ values :=
  arrayRev_error values true _

/-- Undefined is retained as a null slot, even with surrounding elements. -/
theorem array_undefined (before after : List Value) :
    array (before ++ .undefined :: after) = array (before ++ .null :: after) := by
  have go (first : Bool) (out : Units) :
      arrayRev (before ++ .undefined :: after) first out =
        arrayRev (before ++ .null :: after) first out := by
    induction before generalizing first out with
    | nil => rfl
    | cons x rest ih => cases x <;> simp [arrayRev, token, ih]
  exact go true _

private def ascii (s : String) : Units := s.toList.map (·.toNat.toUInt16)

example : stringify .undefined = .ok .undefined := rfl
example (i : Int) : stringify (.bigint i) = .error .typeError := rfl
example : array [.undefined, .number .negZero, .number .nan, .number .posInf] =
    .ok (.string (ascii "[null,0,null,null]")) := rfl
example : record [([97], .bigint 5), ([98], .bool false), ([97], .null)] =
    .ok (.string (ascii "{\"a\":null,\"b\":false}")) := rfl
example : record [([97], .null), ([98], .undefined), ([97], .undefined)] =
    .ok (.string (ascii "{}")) := rfl
example : stringify (.string [8, 9, 10, 12, 13, 34, 92, 47]) =
    .ok (.string (ascii "\"\\b\\t\\n\\f\\r\\\"\\\\/\"")) := rfl
example : quoteString [0, 31, 0xd800, 65, 0xdfff] =
    ascii "\"\\u0000\\u001f\\ud800A\\udfff\"" := rfl
example : quoteString [0xd83d, 0xde80, 0x2028, 0x2029] =
    [34, 0xd83d, 0xde80, 0x2028, 0x2029, 34] := rfl

-- A private inverse for the string-quoting theorem. Its only accepted
-- inputs are a single quoted string with canonical lowercase hex escapes
-- and no trailing text. There is no parser for JSON values here.
private def digit (c : UInt16) : Option Nat :=
  if 48 ≤ c ∧ c ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c ∧ c ≤ 102 then some (c.toNat - 87)
  else none

private def readHex (a b c d : UInt16) : Option UInt16 := do
  return (4096 * (← digit a) + 256 * (← digit b) + 16 * (← digit c) + (← digit d)).toUInt16

private def short : UInt16 → Option UInt16
  | 0x62 => some 8
  | 0x74 => some 9
  | 0x6e => some 10
  | 0x66 => some 12
  | 0x72 => some 13
  | 0x22 => some 0x22
  | 0x5c => some 0x5c
  | _ => none

private def readBody : Units → Units → Option Units
  | [], _ => none
  | c :: rest, out =>
    if c = 0x22 then (if rest.isEmpty then some out.reverse else none)
    else if c = 0x5c then
      match rest with
      | [] => none
      | x :: xs =>
        if x = 0x75 then
          match xs with
          | a :: b :: c :: d :: tail =>
            match readHex a b c d with
            | some u => readBody tail (u :: out)
            | none => none
          | _ => none
        else
          match short x with
          | some u => readBody xs (u :: out)
          | none => none
    else if c < 0x20 then none
    else readBody rest (c :: out)

private def recover : Units → Option Units
  | 0x22 :: rest => readBody rest []
  | _ => none

private theorem digit_hex (n : Nat) (h : n < 16) : digit (hex n) = some n := by
  have table : ∀ i : Fin 16, digit (hex i.val) = some i.val := by decide +kernel
  exact table ⟨n, h⟩

private theorem read_unicode (c : UInt16) (tail out : Units) :
    readBody (unicodeEscape c ++ tail) out = readBody tail (c :: out) := by
  let n := c.toNat
  have bound : n < 65536 := c.toNat_lt
  have digits : readHex (hex (n / 4096)) (hex (n / 256 % 16)) (hex (n / 16 % 16))
      (hex (n % 16)) = some c := by
    rw [readHex, digit_hex _ (by omega), digit_hex _ (by omega),
      digit_hex _ (by omega), digit_hex _ (by omega)]
    change some (4096 * (n / 4096) + 256 * (n / 256 % 16) +
      16 * (n / 16 % 16) + n % 16).toUInt16 = _
    rw [show 4096 * (n / 4096) + 256 * (n / 256 % 16) +
      16 * (n / 16 % 16) + n % 16 = n by omega]
    exact congrArg some UInt16.ofNat_toNat
  change readBody (0x5c :: 0x75 :: hex (n / 4096) :: hex (n / 256 % 16) ::
    hex (n / 16 % 16) :: hex (n % 16) :: tail) out = _
  rw [readBody.eq_def]
  simp only [show (0x5c : UInt16) ≠ 0x22 by decide, ↓reduceIte, digits]

private theorem read_literal (c : UInt16) (tail out : Units)
    (quote : c ≠ 0x22) (slash : c ≠ 0x5c) (control : ¬ c < 0x20) :
    readBody (c :: tail) out = readBody tail (c :: out) := by
  rw [readBody.eq_def]
  simp [quote, slash, control]

private theorem read_single (c : UInt16) (tail out : Units) :
    readBody (single c ++ tail) out = readBody tail (c :: out) := by
  rw [single.eq_def]
  split <;> try (rw [readBody.eq_def]; rfl)
  split
  · exact read_unicode c tail out
  · rename_i notSpecial
    apply read_literal
    · assumption
    · assumption
    · exact fun h => notSpecial (.inl h)

private theorem read_pair (a b : UInt16) (tail out : Units) (h : pair a b = true) :
    readBody (a :: b :: tail) out = readBody tail (b :: a :: out) := by
  simp only [pair, Bool.and_eq_true, decide_eq_true_eq, UInt16.le_iff_toNat_le,
    UInt16.lt_iff_toNat_lt, UInt16.toNat_ofNat] at h
  rw [read_literal, read_literal]
  all_goals simp only [ne_eq, ← UInt16.toNat_inj, UInt16.toNat_ofNat,
    UInt16.lt_iff_toNat_lt] <;> omega

private def Prefix (out raw : Units) : Prop :=
  ∀ tail, recover (out.reverse ++ tail) = readBody tail raw

private theorem read_quoted (s out : Units) : ∀ raw, Prefix out raw →
    recover ((quoteRev s out).reverse ++ [0x22]) = some (raw.reverse ++ s) := by
  induction s, out using quoteRev.induct with
  | case1 out =>
    intro raw before
    rw [quoteRev, before, List.append_nil]
    rfl
  | case2 a out =>
    intro raw before
    rw [quoteRev, List.reverseAux_eq, List.reverse_append, List.reverse_reverse,
      List.append_assoc, before, read_single, ← List.reverse_cons]
    rfl
  | case3 a b rest out valid ih =>
    intro raw before
    rw [quoteRev, if_pos valid]
    have step : Prefix (b :: a :: out) (b :: a :: raw) := by
      intro tail
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [before, read_pair a b _ _ valid]
    simpa using ih _ step
  | case4 a b rest out invalid ih =>
    intro raw before
    rw [quoteRev, if_neg invalid]
    have step : Prefix ((single a).reverseAux out) (a :: raw) := by
      intro tail
      rw [List.reverseAux_eq, List.reverse_append, List.reverse_reverse, List.append_assoc,
        before, read_single]
    simpa using ih _ step

/-- Quoting preserves every UTF-16 distinction, including lone surrogates. -/
theorem quoteString_injective {s t : List UInt16} (h : quoteString s = quoteString t) : s = t := by
  have left (u : Units) : recover (quoteString u) = some u := by
    rw [quoteString, List.reverse_cons]
    exact read_quoted u [0x22] [] (fun _ => rfl)
  exact Option.some.inj ((left s).symm.trans ((congrArg recover h).trans (left t)))

theorem stringify_strings {s t : List UInt16} :
    stringify (.string s) = stringify (.string t) ↔ s = t := by
  change Except.ok (ε := Fault) (Value.string (quoteString s)) =
    .ok (.string (quoteString t)) ↔ _
  rw [Except.ok.injEq, Value.string.injEq]
  exact ⟨quoteString_injective, congrArg quoteString⟩

end Leaner.Source.Json
