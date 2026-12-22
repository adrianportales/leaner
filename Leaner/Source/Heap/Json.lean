import Leaner.Source.Heap.Base
import Leaner.Source.Json

/-!
ECMA-262 2026 §25.5. A JSON tree between the primitive and heap layers.
Parse UTF-16 code units directly. The caller supplies the result of
ToString and materializes fresh objects with ordinary own data properties.
No evaluation of source text, reviver, replacer or user hooks occurs here.
-/
namespace Leaner.Source.Heap.Json

/-- The same container structure is used for plain data, parsed leaves
paired with their exact spelling, and validated raw serialization tokens. -/
inductive TreeOf (α : Type) where
  | prim (value : α)
  | array (items : List (TreeOf α))
  | object (fields : List (Units × TreeOf α))
  deriving Repr, BEq

/-- Keep the plain tree and its constructor argument types independent
of any expected type supplied by the caller. -/
abbrev Tree := TreeOf Value
@[match_pattern] abbrev Tree.prim (value : Value) : Tree := TreeOf.prim value
@[match_pattern] abbrev Tree.array (items : List Tree) : Tree := TreeOf.array items
@[match_pattern] abbrev Tree.object (fields : List (Units × Tree)) : Tree := TreeOf.object fields

-- Nested trees support decidable equality for concrete kernel proofs.
mutual
  private def equalTree {α} [DecidableEq α] : (x y : TreeOf α) → Decidable (x = y)
    | .prim x, .prim y => decidable_of_iff (x = y) (by simp)
    | .array xs, .array ys =>
      letI := equalItems xs ys
      decidable_of_iff (xs = ys) (by simp)
    | .object xs, .object ys =>
      letI := equalFields xs ys
      decidable_of_iff (xs = ys) (by simp)
    | .prim _, .array _ | .prim _, .object _ | .array _, .prim _
    | .array _, .object _ | .object _, .prim _ | .object _, .array _ =>
      isFalse (by intro h; cases h)

  private def equalItems {α} [DecidableEq α] : (xs ys : List (TreeOf α)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | x :: xs, y :: ys =>
      letI := equalTree x y
      letI := equalItems xs ys
      decidable_of_iff (x = y ∧ xs = ys) (by simp)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)

  private def equalFields {α} [DecidableEq α] : (xs ys : List (Units × TreeOf α)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | (k, x) :: xs, (l, y) :: ys =>
      letI := equalTree x y
      letI := equalFields xs ys
      decidable_of_iff ((k = l ∧ x = y) ∧ xs = ys) (by simp)
    | [], _ :: _ | _ :: _, [] => isFalse (by intro h; cases h)
end

instance {α} [DecidableEq α] : DecidableEq (TreeOf α) := equalTree

private def put {α} : List (Units × α) → Units × α → List (Units × α)
  | [], p => [p]
  | old :: rest, p => if old.1 = p.1 then p :: rest else old :: put rest p

/-- Overwriting a key keeps its first insertion position. The string
"__proto__" follows the same data-property rule as every other name. -/
def visibleFields {α} (fields : List (Units × α)) : List (Units × α) :=
  fields.foldl put []

private def decimal (c : UInt16) : Bool := 48 ≤ c && c ≤ 57

private def digits : Units → Option Units
  | [] => none
  | c :: rest => if decimal c then some (rest.dropWhile decimal) else none

-- StringNumeric handles rounding only after the entire token satisfies
-- the narrower JSON grammar, including the leading zero restriction.
private def number? (s : Units) : Option JS.Number := do
  let unsigned := match s with | 45 :: tail => tail | _ => s
  let rest ← match unsigned with
    | 48 :: tail => some tail
    | _ => digits unsigned
  let rest ← match rest with
    | 46 :: tail => digits tail
    | _ => some rest
  match rest with
  | [] => pure ()
  | 69 :: tail | 101 :: tail =>
    let power := match tail with | 43 :: xs | 45 :: xs => xs | _ => tail
    guard (!power.isEmpty && power.all decimal)
  | _ => none
  return StringNumeric.toNumber s

private def literal : Units → Option Value
  | [110, 117, 108, 108] => some .null
  | [116, 114, 117, 101] => some (.bool true)
  | [102, 97, 108, 115, 101] => some (.bool false)
  | s => (number? s).map Value.number

private def hexDigit (c : UInt16) : Option Nat :=
  if decimal c then some (c.toNat - 48)
  else if 65 ≤ c && c ≤ 70 then some (c.toNat - 55)
  else if 97 ≤ c && c ≤ 102 then some (c.toNat - 87)
  else none

private def unicode (a b c d : UInt16) : Option UInt16 := do
  return (4096 * (← hexDigit a) + 256 * (← hexDigit b) +
    16 * (← hexDigit c) + (← hexDigit d)).toUInt16

private def escape : UInt16 → Option UInt16
  | 34 => some 34
  | 47 => some 47
  | 92 => some 92
  | 98 => some 8
  | 102 => some 12
  | 110 => some 10
  | 114 => some 13
  | 116 => some 9
  | _ => none

/-- Only primitive tokens need a source payload. Duplicate fields are
resolved as a unit, preserving the winning token even for equal values. -/
abbrev Parsed := TreeOf (Value × Units)

private inductive Token where
  | atom (v : Value) (source : Units)
  | punct (c : UInt16)

-- Partially built containers are held in reverse insertion order.
private inductive Frame where
  | array (items : List Parsed)
  | object (fields : List (Units × Parsed)) (name : Units)

private inductive Phase where
  | value
  | firstItem
  | key (fields : List (Units × Parsed))
  | colon (fields : List (Units × Parsed)) (name : Units)
  | after (v : Parsed)

private abbrev State := Phase × List Frame

private def start (stack : List Frame) : Token → Option State
  | .atom v source => some (.after (.prim (v, source)), stack)
  | .punct 91 => some (.firstItem, stack)
  | .punct 123 => some (.key [], stack)
  | _ => none

-- A comma always requires another item or key. Closing an empty
-- container is possible only immediately after its opening delimiter.
private def step : State → Token → Option State
  | (.value, stack), t => start stack t
  | (.firstItem, stack), .punct 93 => some (.after (.array []), stack)
  | (.firstItem, stack), t => start (.array [] :: stack) t
  | (.key [], stack), .punct 125 => some (.after (.object []), stack)
  | (.key fields, stack), .atom (.string name) _ => some (.colon fields name, stack)
  | (.colon fields name, stack), .punct 58 => some (.value, .object fields name :: stack)
  | (.after v, .array items :: stack), .punct 44 =>
    some (.value, .array (v :: items) :: stack)
  | (.after v, .array items :: stack), .punct 93 =>
    some (.after (.array (v :: items).reverse), stack)
  | (.after v, .object fields name :: stack), .punct 44 =>
    some (.key ((name, v) :: fields), stack)
  | (.after v, .object fields name :: stack), .punct 125 =>
    some (.after (.object (visibleFields ((name, v) :: fields).reverse)), stack)
  | _, _ => none

private def flush (state : State) (rev : Units) : Option State := do
  if rev.isEmpty then return state
  let source := rev.reverse
  step state (.atom (← literal source) source)

def whitespace (c : UInt16) : Bool := c == 9 || c == 10 || c == 13 || c == 32

private def punctuation : UInt16 → Bool
  | 44 | 58 | 91 | 93 | 123 | 125 => true
  | _ => false

private inductive Lex where
  | plain (rev : Units)
  | quoted (rev raw : Units)

/-- Each transition consumes at least one input unit. The explicit
container stack allows nesting without a separately chosen depth limit.
String escapes produce exactly one unit, even for lone surrogates. -/
private def scan : Units → State → Lex → Option Parsed
  | [], state, .plain rev => do
    let (.after t, []) ← flush state rev | none
    return t
  | [], _, .quoted _ _ => none
  | c :: tail, state, .plain rev => do
    if whitespace c then scan tail (← flush state rev) (.plain [])
    else if c = 34 then scan tail (← flush state rev) (.quoted [] [34])
    else if punctuation c then
      scan tail (← step (← flush state rev) (.punct c)) (.plain [])
    else scan tail state (.plain (c :: rev))
  | c :: tail, state, .quoted rev raw => do
    if c = 34 then
      let t := Token.atom (.string rev.reverse) (34 :: raw).reverse
      scan tail (← step state t) (.plain [])
    else if c = 92 then
      match tail with
      | 117 :: a :: b :: c :: d :: xs =>
        let unit ← unicode a b c d
        scan xs state (.quoted (unit :: rev) (d :: c :: b :: a :: 117 :: 92 :: raw))
      | x :: xs => scan xs state (.quoted ((← escape x) :: rev) (x :: 92 :: raw))
      | [] => none
    else if c < 32 then none
    else scan tail state (.quoted (c :: rev) (c :: raw))

def parseWithSource (s : Units) : Except Fault Parsed :=
  match scan s (.value, []) (.plain []) with
  | none => .error .syntaxError
  | some t => .ok t

mutual
  private def erase : Parsed → Tree
    | .prim (v, _) => .prim v
    | .array items => .array (eraseItems items)
    | .object fields => .object (eraseFields fields)

  private def eraseItems : List Parsed → List Tree
    | [] => []
    | x :: xs => erase x :: eraseItems xs

  private def eraseFields : List (Units × Parsed) → List (Units × Tree)
    | [] => []
    | (k, x) :: xs => (k, erase x) :: eraseFields xs
end

def parse (s : Units) : Except Fault Tree := erase <$> parseWithSource s

-- §25.5.3 rules out leading and trailing whitespace and containers
-- before parsing. Full token validation still uses ParseJSON.
private def boundary (c : UInt16) : Bool := c == 34 || decimal c || (97 ≤ c && c ≤ 122)

def validRaw (text : Units) : Bool :=
  text.head?.any (fun c => c == 45 || boundary c) && text.getLast?.any boundary &&
    match parseWithSource text with
    | .ok (.prim _) => true
    | _ => false

/-- The raw brand carries the checked UTF-16 text. A caller cannot
introduce arbitrary output tokens by constructing a serialization tree. -/
structure Raw where
  text : Units
  valid : validRaw text = true

def parseRaw (text : Units) : Except Fault Raw :=
  if h : validRaw text then .ok ⟨text, h⟩ else .error .syntaxError

theorem Raw.parses (r : Raw) : ∃ v, parse r.text = .ok (.prim v) := by
  have h := r.valid
  unfold validRaw at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨_, h⟩ := h
  unfold parse
  split at h
  · rename_i p eq
    rw [eq]
    exact ⟨p.1, rfl⟩
  · contradiction

/-- Primitive space arguments are clipped to ten UTF-16 units. A gap
may contain arbitrary text, including a truncated surrogate pair. -/
def gap : Value → Units
  | .number (.infinity false) => List.replicate 10 32
  | .number n => List.replicate (min 10 n.truncInt.toNat) 32
  | .string s => s.take 10
  | _ => []

-- Array-index keys precede other string keys. The sentinel 2^32 - 1
-- is itself an ordinary key. Equal ranks retain their insertion order.
private def rank (s : Units) : Nat :=
  if s.isEmpty || s.length > 10 || !s.all decimal || (s.length > 1 && s.head? == some 48)
  then 4294967295
  else min 4294967295 (s.foldl (fun n c => 10 * n + (c.toNat - 48)) 0)

-- Fold from the right and insert before equal ranks for stable ordering.
-- Structural recursion keeps object rendering reducible in the kernel.
private def insertField {α} (index : Nat) (p : Units × α) :
    List (Units × α) → List (Units × α)
  | [] => [p]
  | q :: rest =>
    if index ≤ rank q.1 then p :: q :: rest else q :: insertField index p rest

-- A writer prepends its output to a tail. Containers do not have to
-- repeatedly copy the serialized text of all their descendants.
private abbrev Writer := Units → Units
private abbrev Printed := Except Fault (Option Writer)

private def primitive (v : Value) : Printed := do
  match ← Leaner.Source.Json.stringify v with
  | .string s => return some (fun tail => s ++ tail)
  | _ => return none

private def container (left right : UInt16) (space indent : Units) (items : List Writer) :
    Writer :=
  match items with
  | [] => fun tail => left :: right :: tail
  | x :: xs =>
    let line := if space.isEmpty then [] else 10 :: indent ++ space
    let last := if space.isEmpty then [] else 10 :: indent
    fun tail =>
      let stop := last ++ right :: tail
      let rest := xs.foldr (fun write out => 44 :: line ++ write out) stop
      left :: line ++ x rest

private def arrayItem (p : Printed) : Except Fault Writer := do
  return (← p).getD (fun tail => Value.null.text ++ tail)

private def member (space : Units) (p : Units × Printed) : Printed := do
  let some write ← p.2 | return none
  let colon := if space.isEmpty then [58] else [58, 32]
  let key := Leaner.Source.Json.quoteString p.1 ++ colon
  return some (fun tail => key ++ write tail)

mutual
  private def printTree {α} (leaf : α → Printed) (preserve : Bool) (space indent : Units) :
      TreeOf α → Printed
    | .prim v => leaf v
    | .array items => do
      let tokens ← (printItems leaf preserve space (indent ++ space) items).mapM arrayItem
      return some (container 91 93 space indent tokens)
    | .object fields => do
      let entries := printFields leaf preserve space (indent ++ space) fields
      let ordered := if preserve then entries else
        (visibleFields entries).foldr (fun p acc => insertField (rank p.1) p acc) []
      let tokens ← ordered.mapM (member space)
      return some (container 123 125 space indent (tokens.filterMap id))

  private def printItems {α} (leaf : α → Printed) (preserve : Bool) (space indent : Units) :
      List (TreeOf α) → List Printed
    | [] => []
    | t :: ts => printTree leaf preserve space indent t :: printItems leaf preserve space indent ts

  private def printFields {α} (leaf : α → Printed) (preserve : Bool) (space indent : Units) :
      List (Units × TreeOf α) → List (Units × Printed)
    | [] => []
    | (k, t) :: ts => (k, printTree leaf preserve space indent t) :: printFields leaf preserve space indent ts
end

/-- Serialize a finite data tree. Undefined at the root stays undefined,
in arrays it becomes null, and object properties containing it are omitted.
Live BigInts throw, even inside a nested container. -/
def render (tree : Tree) (space : Value := .undefined) : Except Fault Value := do
  let some write ← printTree primitive false (gap space) [] tree | return .undefined
  return .string (write [])

/-- Serialize fields already visited in their observable order, including
the custom order of a property list or an ownKeys trap. -/
def renderOrdered (tree : Tree) (space : Value) : Except Fault Value := do
  let some write ← printTree primitive true (gap space) [] tree | return .undefined
  return .string (write [])

private def preparedLeaf : Value ⊕ Raw → Printed
  | .inl v => primitive v
  | .inr r => .ok (some (fun tail => r.text ++ tail))

/-- Raw text is inserted verbatim following toJSON and the replacer.
Ordinary strings and keys still use the normal JSON escaping rules. -/
def renderPrepared (tree : TreeOf (Value ⊕ Raw)) (space : Value) : Except Fault Value := do
  let some write ← printTree preparedLeaf true (gap space) [] tree | return .undefined
  return .string (write [])

theorem render_raw (r : Raw) (space : Value) :
    renderPrepared (.prim (.inr r)) space = .ok (.string r.text) := by
  change Except.ok (ε := Fault) (Value.string (r.text ++ [])) = _
  rw [List.append_nil]

private theorem lookup_put {α} (fields : List (Units × α)) (k key : Units) (v : α) :
    (put fields (k, v)).lookup key = ((k, v) :: fields).lookup key := by
  induction fields with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨name, old⟩ := p
    by_cases h : name = k
    · subst name
      simp [put, List.lookup_cons]
      cases key == k <;> rfl
    · by_cases eq : key = k
      · subst key
        simp [put, List.lookup_cons, h, beq_eq_false_iff_ne.mpr (Ne.symm h), ih]
      · simp [put, List.lookup_cons, h, beq_eq_false_iff_ne.mpr eq, ih]

/-- For any sequence of parsed properties, each read sees the final value. -/
theorem visibleFields_lookup {α} (fields : List (Units × α)) (key : Units) :
    (visibleFields fields).lookup key = fields.reverse.lookup key := by
  have go (acc : List (Units × α)) :
      (fields.foldl put acc).lookup key = (fields.reverse ++ acc).lookup key := by
    induction fields generalizing acc with
    | nil => rfl
    | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      rw [List.foldl_cons, ih, List.reverse_cons, List.append_assoc,
        List.lookup_append, List.lookup_append, lookup_put]
      rfl
  simpa [visibleFields] using go []

private theorem keys_put {α} (fields : List (Units × α)) (key : Units) (v : α) :
    (put fields (key, v)).map Prod.fst =
      if key ∈ fields.map Prod.fst then fields.map Prod.fst else fields.map Prod.fst ++ [key] := by
  induction fields with
  | nil => simp [put]
  | cons p rest ih =>
    by_cases h : p.1 = key
    · simp [put, h]
    · by_cases mem : key ∈ rest.map Prod.fst <;> simp [put, h, Ne.symm h, ih, mem]

/-- Only a new key changes the order retained for heap materialization. -/
theorem visibleFields_keys {α} (fields : List (Units × α)) (key : Units) (v : α) :
    let previous := (visibleFields fields).map Prod.fst
    (visibleFields (fields ++ [(key, v)])).map Prod.fst =
      if key ∈ previous then previous else previous ++ [key] := by
  simp only [visibleFields, List.foldl_append, List.foldl_cons, List.foldl_nil, keys_put]

theorem parse_fault (s : Units) (e : Fault) (h : parse s = .error e) : e = .syntaxError := by
  unfold parse parseWithSource at h
  split at h
  · exact (Except.error.inj h).symm
  · contradiction

theorem leading_whitespace (before s : Units) (h : ∀ c ∈ before, whitespace c = true) :
    parse (before ++ s) = parse s := by
  induction before with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [← ih h.2]
    unfold parse parseWithSource
    rw [List.cons_append, scan.eq_def]
    simp only [h.1, ↓reduceIte]
    rfl

private theorem raw_chars (s rev raw : Units) (h : ∀ c ∈ s, ¬ c < 32 ∧ c ≠ 34 ∧ c ≠ 92) :
    scan (s ++ [34]) (.value, []) (.quoted rev raw) =
      some (.prim (.string (rev.reverse ++ s), (34 :: (s.reverse ++ raw)).reverse)) := by
  induction s generalizing rev raw with
  | nil => rw [List.append_nil]; rfl
  | cons c cs ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.cons_append, scan.eq_def]
    simp only [h.1.1, h.1.2.1, h.1.2.2, ↓reduceIte]
    simpa using ih (c :: rev) (c :: raw) h.2

theorem parse_raw_string_with_source (s : Units)
    (h : ∀ c ∈ s, ¬ c < 32 ∧ c ≠ 34 ∧ c ≠ 92) :
    parseWithSource (34 :: (s ++ [34])) =
      .ok (.prim (.string s, 34 :: (s ++ [34]))) := by
  unfold parseWithSource
  change (match scan (s ++ [34]) (.value, []) (.quoted [] [34]) with
    | none => Except.error (α := Parsed) Fault.syntaxError
    | some t => Except.ok t) = _
  rw [raw_chars s [] [34] h]
  simp

/-- Literal strings preserve every unit that needs no escape, including
unpaired surrogates and U+2028/U+2029. -/
theorem parse_raw_string (s : Units) (h : ∀ c ∈ s, ¬ c < 32 ∧ c ≠ 34 ∧ c ≠ 92) :
    parse (34 :: (s ++ [34])) = .ok (.prim (.string s)) := by
  unfold parse
  rw [parse_raw_string_with_source s h]
  rfl

theorem gap_length (space : Value) : (gap space).length ≤ 10 := by
  cases space with
  | number n =>
    cases n with
    | infinity sign => cases sign <;> simp [gap, Nat.min_le_left]
    | _ => simp [gap, Nat.min_le_left]
  | _ => simp [gap, Nat.min_le_left]

theorem render_primitive (v space : Value) :
    render (.prim v) space = Leaner.Source.Json.stringify v := by
  cases v with
  | number n =>
    change Except.ok (ε := Fault) (Value.string
      ((if n.isFinite then (Value.number n).text else Value.null.text) ++ [])) = _
    rw [List.append_nil]
    rfl
  | string s =>
    change Except.ok (ε := Fault) (Value.string (Leaner.Source.Json.quoteString s ++ [])) = _
    rw [List.append_nil]
    rfl
  | bool b => cases b <;> rfl
  | _ => rfl

example : (parseWithSource (utf16 " {\"x\":1,\"\\u0078\":1.0,\"e\":\"\\u0041\\n\"} ")).toOption =
    some (.object [([120], .prim (.number (.ofNat 1), utf16 "1.0")),
      ([101], .prim (.string [65, 10], utf16 "\"\\u0041\\n\""))]) := by decide +kernel

example : (["", " 0", "1\\t", "1\n", "{}", "[]", "null true", "-01", "1e", "true "].all
    (fun s => !validRaw (utf16 s))) = true := by decide +kernel

example : (["-0", "1e999", "1.200E-1", "\"\\ud800\"", "null", "true"].all
    (fun s => validRaw (utf16 s))) = true := by decide +kernel

example : (parse (utf16 " \r[null,true,false,-0,1.25e+2,1e999,-1e-999]\t")).toOption =
    some (.array [.prim .null, .prim (.bool true), .prim (.bool false),
      .prim (.number .negZero), .prim (.number (.ofNat 125)),
      .prim (.number .posInf), .prim (.number .negZero)]) := by decide +kernel

example : (parse (utf16 "\"\\b\\t\\n\\f\\r\\\"\\/\\\\\\uD83d\\ude80\\uDfff\"")).toOption =
    some (.prim (.string [8, 9, 10, 12, 13, 34, 47, 92, 0xd83d, 0xde80, 0xdfff])) := by
  decide +kernel

example : (parse (utf16 "{\"x\":[],\"__proto__\":{},\"\\u0078\":true,\"__proto__\":null}")).toOption =
    some (.object [([120], .prim (.bool true)), (utf16 "__proto__", .prim .null)]) := by
  decide +kernel

example : (["", "01", "+2", "-.2", "1.", "1e+", "NaN", "Infinity", "[,]", "[1,]",
    "{\"a\":0,}", "[[]", "null true", "/* */0", "\"\\x20\"", "\"\\u12G4\"", "\"\n\""].all
    (fun s => (parse (utf16 s)).toOption.isNone)) = true := by decide +kernel

example : parse [0xfeff, 49] = .error .syntaxError := rfl
example : parse [49, 0x2028] = .error .syntaxError := rfl

example : (do
    let t ← parse (utf16 "{\"k\":[1,{}],\"10\":null,\"2\":true}")
    render t (.number (.ofNat 2)) : Except Fault Value).toOption =
    some (.string (utf16 "{\n  \"2\": true,\n  \"10\": null,\n  \"k\": [\n    1,\n    {}\n  ]\n}")) := by
  decide +kernel

example : (render (.object [([97], .prim (.bigint 1)), ([98], .prim .undefined),
    ([97], .array [.prim .undefined])])).toOption =
    some (.string (utf16 "{\"a\":[null]}")) := by decide +kernel

example : render (.array [.object [([97], .prim (.bigint 1))]]) = .error .typeError := rfl
example : gap (.number (.ofBits 0x3feccccccccccccd)) = [] := by decide +kernel
example : (render (.array [.prim .null]) (.string [0])).toOption =
    some (.string [91, 10, 0, 110, 117, 108, 108, 10, 93]) := by decide +kernel

end Leaner.Source.Heap.Json
