import Leaner.Source.Heap.RegexObjects

/-!
Effectful String methods, ECMA-262 2026 §§22.1.2.4, 22.1.3 and B.2.2.
String pattern hooks observe the original receiver and arguments. Only
the fallback operation coerces them here. The fixed locale profile uses
Unicode default casing and NFC-normalized UTF-16 ordering without ECMA-402.
-/
namespace Leaner.Source.Heap.Strings

-- Method name, tag and optional attribute for Annex B CreateHTML.
private def wrappers : List (String × String × String) :=
  [("anchor", "a", "name"), ("big", "big", ""), ("blink", "blink", ""),
   ("bold", "b", ""), ("fixed", "tt", ""), ("fontcolor", "font", "color"),
   ("fontsize", "font", "size"), ("italics", "i", ""), ("link", "a", "href"),
   ("small", "small", ""), ("strike", "strike", ""), ("sub", "sub", ""), ("sup", "sup", "")]

private def methods : List (String × Nat) :=
  [("localeCompare", 1), ("match", 1), ("matchAll", 1), ("search", 1), ("split", 2),
   ("toLocaleLowerCase", 0), ("toLocaleUpperCase", 0), ("substr", 2)] ++
  wrappers.map fun (name, _, attr) => (name, if attr == "" then 0 else 1)

def setup : Realm.Setup Unit := do
  Realm.methods "String" [("raw", 1)]
  Realm.methods "String.prototype" methods

/-- Realm.core already installed the two replacement functions. Preserve
their identities and dispatch both through the effectful path. -/
def handles (name : String) : Bool :=
  name == "String.raw" || name == "String.prototype.replace" ||
  name == "String.prototype.replaceAll" ||
  ("String.prototype.".toList.isPrefixOf name.toList &&
    (methods.lookup (name.drop "String.prototype.".length)).isSome)

private def raw (args : List Val) : Eval Val := do
  let cooked ← toObject (arg args)
  let literals ← toObject (← getName cooked "raw")
  let count ← lengthOf literals
  let mut remaining := args.drop 1
  let mut out := []
  for i in steps count do
    let part ← toUnits (← getKey literals (.index i))
    out := part.reverseAux out
    if i + 1 < count then
      if let sub :: tail := remaining then
        out := (← toUnits sub).reverseAux out
        remaining := tail
  return .string out.reverse

-- Knuth–Morris–Pratt over UTF-16. A link for prefix length j+1 points
-- to a proper prefix of length at most j. Each fallback strictly reduces
-- the length, so k+1 probes suffice starting at length k.
private def extend (needle : Array UInt16) (links : Array Nat) (c : UInt16) :
    Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, k =>
    if needle[k]? == some c then k + 1 else
      match k with
      | 0 => 0
      | j + 1 => extend needle links c fuel (min j (links[j]?.getD 0))

private def prefixLinks (pattern : Units) (needle : Array UInt16) : Array Nat :=
  let (_, links) := (pattern.drop 1).foldl (fun (k, table) c =>
    let next := extend needle table c (k + 1) k
    (next, table.push next)) (0, #[0])
  links

private def scan (needle : Array UInt16) (links : Array Nat) :
    Units → Nat → Nat → Nat → List Nat → List Nat
  | [], _, _, _, out => out.reverse
  | _, _, _, 0, out => out.reverse
  | c :: rest, i, k, limit + 1, out =>
    let next := extend needle links c (k + 1) k
    if next == needle.size then
      -- A successful match resets the prefix so matches never overlap.
      scan needle links rest (i + 1) 0 limit ((i + 1 - next) :: out)
    else scan needle links rest (i + 1) next (limit + 1) out

private def positions (input pattern : Units) (limit : Nat) : List Nat :=
  if pattern.isEmpty then List.range (min limit (input.length + 1))
  else
    let needle := pattern.toArray
    scan needle (prefixLinks pattern needle) input 0 0 limit []

-- Template substitutions normally complete without a suspension. Recur
-- directly in this case to avoid a host stack frame per match. User calls
-- resume through the ordinary heap continuation in the second branch.
private def replaceLoop (sub : Nat → Eval Units) (width : Nat) :
    List Nat → Units → Nat → Units → Context → Progress Val
  | [], remaining, _, out, c => .ok (.string (out.reverseAux remaining)) c
  | pos :: rest, remaining, start, out, c =>
    let count := pos - start
    let before := (remaining.take count).reverseAux out
    let after := remaining.drop (count + width)
    match sub pos c with
    | .ok text d => replaceLoop sub width rest after (pos + width) (text.reverseAux before) d
    | action => action.bind fun text =>
        replaceLoop sub width rest after (pos + width) (text.reverseAux before)

-- A replacement function sees each disjoint match in the original input,
-- including both sides of a surrogate pair when the search string is empty.
private def replace (input : Units) (search value : Val) (all : Bool) : Eval Val := do
  let needle ← toUnits search
  let sub ← if ← callable value then
      pure fun pos => do toUnits (← call value .undefined [.string needle, .nat pos, .string input])
    else do
      let template ← toUnits value
      pure fun pos => RegexObjects.getSubstitution needle input pos [] .undefined template
  let found := positions input needle (if all then input.length + 1 else 1)
  replaceLoop sub needle.length found input 0 []

private def pieces (input needle : Units) (limit : Nat) : List Val := Id.run do
  if limit == 0 then return []
  if needle.isEmpty then return (input.take limit).map (fun c => .string [c])
  let width := needle.length
  let mut out := []
  let mut start := 0
  let mut remaining := input
  for pos in positions input needle limit do
    let count := pos - start
    out := Val.string (remaining.take count) :: out
    remaining := remaining.drop (count + width)
    start := pos + width
  if out.length == limit then return out.reverse
  return (.string remaining :: out).reverse

private def splitString (input : Units) (separator limit : Val) : Eval Val := do
  let n ← if limit == .undefined then pure 0xffffffff else do pure (← toNumber limit).toUint32
  -- Even a zero limit observes side effects of converting the separator.
  let needle ← toUnits separator
  let items := if separator == .undefined && n != 0 then [.string input]
    else pieces input needle n
  return .obj (← arrayOf items)

private def requireGlobal (pattern : Val) : Eval Unit := do
  if ← isRegExp pattern then
    let flags ← readKey pattern (.name "flags")
    if flags.nullish then fault .typeError
    if !(← toUnits flags).contains 103 then fault .typeError

private def dispatch (name : String) (receiver search second : Val) : Eval Val := do
  let op := if name == "replaceAll" then "replace" else name
  let symbol ← wellKnown op
  -- The 2026 edition only dispatches custom symbol methods on objects.
  -- A primitive goes directly to the fallback, even if its prototype
  -- contains a user-installed Symbol.match, Symbol.split, etc.
  if search.isObject then
    if name == "matchAll" || name == "replaceAll" then requireGlobal search
    if let some method ← getMethod search symbol then
      let args := if op == "replace" || op == "split" then [receiver, second] else [receiver]
      return ← call (.obj method) search args
  let input ← toUnits receiver
  if op == "replace" then return ← replace input search second (name == "replaceAll")
  if op == "split" then return ← splitString input search second
  let flags := if op == "matchAll" then Val.str "g" else .undefined
  let rx ← RegexObjects.create search flags
  call (← readKey rx symbol) rx [.string input]

private def substr (s : Units) (first second : Val) : Eval Val := do
  let size := s.length
  let begin ← toNumber first
  let start := if begin == .posInf then size else if begin == .negInf then 0
    else if begin.truncInt < 0 then size - begin.truncInt.natAbs
    else min size begin.truncInt.toNat
  let count ← if second == .undefined then pure size else toLength second
  return .string ((s.drop start).take (min size count))

private def html (tag attr : String) (content : Units) (value : Val) : Eval Val := do
  let mut openTag := 60 :: utf16 tag
  if attr != "" then
    let rawValue ← toUnits value
    let escaped := rawValue.flatMap (fun u => if u == 34 then utf16 "&quot;" else [u])
    openTag := openTag ++ [32] ++ utf16 attr ++ [61, 34] ++ escaped ++ [34]
  return .string (openTag ++ [62] ++ content ++ [60, 47] ++ utf16 tag ++ [62])

private def ordinal : Units → Units → Int
  | [], [] => 0
  | [], _ => -1
  | _, [] => 1
  | a :: xs, b :: ys => if a == b then ordinal xs ys else if a < b then -1 else 1

/-- Implementation-defined ordering in the ECMA-262 profile without Intl.
Canonical equivalents compare equal. Reserved locale parameters are ignored. -/
def localeCompare (a b : Units) : Int :=
  ordinal (Normalize.normalize .nfc a) (Normalize.normalize .nfc b)

private def method (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  if receiver.nullish then fault .typeError
  let first := arg args
  match name with
  | "match" | "matchAll" | "replace" | "replaceAll" | "search" | "split" =>
    dispatch name receiver first (arg args 1)
  | _ =>
    let input ← toUnits receiver
    match name with
    | "substr" => substr input first (arg args 1)
    | "toLocaleLowerCase" => return .string (Casing.toLowerCase input)
    | "toLocaleUpperCase" => return .string (Casing.toUpperCase input)
    | "localeCompare" => return .prim (.number (.ofInt (localeCompare input (← toUnits first))))
    | _ =>
      let some (tag, attr) := wrappers.lookup name | block ("unknown String method " ++ name)
      html tag attr input first

def run : Native := fun name receiver args newTarget => do
  if newTarget.isSome then fault .typeError
  if name == "String.raw" then return ← raw args
  method (name.drop "String.prototype.".length) receiver args

/-! Search invariants. A mismatch can only move toward a shorter prefix.
Even an arbitrary link table cannot overrun the structural recursion bound
or cause the scanner to consume a code unit twice. -/

private theorem extend_stable (needle : Array UInt16) (links : Array Nat) (c : UInt16)
    (fuel k extra : Nat) (h : k < fuel) :
    extend needle links c (fuel + extra) k = extend needle links c fuel k := by
  induction fuel generalizing k with
  | zero => exact False.elim ((Nat.not_lt_zero _) h)
  | succ n ih =>
    rw [Nat.succ_add]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [extend]
      split
      · rfl
      · exact ih _ (Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.lt_of_succ_lt_succ h))

private theorem extend_bound (needle : Array UInt16) (links : Array Nat) (c : UInt16)
    (fuel k : Nat) : extend needle links c fuel k ≤ k + 1 := by
  induction fuel generalizing k with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases k with
    | zero => rw [extend]; split <;> decide
    | succ k =>
      rw [extend]
      split
      · exact Nat.le_refl _
      · exact Nat.le_trans (ih _) (Nat.succ_le_succ (Nat.le.step (Nat.min_le_left _ _)))

private theorem scan_disjoint (needle : Array UInt16) (links : Array Nat) (input : Units)
    (i k limit : Nat) (out : List Nat)
    (progress : k ≤ i)
    (prior : out.Pairwise fun a b => b + needle.size ≤ a)
    (ready : ∀ x ∈ out, x + needle.size + k ≤ i) :
    (scan needle links input i k limit out).Pairwise fun a b => a + needle.size ≤ b := by
  induction input generalizing i k limit out with
  | nil => rw [scan]; exact List.pairwise_reverse.mpr prior
  | cons c rest ih =>
    cases limit with
    | zero => exact List.pairwise_reverse.mpr prior
    | succ limit =>
      have bound := extend_bound needle links c (k + 1) k
      rw [scan]
      split
      · rename_i hit
        have eq := beq_iff_eq.mp hit
        apply ih
        · exact Nat.zero_le _
        · apply List.pairwise_cons.mpr
          refine ⟨?_, prior⟩
          intro x hx
          have := ready x hx
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · have := ready x h
            omega
      · apply ih _ _ _ _ (by omega) prior
        intro x hx
        have := ready x hx
        omega

private theorem positions_disjoint (input pattern : Units) (limit : Nat) :
    (positions input pattern limit).Pairwise fun a b => a + pattern.length ≤ b := by
  cases pattern with
  | nil => exact List.pairwise_le_range
  | cons c rest =>
    unfold positions
    simp only [List.isEmpty_cons, Bool.false_eq_true, if_false]
    rw [← List.size_toArray (as := c :: rest)]
    exact scan_disjoint _ _ _ _ _ _ _ (Nat.le_refl 0) List.Pairwise.nil (by simp)

/-- Direct tail recursion is observationally the same as binding every
substitution in order, even if the callback suspends or throws. -/
private theorem replaceLoop_cons (sub : Nat → Eval Units) (width pos : Nat)
    (rest : List Nat) (remaining : Units) (start : Nat) (out : Units) (c : Context) :
    replaceLoop sub width (pos :: rest) remaining start out c =
      (sub pos c).bind fun text =>
        replaceLoop sub width rest (remaining.drop (pos - start + width)) (pos + width)
          (text.reverseAux ((remaining.take (pos - start)).reverseAux out)) := by
  rw [replaceLoop]
  cases sub pos c <;> rfl

private theorem ordinal_zero_iff (a b : Units) : ordinal a b = 0 ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp [ordinal]
  | cons x xs ih =>
    cases b with
    | nil => simp [ordinal]
    | cons y ys =>
      by_cases eq : x = y
      · simp [ordinal, eq, ih]
      · simp [ordinal, eq]
        split <;> decide

theorem localeCompare_zero_iff (a b : Units) :
    localeCompare a b = 0 ↔ Normalize.normalize .nfc a = Normalize.normalize .nfc b :=
  ordinal_zero_iff _ _

/-- The first substitution is converted after reading the first literal
and before reading the next. Each operation uses the updated context. -/
theorem raw_interleaves (id rawId sub : Nat) (a b c d e : Context) :
    ∃ k l m n p, run "String.raw" .null [.obj id, .obj sub] none a =
      .suspend (.get id (.name "raw") (.obj id)) a k ∧
      k (.ok (.value (.obj rawId))) b = .suspend (.get rawId .length (.obj rawId)) b l ∧
      l (.ok (.value (.nat 2))) c = .suspend (.get rawId (.index 0) (.obj rawId)) c m ∧
      m (.ok (.value (.str "a"))) d = .suspend (.primitive (.obj sub) .string) d n ∧
      n (.ok (.value (.str "x"))) e = .suspend (.get rawId (.index 1) (.obj rawId)) e p := by
  exact ⟨_, _, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem replaceAll_requires_global (id receiver : Nat) (a b c : Context)
    (matchId replaceId : Nat) :
    let init := { a with world.wellKnown := [("match", matchId), ("replace", replaceId)] }
    ∃ k l, run "String.prototype.replaceAll" (.obj receiver) [.obj id] none init =
      .suspend (.get id (.sym matchId) (.obj id)) init k ∧
      k (.ok (.value (.bool true))) b = .suspend (.get id (.name "flags") (.obj id)) b l ∧
      l (.ok (.value (.str "iu"))) c = .error (.fault .typeError) c := by
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem split_zero_converts_separator (id limit splitId : Nat) (a b c : Context) :
    let init := { a with world.wellKnown := [("split", splitId)] }
    ∃ k l m, run "String.prototype.split" (.str "") [.obj id, .obj limit] none init =
      .suspend (.get id (.sym splitId) (.obj id)) init k ∧
      k (.ok (.value .undefined)) b = .suspend (.primitive (.obj limit) .number) b l ∧
      l (.ok (.value (.nat 0))) c = .suspend (.primitive (.obj id) .string) c m := by
  exact ⟨_, _, _, rfl, rfl, rfl⟩

example : handles "String.prototype.matchAll" = true := by decide +kernel
example : handles "String.prototype.@@iterator" = false := by decide +kernel
example : localeCompare (utf16 "A\u030A") (utf16 "Å") = 0 := by decide +kernel
example : positions (utf16 "aaababaaba") (utf16 "aba") 10 = [2, 7] := by decide +kernel
example : positions (utf16 "🚀") [] 9 = [0, 1, 2] := by decide +kernel
example : pieces (utf16 "🚀") [] 2 = [.string [0xd83d], .string [0xde80]] := by decide +kernel
example (c : Context) :
    replace (utf16 "ababa") (.str "aba") (.str "<$&>") true c = .ok (.str "<aba>ba") c := rfl

end Leaner.Source.Heap.Strings
