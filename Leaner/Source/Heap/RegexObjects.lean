import Leaner.Source.Heap.Regexp
import Leaner.Source.Heap.RegexObjects.Text

/-!
RegExp objects, ECMA-262 2025 §§22.2.3–22.2.9 and B.2.4. The matcher uses
a snapshot taken after the observable lastIndex conversion. Every hook,
species lookup and accessor runs in the same heap as the surrounding code.
The VM's execution limit also governs custom exec loops.
-/
namespace Leaner.Source.Heap.RegexObjects

private def flagsInOrder : List (String × UInt16) :=
  [("hasIndices", 100), ("global", 103), ("ignoreCase", 105), ("multiline", 109),
   ("dotAll", 115), ("unicode", 117), ("unicodeSets", 118), ("sticky", 121)]

def setup : Realm.Setup Unit := do
  discard <| Realm.constructor "RegExp" 2
  Realm.methods "RegExp" [("escape", 1)]
  Realm.species "RegExp"
  let proto := "RegExp.prototype"
  Realm.methods proto [("exec", 1)]
  for key in ["dotAll", "flags", "global", "hasIndices", "ignoreCase", "multiline",
              "source", "sticky", "unicode"] do
    Realm.getter proto key
  Realm.methods proto [("compile", 2), ("toString", 0), ("test", 1)]
  Realm.getter proto "unicodeSets"
  for (name, arity) in [("match", 1), ("matchAll", 1), ("replace", 2), ("search", 1), ("split", 2)] do
    Realm.symbolMethod proto name arity
  discard <| Realm.literal "RegExpStringIterator.prototype" "Iterator.prototype"
  Realm.methods "RegExpStringIterator.prototype" [("next", 0)]
  Realm.tag "RegExpStringIterator.prototype" "RegExp String Iterator"

private def parse (source flags : Units) : Eval Regex.Pattern :=
  match Regex.parse source flags with
  | .ok p => pure p
  | .error .syntax => fault .syntaxError
  | .error (.unsupported why) => block ("RegExp parser " ++ why)

private def indexed (proto : Option Nat) (index : Val) : Object :=
  { proto, properties := [(.name "lastIndex", .data index true false false)] }

/-- Literals always allocate a new object with the intrinsic prototype. -/
def literal (source flags : Units) : Eval Val := do
  let p ← parse source flags
  let o := indexed ((← world).proto "RegExp") (.nat 0)
  return .obj (← alloc o (some (.regexp p)))

private def optionalText (v : Val) : Eval Units :=
  if v == .undefined then pure [] else toUnits v

private def initializePattern (id : Nat) (source flags : Val) : Eval Val := do
  let text ← optionalText source
  let modes ← optionalText flags
  let p ← parse text modes
  -- compile can encounter a read-only lastIndex. Its new pattern is
  -- already installed if the final write throws.
  putSlot id (.regexp p)
  setKey id (.name "lastIndex") (.nat 0)
  return .obj id

/-- RegExpCreate receives unprocessed arguments, including ordinary
objects. The RegExp constructor has a separate IsRegExp algorithm. -/
def create (source flags : Val) : Eval Val := do
  let id ← alloc (indexed ((← world).proto "RegExp") .undefined)
  initializePattern id source flags

private def pattern? (v : Val) : Eval (Option Regex.Pattern) := do
  let .obj id := v | return none
  let some (.regexp p) ← getSlot id | return none
  return some p

private def patternAt (id : Nat) : Eval Regex.Pattern := do
  let some (.regexp p) ← getSlot id | fault .typeError
  return p

private def regexp (source flags : Val) (newTarget : Option Val) : Eval Val := do
  let isRegex ← isRegExp source
  let ctor := newTarget.getD (.obj (← getIntrinsic "RegExp"))
  if newTarget.isNone && isRegex && flags == .undefined then
    if (← readKey source (.name "constructor")).sameValue ctor then return source
  let mut text := source
  let mut modes := flags
  if let some p ← pattern? source then
    text := .string p.source
    if flags == .undefined then modes := .string p.flags.text
  else if isRegex then
    text ← readKey source (.name "source")
    if flags == .undefined then modes ← readKey source (.name "flags")
  let proto ← constructorProto ctor "RegExp"
  initializePattern (← alloc (indexed proto .undefined)) text modes

private def compile (id : Nat) (source flags : Val) : Eval Val := do
  discard <| patternAt id
  if let some p ← pattern? source then
    if flags != .undefined then fault .typeError
    return ← initializePattern id (.string p.source) (.string p.flags.text)
  initializePattern id source flags

private def getter (name : String) (id : Nat) : Eval Val := do
  if name == "flags" then
    let mut text := []
    for (key, flag) in flagsInOrder do
      let value ← getName id key
      text := if value.truthy then flag :: text else text
    return .string text.reverse
  let some p ← pattern? (.obj id) | do
    if (← world).proto "RegExp" != some id then fault .typeError
    return if name == "source" then .str "(?:)" else .undefined
  if name == "source" then return .string p.escapedSource
  let some flag := flagsInOrder.lookup name | block ("unknown RegExp getter " ++ name)
  return .bool (p.flags.text.contains flag)

private def flagsOf (id : Nat) : Eval Units := do toUnits (← getName id "flags")

private def species (id : Nat) : Eval Val := do
  let constructor ← getName id "constructor"
  if constructor != .undefined then
    let owner ← requireObject constructor
    let value ← getKey owner (← wellKnown "species")
    if !value.nullish then
      ensure (← isConstructor value)
      return value
  return .obj (← getIntrinsic "RegExp")

/-- Assign existing entries to named captures. In the indices case this
preserves object identity between indices[i] and indices.groups[name].
A participating alternative wins over all unmatched alternatives. -/
private def groupObject (names : List (Units × Nat)) (entries : Array Val) : Eval Val := do
  if names.isEmpty then return .undefined
  let id ← alloc {}
  let mut matched : List Units := []
  for (key, i) in names do
    unless matched.contains key do
      let value := entries[i]?.getD .undefined
      createData id (.str key) value
      if value != .undefined then matched := key :: matched
  return .obj id

private def pair : Option Regex.Span → Eval Val
  | none => pure .undefined
  | some s => do return .obj (← arrayOf [.nat s.start, .nat s.stop])

private def matchArray (p : Regex.Pattern) (input : Units) (m : Regex.Match) : Eval Nat := do
  let spans := some m.whole :: m.captures
  let strings := spans.map fun s => (s.map (fun v => Val.string (v.slice input))).getD .undefined
  let id ← arrayOf strings
  createData id (.name "index") (.nat m.whole.start)
  createData id (.name "input") (.string input)
  createData id (.name "groups") (← groupObject p.names strings.toArray)
  if p.flags.hasIndices then
    let entries ← spans.mapM pair
    let indices ← arrayOf entries
    createData indices (.name "groups") (← groupObject p.names entries.toArray)
    createData id (.name "indices") (.obj indices)
  return id

private def lastIndex (id : Nat) : Eval Nat := do toLength (← getName id "lastIndex")

private def setIndex (id index : Nat) : Eval Unit := setKey id (.name "lastIndex") (.nat index)

private def builtinExec (id : Nat) (input : Units) : Eval (Option Nat) := do
  let start ← lastIndex id
  let p ← patternAt id
  match Regex.exec p input start with
  | .limit => block "RegExp matcher step limit"
  | .miss next =>
    if p.flags.stateful then setIndex id next
    return none
  | .hit result next =>
    if p.flags.stateful then setIndex id next
    return some (← matchArray p input result)

/-- RegExpExec performs a fresh property read at every invocation. -/
private def exec (id : Nat) (input : Units) : Eval (Option Nat) := do
  let method ← getName id "exec"
  if ← callable method then
    let result ← call method (.obj id) [.string input]
    if result == .null then return none
    return some (← requireObject result)
  discard <| patternAt id
  builtinExec id input

private def fullUnicode (flags : Units) : Bool := flags.contains 117 || flags.contains 118

private def advanceEmpty (id : Nat) (input : Units) (full : Bool) : Eval Unit := do
  setIndex id (Regex.advanceStringIndex input (← lastIndex id) full)

private def matchedText (id : Nat) : Eval Units := do toUnits (← getKey id (.index 0))

-- Ordinary globals terminate after progressing through input, but a
-- custom exec may return arbitrarily many results at the same position.
private def globalResults {α : Type} (id : Nat) (input : Units) (full : Bool)
    (keep : Nat → Units → α) : Eval (List α) := do
  setIndex id 0
  let mut results := []
  for _ in steps 0x1fffffffffffff do
    let some found ← exec id input | return results.reverse
    let text ← matchedText found
    results := keep found text :: results
    if text.isEmpty then advanceEmpty id input full
  block "RegExp global result limit"

private def matchMethod (id : Nat) (input : Units) : Eval Val := do
  let flags ← flagsOf id
  if !flags.contains 103 then return protoValue (← exec id input)
  let results ← globalResults id input (fullUnicode flags) (fun _ s => Val.string s)
  if results.isEmpty then return .null
  return .obj (← arrayOf results)

private def search (id : Nat) (input : Units) : Eval Val := do
  let before ← getName id "lastIndex"
  if !before.sameValue (.nat 0) then setIndex id 0
  let result ← exec id input
  let after ← getName id "lastIndex"
  if !after.sameValue before then setKey id (.name "lastIndex") before
  let some found := result | return .prim (.number (.ofInt (-1)))
  getName found "index"

private def matchAll (id : Nat) (input : Units) : Eval Val := do
  let ctor ← species id
  let flags ← flagsOf id
  let matcher ← construct ctor [.obj id, .string flags]
  let target ← requireObject matcher
  setIndex target (← lastIndex id)
  let slot := Slot.regexpIterator matcher input (flags.contains 103) (fullUnicode flags) false false
  return .obj (← make "RegExpStringIterator" (some slot))

private def next (receiver : Val) : Eval Val := do
  let id ← requireObject receiver
  let some (.regexpIterator matcher input global full done running) ← getSlot id | fault .typeError
  if running then fault .typeError
  if done then return ← iteratorResult .undefined true
  let slot := Slot.regexpIterator matcher input global full
  putSlot id (slot false true)
  try
    let target ← requireObject matcher
    let some found ← exec target input | do
      putSlot id (slot true false)
      return ← iteratorResult .undefined true
    if global then
      if (← matchedText found).isEmpty then advanceEmpty target input full
    putSlot id (slot (!global) false)
    iteratorResult (.obj found) false
  catch e =>
    putSlot id (slot true false)
    throw e

private def readCapture (id index : Nat) : Eval (Option Units) := do
  let v ← getKey id (.index index)
  if v == .undefined then return none
  return some (← toUnits v)

private def replacement (id : Nat) (input : Units) (length : Nat)
    (action : Val) (template : Option Units) : Eval (Nat × Nat × Units) := do
  let size ← lengthOf id
  let text ← matchedText id
  let index ← toNumber (← getName id "index")
  let pos := if index == .posInf then length else min index.truncInt.toNat length
  let mut reversed := []
  for i in indices 1 size do
    reversed := (← readCapture id i) :: reversed
  let captures := reversed.reverse
  let groups ← getName id "groups"
  let subst ← match template with
    | some value => getSubstitution text input pos captures groups value
    | none => do
      let first := Val.string text :: captures.map (fun s => (s.map Val.string).getD .undefined)
      let args := first ++ [.nat pos, .string input] ++ (if groups == .undefined then [] else [groups])
      toUnits (← call action .undefined args)
  return (pos, text.length, subst)

-- The first pass stores object identities. The second pass observes
-- whatever properties those objects have when each substitution runs.
private def replace (id : Nat) (input : Units) (value : Val) : Eval Val := do
  let template ← if ← callable value then pure none else some <$> toUnits value
  let flags ← flagsOf id
  let found ← if flags.contains 103 then
    globalResults id input (fullUnicode flags) (fun result _ => result)
  else do pure (← exec id input).toList
  let length := input.length
  let mut next := 0
  let mut remaining := input
  let mut out := []
  for result in found do
    let (pos, size, subst) ← replacement result input length value template
    if pos ≥ next then
      let count := pos - next
      out := subst.reverseAux ((remaining.take count).reverseAux out)
      remaining := remaining.drop (count + size)
      next := pos + size
  return .string (out.reverseAux remaining)

private def asArray (items : List Val) : Eval Val := do return .obj (← arrayOf items.reverse)

private def splitMethod (id : Nat) (input : Units) (limit : Val) : Eval Val := do
  let ctor ← species id
  let flags ← flagsOf id
  let full := fullUnicode flags
  let modes := if flags.contains 121 then flags else flags ++ [121]
  let splitter ← requireObject (← construct ctor [.obj id, .string modes])
  let maxItems ← if limit == .undefined then pure 0xffffffff else do pure (← toNumber limit).toUint32
  if maxItems == 0 then return ← asArray []
  if input.isEmpty then
    if (← exec splitter input).isSome then return ← asArray []
    return ← asArray [.string []]
  let size := input.length
  let mut start := 0
  let mut pos := 0
  let mut count := 0
  let mut out := []
  for _ in steps 0x1fffffffffffff do
    if pos ≥ size then return ← asArray (.string (input.drop start) :: out)
    setIndex splitter pos
    let found ← exec splitter input
    if let some result := found then
      let stop := min (← lastIndex splitter) size
      if stop != start then
        out := .string ((input.drop start).take (pos - start)) :: out
        count := count + 1
        if count == maxItems then return ← asArray out
        start := stop
        let len ← lengthOf result
        for i in indices 1 len do
          out := (← getKey result (.index i)) :: out
          count := count + 1
          if count == maxItems then return ← asArray out
        pos := start
        continue
    pos := Regex.advanceStringIndex input pos full
  block "RegExp split iteration limit"

private def method (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  let id ← requireObject receiver
  let first := arg args
  match name with
  | "toString" =>
    let source ← toUnits (← getName id "source")
    let flags ← flagsOf id
    return .string ([47] ++ source ++ [47] ++ flags)
  | "compile" => compile id first (arg args 1)
  | "exec" =>
    discard <| patternAt id
    return protoValue (← builtinExec id (← toUnits first))
  | "test" => return .bool (← exec id (← toUnits first)).isSome
  | "@@match" => matchMethod id (← toUnits first)
  | "@@matchAll" => matchAll id (← toUnits first)
  | "@@search" => search id (← toUnits first)
  | "@@replace" => replace id (← toUnits first) (arg args 1)
  | "@@split" => splitMethod id (← toUnits first) (arg args 1)
  | _ =>
    if name.take 4 == "get " then return ← getter (name.drop 4) id
    block ("unknown RegExp method " ++ name)

def run : Native := fun name receiver args newTarget => do
  if name == "RegExp" then return ← regexp (arg args) (arg args 1) newTarget
  if newTarget.isSome then fault .typeError
  match name with
  | "RegExp.escape" =>
    let .prim (.string input) := arg args | fault .typeError
    return .string (escape input)
  | "RegExp.get @@species" => return receiver
  | "RegExpStringIterator.prototype.next" => next receiver
  | _ => method (name.drop "RegExp.prototype.".length) receiver args

/-! Observable ordering of reads, coercions and writes. Each continuation
can receive an independently modified world from user code. -/

/-- Every evaluation of a literal creates a fresh branded object. -/
theorem literal_allocates {source flags : Units} {p : Regex.Pattern} (c : Context)
    (valid : Regex.parse source flags = .ok p)
    (aligned : c.world.store.objects.size = c.world.slots.size) :
    ∃ d, literal source flags c = .ok (.obj c.world.store.objects.size) d ∧
      d.world.slot c.world.store.objects.size = some (.regexp p) ∧
      d.world.store.objects.size = c.world.store.objects.size + 1 := by
  unfold literal parse
  rw [valid]
  refine ⟨_, rfl, ?_, ?_⟩
  · exact c.world.alloc_slot _ _ aligned
  · simp [World.alloc, Store.alloc]

theorem get_flags_order (id : Nat) (a b c : Context) (x y : Val) :
    ∃ k l m, run "RegExp.prototype.get flags" (.obj id) [] none a =
      .suspend (.get id (.name "hasIndices") (.obj id)) a k ∧
      k (.ok (.value x)) b = .suspend (.get id (.name "global") (.obj id)) b l ∧
      l (.ok (.value y)) c = .suspend (.get id (.name "ignoreCase") (.obj id)) c m := by
  exact ⟨_, _, _, rfl, rfl, rfl⟩

theorem search_resets_negative_zero (id : Nat) (a b c : Context) :
    ∃ k l, run "RegExp.prototype.@@search" (.obj id) [.str "x"] none a =
      .suspend (.get id (.name "lastIndex") (.obj id)) a k ∧
      k (.ok (.value (.prim (.number (.finite true 0))))) b =
        .suspend (.set id (.name "lastIndex") (.nat 0) (.obj id)) b l ∧
      l (.ok (.value (.bool false))) c = .error (.fault .typeError) c := by
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem matchAll_reads_constructor (id : Nat) (a b : Context) :
    ∃ k, run "RegExp.prototype.@@matchAll" (.obj id) [.str "x"] none a =
      .suspend (.get id (.name "constructor") (.obj id)) a k ∧
      k (.ok (.value .null)) b = .error (.fault .typeError) b := by
  exact ⟨_, rfl, rfl⟩

theorem iterator_reentry (id : Nat) (matcher : Val) (input : Units) (global full : Bool)
    (c : Context) (h : c.world.slot id = some (.regexpIterator matcher input global full false true)) :
    run "RegExpStringIterator.prototype.next" (.obj id) [] none c =
      .error (.fault .typeError) c := by
  change next (.obj id) c = _
  unfold next
  simp only [requireObject, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind]
  simp [h]
  rfl

theorem exec_requires_slot (id : Nat) (arg : Val) (c : Context)
    (h : c.world.slot id = none) :
    run "RegExp.prototype.exec" (.obj id) [arg] none c = .error (.fault .typeError) c := by
  change method "exec" (.obj id) [arg] c = _
  simp only [method, requireObject, discard, patternAt, getSlot, world, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind]
  simp [h]
  rfl

end Leaner.Source.Heap.RegexObjects
