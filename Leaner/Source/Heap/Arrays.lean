import Leaner.Source.Heap.Iterator
import Leaner.Source.Heap.Steps

/-!
Synchronous Array built-ins, ECMA-262 2025 §§10.4.2.3 and 23.1, in one
realm. Every observable access, call and conversion goes through Eval.
Most algorithms capture a length and then consult the live object for
each index. Iterators obtain a new length on each step. The callback
can change later properties or throw after earlier writes have succeeded.

The host supplies intrinsic references, well-known symbols and internal
method dispatch. Array.prototype[Symbol.iterator] aliases values.
Array.prototype[Symbol.unscopables] has a null-prototype value with
the listed names as ordinary true data properties. Locale calls use the
ECMA-262 profile with comma as the list separator.
-/
namespace Leaner.Source.Heap.Arrays

private def maxSafe : Nat := 0x1fffffffffffff

def statics : List (String × Nat) := [("isArray", 1), ("from", 1), ("of", 0)]

def unscopables : List String :=
  ["at", "copyWithin", "entries", "fill", "find", "findIndex", "findLast",
   "findLastIndex", "flat", "flatMap", "includes", "keys", "toReversed",
   "toSorted", "toSpliced", "values"]

private def setLength (id n : Nat) : Eval Unit := setKey id .length (.nat n)

private def checkedSize (n : Nat) : Eval Unit := ensure (n ≤ maxSafe)

/-- In a single realm no foreign intrinsic Array constructor needs to be
replaced. A null constructor throws, but a null @@species selects Array. -/
def species (id len : Nat) : Eval Nat := do
  if !(← isArray (.obj id)) then return ← newArray len
  let ctor ← getName id "constructor"
  if ← isConstructor ctor then checkFunctionRealm ctor
  let choice ← match ctor with
    | .obj c => do
      let v ← getKey c (← wellKnown "species")
      pure (if v == .null then .undefined else v)
    | _ => pure ctor
  if choice == .undefined then return ← newArray len
  ensure (← isConstructor choice)
  requireObject (← construct choice [.nat len])

private def build (args : List Val) (newTarget : Option Val) : Eval Val := do
  let target ← match newTarget with
    | some v => pure v
    | none => do pure (.obj (← getIntrinsic "Array"))
  let proto ← constructorProto target "Array"
  match args with
  | [] => return .obj (← alloc (.array proto))
  | [v] =>
    let id ← alloc (.array proto)
    let n ← match v with
      | .prim (.number x) => checked (arrayLength x)
      | _ => do
        createData id (.index 0) v
        pure 1
    setLength id n
    return .obj id
  | _ =>
    if args.length > 0xffffffff then fault .rangeError
    -- A fresh, unreachable array never calls an inherited setter on
    -- CreateDataProperty. Build its dense own properties in linear time.
    let o := Object.array proto args.length
    let ps := args.zipIdx.map fun (v, i) => (Key.index i, Property.data v true true true)
    return .obj (← alloc { o with properties := o.properties ++ ps })

-- Array.from's iterable branch constructs with no argument. The array-like
-- branch and Array.of supply a length, including an explicit zero.
private def resultObject (ctor : Val) (len : Option Nat) : Eval Nat := do
  if ← isConstructor ctor then
    return ← requireObject (← construct ctor (len.toList.map Val.nat))
  newArray (len.getD 0)

private def ofItems (ctor : Val) (items : List Val) : Eval Val := do
  let id ← resultObject ctor (some items.length)
  for (v, i) in items.zipIdx do
    createData id (.index i) v
  setLength id items.length
  return .obj id

private def mapItem (mapper thisArg value : Val) (index : Nat) : Eval Val := do
  if mapper == .undefined then return value
  call mapper thisArg [value, .nat index]

private def fromItems (ctor : Val) (args : List Val) : Eval Val := do
  let items := arg args
  let mapper := arg args 1
  let thisArg := arg args 2
  if mapper != .undefined then ensure (← callable mapper)
  if let some method ← getMethod items (← wellKnown "iterator") then
    let id ← resultObject ctor none
    let it ← iteratorFrom items (.obj method)
    for i in steps maxSafe do
      -- next/done/value failures and setting length after exhaustion
      -- propagate without IteratorClose. Consumer failures close it.
      let some value ← it.step | do
        setLength id i
        return .obj id
      try
        let mapped ← mapItem mapper thisArg value i
        createData id (.index i) mapped
      catch e => it.closeAbrupt e
    return ← it.closeAbrupt (.fault .typeError)
  let source ← toObject items
  let len ← lengthOf source
  let id ← resultObject ctor (some len)
  for i in steps len do
    let value ← getKey source (.index i)
    let mapped ← mapItem mapper thisArg value i
    createData id (.index i) mapped
  setLength id len
  return .obj id

/-! Array iterators (§23.1.5) -/

def createIterator (target : Nat) (kind : IterKind) : Eval Val := do
  return .obj (← make "ArrayIterator" (some (.arrayIterator target kind (some 0))))

private def iteratorLength (target : Nat) : Eval Nat := do
  match ← getSlot target with
  | some (.typed buffer view) =>
    let some (.buffer b) ← getSlot buffer | block "typed iterator missing its buffer"
    let some len := Bytes.typedLength? b view | fault .typeError
    return len
  | _ => lengthOf target

/-- Per GeneratorResume, reentry throws while a getter is running. A
throwing getter closes the iterator. None represents completion and
2^53 represents execution, beyond every possible next index. -/
def next (receiver : Val) : Eval Val := do
  let id ← requireObject receiver
  let some (.arrayIterator target kind cursor) ← getSlot id | fault .typeError
  let some i := cursor | return ← iteratorResult .undefined true
  if i > maxSafe then fault .typeError
  putSlot id (.arrayIterator target kind (some (maxSafe + 1)))
  try
    let len ← iteratorLength target
    if i ≥ len then
      putSlot id (.arrayIterator target kind none)
      return ← iteratorResult .undefined true
    let value ← match kind with
      | .keys => pure (.nat i)
      | .values => getKey target (.index i)
      | .entries => do
        let element ← getKey target (.index i)
        pure (.obj (← arrayOf [.nat i, element]))
    let result ← iteratorResult value false
    putSlot id (.arrayIterator target kind (some (i + 1)))
    return result
  catch e =>
    putSlot id (.arrayIterator target kind none)
    throw e

/-! Observable reads and moves -/

/-- Distinguish a hole from a present undefined or an inherited value.
HasProperty precedes Get and each can itself be observable. -/
private def present (id i : Nat) : Eval (Option Val) := do
  let key := Key.index i
  if !(← hasKey id key) then return none
  return some (← getKey id key)

private def move (id source dest : Nat) : Eval Unit := do
  match ← present id source with
  | some v => setKey id (.index dest) v
  | none => deleteKey id (.index dest)

private def copyPresent (source start dest offset count : Nat) : Eval Unit := do
  for i in steps count do
    if let some v ← present source (start + i) then
      createData dest (.index (offset + i)) v

-- The infinities only need to lie outside the index range. NaN truncates
-- to zero. A negative index is relative to the captured length.
private def integer (len : Nat) (v : Val) : Eval Int := do
  match ← toNumber v with
  | .infinity neg => return if neg then -(len : Int) - 1 else (len : Int)
  | n => return n.truncInt

private def relative (len : Nat) (v : Val) : Eval Int := do
  let i ← integer len v
  return if i < 0 then (len : Int) + i else i

private def endpoint (len : Nat) (v : Val) (fallback : Nat := 0) : Eval Nat := do
  if v == .undefined then return fallback
  return min len (← relative len v).toNat

/-! In-place operations -/

private def reverse (id len : Nat) : Eval Val := do
  for low in steps (len / 2) do
    let high := len - 1 - low
    let a ← present id low
    let b ← present id high
    match a, b with
    | some x, some y =>
      setKey id (.index low) y
      setKey id (.index high) x
    | none, some y =>
      setKey id (.index low) y
      deleteKey id (.index high)
    | some x, none =>
      deleteKey id (.index low)
      setKey id (.index high) x
    | none, none => pure ()
  return .obj id

private def copyWithin (id len : Nat) (args : List Val) : Eval Val := do
  let dest ← endpoint len (arg args)
  let start ← endpoint len (arg args 1)
  let stop ← endpoint len (arg args 2) len
  let count := min (stop - start) (len - dest)
  let backward := start < dest && dest < start + count
  for i in steps count do
    let offset := if backward then count - 1 - i else i
    move id (start + offset) (dest + offset)
  return .obj id

private def fill (id len : Nat) (args : List Val) : Eval Val := do
  let start ← endpoint len (arg args 1)
  let stop ← endpoint len (arg args 2) len
  for i in indices start stop do
    setKey id (.index i) (arg args)
  return .obj id

-- Both operations set length even when the receiver is empty.
private def removeEnd (id len : Nat) (front : Bool) : Eval Val := do
  if len == 0 then
    setLength id 0
    return .undefined
  let first ← getKey id (.index (if front then 0 else len - 1))
  if front then
    for i in indices 1 len do move id i (i - 1)
  deleteKey id (.index (len - 1))
  setLength id (len - 1)
  return first

private def insertEnd (id len : Nat) (items : List Val) (front : Bool) : Eval Val := do
  let n := items.length
  checkedSize (len + n)
  if front && n > 0 then
    for i in steps len do
      let k := len - 1 - i
      move id k (k + n)
  let start := if front then 0 else len
  for (item, i) in items.zipIdx do setKey id (.index (start + i)) item
  setLength id (len + n)
  return .nat (len + n)

/-! Copies, concatenation and splice -/

private def slice (id len : Nat) (args : List Val) : Eval Val := do
  let start ← endpoint len (arg args)
  let stop ← endpoint len (arg args 1) len
  let count := stop - start
  let target ← species id count
  copyPresent id start target 0 count
  setLength target count
  return .obj target

private def spreadable (element : Val) : Eval Bool := do
  let .obj id := element | return false
  let spread ← getKey id (← wellKnown "isConcatSpreadable")
  if spread == .undefined then return ← isArray element
  return spread.truthy

private def concat (id : Nat) (args : List Val) : Eval Val := do
  let target ← species id 0
  let mut count := 0
  for element in Val.obj id :: args do
    if ← spreadable element then
      let source ← requireObject element
      let n ← lengthOf source
      checkedSize (count + n)
      copyPresent source 0 target count n
      count := count + n
    else
      checkedSize (count + 1)
      createData target (.index count) element
      count := count + 1
  setLength target count
  return .obj target

private def spliceRange (len : Nat) (args : List Val) : Eval (Nat × Nat × List Val) := do
  let start ← endpoint len (arg args)
  match args with
  | [] => return (0, 0, [])
  | [_] => return (start, len - start, [])
  | _ :: count :: items =>
    let remove := min (len - start) (← integer len count).toNat
    return (start, remove, items)

private def splice (id len : Nat) (args : List Val) : Eval Val := do
  let (start, remove, items) ← spliceRange len args
  let count := items.length
  let size := len - remove + count
  checkedSize size
  let removed ← species id remove
  copyPresent id start removed 0 remove
  setLength removed remove
  if count < remove then
    for k in indices start (len - remove) do move id (k + remove) (k + count)
    for i in steps (len - size) do deleteKey id (.index (len - i - 1))
  else if remove < count then
    for i in steps (len - remove - start) do
      let k := len - remove - 1 - i
      move id (k + remove) (k + count)
  for (v, i) in items.zipIdx do setKey id (.index (start + i)) v
  setLength id size
  return .obj removed

-- The change-by-copy methods use fresh intrinsic arrays. They read through
-- holes, and never touch the positions that are replaced or skipped.
private def toSpliced (id len : Nat) (args : List Val) : Eval Val := do
  let (start, skip, items) ← spliceRange len args
  let count := items.length
  let size := len - skip + count
  checkedSize size
  let target ← newArray size
  for i in steps start do
    createData target (.index i) (← getKey id (.index i))
  for (v, i) in items.zipIdx do
    createData target (.index (start + i)) v
  for i in indices (start + skip) len do
    createData target (.index (i - skip + count)) (← getKey id (.index i))
  return .obj target

private def toReversed (id len : Nat) : Eval Val := do
  let target ← newArray len
  for i in steps len do
    createData target (.index i) (← getKey id (.index (len - i - 1)))
  return .obj target

private def withValue (id len : Nat) (args : List Val) : Eval Val := do
  let pos ← relative len (arg args)
  if pos < 0 || pos ≥ len then fault .rangeError
  let target ← newArray len
  for i in steps len do
    let key := Key.index i
    let v ← if i == pos.toNat then pure (arg args 1) else getKey id key
    createData target key v
  return .obj target

/-! Searches and callback methods -/

private def readAt (id len : Nat) (index : Val) : Eval Val := do
  let pos ← relative len index
  if pos < 0 || pos ≥ len then return .undefined
  getKey id (.index pos.toNat)

private def missingIndex := Val.prim (.number (.ofInt (-1)))

private def indexOf (id len : Nat) (args : List Val) (backward : Bool) : Eval Val := do
  if len == 0 then return missingIndex
  let start ← match args[1]? with
    | none => pure (if backward then (len : Int) - 1 else 0)
    | some v => relative len v
  let count := if backward then min len (start + 1).toNat else len - start.toNat
  for i in steps count do
    let k := if backward then count - 1 - i else start.toNat + i
    if let some v ← present id k then
      if (arg args).strictEq v then return .nat k
  return missingIndex

private def includes (id len : Nat) (args : List Val) : Eval Val := do
  if len == 0 then return .bool false
  let start ← endpoint len (arg args 1)
  for i in indices start len do
    let v ← getKey id (.index i)
    if (arg args).sameValueZero v then return .bool true
  return .bool false

private def invoke (fn thisArg : Val) (id index : Nat) (value : Val) : Eval Val :=
  call fn thisArg [value, .nat index, .obj id]

-- The find family calls the predicate even at missing indices.
private def find (id len : Nat) (args : List Val) (backward returnIndex : Bool) : Eval Val := do
  let fn := arg args
  ensure (← callable fn)
  for i in steps len do
    let k := if backward then len - 1 - i else i
    let value ← getKey id (.index k)
    if (← invoke fn (arg args 1) id k value).truthy then
      return if returnIndex then .nat k else value
  return if returnIndex then missingIndex else .undefined

private inductive Visit where
  | forEach | every | some

private def visit (op : Visit) (id len : Nat) (args : List Val) : Eval Val := do
  let fn := arg args
  ensure (← callable fn)
  for i in steps len do
    if let some v ← present id i then
      let answer ← invoke fn (arg args 1) id i v
      match op with
      | .every => if !answer.truthy then return .bool false
      | .some => if answer.truthy then return .bool true
      | .forEach => pure ()
  match op with
  | .forEach => return .undefined
  | .every => return .bool true
  | .some => return .bool false

private def mapOrFilter (id len : Nat) (args : List Val) (filtering : Bool) : Eval Val := do
  let fn := arg args
  ensure (← callable fn)
  let target ← species id (if filtering then 0 else len)
  let mut count := 0
  for i in steps len do
    if let some value ← present id i then
      let answer ← invoke fn (arg args 1) id i value
      if filtering then
        if answer.truthy then
          createData target (.index count) value
          count := count + 1
      else createData target (.index i) answer
  return .obj target

private def reduce (id len : Nat) (args : List Val) (backward : Bool) : Eval Val := do
  let fn := arg args
  ensure (← callable fn)
  let mut acc := args[1]?
  for i in steps len do
    let k := if backward then len - 1 - i else i
    if let some value ← present id k then
      match acc with
      | none => acc := some value
      | some a => acc := some (← call fn .undefined [a, value, .nat k, .obj id])
  let some result := acc | fault .typeError
  return result

/-! FlattenIntoArray -/

private structure Level where
  source : Nat
  len : Nat
  depth : Option Nat
  index : Nat := 0

private def flattenDepth (v : Val) : Eval (Option Nat) := do
  if v == .undefined then return some 1
  let n ← toNumber v
  if n == .posInf then return none
  return some n.truncInt.toNat

/-- Keep an explicit stack so each nested array has its own captured
length. A mapper is called only at the root. Infinite depth is represented
by none and can encounter cycles. Traversal exhaustion is a model limit. -/
private def flatten (id len : Nat) (args : List Val) (mapping : Bool) : Eval Val := do
  if mapping then ensure (← callable (arg args))
  let depth ← if mapping then pure (some 1) else flattenDepth (arg args)
  let target ← species id 0
  let mut stack : List Level := [{ source := id, len, depth }]
  let mut count := 0
  for _ in steps (2^64) do
    let top :: outer := stack | return .obj target
    if top.index ≥ top.len then
      stack := outer
      continue
    stack := { top with index := top.index + 1 } :: outer
    let some item ← present top.source top.index | continue
    let value ← if mapping && outer.isEmpty then invoke (arg args) (arg args 1) id top.index item
                else pure item
    let descend ← if top.depth == some 0 then pure false else isArray value
    if descend then
      let child ← requireObject value
      let size ← lengthOf child
      stack := { source := child, len := size, depth := top.depth.map Nat.pred } :: stack
    else
      checkedSize (count + 1)
      createData target (.index count) value
      count := count + 1
  block "flat traversal exceeded 2^64 steps"

/-! SortIndexedProperties -/

private def merge (before : Val → Val → Eval Bool) (xs ys : List Val) : Eval (List Val) := do
  let mut left := xs
  let mut right := ys
  let mut out := []
  for _ in steps (xs.length + ys.length) do
    let a :: as := left | return out.reverseAux right
    let b :: bs := right | return out.reverseAux left
    if ← before b a then
      out := b :: out
      right := bs
    else
      out := a :: out
      left := as
  return out.reverse

private theorem halves_fit (xs : List Val) (depth : Nat) (h : xs.length ≤ depth + 1)
    (many : 2 ≤ xs.length) :
    (xs.splitAt (xs.length / 2)).1.length ≤ depth ∧
    (xs.splitAt (xs.length / 2)).2.length ≤ depth := by
  simp only [List.splitAt_eq, List.length_take, List.length_drop]
  omega

private def sortRuns (before : Val → Val → Eval Bool) :
    (depth : Nat) → (xs : List Val) → xs.length ≤ depth → Eval (List Val)
  | _, [], _ => pure []
  | _, [v], _ => pure [v]
  | 0, _ :: _ :: _, h => False.elim (by simp at h)
  | depth + 1, x :: y :: rest, h => do
    let xs := x :: y :: rest
    let parts := xs.splitAt (xs.length / 2)
    have fit := halves_fit xs depth h (by simp [xs])
    let a ← sortRuns before depth parts.1 fit.1
    let b ← sortRuns before depth parts.2 fit.2
    merge before a b

/-- ECMA-262 permits an implementation-defined sequence of comparisons.
Sort the left half then the right, merging by testing whether the right
head strictly precedes the left. Equal elements come from the left first.
The predicate can suspend. Comparisons and conversions are never cached. -/
def stableSort (before : Val → Val → Eval Bool) (xs : List Val) : Eval (List Val) :=
  sortRuns before xs.length xs (Nat.le_refl _)

private def beforeValue (comparator x y : Val) : Eval Bool := do
  if x == .undefined then return false
  if y == .undefined then return true
  if comparator != .undefined then
    let result ← toNumber (← call comparator .undefined [x, y])
    return result.lt .zero
  let a ← toUnits x
  let b ← toUnits y
  return decide (a < b)

private def sorted (id len : Nat) (comparator : Val) (copy : Bool) : Eval Val := do
  let target ← if copy then newArray len else pure id
  let mut reversed := []
  for i in steps len do
    if copy then
      reversed := (← getKey id (.index i)) :: reversed
    else if let some v ← present id i then
      reversed := v :: reversed
  let values ← stableSort (beforeValue comparator) reversed.reverse
  let mut index := 0
  for v in values do
    if copy then createData target (.index index) v
    else setKey id (.index index) v
    index := index + 1
  if !copy then
    for i in indices index len do deleteKey id (.index i)
  return .obj target

/-! String conversions -/

private def render (id len : Nat) (separator : Units) (locale : Bool) : Eval Val := do
  let mut out : Units := []
  for i in steps len do
    if i != 0 then out := separator.reverseAux out
    let element ← getKey id (.index i)
    if !element.nullish then
      let value ← if locale then do
        let method ← readKey element (.name "toLocaleString")
        call method element
      else pure element
      let part ← toUnits value
      out := part.reverseAux out
  return .string out.reverse

private def join (id len : Nat) (separator : Val) (locale : Bool) : Eval Val := do
  let sep ← if locale || separator == .undefined then pure [44] else toUnits separator
  let active := (← world).joining
  -- Use the host convention of an empty contribution for recursion on
  -- an active join. Length and separator conversions have already run.
  if active.contains id then return .string []
  editWorld fun w => { w with joining := id :: active }
  try
    let result ← render id len sep locale
    editWorld fun w => { w with joining := active }
    return result
  catch e =>
    editWorld fun w => { w with joining := active }
    throw e

private def arrayString (id : Nat) : Eval Val := do
  let method ← getName id "join"
  if ← callable method then return ← call method (.obj id)
  call (.obj (← getIntrinsic "Object.prototype.toString")) (.obj id)

/-! Intrinsic dispatch -/

private inductive Method where
  | atIndex | concat | copyWithin | fill | lastIndexOf | pop | push | reverse | shift | unshift
  | slice | splice | includes | indexOf | join | filter | flat | flatMap | map
  | toReversed | toSpliced | withValue | toLocaleString | toString
  | visit (op : Visit)
  | find (backward returnIndex : Bool)
  | sort (copy : Bool)
  | reduce (backward : Bool)
  | iterate (kind : IterKind)

private def rows : List (String × Nat × Method) :=
  [("at", 1, .atIndex), ("concat", 1, .concat), ("copyWithin", 2, .copyWithin),
   ("fill", 1, .fill), ("find", 1, .find false false), ("findIndex", 1, .find false true),
   ("findLast", 1, .find true false), ("findLastIndex", 1, .find true true),
   ("lastIndexOf", 1, .lastIndexOf), ("pop", 0, .pop), ("push", 1, .push),
   ("reverse", 0, .reverse), ("shift", 0, .shift), ("unshift", 1, .unshift),
   ("slice", 2, .slice), ("sort", 1, .sort false), ("splice", 2, .splice),
   ("includes", 1, .includes), ("indexOf", 1, .indexOf), ("join", 1, .join),
   ("keys", 0, .iterate .keys), ("entries", 0, .iterate .entries),
   ("values", 0, .iterate .values), ("forEach", 1, .visit .forEach), ("filter", 1, .filter),
   ("flat", 0, .flat), ("flatMap", 1, .flatMap), ("map", 1, .map),
   ("every", 1, .visit .every), ("some", 1, .visit .some), ("reduce", 1, .reduce false),
   ("reduceRight", 1, .reduce true), ("toReversed", 0, .toReversed),
   ("toSorted", 1, .sort true), ("toSpliced", 2, .toSpliced), ("with", 2, .withValue),
   ("toLocaleString", 0, .toLocaleString), ("toString", 0, .toString)]

def methods : List (String × Nat) := rows.map fun (name, arity, _) => (name, arity)

private def dispatch := rows.map fun (name, _, op) => ("Array.prototype." ++ name, op)

-- Only sort checks its callback before ToObject and LengthOfArrayLike.
-- concat, iterator creation and toString do not begin by reading length.
private def method (op : Method) (receiver : Val) (args : List Val) : Eval Val := do
  if let .sort _ := op then
    if arg args != .undefined then ensure (← callable (arg args))
  let id ← toObject receiver
  match op with
  | .iterate kind => createIterator id kind
  | .concat => concat id args
  | .toString => arrayString id
  | .atIndex => readAt id (← lengthOf id) (arg args)
  | .copyWithin => copyWithin id (← lengthOf id) args
  | .fill => fill id (← lengthOf id) args
  | .find back index => find id (← lengthOf id) args back index
  | .lastIndexOf => indexOf id (← lengthOf id) args true
  | .pop => removeEnd id (← lengthOf id) false
  | .push => insertEnd id (← lengthOf id) args false
  | .reverse => reverse id (← lengthOf id)
  | .shift => removeEnd id (← lengthOf id) true
  | .unshift => insertEnd id (← lengthOf id) args true
  | .slice => slice id (← lengthOf id) args
  | .sort copy => sorted id (← lengthOf id) (arg args) copy
  | .splice => splice id (← lengthOf id) args
  | .includes => includes id (← lengthOf id) args
  | .indexOf => indexOf id (← lengthOf id) args false
  | .join => join id (← lengthOf id) (arg args) false
  | .visit mode => visit mode id (← lengthOf id) args
  | .filter => mapOrFilter id (← lengthOf id) args true
  | .flat => flatten id (← lengthOf id) args false
  | .flatMap => flatten id (← lengthOf id) args true
  | .map => mapOrFilter id (← lengthOf id) args false
  | .reduce back => reduce id (← lengthOf id) args back
  | .toReversed => toReversed id (← lengthOf id)
  | .toSpliced => toSpliced id (← lengthOf id) args
  | .withValue => withValue id (← lengthOf id) args
  | .toLocaleString => join id (← lengthOf id) .undefined true

def run (name : String) (receiver : Val) (args : List Val) (newTarget : Option Val) :
    Eval Val := do
  if name == "Array" then return ← build args newTarget
  if newTarget.isSome then fault .typeError
  match name with
  | "Array.isArray" => return .bool (← isArray (arg args))
  | "Array.from" => fromItems receiver args
  | "Array.of" => ofItems receiver args
  | "ArrayIterator.prototype.next" => next receiver
  | _ =>
    let some op := dispatch.lookup name | block ("unknown Array intrinsic " ++ name)
    method op receiver args

/-! Observable effects

A suspended request receives a fresh context with its reply. Quantifying
each such context independently allows a getter or setter to change any
part of the heap, including when it throws.
-/

/-- A successful two-element comparison keeps its effects. An equal
second item remains after the first when the comparator returns false. -/
theorem stableSort_pair (before : Val → Val → Eval Bool) (x y : Val)
    (c d : Context) (swap : Bool) (h : before y x c = .ok swap d) :
    stableSort before [x, y] c = .ok (if swap then [y, x] else [x, y]) d := by
  change sortRuns _ 2 [x, y] (Nat.le_refl _) c = _
  rw [sortRuns.eq_def]
  simp
  change merge before [x] [y] c = _
  unfold merge
  simp only [steps_eq, List.length_cons, List.length_nil, List.range_succ, List.range_zero,
    List.nil_append, List.cons_append, List.forIn_cons, List.forIn_nil, Bind.bind, Pure.pure,
    instMonadEval, Progress.bind, h]
  cases swap <;> rfl

/-- A populated singleton is read and written even without comparisons.
A rejected write therefore still throws. -/
theorem sort_singleton (id : Nat) (v : Val) (c₀ c₁ c₂ c₃ c₄ : Context) :
    ∃ k₀ k₁ k₂ k₃, run "Array.prototype.sort" (.obj id) [] none c₀ =
      .suspend (.get id .length (.obj id)) c₀ k₀ ∧
    k₀ (.ok (.value (.nat 1))) c₁ = .suspend (.has id (.index 0)) c₁ k₁ ∧
    k₁ (.ok (.value (.bool true))) c₂ = .suspend (.get id (.index 0) (.obj id)) c₂ k₂ ∧
    k₂ (.ok (.value v)) c₃ = .suspend (.set id (.index 0) v (.obj id)) c₃ k₃ ∧
    k₃ (.ok (.value (.bool false))) c₄ = .error (.fault .typeError) c₄ := by
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl⟩

theorem map_reads_length (id : Nat) (args : List Val) (c : Context) :
    ∃ k, run "Array.prototype.map" (.obj id) args none c =
      .suspend (.get id .length (.obj id)) c k := ⟨_, rfl⟩

theorem sort_checks_comparator (v : Val) (c : Context) :
    run "Array.prototype.sort" v [.null] none c = .error (.fault .typeError) c := rfl

theorem includes_reads_holes (id : Nat) (c₀ c₁ c₂ : Context) :
    ∃ k₀ k₁, run "Array.prototype.includes" (.obj id) [.undefined] none c₀ =
      .suspend (.get id .length (.obj id)) c₀ k₀ ∧
    k₀ (.ok (.value (.nat 1))) c₁ = .suspend (.get id (.index 0) (.obj id)) c₁ k₁ ∧
    k₁ (.ok (.value .undefined)) c₂ = .ok (.bool true) c₂ := by
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem indexOf_skips_holes (id : Nat) (c₀ c₁ c₂ : Context) :
    ∃ k₀ k₁, run "Array.prototype.indexOf" (.obj id) [.undefined] none c₀ =
      .suspend (.get id .length (.obj id)) c₀ k₀ ∧
    k₀ (.ok (.value (.nat 1))) c₁ = .suspend (.has id (.index 0)) c₁ k₁ ∧
    k₁ (.ok (.value (.bool false))) c₂ = .ok (.prim (.number (.ofInt (-1)))) c₂ := by
  exact ⟨_, _, rfl, rfl, rfl⟩

theorem next_rejects_reentry (c : Context) (id target : Nat) (kind : IterKind)
    (h : c.world.slot id = some (.arrayIterator target kind (some 0x20000000000000))) :
    next (.obj id) c = .error (.fault .typeError) c := by
  unfold next
  simp only [requireObject, getSlot, world, Bind.bind, Pure.pure, instMonadEval, Progress.bind]
  simp [h]
  rfl

/-- A throwing element getter unwinds the active join stack while
preserving all other effects of the getter. -/
theorem join_abrupt (id : Nat) (c₀ c₁ c₂ : Context) (err : Val) :
    ∃ k₀ k₁, run "Array.prototype.join" (.obj id) [] none c₀ =
      .suspend (.get id .length (.obj id)) c₀ k₀ ∧
    k₀ (.ok (.value (.nat 1))) { c₁ with world.joining := [] } =
      .suspend (.get id (.index 0) (.obj id)) { c₁ with world.joining := [id] } k₁ ∧
    k₁ (.error (.abrupt (.thrown err))) c₂ =
      .error (.abrupt (.thrown err)) { c₂ with world.joining := [] } := by
  exact ⟨_, _, rfl, rfl, rfl⟩

example (ctor items : Val) (c : Context) :
    run "Array.from" ctor [items, .null] none c = .error (.fault .typeError) c := rfl

example : methods.length = 38 ∧ statics.length = 3 ∧ unscopables.length = 16 := by decide +kernel

end Leaner.Source.Heap.Arrays
