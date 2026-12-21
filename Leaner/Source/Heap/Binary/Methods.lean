import Leaner.Source.Heap.Binary.Typed

/-!
Methods of %TypedArray%.prototype (§23.2.3). Operations use the internal
length even when the receiver has a shadowing "length" property. Indexed
Get and Set use the live view. A callback may make a previously present
element read as undefined or make a write silently ineffective.
-/
namespace Leaner.Source.Heap.Binary

/-! Mutating and copying a window -/

/-- If a coercion shrinks the buffer, the copy stops at the first
out-of-bounds byte in the original direction. A backward copy can
therefore stop before moving any bytes. -/
def copyCount (src dest count current : Nat) : Nat :=
  let available := min (current - src) (current - dest)
  if src < dest && dest < src + count && available < count then 0
  else min count available

theorem copyCount_bounds (src dest count current : Nat) :
    copyCount src dest count current ≤ count ∧
    copyCount src dest count current ≤ current - src ∧
    copyCount src dest count current ≤ current - dest := by
  simp only [copyCount]
  split <;> omega

private def copyWithin (v : View) (len : Nat) (args : List Val) : Eval Val := do
  let dest ← endpoint len (arg args)
  let first ← endpoint len (arg args 1)
  let last ← endpoint len (arg args 2) len
  let count := min (last - first) (len - dest)
  if count > 0 then
    let retained := copyCount first dest count (← v.validate)
    let b ← v.current
    let result := copyRaw b b (v.location first) (v.location dest) (retained * v.size)
    putSlot v.buffer (.buffer result)
  return v.value

private def fill (v : View) (len : Nat) (args : List Val) : Eval Val := do
  let input ← elementInput v.kind (arg args)
  let first ← endpoint len (arg args 1)
  let last ← endpoint len (arg args 2) len
  let stop := min last (← v.validate)
  for i in indices first stop do v.write i (.prim input)
  return v.value

private def reverse (v : View) (len : Nat) : Eval Val := do
  for low in steps (len / 2) do
    let high := len - low - 1
    let a ← v.read low
    let b ← v.read high
    v.write low b
    v.write high a
  return v.value

private def slice (v : View) (len : Nat) (args : List Val) : Eval Val := do
  let first ← endpoint len (arg args)
  let last ← endpoint len (arg args 1) len
  let count := last - first
  let target ← v.species [.nat count]
  if count > 0 then
    let stop := min last (← v.validate)
    if v.kind == target.kind then
      let size := (stop - first) * v.size
      let src := v.location first
      let dest := target.spec.offset
      let source ← v.current
      let result ← if v.buffer == target.buffer then pure (copyForward source src dest size)
        else do pure (copyRaw source (← target.current) src dest size)
      putSlot target.buffer (.buffer result)
    else
      for i in indices first stop do
        target.write (i - first) (← v.read i)
  return target.value

private def subarray (v : View) (args : List Val) : Eval Val := do
  -- An out-of-bounds original contributes length zero. A custom species
  -- may still return a valid view.
  let len ← v.length
  let first ← endpoint len (arg args)
  let offset := v.location first
  let stop := arg args 1
  if v.spec.length.isNone && stop == .undefined then
    return (← v.species [.obj v.buffer, .nat offset]).value
  let last ← endpoint len stop len
  return (← v.species [.obj v.buffer, .nat offset, .nat (last - first)]).value

private def toReversed (v : View) (len : Nat) : Eval Val := do
  let target ← v.sameType len
  for i in steps len do target.write i (← v.read (len - i - 1))
  return target.value

private def withValue (v : View) (len : Nat) (args : List Val) : Eval Val := do
  let index ← relative len (arg args)
  let input ← elementInput v.kind (arg args 1)
  let current ← v.length
  if index < 0 || index ≥ current then fault .rangeError
  let target ← v.sameType len
  for i in steps len do
    let x ← if i == index.toNat then pure (.prim input) else v.read i
    target.write i x
  return target.value

/-! Searches and callbacks -/

private def missing := Val.prim (.number (.ofInt (-1)))

private def atIndex (v : View) (len : Nat) (index : Val) : Eval Val := do
  let i ← relative len index
  if i < 0 || i ≥ len then return .undefined
  v.read i.toNat

private def includes (v : View) (len : Nat) (args : List Val) : Eval Val := do
  if len == 0 then return .bool false
  let start ← endpoint len (arg args 1)
  for i in indices start len do
    if (arg args).sameValueZero (← v.read i) then return .bool true
  return .bool false

private def indexOf (v : View) (len : Nat) (args : List Val) (back : Bool) : Eval Val := do
  if len == 0 then return missing
  let first ← match args[1]? with
    | none => pure (if back then (len : Int) - 1 else 0)
    | some x => relative len x
  let count := if back then min len (first + 1).toNat else len - first.toNat
  for i in steps count do
    let k := if back then count - 1 - i else first.toNat + i
    if ← hasKey v.id (.index k) then
      if (arg args).strictEq (← v.read k) then return .nat k
  return missing

private def invoke (v : View) (args : List Val) (value : Val) (index : Nat) : Eval Val :=
  call (arg args) (arg args 1) [value, .nat index, v.value]

private inductive Visit where
  | forEach | every | some | find (back index : Bool)

private def visit (mode : Visit) (v : View) (len : Nat) (args : List Val) : Eval Val := do
  ensure (← callable (arg args))
  let backward := match mode with
    | .find back _ => back
    | _ => false
  for i in steps len do
    let k := if backward then len - 1 - i else i
    let x ← v.read k
    let result ← invoke v args x k
    match mode with
    | .forEach => pure ()
    | .every => if !result.truthy then return .bool false
    | .some => if result.truthy then return .bool true
    | .find _ index => if result.truthy then return if index then .nat k else x
  match mode with
  | .every => return .bool true
  | .some => return .bool false
  | .find _ true => return missing
  | _ => return .undefined

private def map (v : View) (len : Nat) (args : List Val) : Eval Val := do
  ensure (← callable (arg args))
  let target ← v.species [.nat len]
  for i in steps len do
    let mapped ← invoke v args (← v.read i) i
    target.write i mapped
  return target.value

private def filter (v : View) (len : Nat) (args : List Val) : Eval Val := do
  ensure (← callable (arg args))
  let mut kept := []
  for i in steps len do
    let x ← v.read i
    if (← invoke v args x i).truthy then kept := x :: kept
  let target ← v.species [.nat kept.length]
  target.writeList kept.reverse
  return target.value

private def reduce (v : View) (len : Nat) (args : List Val) (back : Bool) : Eval Val := do
  let fn := arg args
  ensure (← callable fn)
  let mut acc := args[1]?
  for i in steps len do
    let k := if back then len - 1 - i else i
    let x ← v.read k
    match acc with
    | none => acc := some x
    | some a => acc := some (← call fn .undefined [a, x, .nat k, v.value])
  let some result := acc | fault .typeError
  return result

/-! Comparison and string conversion -/

def beforeValue (comparator x y : Val) : Eval Bool := do
  if comparator != .undefined then
    let n ← toNumber (← call comparator .undefined [x, y])
    return n.lt .zero
  match x, y with
  | .prim (.bigint a), .prim (.bigint b) => return decide (a < b)
  | .prim (.number a), .prim (.number b) =>
    if a.isNaN then return false
    if b.isNaN then return true
    if a.isZero && b.isZero then return a.signBit && !b.signBit
    return a.lt b
  | _, _ => block "inconsistent TypedArray contents"

private def sort (v : View) (len : Nat) (comparator : Val) (copy : Bool) : Eval Val := do
  let target ← if copy then v.sameType len else pure v
  let mut values := []
  for i in steps len do values := (← v.read i) :: values
  let sorted ← Arrays.stableSort (beforeValue comparator) values.reverse
  target.writeList sorted
  return target.value

private def join (v : View) (len : Nat) (separator : Val) (locale : Bool) : Eval Val := do
  let sep ← if locale || separator == .undefined then pure [44] else toUnits separator
  let mut out : Units := []
  for i in steps len do
    if i != 0 then out := sep.reverseAux out
    let x ← v.read i
    if x != .undefined then
      let value ← if locale then do
        let method ← readKey x (.name "toLocaleString")
        call method x
      else pure x
      out := (← toUnits value).reverseAux out
  return .string out.reverse

/-! Prototype dispatch -/

private inductive Method where
  | iterate (kind : IterKind)
  | atIndex | copyWithin | fill | filter | includes | join | map | reverse
  | set | slice | subarray | toReversed | withValue | toLocaleString
  | indexOf (back : Bool)
  | visit (mode : Visit)
  | reduce (back : Bool)
  | sort (copy : Bool)

private def rows : List (String × Nat × Method) :=
  [("entries", 0, .iterate .entries), ("keys", 0, .iterate .keys),
   ("values", 0, .iterate .values), ("at", 1, .atIndex), ("copyWithin", 2, .copyWithin),
   ("every", 1, .visit .every), ("fill", 1, .fill), ("filter", 1, .filter),
   ("find", 1, .visit (.find false false)), ("findIndex", 1, .visit (.find false true)),
   ("findLast", 1, .visit (.find true false)), ("findLastIndex", 1, .visit (.find true true)),
   ("forEach", 1, .visit .forEach), ("includes", 1, .includes), ("indexOf", 1, .indexOf false),
   ("join", 1, .join), ("lastIndexOf", 1, .indexOf true), ("map", 1, .map),
   ("reverse", 0, .reverse), ("reduce", 1, .reduce false), ("reduceRight", 1, .reduce true),
   ("set", 1, .set), ("slice", 2, .slice), ("some", 1, .visit .some),
   ("sort", 1, .sort false), ("subarray", 2, .subarray), ("toReversed", 0, .toReversed),
   ("toSorted", 1, .sort true), ("with", 2, .withValue), ("toLocaleString", 0, .toLocaleString)]

def typedMethods := rows.map fun (name, arity, _) => (name, arity)

private def dispatch := rows.map fun (name, _, op) => ("TypedArray.prototype." ++ name, op)

private def method (op : Method) (receiver : Val) (args : List Val) : Eval Val := do
  if let .sort _ := op then
    if arg args != .undefined then ensure (← callable (arg args))
  let v ← requireView receiver
  -- These two methods only require a brand at entry. Each performs
  -- its own witness checks at a different point in the algorithm.
  match op with
  | .set => setElements v args
  | .subarray => subarray v args
  | .iterate kind =>
    discard <| v.validate
    Arrays.createIterator v.id kind
  | .atIndex => atIndex v (← v.validate) (arg args)
  | .copyWithin => copyWithin v (← v.validate) args
  | .fill => fill v (← v.validate) args
  | .filter => filter v (← v.validate) args
  | .includes => includes v (← v.validate) args
  | .indexOf back => indexOf v (← v.validate) args back
  | .join => join v (← v.validate) (arg args) false
  | .map => map v (← v.validate) args
  | .reduce back => reduce v (← v.validate) args back
  | .reverse => reverse v (← v.validate)
  | .slice => slice v (← v.validate) args
  | .sort copy => sort v (← v.validate) (arg args) copy
  | .toReversed => toReversed v (← v.validate)
  | .toLocaleString => join v (← v.validate) .undefined true
  | .visit mode => visit mode v (← v.validate) args
  | .withValue => withValue v (← v.validate) args

def typedMethod (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  match name with
  | "TypedArray.prototype.get @@toStringTag" =>
    let some v ← asView receiver | return .undefined
    return .str (typeName v.kind)
  | "TypedArray.prototype.get buffer" => return .obj (← requireView receiver).buffer
  | "TypedArray.prototype.get length" => return .nat (← (← requireView receiver).length)
  | "TypedArray.prototype.get byteLength" =>
    let v ← requireView receiver
    return .nat (Bytes.typedByteLength (← v.current) v.spec)
  | "TypedArray.prototype.get byteOffset" =>
    let v ← requireView receiver
    return .nat (Bytes.typedByteOffset (← v.current) v.spec)
  | "TypedArray.prototype.toString" => Arrays.run "Array.prototype.toString" receiver args none
  | "TypedArray.prototype.@@iterator" => method (.iterate .values) receiver args
  | _ =>
    let some op := dispatch.lookup name | block ("unknown TypedArray method " ++ name)
    method op receiver args

theorem sort_zero_signs (c : Context) :
    beforeValue .undefined (.prim (.number .negZero)) (.nat 0) c = .ok true c ∧
    beforeValue .undefined (.nat 0) (.prim (.number .negZero)) c = .ok false c :=
  ⟨rfl, rfl⟩

theorem sort_nan_last (c : Context) (n : JS.Number) (h : n.isNaN = false) :
    beforeValue .undefined (.prim (.number n)) (.prim (.number .nan)) c = .ok true c ∧
    beforeValue .undefined (.prim (.number .nan)) (.prim (.number n)) c = .ok false c := by
  cases n <;> first | exact ⟨rfl, rfl⟩ | contradiction

example : copyCount 0 1 3 3 = 0 ∧ copyCount 1 0 3 3 = 2 := ⟨rfl, rfl⟩

end Leaner.Source.Heap.Binary
