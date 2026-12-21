import Leaner.Source.Env
import Leaner.Source.Dense

/-!
Private storage for dense, non-escaping arrays and argument lists. A
reserved slot gives each allocation the lifetime of its lexical frame.
Array elements are primitive values. No source expression can observe the
representation of the storage or confuse a scalar binding with a vector.
-/
namespace Leaner.Source

namespace Env

def getVector (env : Env) (name : String) : Except Fault (List Value) :=
  match env with
  | .empty => .error .referenceError
  | .scope outer => outer.getVector name
  | .bind key _ _ rest => if key = name then .error .referenceError else rest.getVector name
  | .vector key xs rest => if key = name then .ok xs else rest.getVector name

def putVector (env : Env) (name : String) (xs : List Value) : Except Fault Env :=
  match env with
  | .empty => .error .referenceError
  | .scope outer => Except.map .scope (outer.putVector name xs)
  | .bind key writable value rest =>
    if key = name then .ok (.vector key xs env)
    else Except.map (.bind key writable value) (rest.putVector name xs)
  | .vector key ys rest =>
    if key = name then .ok (.vector key xs rest)
    else Except.map (.vector key ys) (rest.putVector name xs)

theorem get_putVector {env next : Env} {name : String} {xs : List Value}
    (h : env.putVector name xs = .ok next) :
    next.getVector name = .ok xs ∧ ∀ q, next.read q = env.read q := by
  induction env generalizing next with
  | empty => contradiction
  | scope outer ih =>
    cases he : outer.putVector name xs <;> simp [putVector, he, Except.map] at h
    subst next
    simp only [getVector, read]
    exact ih he
  | bind key w v rest ih =>
    by_cases eq : key = name
    · simp [putVector, eq] at h
      subst next
      simp [getVector, read, eq]
    · cases he : rest.putVector name xs <;> simp [putVector, eq, he, Except.map] at h
      subst next
      simp [getVector, read, eq, (ih he).1, (ih he).2]
  | vector key ys rest ih =>
    by_cases eq : key = name
    · simp [putVector, eq] at h
      subst next
      simp [getVector, read, eq]
    · cases he : rest.putVector name xs <;> simp [putVector, eq, he, Except.map] at h
      subst next
      simp [getVector, read, eq, (ih he).1, (ih he).2]

end Env

/-- Fixed literals may use one scalar binding per element. Results whose
length is determined at runtime occupy a single private vector. -/
inductive ArrayRef where
  | slots (names : List String)
  | stored (name : String)
  deriving Repr, DecidableEq

namespace ArrayRef

def read (env : Env) : ArrayRef → Except Fault (List Value)
  | .slots names => names.mapM env.read
  | .stored name => env.getVector name

@[simp] theorem read_scope (env : Env) (a : ArrayRef) :
    a.read (.scope env) = a.read env := by cases a <;> rfl

def write (env : Env) (values : List Value) : ArrayRef → Except Fault Env
  | .stored name => env.putVector name values
  | .slots names => do
    if names.length ≠ values.length then throw .rangeError
    (names.zip values).foldlM (fun e p => e.write p.1 p.2) env

def index? (key : List UInt16) : Option Nat := do
  if key.isEmpty || (key.head? == some 48 && key.length > 1) ||
      key.any (fun u => u < 48 || u > 57) then none
  else some (key.foldl (fun n u => 10 * n + (u.toNat - 48)) 0)

def item (xs : List Value) (key : Value) : Value :=
  -- Numeric property keys are converted without a decimal roundtrip.
  -- Both signs of zero refer to element zero. A string "-0" does not.
  let pos := match key with
    | .number n => if n.isInteger && n.truncInt ≥ 0 then some n.truncInt.toNat else none
    | .bigint n => if n ≥ 0 then some n.toNat else none
    | .string s => index? s
    | _ => none
  match pos with
  | some i => xs[i]?.getD .undefined
  | none => .undefined

def has (length : Nat) (name : List UInt16) : Bool :=
  name == [108,101,110,103,116,104] || (index? name).any (· < length)

example : item [.null] (.number .negZero) = .null := by decide +kernel
example : item [.null] (.string [45,48]) = .undefined := by decide +kernel

end ArrayRef

/-- All argument effects precede these operations. Strings iterate by
code point, while own indexed properties expose UTF-16 code units. -/
inductive ArraySource where
  | literal (xs : List Value)
  | drop (source : ArrayRef) (count : Nat)
  | transform (op : Dense.Op) (source args : ArrayRef)
  | removed (source args : ArrayRef)
  | removeEnd (source : ArrayRef) (last : Bool)
  | split (receiver : String) (args : ArrayRef)
  | concat (parts : List ArrayRef)
  | points (receiver : String)
  | keys (source : ArrayRef)
  | properties (receiver : String) (keys skipNullish : Bool)
  | fromPrimitive (receiver : String)
  deriving Repr, DecidableEq

private def codePoints : List UInt16 → List Value
  | [] => []
  | [a] => [.string [a]]
  | a :: b :: rest =>
    if 0xd800 ≤ a && a ≤ 0xdbff && 0xdc00 ≤ b && b ≤ 0xdfff then
      .string [a,b] :: codePoints rest
    else .string [a] :: codePoints (b :: rest)

private def indexKeys (n : Nat) : List Value :=
  (List.range n).map (fun i => .string (Value.bigint (Int.ofNat i)).text)

def ArraySource.eval (env : Env) : ArraySource → Except Fault (List Value)
  | .literal xs => .ok xs
  | .drop a n => do return (← a.read env).drop n
  | .transform op a args => do Dense.apply op (← a.read env) (← args.read env)
  | .removed a args => do Dense.removed (← a.read env) (← args.read env)
  | .removeEnd a last => do
    let xs ← a.read env
    return if last then xs.dropLast else xs.tail
  | .split receiver args => do
    let xs ← args.read env
    Dense.split (← env.read receiver) (xs[0]?.getD .undefined) (xs[1]?.getD .undefined)
  | .concat refs => do
    let result := (← refs.mapM (ArrayRef.read env)).flatten
    if result.length > 0xffffffff then throw .rangeError
    return result
  | .points receiver => do
    let .string s ← env.read receiver | throw .typeError
    return codePoints s
  | .keys a => do return indexKeys (← a.read env).length
  | .fromPrimitive receiver => do
    let v ← env.read receiver
    if v.nullish then throw .typeError
    let .string s := v | return []
    return codePoints s
  | .properties receiver names skipNullish => do
    let v ← env.read receiver
    if !skipNullish && v.nullish then throw .typeError
    let .string s := v | return []
    if names then return indexKeys s.length
    return s.map (fun u => .string [u])

end Leaner.Source
