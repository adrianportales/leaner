import Leaner.Source.Heap.Steps

/-!
Conversions and operator evaluation on arbitrary references. Each conversion
is sequenced with respect to accesses and calls. In particular numeric
operators can fail on the left before converting the right, while addition
and relational comparison first coerce *both* operands to primitives.
-/
namespace Leaner.Source.Heap

def Val.isObject : Val → Bool
  | .obj _ => true
  | _ => false

def Val.isSymbol : Val → Bool
  | .sym _ => true
  | _ => false

def Val.string (s : Units) : Val := .prim (.string s)

def Val.brand : Val → String
  | .sym _ => "Symbol"
  | .prim (.string _) => "String"
  | .prim (.number _) => "Number"
  | .prim (.bigint _) => "BigInt"
  | .prim (.bool _) => "Boolean"
  | _ => "Object"

/-- String exotica have immutable indexed properties and length.
Materializing the indices gives the same attributes and key order. -/
def boxObject (proto : Option Nat) (v : Val) : Object :=
  match v with
  | .prim (.string units) =>
    let chars := units.zipIdx.map fun (ch, i) =>
      (Key.index i, Property.data (.string [ch]) false true false)
    { proto, properties := (.length, .data (.nat units.length) false false false) :: chars }
  | _ => { proto }

def toObject : Val → Eval Nat
  | .obj id => pure id
  | .undefined | .null => fault .typeError
  | v => do alloc (boxObject ((← world).proto v.brand) v) (some (.box v))

def readKey (v : Val) (k : Key) : Eval Val := do
  getKey (← toObject v) k (some v)

def getMethod (v : Val) (k : Key) : Eval (Option Nat) := do
  let method ← readKey v k
  if method.nullish then return none
  return some (← requireCallable method)

def ordinaryPrimitive (id : Nat) (stringFirst : Bool) : Eval Val := do
  let order := if stringFirst then ["toString", "valueOf"] else ["valueOf", "toString"]
  for name in order do
    let method ← getName id name
    if ← callable method then
      let v ← call method (.obj id)
      if !v.isObject then return v
  fault .typeError

def primitiveAction (v : Val) (hint : Hint) : Eval Val := do
  let .obj id := v | return v
  if let some exotic ← getMethod v (← wellKnown "toPrimitive") then
    let result ← call (.obj exotic) v [.str hint.name]
    if result.isObject then fault .typeError
    return result
  ordinaryPrimitive id (hint == .string)

def toPrimitive (v : Val) (hint : Hint := .defaultHint) : Eval Val :=
  if v.isObject then askValue (.primitive v hint) else pure v

def scalar : Val → Eval Value
  | .prim x => pure x
  | _ => fault .typeError

def toUnits (v : Val) : Eval Units := do
  return (← scalar (← toPrimitive v .string)).text

def toKey (v : Val) : Eval Key := do
  let some k := (← toPrimitive v .string).primitiveKey | fault .typeError
  return k

def toNumber (v : Val) : Eval JS.Number := do
  let x ← scalar (← toPrimitive v .number)
  let .number n ← checked (unary .plus x) | fault .typeError
  return n

def toNumeric (v : Val) : Eval Value := do
  checked (unary .numeric (← scalar (← toPrimitive v .number)))

def toLength (v : Val) : Eval Nat := do
  let n ← toNumber v
  if n == .posInf then return 9007199254740991
  return min n.truncInt.toNat 9007199254740991

def lengthOf (id : Nat) : Eval Nat := do toLength (← getKey id .length)

def toIndex (v : Val) : Eval Nat := do
  let n ← toNumber v
  if n == .posInf || n == .negInf || n.truncInt < 0 || n.truncInt > 9007199254740991 then
    fault .rangeError
  return n.truncInt.toNat

def listLike (v : Val) : Eval (List Val) := do
  let id ← requireObject v
  let len ← lengthOf id
  if len > 1048576 then block "large argument list"
  (List.range len).mapM fun i => getKey id (.index i)

/-- Fast CreateArrayFromList on a fresh ordinary array, before any user
code can obtain a reference. No inherited setters are invoked. -/
def arrayOf (xs : List Val) : Eval Nat := do
  if xs.length > 4294967295 then fault .rangeError
  let a := Object.array ((← world).proto "Array") xs.length
  let props := xs.zipIdx.map fun (v, i) => (Key.index i, Property.data v true true true)
  alloc { a with properties := a.properties ++ props }

def newArray (len : Nat := 0) : Eval Nat := do
  if len > 4294967295 then fault .rangeError
  alloc (.array ((← world).proto "Array") len)

/-- Both IsArray and GetFunctionRealm follow proxy targets without invoking
traps. Only the latter follows bound functions. The target was allocated
before its wrapper, so a whole chain fits in the current slot array. -/
def resolveProxyChain (id : Nat) (followBound : Bool) : Eval Nat := do
  let w ← world
  let mut current := id
  for _ in steps (w.slots.size + 1) do
    match w.slot current with
    | some (.proxy none ..) => fault .typeError
    | some (.proxy (some (target, _)) ..) => current := target
    | some (.function (.bound (.obj target) ..)) =>
      if !followBound then return current
      current := target
    | _ => return current
  block "cyclic proxy or bound function chain"

/-- GetFunctionRealm still checks revocation in a single realm. -/
def checkFunctionRealm (fn : Val) : Eval Unit := do
  discard <| resolveProxyChain (← requireObject fn) true

def constructorProto (newTarget : Val) (fallback : String) : Eval (Option Nat) := do
  let .obj id ← readKey newTarget (.name "prototype") | do
    checkFunctionRealm newTarget
    return (← world).proto fallback
  return some id

def makeFrom (newTarget : Val) (fallback : String) (slot : Option Slot := none) : Eval Nat := do
  alloc { proto := ← constructorProto newTarget fallback } slot

def unaryValue (op : UnaryOp) (v : Val) : Eval Val := do
  match op with
  | .voidOp => return .undefined
  | .typeOf => return .str ((← world).typeName v)
  | .boolean => return .bool v.truthy
  | .toString => return .string (← toUnits v)
  | _ => return .prim (← checked (unary op (← scalar (← toPrimitive v .number))))

def equal (x y : Val) : Eval Bool := do
  if x.nullish || y.nullish then return x.nullish && y.nullish
  if x.isObject && y.isObject then return x.strictEq y
  let a ← toPrimitive x
  let b ← toPrimitive y
  match a, b with
  | .prim l, .prim r => return l.looseEq r
  | _, _ => return a.strictEq b

def binaryValue (op : BinOp) (x y : Val) : Eval Val := do
  match op with
  | .strictEq => return .bool (x.strictEq y)
  | .eq => return .bool (← equal x y)
  | .add | .lt | .le | .gt | .ge =>
    let hint := if op == .add then Hint.defaultHint else .number
    let l ← toPrimitive x hint
    let r ← toPrimitive y hint
    return .prim (← checked (binary op (← scalar l) (← scalar r)))
  | _ =>
    let l ← toNumeric x
    let r ← toNumeric y
    if let .bigint a := l then
      if let .bigint b := r then
        if op == .power && b > 0 && a.natAbs > 1 && b.toNat * a.natAbs.log2 > 1048576 then
          block "large BigInt power"
        if (op == .shl && b > 1048576) || (op == .shr && b < -1048576) then
          block "large BigInt shift"
    return .prim (← checked (binary op l r))

theorem toPrimitive_scalar (v : Value) (hint : Hint) : toPrimitive (.prim v) hint = pure (.prim v) := rfl

theorem strict_identity (id : Nat) :
    binaryValue .strictEq (.obj id) (.obj id) = pure (Val.bool true) := by
  simp [binaryValue, Val.strictEq, Val.sameValue]

end Leaner.Source.Heap
