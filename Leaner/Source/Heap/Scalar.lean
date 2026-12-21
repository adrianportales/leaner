import Leaner.Source.Heap.Realm
import Leaner.Source.Heap.SumPrecise

/-!
Intrinsic functions on primitive values. Validate each receiver and convert
arguments one at a time. A user conversion can throw before a later
argument is converted. Constructors may allocate boxes with custom prototypes.
-/
namespace Leaner.Source.Heap

def unbox (v : Val) : Eval Val := do
  let .obj id := v | return v
  let some (.box primitive) ← getSlot id | fault .typeError
  return primitive

def symbolInfo (id : Nat) : Eval SymbolInfo := do
  let some info := (← world).symbols[id]? | block "unknown symbol"
  return info

def symbolText (id : Nat) : Eval Units := do
  return utf16 "Symbol(" ++ ((← symbolInfo id).description.getD []) ++ [41]

def freshSymbol (description : Option Units) (registered := false) : Eval Val := do
  let (w, id) := (← world).symbol ⟨description, registered⟩
  editWorld fun _ => w
  return .sym id

def symbolBuiltin (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  let a := arg args
  match name with
  | "Symbol" =>
    if a == .undefined then freshSymbol none else freshSymbol (some (← toUnits a))
  | "Symbol.for" =>
    let desc ← toUnits a
    if let some id := (← world).symbols.findIdx? (fun s => s.registered && s.description == some desc) then
      return .sym id
    freshSymbol (some desc) true
  | "Symbol.keyFor" =>
    let .sym id := a | fault .typeError
    let info ← symbolInfo id
    if info.registered then return .string (info.description.getD [])
    return .undefined
  | _ =>
    let .sym id ← unbox receiver | fault .typeError
    match name with
    | "Symbol.prototype.get description" =>
      return ((← symbolInfo id).description.map Val.string).getD .undefined
    | "Symbol.prototype.toString" => return .string (← symbolText id)
    | "Symbol.prototype.valueOf" | "Symbol.prototype.@@toPrimitive" => return .sym id
    | _ => block ("unsupported Symbol method " ++ name)

private def scalarArg (mode : Primitive.Coercion) (v : Val) : Eval Value := do
  match mode with
  | .ignore => return .undefined
  | .truthy => return .bool v.truthy
  | .identity =>
    -- Number.is* only inspects its input's type.
    let .prim x := v | return .undefined
    return x
  | _ =>
    let hint := if mode.stringHint then Hint.string else .number
    let x ← scalar (← toPrimitive v hint)
    let actual := if v.isObject then mode.fromObject else mode
    checked (actual.apply x)

private def scalarReceiver (kind : Primitive.Receiver) (v : Val) : Eval Value := do
  match kind with
  | .ignored => return .undefined
  | .genericString =>
    if v.nullish then fault .typeError
    return .string (← toUnits v)
  | _ => checked (kind.apply (← scalar (← unbox v)))

def isRegExp (v : Val) : Eval Bool := do
  let .obj id := v | return false
  let hook ← getKey id (← wellKnown "match")
  if hook != .undefined then return hook.truthy
  if let some (.regexp _) ← getSlot id then return true
  return false

def scalarBuiltin (name : String) (receiver : Val) (args : List Val) (newTarget : Option Val) :
    Eval Val := do
  if name == "String" && newTarget.isNone then
    if let .sym id := arg args then return .string (← symbolText id)
  let some kind := Primitive.receiver name | block ("unsupported intrinsic " ++ name)
  let base ← scalarReceiver kind receiver
  if ["String.prototype.includes","String.prototype.startsWith","String.prototype.endsWith"].contains name then
    if ← isRegExp (arg args) then fault .typeError
  let mut converted := #[]
  for v in args do
    let i := converted.size
    if i == 1 && Primitive.skipPadding name base (converted[0]?.getD .undefined) then break
    let argMode := Primitive.arg name i
    if argMode == .ignore then break
    converted := converted.push (← scalarArg argMode v)
  let some result := Primitive.call name base converted.toList | block ("intrinsic result limit " ++ name)
  let v := Val.prim (← checked result)
  if let some ctor := newTarget then
    let proto ← constructorProto ctor name
    return .obj (← alloc (boxObject proto v) (some (.box v)))
  return v

def errorBuiltin (name : String) (self : Val) (args : List Val) (newTarget : Option Val) : Eval Val := do
  if name == "Error.prototype.toString" then
    let id ← requireObject self
    let n ← getName id "name"
    let label ← if n == .undefined then pure (utf16 "Error") else toUnits n
    let m ← getName id "message"
    let text ← if m == .undefined then pure [] else toUnits m
    if label.isEmpty then return .string text
    if text.isEmpty then return .string label
    return .string (label ++ [58, 32] ++ text)
  let aggregate := name == "AggregateError"
  let offset := if aggregate then 1 else 0
  let ctor := newTarget.getD (.obj (← getIntrinsic name))
  let id ← makeFrom ctor name (some (.error name))
  let message := arg args offset
  if message != .undefined then defineValue id "message" (.string (← toUnits message)) true
  if let .obj options := arg args (offset + 1) then
    if ← hasKey options (.name "cause") then defineValue id "cause" (← getName options "cause") true
  if aggregate then defineValue id "errors" (.obj (← arrayOf (← iteratorList (arg args)))) true
  return .obj id

def stringIterator (s : Val) : Eval Val := do
  if s.nullish then fault .typeError
  let units ← toUnits s
  return .obj (← make "StringIterator" (some (.stringIterator units)))

def stringNext (receiver : Val) : Eval Val := do
  let id ← requireObject receiver
  let some (.stringIterator rest) ← getSlot id | fault .typeError
  let a :: tail := rest | iteratorResult .undefined true
  if let b :: more := tail then
    if a ≥ 0xd800 && a ≤ 0xdbff && b ≥ 0xdc00 && b ≤ 0xdfff then
      putSlot id (.stringIterator more)
      return ← iteratorResult (.string [a,b]) false
  putSlot id (.stringIterator tail)
  iteratorResult (.string [a]) false

def coreNative : Native := fun name receiver args newTarget => do
  match name with
  | "String.prototype.@@iterator" => stringIterator receiver
  | "StringIterator.prototype.next" => stringNext receiver
  | "Iterator.prototype.@@iterator" => return receiver
  | "eval" =>
    if let .prim (.string _) := arg args then block "dynamic eval"
    return arg args
  | "Math.sumPrecise" => SumPrecise.run (arg args)
  | "Math.random" =>
    let n :: rest := (← world).host.random | block "missing random sample"
    if n.signBit || !(n.lt (.ofNat 1)) then block "invalid random sample"
    editWorld fun w => { w with host.random := rest }
    return .prim (.number n)
  | _ =>
    if name == "Error" || Realm.errorTypes.contains name || name == "Error.prototype.toString" then
      return ← errorBuiltin name receiver args newTarget
    if name == "Symbol" || "Symbol.".toList.isPrefixOf name.toList then return ← symbolBuiltin name receiver args
    if name == "%ThrowTypeError%" || "Function".toList.isPrefixOf name.toList then
      return ← functionBuiltin name receiver args
    scalarBuiltin name receiver args newTarget

end Leaner.Source.Heap
