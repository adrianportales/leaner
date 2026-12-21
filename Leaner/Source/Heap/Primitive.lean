import Leaner.Source.Heap.Base
import Leaner.Source.Date
import Leaner.Source.Decimal
import Leaner.Source.ParsePrefix
import Leaner.Source.Radix
import Leaner.Source.StringOps
import Leaner.Source.Uri

/-!
Pure scalar bodies for the heap evaluator (ECMA-262 2025 §§19–22).

Each row describes a local property name, the function's length and the
operation to perform. The evaluator installs properties on the appropriate
objects, sharing the global parseInt and parseFloat functions with their
Number aliases. It dispatches by the original intrinsic's identity, even
for extracted methods. A method's length says nothing about how many
arguments it converts.

The VM evaluates all argument expressions, then handles receiver checks,
conversion hooks and abrupt completions in specification order. See
`receiver`, `arg`, `Coercion.apply` and `skipPadding`. `call` accepts both
plain scalar inputs and the resulting converted arguments. Preserve
argument count, including the difference between f() and f(undefined).

The numeric, Unicode and UTC profiles are those of the imported modules.
Actions requiring an object result, a clock, locale data, random state or
user calls have no scalar body. A missing body or an unsupported allocation
returns none so the caller can stop the model without inventing an outcome.
-/
namespace Leaner.Source.Heap.Primitive

inductive Receiver where
  | ignored
  | number | bigint | boolean | string
  | genericString
  deriving Repr, DecidableEq, Inhabited

inductive Coercion where
  | ignore | identity | truthy
  | string | optionalString | number | optionalNumber
  | numberCtor | bigintCtor | bigint | index | codePoint
  deriving Repr, DecidableEq, Inhabited

private inductive Op where
  | convert (kind : Coercion)
  | parseInt | parseFloat
  | uri (op : Uri.Op)
  | globalTest (op : UnaryOp)
  | numberTest (op : UnaryOp)
  | narrow (signed : Bool)
  | mathUnary (op : MathUnary)
  | mathBinary (op : MathBinary)
  | variadic (op : Variadic)
  | sameValue
  | utc | dateParse
  | decimal (op : Decimal.Op)
  | text (op : StringOp)
  | toString (brand : Receiver)
  | valueOf (brand : Receiver)

private abbrev Rows := List (String × Nat × Op)

private def globals : Rows :=
  [("BigInt", 1, .convert .bigintCtor), ("Boolean", 1, .convert .truthy),
   ("Number", 1, .convert .numberCtor), ("String", 1, .convert .string),
   ("decodeURI", 1, .uri .decodeURI), ("decodeURIComponent", 1, .uri .decodeURIComponent),
   ("encodeURI", 1, .uri .encodeURI), ("encodeURIComponent", 1, .uri .encodeURIComponent),
   ("isFinite", 1, .globalTest .isFinite), ("isNaN", 1, .globalTest .isNaN),
   ("parseFloat", 1, .parseFloat), ("parseInt", 2, .parseInt)]

private def numbers : Rows :=
  [("isFinite", 1, .numberTest .isFinite), ("isInteger", 1, .numberTest .isInteger),
   ("isNaN", 1, .numberTest .isNaN), ("isSafeInteger", 1, .numberTest .isSafeInteger),
   ("parseFloat", 1, .parseFloat), ("parseInt", 2, .parseInt)]

private def maths : Rows :=
  [("abs", 1, .mathUnary .abs), ("acos", 1, .mathUnary .acos),
   ("acosh", 1, .mathUnary .acosh), ("asin", 1, .mathUnary .asin),
   ("asinh", 1, .mathUnary .asinh), ("atan", 1, .mathUnary .atan),
   ("atanh", 1, .mathUnary .atanh), ("atan2", 2, .mathBinary .atan2),
   ("ceil", 1, .mathUnary .ceil), ("cbrt", 1, .mathUnary .cbrt),
   ("expm1", 1, .mathUnary .expm1), ("clz32", 1, .mathUnary .clz32),
   ("cos", 1, .mathUnary .cos), ("cosh", 1, .mathUnary .cosh),
   ("exp", 1, .mathUnary .exp), ("floor", 1, .mathUnary .floor),
   ("fround", 1, .mathUnary .fround), ("f16round", 1, .mathUnary .f16round),
   ("hypot", 2, .variadic .hypot), ("imul", 2, .mathBinary .imul),
   ("log", 1, .mathUnary .log), ("log1p", 1, .mathUnary .log1p),
   ("log2", 1, .mathUnary .log2), ("log10", 1, .mathUnary .log10),
   ("max", 2, .variadic .max), ("min", 2, .variadic .min),
   ("pow", 2, .mathBinary .pow), ("round", 1, .mathUnary .round),
   ("sign", 1, .mathUnary .sign), ("sin", 1, .mathUnary .sin),
   ("sinh", 1, .mathUnary .sinh), ("sqrt", 1, .mathUnary .sqrt),
   ("tan", 1, .mathUnary .tan), ("tanh", 1, .mathUnary .tanh),
   ("trunc", 1, .mathUnary .trunc)]

private def bigints : Rows := [("asUintN", 2, .narrow false), ("asIntN", 2, .narrow true)]
private def strings : Rows :=
  [("fromCharCode", 1, .variadic .fromCharCode), ("fromCodePoint", 1, .variadic .fromCodePoint)]
private def objects : Rows := [("is", 2, .sameValue)]
private def dates : Rows := [("parse", 1, .dateParse), ("UTC", 7, .utc)]

private def numberMethods : Rows :=
  [("toExponential", 1, .decimal .toExponential), ("toFixed", 1, .decimal .toFixed),
   ("toPrecision", 1, .decimal .toPrecision), ("toString", 1, .toString .number),
   ("valueOf", 0, .valueOf .number)]

private def bigintMethods : Rows :=
  [("toString", 0, .toString .bigint), ("valueOf", 0, .valueOf .bigint)]

private def booleanMethods : Rows :=
  [("toString", 0, .toString .boolean), ("valueOf", 0, .valueOf .boolean)]

private def stringMethods : Rows :=
  [("at", 1, .text .at), ("charAt", 1, .text .charAt), ("charCodeAt", 1, .text .charCodeAt),
   ("codePointAt", 1, .text .codePointAt), ("concat", 1, .variadic .concat),
   ("endsWith", 1, .text .endsWith), ("includes", 1, .text .includes),
   ("indexOf", 1, .text .indexOf), ("isWellFormed", 0, .text .isWellFormed),
   ("lastIndexOf", 1, .text .lastIndexOf), ("normalize", 0, .text .normalize),
   ("padEnd", 1, .text .padEnd), ("padStart", 1, .text .padStart),
   ("repeat", 1, .text .repeat), ("replace", 2, .text .replace),
   ("replaceAll", 2, .text .replaceAll), ("slice", 2, .text .slice),
   ("startsWith", 1, .text .startsWith), ("substring", 2, .text .substring),
   ("toString", 0, .toString .string), ("toWellFormed", 0, .text .toWellFormed),
   ("trim", 0, .text .trim), ("trimStart", 0, .text .trimStart), ("trimEnd", 0, .text .trimEnd),
   ("toLowerCase", 0, .text .toLowerCase), ("toUpperCase", 0, .text .toUpperCase),
   ("valueOf", 0, .valueOf .string)]

private def methods (rows : Rows) : List (String × Nat) :=
  rows.map fun (name, length, _) => (name, length)

def global := methods globals
def number := methods numbers
def math := methods maths
def bigint := methods bigints
def string := methods strings
def object := methods objects
def date := methods dates
def numberPrototype := methods numberMethods
def bigintPrototype := methods bigintMethods
def booleanPrototype := methods booleanMethods
def stringPrototype := methods stringMethods

def globalConstants : List (String × Value) :=
  [("Infinity", .number .posInf), ("NaN", .number .nan), ("undefined", .undefined)]

def numberConstants : List (String × Value) :=
  [("MAX_VALUE", .number (.ofBits 0x7fefffffffffffff)), ("MIN_VALUE", .number (.ofBits 1)),
   ("NaN", .number .nan), ("NEGATIVE_INFINITY", .number .negInf),
   ("POSITIVE_INFINITY", .number .posInf),
   ("MAX_SAFE_INTEGER", .number (.ofBits 0x433fffffffffffff)),
   ("MIN_SAFE_INTEGER", .number (.ofBits 0xc33fffffffffffff)),
   ("EPSILON", .number (.ofBits 0x3cb0000000000000))]

def mathConstants : List (String × Value) :=
  [("E", .number (.ofBits 0x4005bf0a8b145769)), ("LN10", .number (.ofBits 0x40026bb1bbb55516)),
   ("LN2", .number (.ofBits 0x3fe62e42fefa39ef)), ("LOG10E", .number (.ofBits 0x3fdbcb7b1526e50e)),
   ("LOG2E", .number (.ofBits 0x3ff71547652b82fe)), ("PI", .number (.ofBits 0x400921fb54442d18)),
   ("SQRT1_2", .number (.ofBits 0x3fe6a09e667f3bcd)), ("SQRT2", .number (.ofBits 0x3ff6a09e667f3bcd))]

private def table : String → Rows
  | "" => globals
  | "Number." => numbers
  | "Math." => maths
  | "BigInt." => bigints
  | "String." => strings
  | "Object." => objects
  | "Date." => dates
  | "Number.prototype." => numberMethods
  | "BigInt.prototype." => bigintMethods
  | "Boolean.prototype." => booleanMethods
  | "String.prototype." => stringMethods
  | _ => []

-- Split only the final component. List operations also reduce in the kernel.
private def resolve (name : String) : Option Op :=
  let chars := name.toList.reverse
  let localName := chars.takeWhile (· != '.')
  let scope := String.mk (chars.drop localName.length).reverse
  ((table scope).lookup (String.mk localName.reverse)).map Prod.snd

private def Op.receiver : Op → Receiver
  | .decimal _ => .number
  | .text _ | .variadic .concat => .genericString
  | .toString brand | .valueOf brand => brand
  | _ => .ignored

/-- Branded operations require the corresponding primitive or its boxed
internal slot. Generic String methods check the original receiver for
null or undefined. For objects, pass the complete ToString result, even
if a conversion hook produced null or undefined. The VM handles IsRegExp
and @@replace checks in the appropriate order before this scalar path. -/
def receiver (name : String) : Option Receiver := (resolve name).map Op.receiver

def Receiver.apply (kind : Receiver) (v : Value) : Except Fault Value :=
  match kind, v with
  | .ignored, _ => .ok .undefined
  | .number, .number _ | .bigint, .bigint _ | .boolean, .bool _ | .string, .string _ => .ok v
  | .genericString, _ => if v.nullish then .error .typeError else .ok (.string v.text)
  | _, _ => .error .typeError

private def textArg : StringOp → Nat → Coercion
  | .charAt, 0 | .charCodeAt, 0 | .codePointAt, 0 | .at, 0 | .repeat, 0
  | .slice, 0 | .substring, 0 | .padStart, 0 | .padEnd, 0
  | .indexOf, 1 | .lastIndexOf, 1 | .includes, 1 | .startsWith, 1 => .number
  | .slice, 1 | .substring, 1 | .endsWith, 1 => .optionalNumber
  | .indexOf, 0 | .lastIndexOf, 0 | .includes, 0 | .startsWith, 0 | .endsWith, 0
  | .replace, 0 | .replace, 1 | .replaceAll, 0 | .replaceAll, 1 => .string
  | .normalize, 0 | .padStart, 1 | .padEnd, 1 => .optionalString
  | _, _ => .ignore

private def Op.arg : Op → Nat → Coercion
  | .convert kind, 0 => kind
  | .parseFloat, 0 | .parseInt, 0 | .uri _, 0 | .dateParse, 0 | .variadic .concat, _ => .string
  | .numberTest _, 0 | .sameValue, 0 | .sameValue, 1 => .identity
  | .narrow _, 0 => .index
  | .narrow _, 1 => .bigint
  | .variadic .fromCodePoint, _ => .codePoint
  | .globalTest _, 0 | .parseInt, 1 | .mathUnary _, 0 | .mathBinary _, 0 | .mathBinary _, 1
  | .decimal .toFixed, 0 | .variadic _, _ => .number
  | .decimal _, 0 | .toString .bigint, 0 | .toString .number, 0 => .optionalNumber
  | .utc, i => if i < 7 then .number else .ignore
  | .text op, i => textArg op i
  | _, _ => .ignore

/-- Consult only for a recognized name, once per supplied argument in
increasing index order. Ignore, identity and truthy never invoke conversion
hooks. Object.is needs the original heap identities, and Number.is* yields
false on objects and symbols. String(symbol) uses SymbolDescriptiveString
only for a direct symbol argument to the function. -/
def arg (name : String) (index : Nat) : Coercion :=
  ((resolve name).map (fun op => op.arg index)).getD .ignore

def Coercion.needsPrimitive : Coercion → Bool
  | .ignore | .identity | .truthy => false
  | _ => true

def Coercion.stringHint : Coercion → Bool
  | .string | .optionalString => true
  | _ => false

/-- Undefined selects a default only if the original argument itself was
undefined. An object producing undefined must still finish its conversion. -/
def Coercion.fromObject : Coercion → Coercion
  | .optionalNumber => .number
  | .optionalString => .string
  | c => c

/-- ToIndex first truncates toward zero. NaN converts to zero. -/
def toIndex (v : Value) : Except Fault Nat := do
  let .number x ← unary .plus v | throw .typeError
  if let .infinity _ := x then throw .rangeError
  let i := x.truncInt
  if i < 0 || i > 0x1fffffffffffff then throw .rangeError
  return i.toNat

/-- Apply to each primitive before converting the next argument. If an
object's mode needs a primitive, first run ToPrimitive with the string
or number hint, then apply `fromObject`. ToNumber rejects BigInt but Number() accepts it.
ToBigInt rejects Number but BigInt() accepts integral Numbers. Code-point
and width validation can throw before a later conversion has any effects. -/
def Coercion.apply (mode : Coercion) (v : Value) : Except Fault Value := do
  match mode with
  | .ignore => return .undefined
  | .identity => return v
  | .truthy => return .bool v.truthy
  | .string => return .string v.text
  | .optionalString => return if v == .undefined then v else .string v.text
  | .number => unary .plus v
  | .optionalNumber => if v == .undefined then return v else unary .plus v
  | .numberCtor => unary .number v
  | .bigintCtor => unary .bigint v
  | .bigint =>
    if let .number _ := v then throw .typeError
    unary .bigint v
  | .index => return .number (.ofNat (← toIndex v))
  | .codePoint =>
    let n ← unary .plus v
    let _ ← unary .fromCodePoint n
    return n

private def covered (length : Nat) : JS.Number → Bool
  | .infinity neg => neg
  | n => decide (n.truncInt ≤ (length : Int))

/-- After converting the receiver and first argument, skip padStart or
padEnd's fill conversion entirely when the existing length suffices. -/
def skipPadding (name : String) (receiver first : Value) : Bool :=
  match resolve name, receiver with
  | some (.text .padStart), .string s | some (.text .padEnd), .string s =>
    match unary .plus first with
    | .ok (.number n) => covered s.length n
    | _ => false
  | _, _ => false

-- A width can be as large as 2^53 − 1. Avoid constructing 2^width when
-- the value already fits. A negative value narrowed to an enormous
-- *unsigned* width would require a genuinely enormous result.
private def narrowCall (signed : Bool) (bits value : Value) : Option (Except Fault Value) :=
  match toIndex bits with
  | .error e => some (.error e)
  | .ok width =>
    match Coercion.bigint.apply value with
    | .error e => some (.error e)
    | .ok (.bigint n) =>
      if width > 65536 && (n.natAbs >>> (width - 1)) == 0 then
        if signed || n ≥ 0 then some (.ok (.bigint n)) else none
      else some (narrowBigInt signed width (.bigint n))
    | .ok _ => none

-- Dynamic heap calls can bypass the compiler's literal count checks.
-- Bound new padding and repetition allocations before constructing them.
-- Keep semantic errors, empty results and unchanged strings observable.
private def withinBudget (op : StringOp) (v first second : Value) : Bool :=
  match op, v with
  | .repeat, .string s =>
    match unary .plus first with
    | .ok (.number n) =>
      let count := n.truncInt.toNat
      let length := s.length * count
      count ≤ 1 || length ≤ 1048576 || length > 0x1fffffffffffff
    | _ => true
  | .padStart, .string s | .padEnd, .string s =>
    match unary .plus first with
    | .ok (.number n) =>
      covered (max s.length 1048576) n || second == .string []
    | _ => true
  | _, _ => true

private def Op.eval (op : Op) (v : Value) (args : List Value) : Option (Except Fault Value) :=
  let a := args[0]?.getD .undefined
  let b := args[1]?.getD .undefined
  match op with
  | .convert kind =>
    if args.isEmpty && kind == .numberCtor then some (.ok (.number .zero))
    else if args.isEmpty && kind == .string then some (.ok (.string []))
    else some (kind.apply a)
  | .parseInt => some (ParsePrefix.parseInt a b)
  | .parseFloat => some (ParsePrefix.parseFloat a)
  | .uri fn => some (Uri.apply fn a)
  | .globalTest test => some (do unary test (← unary .plus a))
  | .numberTest test => some (unary test a)
  | .narrow signed => narrowCall signed a b
  | .mathUnary fn => some (unary (.math fn) a)
  | .mathBinary fn => some (binary (.math fn) a b)
  | .variadic .concat => some (Variadic.concat.apply (v :: args))
  | .variadic fn => some (fn.apply args)
  | .sameValue => some (.ok (.bool (decide (a = b))))
  | .utc => some (Date.utc args)
  | .dateParse => some (Date.parse a)
  | .decimal fn => some (Decimal.apply fn v a)
  | .text fn => if withinBudget fn v a b then some (fn.apply v a b) else none
  | .toString _ => some (Radix.apply v a)
  | .valueOf _ => some (.ok v)

/-- Dispatch a recognized scalar intrinsic by canonical name, e.g.
`Math.sin` or `String.prototype.slice`. Unsupported names and outsize
allocations return none. Repeat and padding cap new results at 2^20 code
units. BigInt narrowing avoids new huge unsigned expansions above 65536
bits. As elsewhere, the model assumes memory for ordinary operations. -/
def call (name : String) (receiver : Value) (args : List Value) : Option (Except Fault Value) := do
  let op ← resolve name
  match op.receiver.apply receiver with
  | .error e => some (.error e)
  | .ok v => op.eval v args

theorem unknown {name : String} (missing : receiver name = none)
    (base : Value) (args : List Value) : call name base args = none := by
  cases h : resolve name <;> simp_all [receiver, call]

theorem bad_receiver {name : String} {brand : Receiver} {base : Value} {e : Fault}
    (known : receiver name = some brand) (failure : brand.apply base = .error e)
    (args : List Value) : call name base args = some (.error e) := by
  cases h : resolve name with
  | none => simp [receiver, h] at known
  | some op =>
    simp [receiver, h] at known
    subst brand
    simp [call, h, failure]

@[simp] theorem fromObject_idem (c : Coercion) : c.fromObject.fromObject = c.fromObject := by
  cases c <;> rfl

@[simp] theorem fromObject_hint (c : Coercion) : c.fromObject.stringHint = c.stringHint := by
  cases c <;> rfl

@[simp] theorem fromObject_needed (c : Coercion) :
    c.fromObject.needsPrimitive = c.needsPrimitive := by
  cases c <;> rfl

theorem index_bound {v : Value} {n : Nat} (h : toIndex v = .ok n) : n < 2^53 := by
  cases coerce : unary .plus v with
  | error => simp [toIndex, coerce, Bind.bind, Except.bind] at h
  | ok x =>
    cases x <;> simp [toIndex, coerce, Bind.bind, Except.bind] at h
    rename_i y
    cases y <;> simp [Pure.pure, Except.pure] at h
    all_goals split at h <;> simp_all <;> omega

theorem number_call (v x : Value) (rest : List Value) :
    call "Number" v (x :: rest) = some (unary .number x) := rfl

theorem bigint_call (v x : Value) (rest : List Value) :
    call "BigInt" v (x :: rest) = some (unary .bigint x) := rfl

theorem object_is (v x y : Value) (rest : List Value) :
    call "Object.is" v (x :: y :: rest) = some (.ok (.bool (decide (x = y)))) := rfl

theorem parseInt_alias (v : Value) (args : List Value) :
    call "Number.parseInt" v args = call "parseInt" v args := rfl

theorem parseFloat_alias (v : Value) (args : List Value) :
    call "Number.parseFloat" v args = call "parseFloat" v args := rfl

theorem math_max (v : Value) (args : List Value) :
    call "Math.max" v args = some (Variadic.max.apply args) := rfl

theorem math_min (v : Value) (args : List Value) :
    call "Math.min" v args = some (Variadic.min.apply args) := rfl

theorem string_concat (s : Units) (args : List Value) :
    call "String.prototype.concat" (.string s) args =
      some (.ok (.string (s ++ args.flatMap Value.text))) := rfl

/-- Every advertised function has a receiver plan and an intrinsic body. -/
theorem registered :
    [("", global), ("Number.", number), ("Math.", math), ("BigInt.", bigint),
     ("String.", string), ("Object.", object), ("Date.", date),
     ("Number.prototype.", numberPrototype), ("BigInt.prototype.", bigintPrototype),
     ("Boolean.prototype.", booleanPrototype), ("String.prototype.", stringPrototype)].all
      (fun (p, rows) => rows.all (fun (k, _) => (receiver (p ++ k)).isSome)) = true :=
  by decide +kernel

theorem signed_width {width : Nat} {bits : Value} (checked : toIndex bits = .ok width)
    (small : width ≤ 65536) (x : Int) (v : Value) :
    call "BigInt.asIntN" v [bits, .bigint x] =
      some (narrowBigInt true width (.bigint x)) := by
  change narrowCall true bits (.bigint x) = _
  have big : Coercion.bigint.apply (.bigint x) = .ok (.bigint x) := rfl
  simp [narrowCall, checked, big, Nat.not_lt.mpr small]

theorem signed_large {width : Nat} {bits : Value} {x : Int} (checked : toIndex bits = .ok width)
    (large : 65536 < width) (fits : x.natAbs >>> (width - 1) = 0) (v : Value) :
    call "BigInt.asIntN" v [bits, .bigint x] = some (.ok (.bigint x)) := by
  change narrowCall true bits (.bigint x) = _
  have big : Coercion.bigint.apply (.bigint x) = .ok (.bigint x) := rfl
  simp [narrowCall, checked, big, large, fits]

-- Omission, explicit undefined and an object returning undefined are
-- distinct at a call boundary.
example : call "Number" .null [] = some (.ok (.number .zero)) := rfl
example : call "Number" .null [.undefined] = some (.ok (.number .nan)) := rfl
example : call "String" .null [] = some (.ok (.string [])) := rfl
example : call "String" .null [.undefined] = some (.ok (.string (utf16 "undefined"))) := rfl
example : (arg "String.prototype.normalize" 0).apply .undefined = .ok .undefined := rfl
example : (arg "String.prototype.normalize" 0).fromObject.apply .undefined =
    .ok (.string (utf16 "undefined")) := rfl
example : (arg "BigInt.prototype.toString" 0).fromObject.apply .undefined =
    .ok (.number .nan) := rfl
example : (arg "String.fromCodePoint" 3).apply (.number (.ofNat 0x110000)) =
    .error .rangeError := rfl
example : arg "Date.UTC" 7 = .ignore := rfl

-- Branded and generic methods can be extracted and invoked on other values.
example : call "String.prototype.valueOf" (.bool false) [] = some (.error .typeError) := rfl
example : call "String.prototype.charAt" (.bool true) [] = some (.ok (.string [116])) := rfl
example : call "Number.prototype.valueOf" (.number .negZero) [] =
    some (.ok (.number .negZero)) := rfl
example : call "isNaN" .undefined [.bigint 2] = some (.error .typeError) := rfl
example : call "Number.isNaN" .undefined [.bigint 2] = some (.ok (.bool false)) := rfl
example : call "decodeURIComponent" .undefined [.string (utf16 "%C0%80")] =
    some (.error .uriError) := rfl

-- ToIndex precedes ToBigInt. Avoid large allocations even at the
-- maximum valid index and on explicit infinite lengths.
example : call "BigInt.asIntN" .undefined [.number .posInf, .number .zero] =
    some (.error .rangeError) := rfl
example : call "BigInt.asIntN" .undefined [.number .nan, .number .zero] =
    some (.error .typeError) := rfl
example : call "BigInt.asUintN" .undefined [.number (.ofNat 0x1fffffffffffff), .bigint 4] =
    some (.ok (.bigint 4)) := rfl
example : call "BigInt.asIntN" .undefined [.number (.ofNat 0x1fffffffffffff), .bigint (-4)] =
    some (.ok (.bigint (-4))) := rfl
example : call "BigInt.asUintN" .undefined [.number (.ofNat 0x1fffffffffffff), .bigint (-4)] =
    none := rfl
example : skipPadding "String.prototype.padEnd" (.string [1]) (.number (.ofNat 1)) = true := rfl
example : call "String.prototype.padStart" (.string [1]) [.number .posInf, .string []] =
    some (.ok (.string [1])) := rfl
example : call "String.prototype.padStart" (.string [1]) [.number .posInf] = none := rfl
example : call "String.prototype.repeat" (.string []) [.number .posInf] =
    some (.error .rangeError) := rfl
example : call "String.prototype.repeat" (.string [1]) [.number (.ofNat 1048577)] = none := rfl

example : call "Math.random" .undefined [] = none := rfl
example : call "Date.now" .undefined [] = none := rfl
example : call ".Number" .undefined [] = none := rfl

end Leaner.Source.Heap.Primitive
