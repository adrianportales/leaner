import Leaner.Source.Heap.Elements
import Leaner.Source.Heap.AsyncTasks
import Leaner.Source.Heap.Environments

/-!
Functions retain addresses for captured names. A normal call makes
fresh parameter and local bindings. An arrow captures this and new.target.
The continuation of construction implements the constructor return rules.
-/
namespace Leaner.Source.Heap

abbrev Native := String → Val → List Val → Option Val → Eval Val

def bindValue (scope : Lexical) (name : String) (writable : Bool) (initial : Option Val) :
    Eval Lexical := do
  let (cells, scope') := (← world).cells.bind scope name writable initial
  editWorld fun w => { w with cells }
  return scope'

def reserve (name : String) (writable : Bool) (initial : Option Val := none) : Eval Unit := do
  let scope ← bindValue (← frame).scope name writable initial
  editFrame fun f => { f with scope }

def readName (name : String) (optional : Bool := false) : Eval Val := do
  let p ← program
  if p.script || !p.fragments.isEmpty then
    return ← Environments.load (← Environments.resolve name) name optional
  let scope := (← frame).scope
  if let some b := scope.resolve name then return ← checked ((← world).cells.readAt b)
  let global := (← world).global
  if ← hasKey global (.name name) then return ← getName global name
  if optional then return .undefined
  fault .referenceError

def writeName (name : String) (v : Val) (initial : Bool := false) : Eval Unit := do
  let p ← program
  if !initial && (p.script || !p.fragments.isEmpty) then
    return ← Environments.store (← Environments.resolve name) name v
  let scope := (← frame).scope
  if let some b := scope.resolve name then
    let cells ← checked ((← world).cells.updateAt b v initial)
    editWorld fun w => { w with cells }
  else
    let global := (← world).global
    if initial || !(← hasKey global (.name name)) then fault .referenceError
    setKey global (.name name) v

def functionAt (i : Nat) : Eval Function := do
  let some fn := (← program).code[i]? | block "function index out of range"
  return fn

def staticName (k : Key) : Eval Units := do
  match k with
  | .str text => return text
  | .sym i =>
    let some info := (← world).symbols[i]? | block "unknown symbol"
    let some s := info.description | return []
    return [91] ++ s ++ [93]

def defineValue (id : Nat) (name : String) (v : Val) (writable := false)
    (configurable := true) : Eval Unit := do
  ensure (← define id (.name name) {
    value := some v, writable := some writable
    enumerable := some false, configurable := some configurable })

def namedFunction (fn : Callable) (proto : Option Nat) (name : Units) (len : JS.Number) : Eval Nat :=
  alloc { proto, properties := [
    (.length, .data (.prim (.number len)) false false true),
    (.name "name", .data (.string name) false false true)] } (some (.function fn))

private def closureIn (index : Nat) (fn : Function) (scope : Lexical)
    (parent : Option Nat) : Eval Nat := do
  let id ← namedFunction (.closure index scope) parent
    (utf16 fn.name) (.ofNat fn.arity)
  if let some selfName := fn.selfName then
    let named ← bindValue scope selfName false (some (.obj id))
    let named := match named with
      | (n, b) :: rest => (n, { b with readOnly := true }) :: rest
      | [] => []
    putSlot id (.function (.closure index named))
  if fn.form.constructable then
    let proto ← make
    defineValue proto "constructor" (.obj id) true
    defineValue id "prototype" (.obj proto) (fn.form == .ordinary) false
  if fn.form == .generator then
    defineValue id "prototype" (.obj (← make "Generator")) true false
  if fn.form == .asyncGenerator then
    defineValue id "prototype" (.obj (← make "AsyncGenerator")) true false
  return id

def closure (index : Nat) : Eval Nat := do
  let fn ← functionAt index
  let kind := if fn.form.asynchronous then "AsyncFunction"
    else if fn.form == .asyncGenerator then "AsyncGeneratorFunction"
    else if fn.form == .generator then "GeneratorFunction" else "Function"
  closureIn index fn (← frame).scope ((← world).proto kind)

def Program.sourceUnits (p : Program) (file : Nat) : Option Units := do
  if let some text := p.sources[file]? then return utf16 text
  return (← p.fragments[file - p.sources.size]?).source

def Program.owner (p : Program) (index : Nat) : Nat := Id.run do
  let some fn := p.code[index]? | return 0
  let some (file, _, _) := fn.source | return if index < p.sources.size then index else 0
  if file < p.sources.size then return file
  return (p.fragments[file - p.sources.size]?.map (·.owner)).getD 0

def dynamicText (kind : String) (parts : List Units) : Nat × Units :=
  let pre := match kind with
    | "AsyncFunction" => "async function"
    | "GeneratorFunction" => "function*"
    | "AsyncGeneratorFunction" => "async function*"
    | _ => "function"
  let params := List.intercalate (utf16 ",") parts.dropLast
  let body := parts.getLast?.getD []
  (params.length, utf16 (pre ++ " anonymous(") ++ params ++ utf16 "\n) {\n" ++ body ++ utf16 "\n}")

def Program.functionFragment (p : Program) (owner split : Nat) (text : Units) : Option Fragment :=
  p.fragments.find? fun f =>
    f.goal == .dynamic && f.owner == owner && f.split == split && f.source == text

/-- A syntactic candidate cannot redirect a constructor to another
source, module, or parameter/body split, even when hints are ambiguous. -/
theorem Program.functionFragment_exact {p : Program} {owner split : Nat} {text : Units} {f : Fragment}
    (h : p.functionFragment owner split text = some f) :
    f ∈ p.fragments ∧ f.goal = .dynamic ∧ f.owner = owner ∧ f.split = split ∧ f.source = text := by
  unfold functionFragment at h
  refine ⟨Array.mem_of_find?_eq_some h, ?_⟩
  simpa [and_assoc] using Array.find?_some h

/-- CreateDynamicFunction. User conversions and their abrupt completions
precede syntax checks. The prototype getter runs only for valid input. -/
def dynamicFunction (name : String) (args : List Val) (newTarget : Option Val) : Eval Val := do
  let (split, text) := dynamicText name (← args.mapM toUnits)
  let p ← program
  let owner := p.owner (← frame).index
  let some fragment := p.functionFragment owner split text
    | block "dynamic function source outside compiled inventory"
  let some i := fragment.entry | fault .syntaxError
  let proto ← constructorProto (newTarget.getD (.obj (← getIntrinsic name))) name
  let w ← world
  let scope := if p.script then w.moduleScope else []
  return .obj (← closureIn i (← functionAt i) scope proto)

/-- Only methods and accessors acquire a [[HomeObject]]. -/
def setHome (id home : Nat) (k : Key) (mode : Define) : Eval Unit := do
  let some (.function (.closure i scope _)) ← getSlot id | block "expected method"
  putSlot id (.function (.closure i scope (some home)))
  let pre := match mode with
    | .getter => "get "
    | .setter => "set "
    | _ => ""
  defineValue id "name" (.string (utf16 pre ++ (← staticName k)))

def argumentsObject (args : List Val) : Eval Val := do
  let thrower ← getIntrinsic "%ThrowTypeError%"
  let values ← getIntrinsic "Array.prototype.values"
  let indices := args.zipIdx.map fun (v, i) => (Key.index i, Property.data v true true true)
  let id ← alloc { proto := (← world).proto "Object", properties := indices ++ [
    (.length, .data (.nat args.length) true false true),
    (.name "callee", .accessor (some thrower) (some thrower) false false),
    (← wellKnown "iterator", .data (.obj values) true false true)] } (some .arguments)
  return .obj id

private def userCall (id index : Nat) (captured : Lexical) (home : Option Nat)
    (receiver : Val) (args : List Val) (newTarget : Option Val) : Eval Val := do
  let fn ← functionAt index
  if fn.form == .module then block "module called as function"
  let derived := fn.form == .derivedClass
  if newTarget.isNone && (derived || fn.form == .baseClass) then fault .typeError
  let mut scope := captured
  if fn.form != .arrow && fn.form != .asyncArrow then
    let mut self := some receiver
    if let some ctor := newTarget then
      if derived then self := none
      else self := some (.obj (← makeFrom ctor "Object"))
    else if !fn.strict then
      if receiver.nullish then self := some (.obj (← world).global)
      else self := some (.obj (← toObject receiver))
    scope ← bindValue scope "*this*" false self
    scope ← bindValue scope "*new.target*" false (some (newTarget.getD .undefined))
    scope ← bindValue scope "*callee*" false (some (.obj id))
    scope ← bindValue scope "*home*" false (some (protoValue home))
    if fn.form == .baseClass then
      let some (.obj instanceId) := self | block "missing base constructor receiver"
      Elements.initializeInstance id instanceId
  if fn.form.asynchronous then return ← AsyncTasks.start { index, scope, args }
  let v ← askValue (.enterUser { index, scope, args })
  if newTarget.isNone || v.isObject then return v
  if derived && v != .undefined then fault .typeError
  checked ((← world).cells.read scope "*this*")

def invoke (native : Native) (fn receiver : Val) (args : List Val) (newTarget : Option Val) :
    Eval Val := do
  let id ← requireCallable fn
  if newTarget.isSome && !(← isConstructor fn) then fault .typeError
  match (← world).callable fn with
  | none => fault .typeError
  | some (.closure i captured home) => userCall id i captured home receiver args newTarget
  | some (.native "%PromiseCallback%" _) => Promises.callback id receiver args
  | some (.native name _) => native name receiver args newTarget
  | some (.bound target this before _) =>
    match newTarget with
    | none => call target this (before ++ args)
    | some ctor => construct target (before ++ args) (some (if ctor == fn then target else ctor))

private def bound (v : Val) (args : List Val) : Eval Val := do
  let id ← requireCallable v
  let proto ← prototype id
  let before := args.drop 1
  let mut len := JS.Number.zero
  if (← own id .length).isSome then
    if let .prim (.number n) ← getKey id .length then
      len := if n == .posInf then .posInf else .ofNat (n.truncInt.toNat - before.length)
  let name ← getName id "name"
  let suffix := match name with | .prim (.string s) => s | _ => []
  let fn := Callable.bound v (arg args) before (← isConstructor v)
  return .obj (← namedFunction fn proto (utf16 "bound " ++ suffix) len)

def ordinaryHasInstance (ctor v : Val) : Eval Bool := do
  if !(← callable ctor) then return false
  if let some (.bound target ..) := (← world).callable ctor then
    let id ← requireObject target
    if let some hook ← getMethod target (← wellKnown "hasInstance") then
      return (← call (.obj hook) target [v]).truthy
    return (← call (.obj (← getIntrinsic "Function.prototype.@@hasInstance")) (.obj id) [v]).truthy
  let .obj id := v | return false
  let proto ← requireObject (← readKey ctor (.name "prototype"))
  let mut cur := id
  for _ in steps 9007199254740991 do
    let some next ← prototype cur | return false
    if next == proto then return true
    cur := next
  block "prototype search limit"

def instanceOf (v ctor : Val) : Eval Bool := do
  if !ctor.isObject then fault .typeError
  if let some hook ← getMethod ctor (← wellKnown "hasInstance") then
    return (← call (.obj hook) ctor [v]).truthy
  if !(← callable ctor) then fault .typeError
  ordinaryHasInstance ctor v

private def functionText (self : Val) : Eval Val := do
  let id ← requireCallable self
  if let some (.function (.closure i ..)) ← getSlot id then
    if let some (file, offset, count) := (← functionAt i).source then
      let some source := (← program).sourceUnits file | block "missing function source text"
      return .string ((source.drop offset).take count)
  -- Built-in source text uses the initial name. Bound and proxy functions
  -- use the anonymous native syntax, even after their name is redefined.
  let name := ((← world).nativeNames.lookup id).getD ""
  return .str ("function " ++ name ++ "() { [native code] }")

def functionBuiltin (name : String) (self : Val) (args : List Val) : Eval Val := do
  match name with
  | "Function.prototype" => return .undefined
  | "Function.prototype.call" => call self (arg args) (args.drop 1)
  | "Function.prototype.apply" =>
    discard <| requireCallable self
    let xs := arg args 1
    let actual ← if xs.nullish then pure [] else listLike xs
    call self (arg args) actual
  | "Function.prototype.bind" => bound self args
  | "Function.prototype.toString" => functionText self
  | "Function.prototype.@@hasInstance" => return .bool (← ordinaryHasInstance self (arg args))
  | "%ThrowTypeError%" => fault .typeError
  | _ => block ("unsupported function intrinsic " ++ name)

end Leaner.Source.Heap
