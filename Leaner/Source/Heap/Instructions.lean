import Leaner.Source.Heap.Classes
import Leaner.Source.Heap.AsyncGenerators
import Leaner.Source.Heap.Modules
import Leaner.Source.Heap.RegexObjects
import Leaner.Source.Heap.Arguments
import Leaner.Source.Heap.Evaluation

/-!
One source instruction starts an action. The frame's program counter
already points at its successor. Operand order matters when a key, getter
or conversion can run arbitrary code. Only synthetic temporaries and
iteration records are kept outside the source lexical environment.
-/
namespace Leaner.Source.Heap

abbrev CopyData := Nat → Val → List Key → Eval Unit

namespace Instructions

def push (v : Val) : Eval Unit := editFrame fun f => { f with stack := v :: f.stack }

def pop : Eval Val := do
  let v :: stack := (← frame).stack | block "operand stack underflow"
  editFrame fun f => { f with stack }
  return v

private def peek (depth : Nat := 0) : Eval Val := do
  let some v := (← frame).stack[depth]? | block "missing operand"
  return v

private def popArgs (n : Nat) : Eval (List Val) := do
  let stack := (← frame).stack
  let args := stack.take n
  if args.length != n then block "missing arguments"
  editFrame fun f => { f with stack := stack.drop n }
  return args.reverse

private def jump (pc : Nat) : Eval Unit := editFrame fun f => { f with pc }

private def handler (h : Handler) : Eval Unit :=
  editFrame fun f => { f with handlers := h :: f.handlers }

private def unhandle : Eval Handler := do
  let h :: handlers := (← frame).handlers | block "missing control frame"
  editFrame fun f => { f with handlers }
  return h

private def leave : Eval Unit := do
  match ← unhandle with
  | .scope scope => editFrame fun f => { f with scope }
  | .iterator (some it) => it.close
  | .iterator none | .catchAt .. => pure ()
  | _ => block "invalid control exit"

private def enumerateNext (record : Enumeration) : Eval (Option (Val × Enumeration)) := do
  let mut r := record
  for _ in steps 9007199254740991 do
    let some id := r.target | return none
    match r.remaining with
    | none => r := { r with remaining := some (← keys id) }
    | some [] => r := { r with remaining := none, target := ← prototype id }
    | some (k :: rest) =>
      r := { r with remaining := some rest }
      if let .str _ := k then
        if !r.seen.contains k then
          if let some p ← own id k then
            r := { r with seen := k :: r.seen }
            if p.enumerable then return some (k.value, r)
  block "enumeration limit"

/-- Remove the iterator during next. An exception there cannot close it.
Destructuring retains an exhausted record to supply undefined to later slots. -/
private def advance (done : Option Nat) (skip : Bool := false) : Eval Unit := do
  match ← unhandle with
  | .iterator record =>
    if let some it := record then
      if skip then
        let id ← requireObject (← call it.next (.obj it.id))
        if !(← getName id "done").truthy then return ← handler (.iterator record)
      else if let some v ← it.step then
          handler (.iterator record)
          return ← push v
    if let some pc := done then return ← jump pc
    handler (.iterator none)
    if !skip then push .undefined
  | .enumerate record =>
    let some pc := done | block "enumeration in pattern"
    let some (v, rest) ← enumerateNext record | return ← jump pc
    handler (.enumerate rest)
    push v
  | _ => block "missing iterator"

private def collect : Eval Unit := do
  let .iterator record ← unhandle | block "missing iterator"
  let xs ← match record with
    | some it => it.toList
    | none => pure []
  handler (.iterator none)
  push (.obj (← arrayOf xs))

private def appendItem (v : Option Val) : Eval Unit := do
  let id ← requireObject (← peek)
  let n ← lengthOf id
  if n ≥ 4294967295 then fault .rangeError
  match v with
  | some item => createData id (.index n) item
  | none => ensure (← define id .length { value := some (.nat (n + 1)) })

private def spread : Eval Unit := do
  let it ← iterator (← pop)
  it.fold () fun _ v _ => appendItem (some v)

private def defineElement (mode : Define) (enumerable : Bool) : Eval Unit := do
  let v ← pop
  let k ← toKey (← pop)
  let id ← requireObject (← peek)
  match mode with
  | .prototype =>
    if v == .null || v.isObject then
      ensure (← askBool (.setPrototype id (← requireProto v)))
  | .data => ensure (← define id k { Descriptor.data v with enumerable := some enumerable })
  | _ => Classes.publicMethod id k (← requireCallable v) mode enumerable

private def readRef (base raw : Val) : Eval (Key × Val) := do
  if base.nullish then fault .typeError
  if let some (parent, receiver) ← Classes.superParts base then
    let p ← requireObject parent
    let k ← toKey raw
    return (k, ← getKey p k (some receiver))
  let k ← toKey raw
  if let some i ← Elements.token k then return (k, ← Elements.read (← requireObject base) i)
  return (k, ← readKey base k)

private def writeRef (base raw v : Val) : Eval Unit := do
  if base.nullish then fault .typeError
  if let some (parent, receiver) ← Classes.superParts base then
    let p ← requireObject parent
    return ← assignKey p (← toKey raw) v (some receiver)
  let k ← toKey raw
  if let some i ← Elements.token k then return ← Elements.write (← requireObject base) i v
  assignKey (← toObject base) k v (some base)

private def updateRef (increment prefixForm : Bool) : Eval Unit := do
  let raw ← pop
  let base ← pop
  let (key, current) ← readRef base raw
  let old ← toNumeric current
  let v := Val.prim (← checked (unary (if increment then .inc else .dec) old))
  writeRef base key.value v
  push (if prefixForm then v else .prim old)

private def callArgs (constructing : Bool) (count : Option Nat) (evalRef := false) : Eval Unit := do
  let args ← match count with
    | some n => popArgs n
    | none => do listLike (← pop)
  if constructing then push (← construct (← pop) args)
  else
    let receiver ← pop
    let callee ← pop
    -- A bind inside (&&) would fetch the intrinsic even for ordinary calls.
    if evalRef then
      if callee == .obj (← getIntrinsic "eval") then
        return ← push (← Evaluation.perform (arg args) true)
    push (← call callee receiver args)

-- Ordinary calls must reduce even when the realm's intrinsic table is opaque.
example (c : Context) (fn receiver : Val) :
    callArgs false (some 0) false { c with frame.stack := [receiver, fn] } =
      (do push (← call fn receiver [])) { c with frame.stack := [] } := rfl

private def copyScope (names : List String) : Eval Unit := do
  let (cells, scope) ← checked ((← world).cells.copyMany (← frame).scope names)
  modify fun c => { c with frame.scope := scope, world.cells := cells }

private def objectRest (copyData : CopyData) (count : Nat) : Eval Unit := do
  let except ← (← popArgs count).mapM toKey
  let source ← pop
  let target ← make
  copyData target source except
  push (.obj target)

private def templateObject (parts : List (Option Units × Units)) : Eval Val := do
  let f ← frame
  let site := (f.index, f.pc)
  if let some id := (← world).templates.lookup site then return .obj id
  let raw ← arrayOf (parts.map fun p => .string p.2)
  let cooked ← arrayOf (parts.map fun p => p.1.elim .undefined Val.string)
  ensure (← editStore (·.freeze raw))
  defineValue cooked "raw" (.obj raw) false false
  ensure (← editStore (·.freeze cooked))
  editWorld fun w => { w with templates := (site, cooked) :: w.templates }
  return .obj cooked

def execute (copyData : CopyData) (ins : Instr) : Eval Unit := do
  match ins with
  | .lit v => push (.prim v)
  | .regexp source flags => push (← RegexObjects.literal source flags)
  | .template parts => push (← templateObject parts)
  | .importMeta file => push (← Modules.meta file)
  | .dynamicImport file =>
    let opts ← pop
    push (← Modules.dynamicImport file (← pop) opts)
  | .jsonModule file => push (← Modules.jsonValue file)
  | .dup n => push (← peek n)
  | .swap =>
    let x ← pop
    let y ← pop
    push x
    push y
  | .pop => discard pop
  | .read name => push (← readName name)
  | .typeName name => push (← unaryValue .typeOf (← readName name true))
  | .globals lexical functions variables => Environments.globals lexical functions variables
  | .scriptScope =>
    let scope := (← frame).scope
    editWorld fun w => { w with moduleScope := scope }
  | .saveVars => editFrame fun f => { f with varScope := some f.scope }
  | .publishBlock name => Environments.publishBlock name
  | .evalScope names barriers => Evaluation.startScope names barriers
  | .simpleCatch name => Evaluation.simpleCatch name
  | .evalVars functions variables legacy => Evaluation.declarations functions variables legacy
  | .evalWrite name => Evaluation.write name (← pop)
  | .evalEnd => abrupt (.returned (← frame).completion)
  | .openWith => reserve "*with*" false (some (.obj (← toObject (← pop))))
  | .methodName name =>
    let base ← Environments.resolve name
    push (← Environments.load base name)
    push (← Environments.receiver base)
  | .eraseName name => push (.bool (← Environments.erase name))
  | .resolveName name => push (← Environments.resolve name)
  | .loadName name => push (← Environments.load (← peek) name)
  | .storeName name =>
    let value ← pop
    Environments.store (← pop) name value
    push value
  | .stepName name inc pre =>
    let base ← Environments.resolve name
    let old ← toNumeric (← Environments.load base name)
    let v := Val.prim (← checked (unary (if inc then .inc else .dec) old))
    Environments.store base name v
    push (if pre then v else .prim old)
  | .reserve name writable => reserve name writable
  | .init name => writeName name (← pop) true
  | .write name => writeName name (← pop)
  | .param i => push (arg (← frame).args i)
  | .rest i => push (.obj (← arrayOf ((← frame).args.drop i)))
  | .actuals => push (← argumentsObject (← frame).args)
  | .mapped names =>
    let f ← frame
    push (← Arguments.mapped (← readName "*callee*") names f.args f.scope)
  | .closure i => push (.obj (← closure i))
  | .inferName =>
    let k ← toKey (← peek 1)
    defineValue (← requireCallable (← peek)) "name" (.string (← staticName k))
  | .privateName name => Classes.privateName name
  | .classStart i dynamicName =>
    let parent ← if (← functionAt i).form == .derivedClass then some <$> pop else pure none
    let name ← if dynamicName then do some <$> toKey (← peek) else pure none
    push (.obj (← Classes.beginClass i parent name))
  | .classMethod mode isStatic =>
    let fn ← requireCallable (← pop)
    let k ← toKey (← pop)
    Classes.method (← requireObject (← peek)) k fn mode isStatic
  | .classField isStatic =>
    let init ← pop
    let k ← toKey (← pop)
    Classes.field (← requireObject (← peek)) k init isStatic
  | .classBlock =>
    let fn ← requireCallable (← pop)
    Classes.staticBlock (← requireObject (← peek)) fn
  | .classFinish => Classes.finish (← requireObject (← peek))
  | .superRef =>
    let raw ← pop
    push (← Classes.superReference (← pop))
    push raw
  | .superCtor => push (← Classes.superConstructor)
  | .superCall n =>
    let args ← popArgs n
    push (← Classes.superCall (← pop) args)
  | .superApply =>
    let args ← listLike (← pop)
    push (← Classes.superCall (← pop) args)
  | .superDefault => push (← Classes.superCall (← Classes.superConstructor) (← frame).args)
  | .startGenerator => Generators.start
  | .startAsyncGenerator => AsyncGenerators.start
  | .asyncYield => AsyncGenerators.yieldValue (← pop)
  | .asyncDelegate =>
    let it ← match (← frame).delegate with
      | some it => pure it
      | none => do AsyncIterators.get (← pop)
    AsyncGenerators.delegate it
  | .asyncDelegated => push (← AsyncGenerators.delegated)
  | .awaitValue => AsyncTasks.suspend (← pop)
  | .yieldValue => Generators.yieldValue (← pop)
  | .resumeYield => push (← Generators.receive)
  | .delegateYield =>
    let it ← match (← frame).delegate with
      | some it => pure it
      | none => do iterator (← pop)
    push (← Generators.delegateYield it)
  | .unary op => push (← unaryValue op (← pop))
  | .binary op =>
    let y ← pop
    push (← binaryValue op (← pop) y)
  | .logicalNot => push (.bool (!(← pop).truthy))
  | .typeOf => push (← unaryValue .typeOf (← pop))
  | .inOp =>
    let id ← requireObject (← pop)
    let k ← toKey (← pop)
    if let some i ← Elements.token k then push (.bool (← Elements.lookup id i).isSome)
    else push (.bool (← hasKey id k))
  | .instanceOf =>
    let ctor ← pop
    push (.bool (← instanceOf (← pop) ctor))
  | .text => push (.string (← toUnits (← pop)))
  | .key => push (← toKey (← pop)).value
  | .object => push (.obj (← make))
  | .array => push (.obj (← newArray))
  | .append => appendItem (some (← pop))
  | .hole => appendItem none
  | .spread => spread
  | .copyData =>
    let source ← pop
    copyData (← requireObject (← peek)) source []
  | .requireBase => if (← peek).nullish then fault .typeError
  | .objectRest n => objectRest copyData n
  | .iterate => handler (.iterator (some (← iterator (← pop))))
  | .asyncIterate pc => handler (.asyncIterator (← AsyncIterators.get (← pop)) pc false)
  | .asyncNext =>
    let .asyncIterator it pc false ← unhandle | block "missing async iterator"
    handler (.asyncIterator it pc true)
    AsyncTasks.suspend (← call it.next (.obj it.id))
  | .asyncDone done =>
    let .asyncIterator it pc true ← unhandle | block "missing awaited step"
    let id ← requireObject (← Generators.receive)
    if (← getName id "done").truthy then return ← jump done
    let value ← getName id "value"
    handler (.asyncIterator it pc false)
    push value
  | .asyncClose =>
    let .restore reason _ :: _ := (← frame).handlers | block "missing async completion"
    AsyncIterators.close (← pop) reason
  | .asyncClosed =>
    let .restore reason _ ← unhandle | block "missing async completion"
    let sent := (← frame).sent
    editFrame fun f => { f with sent := {} }
    AsyncIterators.closed sent reason
  | .enumerate =>
    let source ← pop
    let target ← if source.nullish then pure none else some <$> toObject source
    handler (.enumerate { target })
  | .next done => advance (some done)
  | .take => advance none
  | .elision => advance none true
  | .collect => collect
  | .define mode enumerable => defineElement mode enumerable
  | .get =>
    let k ← pop
    push (← readRef (← pop) k).2
  | .getKeep =>
    let raw ← pop
    let (key, v) ← readRef (← peek) raw
    push key.value
    push v
  | .put =>
    let v ← pop
    let k ← pop
    writeRef (← pop) k v
    push v
  | .erase =>
    let raw ← pop
    let base ← pop
    if (← Classes.superParts base).isSome then fault .referenceError
    push (.bool (← eraseKey (← toObject base) (← toKey raw)))
  | .update inc pre => updateRef inc pre
  | .call n => callArgs false (some n)
  | .apply => callArgs false none
  | .callEval count => callArgs false count true
  | .construct n => callArgs true (some n)
  | .constructArray => callArgs true none
  | .jump pc => jump pc
  | .branch cond pc => if cond.check (← pop) then jump pc
  | .keep n =>
    let v ← pop
    discard (popArgs n)
    push v
  | .enter => handler (.scope (← frame).scope)
  | .copy names => copyScope names
  | .leave => leave
  | .catchAt pc => handler (.catchAt pc (← frame).scope (← frame).stack)
  | .finallyAt pc => handler (.finallyAt pc (← frame).scope (← frame).stack)
  | .escape pc count => abrupt (.jump pc count)
  | .resume =>
    let .restore reason completion ← unhandle | block "no pending completion"
    editFrame fun f => { f with completion }
    abrupt reason
  | .ret => abrupt (.returned (← pop))
  | .raise => abrupt (.thrown (← pop))
  | .expressionResult =>
    let value ← pop
    editFrame fun f => { f with completion := value }
  | .resetResult => editFrame fun f => { f with completion := .undefined }
  | .moduleEnd =>
    let scope := (← frame).scope
    editWorld fun w => { w with moduleScope := scope }
    abrupt (.returned (← frame).completion)

def fetch (copyData : CopyData) : Eval Reply := do
  let f ← frame
  let fn ← functionAt f.index
  let some ins := fn.body[f.pc]? | block "instruction index out of range"
  jump (f.pc + 1)
  execute copyData ins
  return .value .undefined

end Instructions
end Leaner.Source.Heap
