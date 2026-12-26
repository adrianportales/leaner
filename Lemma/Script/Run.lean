import Lemma.Script.Eval
import Lemma.Script.Arrays
import Lemma.Source.Operators

namespace Lemma.Script.Functions
open Source

-- A top-level function sees the script's live bindings, never the caller's
-- parameters or block locals. Save only the locals when suspending a call.
structure Scope where
  locals : Bindings
  globals : Bindings
  strict : Bool
  nextId : Nat
  heap : ClassHeap

def declarations (body : List Stmt) : List (String × Bool) :=
  body.flatMap fun
    | .declare _ target writable _ => (names target).map (·, writable)
    | _ => []

-- Env.read reports ReferenceError for both missing names and uninitialized
-- cells. Only a genuinely absent name can resolve to a declared function.
private def bound (name : String) : Bindings → Bool
  | .empty => false
  | .bind key _ _ rest => key == name || bound name rest
  | .scope rest | .vector _ _ rest => bound name rest

def Scope.lookup (env : Scope) (name : String) : Option (Except Fault Datum) :=
  if bound name env.locals then
    match env.locals.read name with
    | .ok (.cell index) => some (env.heap.readCell index)
    | .ok (.selfBinding id) => some (.ok (.ctor id))
    | result => some result
  else if bound name env.globals then some (env.globals.read name)
  else if name == "undefined" then some (.ok (.primitive .undefined))
  else none

private def Scope.store (env : Scope) (name : String) (v : Datum) (initializing : Bool) :
    Except Fault Scope := do
  if bound name env.locals then
    if let .ok (.cell index) := env.locals.read name then
      return { env with heap := ← env.heap.writeCell index v initializing }
    -- Only a named function expression's own name ignores sloppy writes.
    if !env.strict && !initializing && (env.locals.read name matches .ok (.selfBinding _)) then return env
    return { env with locals := ← env.locals.update name v initializing }
  if !initializing && name == "undefined" && !bound name env.globals then
    if env.strict then throw .typeError
    return env
  return { env with globals := ← env.globals.update name v initializing }

def errorConstructor : String → Option Fault
  | "Error" => some .genericError
  | "EvalError" => some .evalError
  | "TypeError" => some .typeError
  | "ReferenceError" => some .referenceError
  | "RangeError" => some .rangeError
  | "SyntaxError" => some .syntaxError
  | "URIError" => some .uriError
  | _ => none

def resolveCtor (env : Scope) (ds : List Decl) (name : String) : Option Constructor :=
  match env.lookup name with
  | some (.ok (.ctor id)) => some id
  | some _ => none
  | none =>
    if ds.any (·.name == name) then some (.declared name)
    else if name == "Array" then some .array
    else (errorConstructor name).map Constructor.native

inductive Abrupt where
  | raised (v : Datum)
  | returned (v : Datum)

inductive Callback where
  | method (fn : Datum)
  | anonymous (body : List Stmt) (ownStrict : Bool)
  | nonCallable

inductive Access where
  | delete
  | read (fromSuper : Bool)
  | call (args : Term) (fromSuper : Bool)
  | assign (op : AssignOp) (rhs : Term) (fromSuper : Bool)

abbrev ParsedMember := Member Stmt (Key Term)

inductive Kont where
  | defineBatch (span : Span) (batch : ObjectApi.Batch)
  | descriptorInput (span : Span) (batch : ObjectApi.Batch) (key : PropKey)
  | descriptor (span : Span) (batch : ObjectApi.Batch) (key : PropKey) (input : Datum)
      (desc : Heap.Descriptor) (fields : List String)
  | descriptorField (span : Span) (batch : ObjectApi.Batch) (key : PropKey) (input : Datum)
      (desc : Heap.Descriptor) (field : String) (fields : List String)
  | sequenceItem (span : Span) (source : Datum) (index : Nat) (fixedSize : Option Nat) (rev : List Datum)
  | arrayLength (span : Span) (method : String) (receiver : Datum) (args : List Datum)
  | arrayConstructor (span : Span) (plan : Arrays.Plan)
  | species (span : Span) (plan : Arrays.Plan)
  | speciesResult (span : Span) (plan : Arrays.Plan)
  | flattenValue (span : Span) (plan : Arrays.Plan) (depth : Nat)
  | visitItem (span : Span) (plan : Arrays.Plan) (index : Nat)
  | visitResult (span : Span) (plan : Arrays.Plan) (index : Nat) (item : Datum)
  | arrayOfTarget (span : Span) (items : List Datum)
  | arraySteps (span : Span) (plan : Arrays.Plan)
  | arrayRead (span : Span) (plan : Arrays.Plan)
  | classKey (span : Span) (info : ClassInfo) (item : ParsedMember) (pending : List ParsedMember)
  | endKeys (strict : Bool)
  | newExpr (span : Span) (args : Term)
  | access (span : Span) (key : Key Term) (action : Access)
  | computedKey (span : Span) (receiver : Datum) (action : Access)
  | privateIn (span : Span) (key : String)
  | writePrivate (receiver : Datum) (owner : Constructor) (key : String)
  | initPrivate (receiver : Datum) (owner : Constructor) (key : String) (next : List Stmt)
  | hostArgs (name : String) (pending : List Term) (rev : List Datum) (next : List Stmt)
  | neg
  | choose (yes no : List Stmt)
  | print (span : Span) (next : List Stmt)
  | discard (next : List Stmt)
  | unpack (actions : Pattern) (initializing : Bool) (parents : List Datum)
  | beginBody (body : List Stmt)
  | beginCatch (body : List Stmt)
  | collect (kind : LiteralKind) (key : String) (tail : List (String × Term)) (rev : List (String × Datum))
  | compoundField (span : Span) (op : AssignOp) (rhs : Term) (write : Kont)
  | callValue (span : Span) (receiver : Datum) (args : Term)
  | invokeValue (span : Span) (fn receiver : Datum)
  | explicitCall (span : Span) (fn : Datum) (apply : Bool)
  | bindMethod (fn : Datum)
  | copyRest (span : Span) (source : Datum) (key : PropKey) (keys : List PropKey)
      (rev : List (PropKey × Datum))
  | writeField (span : Span) (receiver : Datum) (key : PropKey) (home : Option (Constructor × Bool))
  | write (name : String)
  | leave (next : List Stmt)
  | right (span : Span) (op : Op) (rhs : Term)
  | apply (span : Span) (op : BinOp) (lhs : Datum)
  | constructValue (span : Span) (fn : Datum)
  | resume (caller : Bindings) (strict : Bool)
  | raise
  | returning
  | handler (target : Pattern) (body : List Stmt)
  | finalize (body : List Stmt) (next : List Stmt)
  | pending (reason : Abrupt)
  | construct (span : Span) (id target : Constructor)
  | bindThis (span : Span) (home : Constructor)
  | supply (value : Datum)
  | callMethod (owner : Constructor) (receiver : Datum) (isStatic : Bool) (param : Pattern) (body : List Stmt)
  | setField (address : Address) (key : PropKey) (next : List Stmt)
  | finishCtor (derived : Bool)
  | literalKey (span : Span) (id : Nat) (expr : Term) (tail : List (String × Term))
  | literalProperty (id : Nat) (key : PropKey) (access : Option Bool) (tail : List (String × Term))
  | inTarget (span : Span) (rhs : Term)
  | inKey (span : Span) (key : Datum)
  | testCtor (rhs : Term)
  | checkInstance (lhs : Datum)
  | hostCallback (expected : Constructor) (message : Option Term) (next : List Stmt)
  | hostStart (expected : Constructor) (callback : Callback) (next : List Stmt)
  | hostGuard (expected : Constructor) (strict : Bool) (next : List Stmt)

inductive Control where
  | hostCall (name : String) (args : List Datum) (next : List Stmt) (env : Scope) (stack : List Kont)
  | ready (body : List Stmt) (env : Scope) (stack : List Kont)
  | eval (term : Term) (env : Scope) (stack : List Kont)
  | value (v : Datum) (env : Scope) (stack : List Kont)
  | done
  | abrupt (reason : Abrupt) (env : Scope) (stack : List Kont)
  | rejected (diagnostic : Diagnostic)

-- Implicit faults and explicit throws enter the same unwinder.
def raiseFault (env : Scope) (k : List Kont) (fault : Fault) : Control :=
  .abrupt (.raised (.constructed (.native fault) env.nextId [])) { env with nextId := env.nextId + 1 } k

private def enterBlock (body : List Stmt) (env : Scope) (k : List Kont) (next : List Stmt := []) : Control :=
  .ready body { env with locals := env.locals.enter (declarations body) } (.leave next :: k)

-- Each step discards one suspended operation. A return skips handlers,
-- but still runs finalizers. An abrupt finalizer replaces its pending reason.
private def unwind (reason : Abrupt) (env : Scope) (frame : Kont) (rest : List Kont) : Control :=
  match frame with
  | .endKeys strict => .abrupt reason { env with locals := env.locals.leave, strict } rest
  | .leave _ => .abrupt reason { env with locals := env.locals.leave } rest
  | .resume caller strict =>
    let outer := { env with locals := caller, strict }
    match reason with
    | .raised _ => .abrupt reason outer rest
    | .returned v => .value v outer rest
  | .finishCtor derived =>
    match reason with
    | .returned v => .value v env (.finishCtor derived :: rest)
    | .raised _ => .abrupt reason env rest
  | .handler target body =>
    match reason with
    | .returned _ => .abrupt reason env rest
    | .raised v =>
      let locals := env.locals.enter ((names target).map (·, true))
      -- Initialize the parameter before entering the catch body. Failures
      -- during destructuring bypass this handler and still run finally.
      .value v { env with locals } (.unpack target true [] :: .beginCatch body :: .leave [] :: rest)
  | .finalize body _ => enterBlock body env (.pending reason :: rest)
  | _ => .abrupt reason env rest

private def invoke (d : Decl) (arg : Datum) (env : Scope) (rest : List Kont)
    (receiver : Option Datum := none) (constructing : Bool := false) : Control :=
  let resumeStack := Kont.resume env.locals env.strict :: rest
  let (outer, cont) := match receiver with
    | none => (Env.empty, resumeStack)
    | some obj => (Env.bind "this" true (some obj) .empty,
        if constructing then Kont.finishCtor false :: resumeStack else resumeStack)
  let locals := outer.enter ((names d.param).map (·, true))
  let stack := Kont.unpack d.param true [] :: .beginBody d.body :: cont
  .value arg { env with locals, strict := d.strict } stack

private def methodLocals (info : ClassInfo) (receiver : Option Datum) (isStatic := false) : Bindings :=
  let outer := match info.binding with
    | some name =>
      let self := if info.id matches .closure .. then Datum.selfBinding info.id else .ctor info.id
      Env.bind name false (some self) info.captured
    | none => info.captured
  let outer := Env.bind "@static" false (some (.primitive (.bool isStatic))) outer
  .bind "this" false receiver (.bind "@home" false (some (.ctor info.id)) outer)

-- The derived constructor's receiver is an uninitialized binding. Reach it
-- through parameter and block frames without changing ordinary lexical init.
private def initializeThis (v : Datum) : Bindings → Except Fault Bindings
  | .bind "this" _ none rest => .ok (.bind "this" false (some v) rest)
  | .bind "this" _ (some _) _ | .empty => .error .referenceError
  | .bind key w cell rest => (initializeThis v rest).map (.bind key w cell)
  | .vector key vals rest => (initializeThis v rest).map (.vector key vals)
  | .scope rest => (initializeThis v rest).map .scope

-- Initializers run with the home class's lexical scope, never in the
-- constructor parameter scope. Resume the suspended computation afterwards.
private def initializeFields (info : ClassInfo) (receiver : Datum) (isStatic : Bool)
    (env : Scope) (rest : List Kont) (result : Datum) : Control :=
  -- Private methods and accessors are available even to the first field.
  match env.heap.installBrand info receiver isStatic with
  | .error err => raiseFault env rest err
  | .ok heap =>
    let env := { env with heap }
    let body := info.initializers isStatic
    if body.isEmpty then .value result env rest
    else
      let locals := methodLocals info (some receiver) isStatic
      .ready body { env with locals, strict := true }
        (.resume env.locals env.strict :: .supply result :: rest)

private def memberName : ParsedMember → Option (Key Term)
  | .field _ key _ | .method _ key .. | .accessor _ _ key .. => some key
  | _ => none

private def resolveMember (item : ParsedMember) (key : PropKey) : Member Stmt PropKey :=
  match item with
  | .constructor param body => .constructor param body
  | .privateFn s name access param body => .privateFn s name access param body
  | .privateField s name init => .privateField s name (inferName ("#" ++ name) init)
  | .field s _ init => .field s key (inferName key.display init)
  | .method s _ param body => .method s key param body
  | .accessor s w _ param body => .accessor s w key param body
  | .staticBlock span body => .staticBlock span body

-- Compute keys once, in source order, before running any static initializers.
-- A pending key can suspend to call arbitrary supported script code.
private def classKeys (info : ClassInfo) (pending : List ParsedMember)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let mut rev := info.members
  let mut tail := pending
  for item in pending do
    tail := tail.drop 1
    match memberName item with
    | some (.computed expr) =>
      return .eval expr env (.classKey expr.span { info with members := rev } item tail :: k)
    | some (.named key) => rev := resolveMember item key :: rev
    | _ => rev := resolveMember item "" :: rev
  let info := { info with members := rev.reverse, captured := env.locals.leave }
  let heap := env.heap.installClass info
  return initializeFields info (.ctor info.id) true { env with heap } k (.ctor info.id)

private def defineClass (ds : List Decl) (span : Span) (index : Nat) (inferred : String)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let some spec := env.heap.templates[index]? | return .rejected ⟨.unsupported, span, "class template"⟩
  let mut ancestors := []
  if let some parent := spec.base then
    if spec.name == some parent then return raiseFault env k .referenceError
    match env.lookup parent, resolveCtor env ds parent with
    | some (.error err), _ => return raiseFault env k err
    | some (.ok _), none => return raiseFault env k .typeError
    | _, some id => ancestors := env.heap.chain id
    | _, none => return .rejected ⟨.unsupported, span, "unknown superclass"⟩
  let id := Constructor.classId env.nextId (spec.name.getD inferred) (ancestors.head?.bind Constructor.nativeBase)
  let info : ClassInfo := ⟨id, ancestors, [], spec.name, .empty, true⟩
  let (outer, heap) := env.heap.capture env.locals
  let locals := outer.enter (spec.name.toList.map (·, false))
  let inner := { env with locals, heap, strict := true, nextId := env.nextId + 1 }
  return classKeys info spec.members inner (.endKeys env.strict :: k)

private def classConstructor (span : Span) (info : ClassInfo) (target : Constructor)
    (args : Datum) (env : Scope) (rest : List Kont) : Control :=
  let derived := !info.ancestors.isEmpty
  let receiver := Datum.constructed target env.nextId []
  let outer := methodLocals info (if derived then none else some receiver)
  let (param, body) := match info.constructor? with
    | some ctor => ctor
    | none =>
      let forward := Stmt.discard span (.superCall span (.ref span "@args"))
      ([], if derived then [forward] else [])
  let outer := Env.bind "@target" false (some (.ctor target)) (.bind "@args" false (some args) outer)
  let locals := outer.enter ((names param).map (·, true))
  let stack := Kont.unpack param true [] :: .beginBody body :: .finishCtor derived ::
    .resume env.locals env.strict :: rest
  let inner := { env with locals, strict := info.strict }
  if derived then .value args inner stack
  else initializeFields info receiver false { inner with nextId := env.nextId + 1 } stack args

-- Keep the original new target across every super call. Only the base
-- allocates an object. A superclass may return a replacement object.
private def construct (ds : List Decl) (span : Span) (id target : Constructor) (args : Datum)
    (env : Scope) (rest : List Kont) : Control := Id.run do
  let .values values := args | return .rejected ⟨.unsupported, span, "constructor arguments"⟩
  if let some info := env.heap.find id then
    return classConstructor span info target args env rest
  let arg := values.head?.getD (.primitive .undefined)
  let serial := env.nextId
  let env := { env with nextId := serial + 1 }
  match id with
  | .array =>
    let mut heap := env.heap
    if let [.primitive (.number n)] := values then
      let .ok size := Heap.arrayLength n | return raiseFault env rest .rangeError
      heap := heap.newArray serial size
    else heap := heap.arrayLiteral serial (values.map some)
    let value := if target == .array then Datum.object serial else .constructed target serial []
    return .value value { env with heap } rest
  | .declared name =>
    match ds.find? (·.name == name) with
    | none => return .rejected ⟨.unsupported, span, "unknown constructor"⟩
    | some d => return invoke d arg env rest (some (.constructed target serial [])) true
  | .native _ =>
    if values.length > 1 then return .rejected ⟨.unsupported, span, "error options"⟩
    match arg with
    | .primitive msg =>
      let units := if msg == .undefined then [] else msg.text
      return .value (.constructed target serial [("message", .primitive (.string units))]) env rest
    | _ => return .rejected ⟨.unsupported, span, "aggregate error message"⟩
  | .test262 =>
    let msg := if arg.truthy then arg else .primitive (.string [])
    return .value (.constructed target serial [("message", msg)]) env rest
  | .closure .. | .classId .. => return .rejected ⟨.unsupported, span, "missing class definition"⟩

private def superCall (span : Span) (args : Term) (env : Scope) (k : List Kont) : Control := Id.run do
  let .ok (.ctor home) := env.locals.read "@home" | return .rejected ⟨.unsupported, span, "super context"⟩
  let .ok (.ctor target) := env.locals.read "@target" | return .rejected ⟨.unsupported, span, "super context"⟩
  let some base := (env.heap.find home).bind (·.ancestors.head?)
    | return .rejected ⟨.unsupported, span, "missing superclass"⟩
  return .eval args env (.construct span base target :: .bindThis span home :: k)

-- The receiver and lookup origin are fixed before running argument or RHS
-- expressions. Only a super reference starts at the home class's parent.
private def readMember (span : Span) (receiver : Datum) (key : String) (isPrivate : Bool)
    (member : ClassHeap.Lookup) (env : Scope) (k : List Kont) : Control :=
  match member with
  | .value result => .value result env k
  | .descriptor none => .value (.primitive .undefined) env k
  | .descriptor (some fn) =>
    .value (.values []) env (.invokeValue span fn receiver :: k)
  | .method owner param body =>
    match k with
    | .callValue _ _ args :: rest => .eval args env (.callMethod owner receiver (receiver matches .ctor _) param body :: rest)
    | _ => .value (.methodRef owner key (receiver matches .ctor _) isPrivate none) env k
  | .accessor _ none =>
    if isPrivate then raiseFault env k .typeError else .value (.primitive .undefined) env k
  | .accessor owner (some (params, body)) =>
    .value (.values []) env (.callMethod owner receiver (receiver matches .ctor _) params body :: k)
  | .unsupported => .rejected ⟨.unsupported, span, "unsupported property lookup"⟩

private def refused (v : Datum) (env : Scope) (k : List Kont) (mustSucceed : Bool) : Control :=
  if env.strict || mustSucceed then raiseFault env k .typeError else .value v env k

-- OrdinarySet calls an inherited setter with the original receiver.
-- A writable data property updates the receiver's own descriptor instead.
private def writeField (span : Span) (receiver : Datum) (key : PropKey)
    (home : Option (Constructor × Bool)) (v : Datum)
    (env : Scope) (k : List Kont) (mustSucceed : Bool := false) : Control := Id.run do
  match env.heap.findProperty receiver key home with
  | some (.accessor _ (some id) ..) =>
    let some fn := env.heap.refs[id]? | return .rejected ⟨.unsupported, span, "setter reference"⟩
    return .value (.values [v]) env (.invokeValue span fn receiver :: .supply v :: k)
  | some (.accessor ..) | some (.data _ false ..) => return refused v env k mustSucceed
  | _ => pure ()
  if receiver.nullish then return raiseFault env k .typeError
  let some a := receiver.address | return .rejected ⟨.unsupported, span, "unsupported field target"⟩
  let (value, heap) := env.heap.encode v
  let desc : Heap.Descriptor ← match (heap.objectAt a).getOwn key.heapKey with
    | some (.data _ true ..) => pure { value := some value }
    | some _ => return refused v env k mustSucceed
    | none => pure (Heap.Descriptor.data value)
  match heap.defineChecked a key desc with
  | .error (some fault) => return raiseFault env k fault
  | .error none => return .rejected ⟨.unsupported, span, "array length conversion"⟩
  | .ok (heap, false) => return refused v { env with heap } k mustSucceed
  | .ok (heap, true) => return .value v { env with heap } k

private def writePrivate (receiver : Datum) (owner : Constructor) (key : String) (v : Datum)
    (env : Scope) (k : List Kont) : Control :=
  match env.heap.privateLookup receiver owner key true with
  | some (.accessor _ (some (params, body))) =>
    .value (.values [v]) env (.callMethod owner receiver (receiver matches .ctor _) params body :: .supply v :: k)
  | some (.value _) =>
    match env.heap.storeSlot receiver owner key v false with
    | .ok heap => .value v { env with heap } k
    | .error err => raiseFault env k err
  | _ => raiseFault env k .typeError

private def compound (span : Span) (old : Datum) (op : AssignOp) (rhs : Term)
    (env : Scope) (write : Kont) (k : List Kont) : Control :=
  match op with
  | .binary fn => .eval rhs env (.apply span fn old :: write :: k)
  | _ =>
    let skip := match op with
      | .logicalAnd => !old.truthy
      | .logicalOr => old.truthy
      | .nullish => !old.nullish
      | _ => false
    if skip then .value old env k else .eval rhs env (write :: k)

private def memberAccess (span : Span) (receiver : Datum) (key : PropKey) (isPrivate : Bool)
    (action : Access) (env : Scope) (k : List Kont) : Control := Id.run do
  let fromSuper := match action with
    | .delete => false
    | .read s | .call _ s | .assign _ _ s => s
  let mut home := none
  if fromSuper then
    let .ok (.ctor id) := env.locals.read "@home"
      | return .rejected ⟨.unsupported, span, "super context"⟩
    let stat := env.locals.read "@static" matches .ok (.primitive (.bool true))
    home := some (id, stat)
  let mut owner := none
  if isPrivate then
    owner := env.heap.privateOwner key.display env.locals
    if owner.isNone then return .rejected ⟨.unsupported, span, "private member context"⟩
  if let .builtin "Symbol" := receiver then
    if key == .name "species" && (action matches .read _) then return .value .species env k
    return .rejected ⟨.unsupported, span, "unsupported Symbol operation"⟩
  if let .builtin "" := receiver then
    let key := key.display
    if !(ObjectApi.methods.contains key) then return .rejected ⟨.unsupported, span, "Object method"⟩
    match action with
    | .read _ => return .value (.builtin key) env k
    | .call args _ => return .eval args env (.invokeValue span (.builtin key) receiver :: k)
    | _ => return .rejected ⟨.unsupported, span, "Object intrinsic mutation"⟩
  if !isPrivate && !fromSuper && (receiver matches .methodRef .. | .boundFn .. | .ctor _ | .builtin _) &&
      (env.heap.findProperty receiver key).isNone then
    let key := key.display
    if let .call args _ := action then
      if key == "bind" then return .eval args env (.bindMethod receiver :: k)
      if key == "call" || key == "apply" then
        return .eval args env (.explicitCall span receiver (key == "apply") :: k)
  let mut rest := k
  match action with
  | .delete =>
    if receiver.nullish then return raiseFault env k .typeError
    let some a := receiver.address | return .rejected ⟨.unsupported, span, "delete target"⟩
    let (obj, ok) := (env.heap.objectAt a).delete key.heapKey
    if !ok && env.strict then return raiseFault env k .typeError
    return .value (.primitive (.bool ok)) { env with heap := env.heap.putObject a obj } k
  | .read _ => pure ()
  | .call args _ => rest := .callValue span receiver args :: k
  | .assign op rhs _ =>
    if !isPrivate then
      if key == .name "__proto__" then
        return .rejected ⟨.unsupported, span, "constructor or prototype mutation"⟩
      if receiver.address.isNone && !receiver.nullish && !fromSuper then
        return .rejected ⟨.unsupported, span, "unsupported field target"⟩
    let write := match owner with
      | some id => Kont.writePrivate receiver id key.display
      | none => Kont.writeField span receiver key home
    -- Simple assignment checks the brand after RHS evaluation. Compound
    -- assignment must perform the read (including any getter) first.
    if op == .set then return .eval rhs env (write :: k)
    rest := .compoundField span op rhs write :: k
  if receiver.nullish && !fromSuper then return raiseFault env k .typeError
  if let some id := owner then
    let some member := env.heap.privateLookup receiver id key.display | return raiseFault env k .typeError
    return readMember span receiver key.display true member env rest
  return readMember span receiver key.display false (env.heap.lookup receiver key home) env rest

-- Nested f(x) = x + x can double a string on each call within the
-- step budget. Check every computed value before passing it to a caller.
def maxStringUnits := 16384

private def freshObject (fields : List (String × Datum)) (env : Scope) (k : List Kont) : Control :=
  let heap := env.heap.literal env.nextId fields
  .value (.object env.nextId) { env with heap, nextId := env.nextId + 1 } k

-- Collect rest properties in own-key order. Each Get can run an accessor
-- before the next selected property is read.
private def copyRest (span : Span) (source : Datum) (keys : List PropKey)
    (rev : List (PropKey × Datum)) (env : Scope) (k : List Kont) : Control := Id.run do
  let some a := source.address | return .rejected ⟨.unsupported, span, "rest source"⟩
  let mut tail := keys
  for key in keys do
    tail := tail.drop 1
    if ((env.heap.objectAt a).getOwn key.heapKey).any (·.enumerable) then
      return memberAccess span source key false (.read false) env (.copyRest span source key tail rev :: k)
  let mut heap := env.heap
  for (key, value) in rev.reverse do
    let some next := heap.createData (.object env.nextId) key value | return raiseFault env k .typeError
    heap := next
  return .value (.object env.nextId) { env with heap, nextId := env.nextId+1 } k

private def freshArray (items : List Datum) (env : Scope) (k : List Kont) : Control :=
  let heap := env.heap.arrayLiteral env.nextId (items.map some)
  .value (.object env.nextId) { env with heap, nextId := env.nextId + 1 } k

-- Rest follows a live array iterator. apply snapshots length before Get.
private def sequenceRead (span : Span) (source : Datum) (index : Nat) (fixedSize : Option Nat)
    (rev : List Datum) (env : Scope) (k : List Kont) : Control :=
  let len := fixedSize.getD ((env.heap.arrayLength source).getD 0)
  if index >= len then
    if fixedSize.isSome then .value (.values rev.reverse) env k
    else freshArray rev.reverse env k
  else memberAccess span source (toString index) false (.read false) env
    (.sequenceItem span source (index+1) fixedSize rev :: k)

private def beginDescriptor (span : Span) (batch : ObjectApi.Batch) (key : PropKey)
    (input : Datum) (env : Scope) (k : List Kont) : Control :=
  if input matches .primitive _ then raiseFault env k .typeError
  else if input.address.isNone then .rejected ⟨.unsupported, span, "descriptor source"⟩
  else .value input env (.descriptor span batch key input {} ObjectApi.descriptorKeys :: k)

private def defineProperties (span : Span) (batch : ObjectApi.Batch)
    (env : Scope) (k : List Kont) : Control := Id.run do
  if let key :: remaining := batch.remaining then
    let some a := batch.source.address | return .rejected ⟨.unsupported, span, "properties source"⟩
    let batch := { batch with remaining }
    if ((env.heap.objectAt a).getOwn key.heapKey).any (·.enumerable) then
      return memberAccess span batch.source key false (.read false) env (.descriptorInput span batch key :: k)
    return .value batch.source env (.defineBatch span batch :: k)
  let mut heap := env.heap
  for (key, desc) in batch.ready.reverse do
    match heap.defineChecked batch.address key desc with
    | .error none => return .rejected ⟨.unsupported, span, "array length conversion"⟩
    | .error (some fault) => return raiseFault { env with heap } k fault
    | .ok (next, false) => return raiseFault { env with heap := next } k .typeError
    | .ok (next, true) => heap := next
  return .value batch.target { env with heap } k

private def startDefinition (span : Span) (many : Bool) (args : List Datum)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let target := args[0]?.getD (.primitive .undefined)
  if target matches .primitive _ then return raiseFault env k .typeError
  let some address := target.address | return .rejected ⟨.unsupported, span, "descriptor target"⟩
  let source := args[1]?.getD (.primitive .undefined)
  if !many then
    let some key := propertyName source | return .rejected ⟨.unsupported, span, "descriptor key"⟩
    return beginDescriptor span { target, address } key (args[2]?.getD (.primitive .undefined)) env k
  if source.nullish then return raiseFault env k .typeError
  if let .primitive p := source then
    if let .string (_ :: _) := p then return raiseFault env k .typeError
    return .value target env k
  let some a := source.address | return .rejected ⟨.unsupported, span, "properties source"⟩
  let remaining := ownPropertyKeys (env.heap.objectAt a)
  return defineProperties span { target, address, source, remaining } env k

private def convertDescriptor (span : Span) (batch : ObjectApi.Batch) (key : PropKey)
    (input : Datum) (d : Heap.Descriptor) (fields : List String)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let mut tail := fields
  for field in fields do
    tail := tail.drop 1
    if (env.heap.findProperty input field).isSome then
      return memberAccess span input field false (.read false) env
        (.descriptorField span batch key input d field tail :: k)
  if !d.valid then return raiseFault env k .typeError
  return .value input env (.defineBatch span { batch with ready := (key, d) :: batch.ready } :: k)

private def arrayStep (span : Span) (p : Arrays.Plan) (env : Scope) (k : List Kont) : Control := Id.run do
  let op :: pending := p.pending
    | return .value ((p.stack.head?.join).getD p.result) env k
  let some a := p.source.address | return .rejected ⟨.unsupported, span, "array receiver"⟩
  let next := { p with pending }
  let resume := Kont.arraySteps span next :: k
  let remove := fun i plan =>
    let (obj, ok) := (env.heap.objectAt a).delete (.name (toString (i : Nat)))
    if ok then Control.value p.source { env with heap := env.heap.putObject a obj }
      (.arraySteps span plan :: k)
    else raiseFault env k .typeError
  match op with
  | .flatten source i limit depth =>
    if i >= limit then return .value source env resume
    let tail := { next with pending := .flatten source (i+1) limit depth :: pending }
    let key := toString i
    if (env.heap.findProperty source key).isNone then
      return .value source env (.arraySteps span tail :: k)
    return memberAccess span source key false (.read false) env (.flattenValue span tail depth :: k)
  | .append item =>
    -- concat obtains each array's current length only after the preceding
    -- part has finished. Earlier indexed getters can change later inputs.
    if let some size := env.heap.arrayLength item then
      if size > Arrays.scanLimit then return .rejected ⟨.unsupported, span, "concat scan length"⟩
      let steps := Arrays.copy 0 size p.selected ++ pending
      let next := { next with source := item, pending := steps, selected := p.selected + size }
      return .value item env (.arraySteps span next :: k)
    let some target := p.result.address | return .rejected ⟨.unsupported, span, "concat result"⟩
    let some heap := env.heap.createData target (toString p.selected) item | return raiseFault env k .typeError
    return .value item { env with heap } (.arraySteps span { next with selected := p.selected + 1 } :: k)
  | .finishConcat => return writeField span p.result "length" none (Arrays.number p.selected) env resume true
  | .visit i =>
    let key := toString i
    if (env.heap.findProperty p.source key).isNone then return .value p.source env resume
    return memberAccess span p.source key false (.read false) env (.visitItem span next i :: k)
  | .finishCopy len =>
    return writeField span p.result "length" none (Arrays.number len) env resume true
  | .read i includeHoles =>
    let key := toString i
    if !includeHoles && (env.heap.findProperty p.source key).isNone then
      return .value p.source env (.arraySteps span { next with stack := none :: p.stack } :: k)
    return memberAccess span p.source key false (.read false) env (.arrayRead span next :: k)
  | .remove i => return remove i next
  | .store i value => return writeField span p.source (toString i) none value env resume true
  | .resize len => return writeField span p.source "length" none (Arrays.number len) env resume true
  | .put i | .copyOut i =>
    let value :: stack := p.stack | return .rejected ⟨.unsupported, span, "array operation"⟩
    let next := { next with stack }
    let rest := Kont.arraySteps span next :: k
    if op matches .put _ then
      let some value := value | return remove i next
      return writeField span p.source (toString i) none value env rest true
    let some value := value | return .value p.source env rest
    let some result := p.result.address | return .rejected ⟨.unsupported, span, "array result"⟩
    let some heap := env.heap.createData result (toString i) value | return raiseFault env k .typeError
    return .value p.source { env with heap } rest

-- Keep suspended traversals on the machine stack. A self-referential
-- array cannot cause recursive calls on the native stack.
private def flattenValue (span : Span) (p : Arrays.Plan) (depth : Nat) (item : Datum)
    (env : Scope) (k : List Kont) : Control := Id.run do
  match depth, env.heap.arrayLength item with
  | n + 1, some len =>
    if len > Arrays.scanLimit then return .rejected ⟨.unsupported, span, "flatten scan length"⟩
    let pending := Arrays.Op.flatten item 0 len n :: p.pending
    return .value item env (.arraySteps span { p with pending } :: k)
  | _, _ =>
    match p.result.address.bind (fun a => env.heap.createData a (toString p.selected) item) with
    | none => return raiseFault env k .typeError
    | some heap =>
      return .value item { env with heap } (.arraySteps span { p with selected := p.selected+1 } :: k)

-- Bound calls prepend arguments, but construction ignores the bound receiver.
private def constructorTarget : Datum → List Datum → Option (Constructor × List Datum)
  | .ctor id, args => some (id, args)
  | .boundFn _ fn _ prefixArgs, args => constructorTarget fn (prefixArgs ++ args)
  | _, _ => none

-- Array.of.call(C, ...) constructs C with the item count. Define own data
-- properties before the final ordinary Set of length, which can run a setter.
private def populateArrayOf (span : Span) (target : Datum) (items : List Datum)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let some a := target.address | return .rejected ⟨.unsupported, span, "Array.of result"⟩
  let mut heap := env.heap
  for item in items, i in [:items.length] do
    let some next := heap.createData a (toString i) item | return raiseFault { env with heap } k .typeError
    heap := next
  return writeField span target "length" none (Arrays.number items.length) { env with heap } (.supply target :: k) true

private def arraySpecies (span : Span) (plan : Arrays.Plan) (env : Scope) (rest : List Kont) : Control :=
  if (env.heap.arrayLength plan.source).isNone then
    .value (.primitive .undefined) env (.species span plan :: rest)
  else memberAccess span plan.source "constructor" false (.read false) env (.arrayConstructor span plan :: rest)

private def arrayBuiltin (span : Span) (method : String) (receiver : Datum) (args : List Datum)
    (env : Scope) (rest : List Kont) : Control := Id.run do
  if method == "Array.isArray" then
    let first := args.head?.getD (.primitive .undefined)
    return .value (.primitive (.bool (env.heap.arrayLength first).isSome)) env rest
  if method == "Array.of" then
    if let some (id, values) := constructorTarget receiver [Arrays.number args.length] then
      return .value (.values values) env
        (.construct span id id :: .arrayOfTarget span args :: rest)
    if receiver matches .builtin "" then
      return .rejected ⟨.unsupported, span, "Array.of constructor"⟩
    return freshArray args env rest
  if method == "Array.speciesGetter" then return .value receiver env rest
  if receiver.nullish then return raiseFault env rest .typeError
  if receiver.address.isNone then return .rejected ⟨.unsupported, span, "array-like receiver"⟩
  if method == "Array.concat" then
    let pending := (receiver :: args).map Arrays.Op.append ++ [.finishConcat]
    return arraySpecies span { source := receiver, pending, outputLength := some 0 } env rest
  return memberAccess span receiver "length" false (.read false) env
    (.arrayLength span (method.drop 6) receiver args :: rest)

-- Length is read once. Validate the callback before reading constructor
-- or @@species, then carry the plan across any user-defined calls.
private def startArray (span : Span) (method : String) (receiver : Datum) (args : List Datum)
    (length : Datum) (env : Scope) (rest : List Kont) : Control := Id.run do
  let some len := Arrays.lengthOf length | return .rejected ⟨.unsupported, span, "array-like length"⟩
  if (method == "push" || method == "unshift") && len + args.length > 9007199254740991 then
    return raiseFault env rest .typeError
  let some plan := Arrays.plan method receiver len args
    | return .rejected ⟨.unsupported, span, "array operation or scan length"⟩
  if let some (_, fn, _) := plan.callback then
    unless fn matches .ctor _ | .methodRef .. | .boundFn .. | .builtin _ do
      return raiseFault env rest .typeError
  if plan.outputLength.isNone then return arrayStep span plan env rest
  return arraySpecies span plan env rest

private def selectSpecies (span : Span) (plan : Arrays.Plan) (ctor : Datum)
    (env : Scope) (rest : List Kont) : Control := Id.run do
  if ctor matches .primitive .undefined then return .value ctor env (.species span plan :: rest)
  if ctor matches .primitive _ | .species then return raiseFault env rest .typeError
  return memberAccess span ctor .species false (.read false) env (.species span plan :: rest)

private def createSpecies (span : Span) (plan : Arrays.Plan) (candidate : Datum)
    (env : Scope) (rest : List Kont) : Control := Id.run do
  let size := plan.outputLength.getD 0
  let ctor := if candidate.nullish then Datum.ctor .array else candidate
  if ctor matches .builtin "" then return .rejected ⟨.unsupported, span, "boxed species constructor"⟩
  let some (id, args) := constructorTarget ctor [Arrays.number size] | return raiseFault env rest .typeError
  return .value (.values args) env (.construct span id id :: .speciesResult span plan :: rest)

private def visitResult (span : Span) (p : Arrays.Plan) (i : Nat) (item value : Datum)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let some (method, _, _) := p.callback | return .rejected ⟨.unsupported, span, "missing callback"⟩
  if method == "flatMap" then return flattenValue span p 1 value env k
  if method == "forEach" || (method == "filter" && !value.truthy) then
    return arrayStep span p env k
  let some a := p.result.address | return .rejected ⟨.unsupported, span, "species result"⟩
  let (index, data) := if method == "map" then (i, value) else (p.selected, item)
  let some heap := env.heap.createData a (toString index) data | return raiseFault env k .typeError
  return arrayStep span { p with selected := p.selected + 1 } { env with heap } k

-- Each selection keeps its source until pop. A default runs in the current
-- environment, after earlier bindings and before later initializations.
private def unpack (ds : List Decl) (v : Datum) (env : Scope) (rest : List Kont) (initializing : Bool)
    (parents : List Datum) (actions : Pattern) : Control :=
  match actions with
  | [] => .value v env rest
  | action :: tail =>
    let next := Kont.unpack tail initializing parents :: rest
    let select := fun child =>
      Control.value child env (.unpack tail initializing (v :: parents) :: rest)
    match action with
    | .bind span name =>
      if !initializing && !(bound name env.locals || bound name env.globals) &&
          ((!env.strict && name != "undefined") || (resolveCtor env ds name).isSome) then
        .rejected ⟨.unsupported, span, "assignment requires a lexical binding"⟩
      else
        match env.store name v initializing with
        | .ok updated => .value v updated next
        | .error err => raiseFault env rest err
    | .fallback expr =>
      if v matches .primitive .undefined then .eval expr env next else .value v env next
    | .iterate =>
      match v.elements? with
      | some xs => .value (.values xs) env next
      | none => if (env.heap.arrayLength v).isSome then .value v env next
        else raiseFault env rest .typeError
    | .requireObject =>
      if v.nullish then raiseFault env rest .typeError else .value v env next
    | .element i =>
      match v with
      | .values xs => select (xs[i]?.getD (.primitive .undefined))
      | _ =>
        if i >= (env.heap.arrayLength v).getD 0 then
          .value (.primitive .undefined) env (.unpack tail initializing (.values [] :: parents) :: rest)
        else memberAccess ⟨0, 0⟩ v (toString i) false (.read false) env
          (.unpack tail initializing (v :: parents) :: rest)
    | .get span key =>
      memberAccess span v key false (.read false) env
        (.unpack tail initializing (v :: parents) :: rest)
    | .arrayRest i =>
      match v with
      | .values xs => freshArray (xs.drop i) env (.unpack tail initializing (v :: parents) :: rest)
      | _ => sequenceRead ⟨0, 0⟩ v i none [] env (.unpack tail initializing (v :: parents) :: rest)
    | .objectRest keys =>
      let stack := Kont.unpack tail initializing (v :: parents) :: rest
      if let some a := v.address then
        let names := (ownPropertyKeys (env.heap.objectAt a)).filter fun
          | .name name => !keys.contains name
          | .species => true
        copyRest ⟨0, 0⟩ v names [] env stack
      else freshObject (v.excluding keys) env stack
    | .pop =>
      match parents with
      | p :: ps => .value p env (.unpack tail initializing ps :: rest)
      | [] => raiseFault env rest .typeError

-- Define object properties in order. Keep the kind of a literal accessor
-- separate from its function value: copying that value creates a data property.
private def objectFields (id : Nat) (items : List (String × Term))
    (env : Scope) (k : List Kont) : Control :=
  match items with
  | [] => .value (.object id) env k
  | (_, .computedItem span key expr) :: tail => .eval key env (.literalKey span id expr tail :: k)
  | (key, expr) :: tail =>
    let access := match expr with | .accessor _ _ _ setter _ => some setter | _ => none
    if let .accessor span index .. := expr then
      match (env.heap.templates[index]?.map ClassSpec.members : Option (List ParsedMember)) with
      | some [.accessor _ _ (.computed e) ..] => .eval e env (.literalKey span id expr tail :: k)
      | _ => .eval expr env (.literalProperty id key access tail :: k)
    else .eval expr env (.literalProperty id key access tail :: k)

private def literalAccessor (span : Span) (index : Nat) (key : PropKey) (setter strict : Bool)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let some spec := env.heap.templates[index]? | return .rejected ⟨.unsupported, span, "accessor template"⟩
  let owner := Constructor.classId env.nextId "" none
  let (locals, heap) := env.heap.capture env.locals
  let info : ClassInfo := ⟨owner, [], spec.members.map (resolveMember · key), none, locals, strict || env.strict⟩
  let heap := { heap with classes := info :: heap.classes }
  return .value (.methodRef owner key false false (some setter)) { env with locals, heap, nextId := env.nextId + 1 } k

private def literalProperty (id : Nat) (key : PropKey) (access : Option Bool) (v : Datum)
    (heap : ClassHeap) : Option ClassHeap := do
  let some setter := access | heap.createData (.object id) key v
  let (ref, heap) := heap.intern v
  let d : Heap.Descriptor := { configurable := some true, enumerable := some true }
  let d := if setter then { d with setter := some (some ref) } else { d with getter := some (some ref) }
  heap.define (.object id) key d

-- Evaluate every literal element before the first pattern write.
private def collect (kind : LiteralKind) (pending : List (String × Term))
    (rev : List (String × Datum)) (env : Scope) (k : List Kont) : Control :=
  match kind, pending with
  | .object, items => objectFields env.nextId items { env with nextId := env.nextId + 1 } k
  | .arguments, [] => .value (.values (rev.reverse.map Prod.snd)) env k
  | .array, [] =>
    let items := rev.reverse.map fun (tag, v) => if tag == "hole" then none else some v
    let heap := env.heap.arrayLiteral env.nextId items
    .value (.object env.nextId) { env with heap, nextId := env.nextId + 1 } k
  | _, (key, expr) :: tail => .eval expr env (.collect kind key tail rev :: k)

-- A function expression has a fresh identity and prototype on every
-- evaluation. Only an explicit name creates a private recursive binding.
private def functionExpression (span : Span) (index : Nat) (inferred : String) (strict : Bool)
    (env : Scope) (k : List Kont) : Control := Id.run do
  let some spec := env.heap.templates[index]? | return .rejected ⟨.unsupported, span, "function template"⟩
  let id := Constructor.closure env.nextId (spec.name.getD inferred)
  let (locals, heap) := env.heap.capture env.locals
  let info : ClassInfo := ⟨id, [], spec.members.map (resolveMember · ""), spec.name, locals, strict || env.strict⟩
  let heap := heap.installClass info
  return .value (.ctor id) { env with locals, heap, nextId := env.nextId + 1 } k

private def invokeValue (ds : List Decl) (span : Span) (fn receiver args : Datum)
    (env : Scope) (rest : List Kont) : Control := Id.run do
  let .values values := args | return .rejected ⟨.unsupported, span, "call arguments"⟩
  match fn with
  | .boundFn _ target thisArg boundArgs =>
    return .value (.values (boundArgs ++ values)) env (.invokeValue span target thisArg :: rest)
  | .methodRef owner name flag priv access =>
    let some (param, body) := env.heap.methodBody owner name flag priv access
      | return .rejected ⟨.unsupported, span, "missing method"⟩
    return .value args env (.callMethod owner receiver flag param body :: rest)
  | .ctor id@(.closure ..) =>
    let some info := env.heap.find id | return .rejected ⟨.unsupported, span, "function closure"⟩
    let some (param, body) := info.constructor? | return .rejected ⟨.unsupported, span, "function body"⟩
    let self := if receiver.nullish && !info.strict then none else some receiver
    let locals := (methodLocals info self).enter ((names param).map (·, true))
    let stack := Kont.unpack param true [] :: .beginBody body :: .resume env.locals env.strict :: rest
    return .value args { env with locals, strict := info.strict } stack
  | .ctor (.declared name) =>
    let some d := ds.find? (·.name == name) | return .rejected ⟨.unsupported, span, "missing function"⟩
    let thisArg := if receiver.nullish && !d.strict then none else some receiver
    return invoke d (values.head?.getD (.primitive .undefined)) env rest thisArg
  | .ctor id@(.native _) | .ctor id@(.test262) | .ctor id@(.array) =>
    return construct ds span id id args env rest
  | .builtin method =>
    if method == "ThrowTypeError" then return raiseFault env rest .typeError
    -- String.startsWith does not reduce in kernel-checked script examples.
    if method.take 6 == "Array." then
      return arrayBuiltin span method receiver values env rest
    if method == "defineProperty" || method == "defineProperties" then
      return startDefinition span (method == "defineProperties") values env rest
    let (result, state) := (ObjectApi.run method values).run ⟨env.heap, env.nextId⟩
    let env := { env with heap := state.heap, nextId := state.nextId }
    match result with
    | .ok value => return .value value env rest
    | .error .typeError => return raiseFault env rest .typeError
    | .error .unsupported => return .rejected ⟨.unsupported, span, "unsupported Object operation"⟩
  | _ => return raiseFault env rest .typeError

def step (host : Host) (ds : List Decl) : Control → Option (List Event × Control)
  | .done | .abrupt _ _ [] | .rejected _ | .hostCall .. => none
  | .abrupt _ _ (.hostGuard .. :: _) => none
  | .abrupt reason env (frame :: rest) => some ([], unwind reason env frame rest)
  | .ready [] env (.handler .. :: rest) => some ([], .ready [] env rest)
  | .ready [] env (.finalize body next :: rest) => some ([], enterBlock body env rest next)
  | .ready [] env (.pending reason :: rest) => some ([], .abrupt reason env rest)
  | .ready [] env (.finishCtor derived :: rest) => some ([], .value (.primitive .undefined) env (.finishCtor derived :: rest))
  | .ready [] _ [] => some ([], .done)
  | .ready [] env (.leave next :: rest) =>
    some ([], .ready next { env with locals := env.locals.leave } rest)
  | .ready [] env (.resume caller strict :: rest) =>
    some ([], .value (.primitive .undefined) { env with locals := caller, strict } rest)
  | .ready [] _ _ => none
  | .ready (stmt :: next) env k =>
    match stmt with
    | .empty _ => some ([], .ready next env k)
    | .block _ body => some ([], enterBlock body env k next)
    | .unpack _ target rhs =>
      some ([], .eval rhs env (.unpack target false [] :: .discard next :: k))
    | .declare _ target _ init =>
      let stack := Kont.unpack target true [] :: .discard next :: k
      match init with
      | none => some ([], .value (.primitive .undefined) env stack)
      | some e => some ([], .eval e env stack)
    | .branch _ condition yes no =>
      let alternatives := Kont.choose (yes :: next) (no.toList ++ next)
      some ([], .eval condition env (alternatives :: k))
    | .ret _ result =>
      match result with
      | none => some ([], .abrupt (.returned (.primitive .undefined)) env k)
      | some e => some ([], .eval e env (.returning :: k))
    | .discard _ call => some ([], .eval call env (.discard next :: k))
    | .hostTry span .. =>
      some ([], .rejected ⟨.unsupported, span, "host callback requires a harness"⟩)
    | .raise _ value => some ([], .eval value env (.raise :: k))
    | .protect _ body handler cleanup =>
      let tail := Kont.finalize (cleanup.getD []) next :: k
      let stack := match handler with
        | some (target, code) => Kont.handler target code :: tail
        | none => tail
      some ([], enterBlock body env stack)
    | .initPrivate span key rhs =>
      match env.locals.read "this", env.locals.read "@home" with
      | .ok receiver, .ok (.ctor owner) =>
        some ([], .eval rhs env (.initPrivate receiver owner key next :: k))
      | _, _ => some ([], .rejected ⟨.unsupported, span, "private field initializer"⟩)
    | .setField span key rhs =>
      match env.lookup "this" with
      | some (.error err) => some ([], raiseFault env k err)
      | some (.ok receiver) =>
        match receiver.address with
        | some a => some ([], .eval rhs env (.setField a key next :: k))
        | none => some ([], .rejected ⟨.unsupported, span, "unsupported receiver"⟩)
      | none => some ([], .rejected ⟨.unsupported, span, "field assignment requires a receiver"⟩)
    | .hostCall _ name [] => some ([], .hostCall name [] next env k)
    | .hostCall _ name (arg :: args) =>
      some ([], .eval arg env (.hostArgs name args [] next :: k))
    | .print span arg =>
      match host with
      | .missing => some ([], raiseFault env k .referenceError)
      | .console => some ([], .eval arg env (.print span next :: k))
  | .eval e env k =>
    match e with
    | .number _ n => some ([], .value (.primitive (.number (.ofNat n))) env k)
    | .string _ units => some ([], .value (.primitive (.string units)) env k)
    | .boolean _ b => some ([], .value (.primitive (.bool b)) env k)
    | .undefinedLit _ => some ([], .value (.primitive .undefined) env k)
    | .nullLit _ => some ([], .value (.primitive .null) env k)
    | .functionExpr span index inferred strict =>
      some ([], functionExpression span index inferred strict env k)
    | .invoke span callee args =>
      some ([], .eval callee env (.callValue span (.primitive .undefined) args :: k))
    | .computedItem span .. => some ([], .rejected ⟨.unsupported, span, "computed item outside object"⟩)
    | .accessor span index key setter strict => some ([], literalAccessor span index key setter strict env k)
    | .literal _ kind items => some ([], collect kind items [] env k)
    | .hasProperty span lhs rhs => some ([], .eval lhs env (.inTarget span rhs :: k))
    | .classExpr span index inferred => some ([], defineClass ds span index inferred env k)
    | .newExpr span callee args => some ([], .eval callee env (.newExpr span args :: k))
    | .privateIn span key rhs => some ([], .eval rhs env (.privateIn span key :: k))
    | .delete span base key => some ([], .eval base env (.access span key .delete :: k))
    | .property span base key => some ([], .eval base env (.access span key (.read false) :: k))
    | .superProperty span key => some ([], .eval (.receiver span) env (.access span key (.read true) :: k))
    | .fieldAssign span base key op rhs fromSuper =>
      some ([], .eval base env (.access span key (.assign op rhs fromSuper) :: k))
    | .assign span name op rhs =>
      let write := Kont.write name :: k
      if !(bound name env.locals || bound name env.globals) && name != "undefined" then
        if name == "Array" || name == "Object" || (resolveCtor env ds name).isSome || (op == .set && !env.strict) then
          some ([], .rejected ⟨.unsupported, span, "assignment requires a lexical binding"⟩)
        else if op == .set then
          -- PutValue on an unresolvable strict reference follows RHS evaluation.
          some ([], .eval rhs env write)
        else some ([], raiseFault env k .referenceError)
      else if op == .set then some ([], .eval rhs env write)
      else
        -- Capture the left value before evaluating any RHS side effects.
        match env.lookup name with
        | some (.ok old) => some ([], compound span old op rhs env (.write name) k)
        | _ => some ([], raiseFault env k .referenceError)
    | .group _ arg => some ([], .eval arg env k)
    | .neg _ arg => some ([], .eval arg env (.neg :: k))
    | .binary span op l r => some ([], .eval l env (.right span op r :: k))
    | .ref _ name =>
      match env.lookup name with
      | some (.ok v) => some ([], .value v env k)
      | some (.error err) => some ([], raiseFault env k err)
      | none =>
        match resolveCtor env ds name with
        | some id => some ([], .value (.ctor id) env k)
        | none => if name == "Object" then some ([], .value (.builtin "") env k)
          else if name == "Symbol" then some ([], .value (.builtin "Symbol") env k)
          else some ([], raiseFault env k .referenceError)
    | .receiver span =>
      match env.lookup "this" with
      | some (.ok obj) => some ([], .value obj env k)
      | some (.error err) => some ([], raiseFault env k err)
      | none => some ([], .rejected ⟨.unsupported, span, "this requires a receiver"⟩)
    | .superCall span args => some ([], superCall span args env k)
    | .methodCall span base key args fromSuper =>
      some ([], .eval base env (.access span key (.call args fromSuper) :: k))
    | .instanceOf _ lhs rhs => some ([], .eval lhs env (.testCtor rhs :: k))
    | .call span name args | .construct span name args =>
      -- Resolve the callee before evaluating the argument list. Detaching a
      -- method supplies undefined as this but retains its lexical home.
      let dispatch := fun (fn : Datum) =>
        match e, fn with
        | .construct .., .ctor id => Control.eval args env (.construct span id id :: k)
        | .construct .., .builtin "" => .eval args env (.invokeValue span fn (.primitive .undefined) :: k)
        | .construct .., _ => .eval args env (.constructValue span fn :: k)
        | _, _ => .eval args env (.invokeValue span fn (.primitive .undefined) :: k)
      match env.lookup name, resolveCtor env ds name with
      | some (.error err), _ => some ([], raiseFault env k err)
      | some (.ok fn), _ => some ([], dispatch fn)
      | none, some id => some ([], dispatch (.ctor id))
      | none, none =>
        if name == "Object" then some ([], dispatch (.builtin ""))
        else if name == "Symbol" then some ([], .rejected ⟨.unsupported, span, "Symbol construction"⟩)
        else if e matches .construct .. then some ([], .rejected ⟨.unsupported, span, "unknown constructor"⟩)
        else some ([], raiseFault env k .referenceError)
  | .value v env k =>
    match k with
    | .defineBatch span batch :: rest => some ([], defineProperties span batch env rest)
    | .descriptorInput span batch key :: rest => some ([], beginDescriptor span batch key v env rest)
    | .descriptor span batch key input d fields :: rest =>
      some ([], convertDescriptor span batch key input d fields env rest)
    | .descriptorField span batch key input d field fields :: rest =>
      match ObjectApi.addField env.heap d field v with
      | .error err => some ([], raiseFault env rest err)
      | .ok (heap, desc) => some ([], convertDescriptor span batch key input desc fields { env with heap } rest)
    | .sequenceItem span source index fixed rev :: rest =>
      some ([], sequenceRead span source index fixed (v :: rev) env rest)
    | .arrayLength span method receiver args :: rest => some ([], startArray span method receiver args v env rest)
    | .arrayConstructor span plan :: rest => some ([], selectSpecies span plan v env rest)
    | .species span plan :: rest => some ([], createSpecies span plan v env rest)
    | .speciesResult span plan :: rest => some ([], arrayStep span { plan with result := v } env rest)
    | .flattenValue span plan depth :: rest => some ([], flattenValue span plan depth v env rest)
    | .visitItem span plan i :: rest =>
      match plan.callback with
      | none => none
      | some (_, fn, receiver) =>
        some ([], .value (.values [v, Arrays.number i, plan.source]) env
          (.invokeValue span fn receiver :: .visitResult span plan i v :: rest))
    | .visitResult span plan i item :: rest => some ([], visitResult span plan i item v env rest)
    | .arrayOfTarget span items :: rest => some ([], populateArrayOf span v items env rest)
    | .arraySteps span plan :: rest => some ([], arrayStep span plan env rest)
    | .arrayRead span plan :: rest =>
      some ([], arrayStep span { plan with stack := some v :: plan.stack } env rest)
    | .hostCallback .. :: _ | .hostStart .. :: _ | .hostGuard .. :: _ => none
    | .raise :: rest => some ([], .abrupt (.raised v) env rest)
    | .returning :: rest => some ([], .abrupt (.returned v) env rest)
    | .construct span id target :: rest => some ([], construct ds span id target v env rest)
    | .supply result :: rest => some ([], .value result env rest)
    | .bindThis span home :: rest =>
      match initializeThis v env.locals, env.heap.find home with
      | .error err, _ => some ([], raiseFault env rest err)
      | .ok locals, some info =>
        some ([], initializeFields info v false { env with locals } rest v)
      | _, none => some ([], .rejected ⟨.unsupported, span, "missing home class"⟩)
    | .callMethod owner receiver flag param body :: rest =>
      match env.heap.find owner with
      | none => none
      | some info =>
        let locals := (methodLocals info (some receiver) flag).enter ((names param).map (·, true))
        let stack := Kont.unpack param true [] :: .beginBody body :: .resume env.locals env.strict :: rest
        some ([], .value v { env with locals, strict := info.strict } stack)
    | .literalKey span id expr tail :: rest =>
      match propertyName v with
      | none => some ([], .rejected ⟨.unsupported, span, "computed property key"⟩)
      | some key =>
        if let .accessor _ index _ setter strict := expr then
          some ([], literalAccessor span index key setter strict env (.literalProperty id key (some setter) tail :: rest))
        else some ([], .eval (inferName key.display expr) env (.literalProperty id key none tail :: rest))
    | .literalProperty id key access tail :: rest =>
      match literalProperty id key access v env.heap with
      | some heap => some ([], objectFields id tail { env with heap } rest)
      | none => some ([], raiseFault env rest .typeError)
    | .inTarget span rhs :: rest => some ([], .eval rhs env (.inKey span v :: rest))
    | .inKey span lhs :: rest =>
      if v matches .primitive _ then some ([], raiseFault env rest .typeError)
      else if let some key := propertyName lhs then
        if (env.heap.findProperty v key).isSome then
          some ([], .value (.primitive (.bool true)) env rest)
        else if v.address.isNone || (Datum.missingProperty key.display).isNone then
          some ([], .rejected ⟨.unsupported, span, "unmodeled prototype"⟩)
        else some ([], .value (.primitive (.bool false)) env rest)
      else some ([], .rejected ⟨.unsupported, span, "property key"⟩)
    | .testCtor rhs :: rest => some ([], .eval rhs env (.checkInstance v :: rest))
    | .checkInstance lhs :: rest =>
      match v with
      | .boundFn _ fn .. => some ([], .value fn env (.checkInstance lhs :: rest))
      | .ctor .array =>
        let yes := match lhs with
          | .prototype id => ((env.heap.chain id).drop 1).contains .array
          | _ => (env.heap.arrayLength lhs).isSome
        some ([], .value (.primitive (.bool yes)) env rest)
      | .builtin "" => some ([], .value (.primitive (.bool (!(lhs matches .primitive _)))) env rest)
      | .ctor expected =>
        let matchesCtor := match lhs with
          | .constructed actual .. => (env.heap.chain actual).contains expected || actual.nativeBase.any fun base =>
              expected == .native base || expected == .native .genericError
          | _ => false
        some ([], .value (.primitive (.bool matchesCtor)) env rest)
      | _ => some ([], raiseFault env rest .typeError)
    | .setField a key next :: rest =>
      match env.heap.createData a key v with
      | some heap => some ([], .ready next { env with heap } rest)
      | none => some ([], raiseFault env rest .typeError)
    | .finishCtor derived :: rest =>
      match v with
      | .primitive p =>
        if derived && p != .undefined then some ([], raiseFault env rest .typeError)
        else match env.locals.read "this" with
        | .ok obj => some ([], .value obj env rest)
        | .error err => some ([], raiseFault env rest err)
      | _ => some ([], .value v env rest)
    | .hostArgs name [] rev next :: rest =>
      some ([], .hostCall name (v :: rev).reverse next env rest)
    | .hostArgs name (arg :: args) rev next :: rest =>
      some ([], .eval arg env (.hostArgs name args (v :: rev) next :: rest))
    | .unpack actions initializing parents :: rest =>
      some ([], unpack ds v env rest initializing parents actions)
    | .collect kind key tail rev :: rest =>
      some ([], collect kind tail ((key, v) :: rev) env rest)
    | .newExpr span args :: rest =>
      match v with
      | .ctor id => some ([], .eval args env (.construct span id id :: rest))
      | _ => some ([], .eval args env (.constructValue span v :: rest))
    | .endKeys strict :: rest =>
      some ([], .value v { env with locals := env.locals.leave, strict } rest)
    | .classKey span info item pending :: rest =>
      match propertyName v with
      | none => some ([], .rejected ⟨.unsupported, span, "unsupported computed key"⟩)
      | some key =>
        let member := resolveMember item key
        let isStatic := match member with
          | .method s .. | .accessor s .. | .field s .. => s
          | _ => false
        if isStatic && key == .name "prototype" then some ([], raiseFault env rest .typeError)
        else
          let info := { info with members := member :: info.members }
          some ([], classKeys info pending env rest)
    | .access span key action :: rest =>
      match key with
      | .named name => some ([], memberAccess span v name false action env rest)
      | .computed expr => some ([], .eval expr env (.computedKey span v action :: rest))
      | .privateName name => some ([], memberAccess span v name true action env rest)
    | .computedKey span receiver action :: rest =>
      match propertyName v with
      | some key => some ([], memberAccess span receiver key false action env rest)
      | none => some ([], .rejected ⟨.unsupported, span, "unsupported computed key"⟩)
    | .privateIn span key :: rest =>
      match v, env.heap.privateOwner key env.locals with
      | .primitive _, _ => some ([], raiseFault env rest .typeError)
      | _, some owner =>
        some ([], .value (.primitive (.bool (env.heap.privateLookup v owner key).isSome)) env rest)
      | _, _ => some ([], .rejected ⟨.unsupported, span, "private field context"⟩)
    | .writePrivate receiver owner key :: rest =>
      some ([], writePrivate receiver owner key v env rest)
    | .initPrivate receiver owner key next :: rest =>
      match env.heap.storeSlot receiver owner key v true with
      | .ok heap => some ([], .ready next { env with heap } rest)
      | .error err => some ([], raiseFault env rest err)
    | .compoundField span op rhs write :: rest =>
      some ([], compound span v op rhs env write rest)
    | .writeField span receiver key home :: rest =>
      some ([], writeField span receiver key home v env rest)
    | .copyRest span source key keys rev :: rest =>
      some ([], copyRest span source keys ((key, v) :: rev) env rest)
    | .callValue span receiver args :: rest =>
      some ([], .eval args env (.invokeValue span v receiver :: rest))
    | .invokeValue span fn receiver :: rest =>
      some ([], invokeValue ds span fn receiver v env rest)
    | .bindMethod fn :: rest =>
      match v with
      | .values values =>
        let receiver := values.head?.getD (.primitive .undefined)
        let bound := Datum.boundFn env.nextId fn receiver (values.drop 1)
        some ([], .value bound { env with nextId := env.nextId + 1 } rest)
      | _ => none
    | .explicitCall span fn apply :: rest =>
      match v with
      | .values values =>
        let receiver := values.head?.getD (.primitive .undefined)
        let args := if apply then values[1]?.getD (.primitive .undefined) else .values (values.drop 1)
        if args.nullish then some ([], invokeValue ds span fn receiver (.values []) env rest)
        else if args matches .primitive _ then some ([], raiseFault env rest .typeError)
        else if let some len := env.heap.arrayLength args then
          some ([], sequenceRead span args 0 (some len) [] env (.invokeValue span fn receiver :: rest))
        else some ([], invokeValue ds span fn receiver args env rest)
      | _ => none
    | .neg :: rest => some ([], .value (.primitive (.bool (!v.truthy))) env rest)
    | .choose yes no :: rest => some ([], .ready (if v.truthy then yes else no) env rest)
    | .right span op r :: rest =>
      let fn : BinOp := match op with | .add => .add | .mul => .mul
      some ([], .eval r env (.apply span fn v :: rest))
    | .write name :: rest =>
      match env.store name v false with
      | .ok updated => some ([], .value v updated rest)
      | .error err => some ([], raiseFault env k err)
    | .apply span fn l :: rest =>
      match l, v with
      | .primitive a, .primitive b =>
        match binary fn a b with
        | .error err => some ([], raiseFault env k err)
        | .ok (.string units) =>
          if units.length > maxStringUnits then
            some ([], .rejected ⟨.limit, span, "string exceeds 16384 code units"⟩)
          else some ([], .value (.primitive (.string units)) env rest)
        | .ok result => some ([], .value (.primitive result) env rest)
      | _, _ => some ([], .rejected ⟨.unsupported, span, "aggregate coercion"⟩)
    | .constructValue span fn :: rest =>
      if let .values args := v then
        match constructorTarget fn args with
        | some (id, values) => some ([], construct ds span id id (.values values) env rest)
        | none => some ([], raiseFault env rest .typeError)
      else none
    | .beginCatch body :: rest => some ([], enterBlock body env rest)
    | .beginBody body :: rest =>
      let locals := env.locals.enter (declarations body)
      some ([], .ready body { env with locals } rest)
    | .resume caller strict :: rest => some ([], .value v { env with locals := caller, strict } rest)
    | .discard next :: rest => some ([], .ready next env rest)
    | .print span next :: rest =>
      let resume := Control.ready next env rest
      match v with
      | .primitive .undefined => some ([.undefined], resume)
      | .primitive .null => some ([.null], resume)
      | .primitive (.string units) => some ([.string units], resume)
      | .primitive (.bool b) => some ([.boolean b], resume)
      | .primitive (.number n) => some ([.log n], resume)
      | _ => some ([], .rejected ⟨.unsupported, span, "aggregate console output"⟩)
    | .leave _ :: _ | .handler .. :: _ | .finalize .. :: _ | .pending _ :: _ | [] => none

def machine (host : Host) (ds : List Decl) : Machine Control Event :=
  ⟨step host ds, .done, rfl⟩

private theorem bound_enter (outer : Bindings) (names : List (String × Bool)) (name : String)
    (h : name ∈ names.map Prod.fst) : bound name (outer.enter names) = true := by
  induction names with
  | nil => simp at h
  | cons d ds ih =>
    change bound name (.bind d.1 d.2 none (outer.enter ds)) = true
    simp only [List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · simp [bound, h]
    · simp [bound, ih h]

/-- A read immediately after scope entry cannot fall back to a global or
function of the same name, regardless of the outer environment. -/
theorem step_temporal_dead_zone (host : Host) (ds : List Decl) (outer globals : Bindings) (strict : Bool) (serial : Nat) (heap : ClassHeap)
    (names : List (String × Bool)) (name : String) (span : Span) (k : List Kont)
    (h : name ∈ names.map Prod.fst) :
    step host ds (.eval (.ref span name) ⟨outer.enter names, globals, strict, serial, heap⟩ k) =
      some ([], raiseFault ⟨outer.enter names, globals, strict, serial, heap⟩ k .referenceError) := by
  simp [step, Scope.lookup, bound_enter outer names name h, Env.read_enter, h]

/-- Once the condition has a value, selecting a branch consumes one step.
The remaining run depends only on the selected arm, even if fuel runs out. -/
theorem run_choose (host : Host) (ds : List Decl) (fuel : Nat) (v : Datum)
    (env : Scope) (yes no : List Stmt) (rest : List Kont) :
    (machine host ds).run (fuel + 1) (.value v env (.choose yes no :: rest)) =
    (machine host ds).run fuel (.ready (if v.truthy then yes else no) env rest) := by
  rfl

/-- Finishing a function body restores the caller and supplies undefined. -/
theorem run_fallthrough (host : Host) (ds : List Decl) (fuel : Nat)
    (env : Scope) (caller : Bindings) (strict : Bool) (rest : List Kont) :
    (machine host ds).run (fuel + 1) (.ready [] env (.resume caller strict :: rest)) =
    (machine host ds).run fuel (.value (.primitive .undefined) { env with locals := caller, strict } rest) := by
  rfl

def evaluate (host : Host) (fuel : Nat) (script : ScriptBody) : Except Diagnostic Outcome :=
  let heap := ClassHeap.installDeclarations { templates := script.templates } script.decls
  let env : Scope := ⟨.empty, (Env.empty : Bindings).enter (declarations script.body), script.strict, 0, heap⟩
  let (events, state) := (machine host script.decls).run fuel (.ready script.body env [])
  match state with
  | .done => .ok ⟨events, .normal⟩
  | .abrupt (.raised (.constructed (.native fault) ..)) _ [] => .ok ⟨events, .threw fault⟩
  | .abrupt (.raised (.constructed id ..)) _ [] => .ok ⟨events, .uncaught id.name⟩
  | .abrupt (.raised _) _ [] => .ok ⟨events, .uncaught "value"⟩
  | .rejected d => .error d
  | _ => .ok ⟨events, .exhausted⟩

end Lemma.Script.Functions

namespace Lemma.Script

def runFileBytes (bytes : List UInt8) (host : Host) (fuel : Nat) : Except Diagnostic Outcome := do
  match ← parseFile bytes with
  | .arithmetic p => return evaluate host fuel p
  | .functions p => Functions.evaluate host fuel p

end Lemma.Script
