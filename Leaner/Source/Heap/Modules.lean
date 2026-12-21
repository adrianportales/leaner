import Leaner.Source.Heap.Functions
import Leaner.Source.Heap.JsonObjects

/-!
A linked bundle starts with one instruction stream per source module.
First reserve the local cells of every module, then bind every import
to its resolved cell and create function closures. Only after linking
does evaluation execute statements, in dependency postorder. Namespace
properties refer to the same cells, including across cycles.
-/
namespace Leaner.Source.Heap.Modules

private def atIndex {α : Type} (xs : Array α) (index : Nat) : Eval α := do
  let some x := xs[index]? | block "invalid module index"
  return x

private def phase (index pc : Nat) (scope : Lexical) : Eval Lexical := do
  discard <| askValue (.enterUser { index, pc, scope })
  return (← world).moduleScope

private def state (i : Nat) : Eval ModuleState := do
  atIndex (← world).moduleStates i

private def save (i : Nat) (s : ModuleState) : Eval Unit :=
  editWorld fun w => { w with moduleStates := w.moduleStates.setIfInBounds i s }

private def queue (job : Promises.Job) : Eval Unit :=
  editWorld fun w => { w with promiseJobs := w.promiseJobs.enqueue job }

private def resolveImport (index : Nat) (cap : Promises.Capability) (result : Except Val Val) :
    Eval Unit := do
  let value ← match result with
    | .error reason => pure (Except.error reason)
    | .ok _ => do pure (.ok (Val.obj (← atIndex (← world).namespaces index)))
  queue (.resolveImport cap value)

private def finish (i : Nat) (result : Except Val Val) : Eval Unit := do
  let status := match result with
    | .ok _ => ModuleStatus.done
    | .error e => .failed e
  let s ← state i
  save i { s with status, pending := [], imports := [] }
  for (member, cap) in s.imports.reverse do resolveImport member cap result

/-- Start a ready module. Only a body containing top-level await adds
a completion job. Synchronous ancestors run directly in dependency order. -/
private def execute (i : Nat) : Eval Unit := do
  let m ← atIndex (← program).modules i
  let scope ← atIndex (← world).moduleEnvs i
  let f : Frame := { index := i, pc := m.evaluate, scope }
  save i { (← state i) with status := .running, pending := [] }
  if m.hasTLA then
    let promise ← AsyncTasks.start f
    Promises.subscribe (← requireObject promise) (.moduleBody i)
  else
    finish i (← Promises.capture (askValue (.enterUser f)))

/-- All pending edges point to an earlier entry in evaluationOrder.
Consequently a single forward scan also releases transitively ready
synchronous ancestors in the specified async evaluation order. -/
private def release (i : Nat) : Eval Unit := do
  let s ← state i
  if s.status != .waiting then return
  let mut pending := false
  for j in s.pending do
    match (← state j).status with
    | .done => pure ()
    | .failed e => return ← finish i (.error e)
    | _ => pending := true
  if !pending then execute i

def complete (i : Nat) (result : Except Val Val) : Eval Unit := do
  if (← state i).status != .running then return
  finish i result
  for j in (← world).evaluationOrder do release j

private inductive Visit where
  | enter (index : Nat)
  | edge (parent child : Nat)
  | exit (index : Nat)

/-- Edges to an unfinished ancestor are cycle back-edges. A completed
component is represented by its root, even if the imported member
itself executed synchronously. -/
private def dependency (parent child : Nat) : Eval Unit := do
  let s ← state parent
  let target ← state child
  let root := target.root.getD child
  let needed ← state root
  let low := if target.root.isNone then min s.low target.low else s.low
  match needed.status with
  | .failed e => abrupt (.thrown e)
  | .running | .waiting => save parent { s with low, pending := root :: s.pending }
  | _ => save parent { s with low }

private def exit (i : Nat) (active : List Nat) : Eval (List Nat) := do
  let s ← state i
  editWorld fun w => { w with evaluationOrder := w.evaluationOrder.push i }
  if s.pending.isEmpty then
    execute i
    if let .failed e := (← state i).status then abrupt (.thrown e)
  else
    save i { s with status := .waiting }
  if s.dfs != s.low then return active
  let mut rest := active
  for j in active do
    save j { (← state j) with root := some i }
    rest := rest.drop 1
    if i == j then return rest
  block "invalid module component"

/-- Load the complete requested graph before evaluating any of its bodies.
Malformed JSON and deferred parse/link failures are catchable on import.
Each edge can contribute one additional work item, including cycles. -/
private def validate (p : Program) (entry bound : Nat) : Eval Unit := do
  let mut todo := [entry]
  let mut seen := Array.replicate p.modules.size false
  for _ in steps bound do
    let i :: rest := todo | return
    todo := rest
    if ← atIndex seen i then continue
    seen := seen.setIfInBounds i true
    let m ← atIndex p.modules i
    if let some e := m.loadError then fault e
    if m.path.endsWith ".json" then discard <| checked (Json.parse (utf16 (← atIndex p.sources i)))
    todo := m.requests ++ todo
  block "module loading limit"

/-- Explicit depth-first evaluation permits independent sibling modules
to start while earlier siblings await. Each file is entered at most
once. Each dependency contributes two additional work items. -/
private def evaluate (entry : Nat) : Eval Unit := do
  let p ← program
  let bound := p.modules.foldl (fun n m => n + 1 + 2 * m.requests.length) 2
  if let .error e ← Promises.capture (validate p entry bound) then
    finish entry (.error e)
    return
  let mut todo := [Visit.enter entry]
  let mut active := []
  let mut index := 0
  for _ in steps bound do
    let item :: rest := todo | return
    todo := rest
    match item with
    | .enter i =>
      if (← state i).status == .linked then
        save i { status := .visiting, dfs := index, low := index }
        active := i :: active
        index := index + 1
        todo := .exit i :: todo
        let m ← atIndex p.modules i
        for j in m.requests.reverse do todo := .enter j :: .edge i j :: todo
    | _ =>
      let result ← Promises.capture (do
        match item with
        | .edge i j => dependency i j; return active
        | .exit i => exit i active
        | _ => block "invalid module evaluation step")
      match result with
      | .ok stack => active := stack
      | .error e =>
        for i in active do
          save i { (← state i) with status := .failed e, root := some i, pending := [] }
        return
  block "module traversal limit"

/-- A queued import consults the current cycle root. Every waiter gets a
distinct Promise while sharing the module's namespace and completion. -/
def load (i : Nat) (cap : Promises.Capability) : Eval Unit := do
  if (← state i).status == .linked then evaluate i
  let root := (← state i).root.getD i
  let s ← state root
  match s.status with
  | .done => resolveImport i cap (.ok .undefined)
  | .failed e => resolveImport i cap (.error e)
  | .running | .waiting => save root { s with imports := (i, cap) :: s.imports }
  | _ => block "incomplete module traversal"

private def portable (s : String) : Bool :=
  let base := ((s.splitOn ".").headD "").toUpper
  !s.isEmpty && !s.endsWith "." &&
    s.toList.all (fun c => c.isAlphanum || ['.', '_', '-'].contains c) &&
    !["CON", "PRN", "AUX", "NUL"].contains base &&
    !(base.length == 4 && ["COM", "LPT"].contains (base.take 3) &&
      "123456789".toList.contains (base.toList.getLast?.getD '0'))

/-- The host knows only portable IDs in the supplied inventory. It never
consults a directory, URL loader, package map or network. -/
def resolve (importer : String) (text : Units) : Option String := do
  guard (text.all (· < 128))
  let name := String.mk (text.map (fun c => Char.ofNat c.toNat))
  guard (name.startsWith "./" || name.startsWith "../")
  guard (name.endsWith ".js" || name.endsWith ".mjs" || name.endsWith ".json")
  let mut parts := (importer.splitOn "/").reverse.drop 1
  for segment in name.splitOn "/" do
    if segment == "." then continue
    if segment == ".." then
      let _ :: rest := parts | none
      parts := rest
    else
      guard (portable segment)
      parts := segment :: parts
  return String.intercalate "/" parts.reverse

private def wantsJSON (opts : Val) : Eval Bool := do
  if opts == .undefined then return false
  let attrs ← getName (← requireObject opts) "with"
  if attrs == .undefined then return false
  let id ← requireObject attrs
  -- Collect all own enumerable entries before checking any values.
  let mut entries := []
  for key in ← keys id do
    if let .str name := key then
      if let some p ← own id key then
        if p.enumerable then entries := (name, ← getKey id key) :: entries
  if entries.isEmpty then return false
  let [(key, value)] := entries | fault .typeError
  ensure (key == utf16 "type" && value == .str "json")
  return true

private def requested (file : Nat) (spec opts : Val) : Eval Nat := do
  let text ← toUnits spec
  let json ← wantsJSON opts
  let modules := (← program).modules
  if modules.isEmpty then fault .typeError
  let some path := resolve (← atIndex modules file).path text | fault .typeError
  ensure (path.endsWith ".json" == json)
  for (m, i) in modules.toList.zipIdx do
    if m.path == path then return i
  fault .typeError

def dynamicImport (file : Nat) (spec opts : Val) : Eval Val := do
  let cap ← Promises.newCapability
  match ← Promises.capture (requested file spec opts) with
  | .error e => discard <| Promises.deliver cap (.error e)
  | .ok index => queue (.loadModule index cap)
  return cap.promise

def jsonValue (file : Nat) : Eval Val := do
  let text ← atIndex (← program).sources file
  Json.run "JSON.parse" .undefined [.str text] none

private def awaitEvaluation (index : Nat) : Eval Val := do
  match (← state index).status with
  | .done => return .undefined
  | .failed e => abrupt (.thrown e)
  | _ =>
    AsyncTasks.drain
    match (← state index).status with
    | .done => return .undefined
    | .failed e => abrupt (.thrown e)
    | _ => block "pending top-level await without scheduled jobs"

def instantiate : Eval Val := do
  let p ← program
  let tag ← wellKnown "toStringTag"
  let mut spaces := #[]
  for _ in p.modules do
    let id ← alloc { extensible := false, properties := [
      (tag, .data (.str "Module") false false false)] }
    spaces := spaces.push id
  let mut locals := #[]
  for (m, i) in p.modules.toList.zipIdx do
    let mut scope ← bindValue [] "*this*" false (some .undefined)
    scope ← bindValue scope "*namespace*" false (some (.obj (← atIndex spaces i)))
    for (name, target) in m.spaces do
      scope ← bindValue scope name false (some (.obj (← atIndex spaces target)))
    locals := locals.push (← phase i 0 scope)
  let mut scopes := #[]
  for (m, i) in p.modules.toList.zipIdx do
    let mut scope ← atIndex locals i
    for (name, target, source) in m.imports do
      scope ← checked ((← world).cells.alias scope name (← atIndex locals target) source)
    let mut entries := []
    for (name, target, source) in m.exports do
      let some b := (← atIndex locals target).resolve source | block "missing namespace binding"
      entries := (utf16 name, b) :: entries
    putSlot (← atIndex spaces i) (.moduleNamespace entries.reverse)
    scopes := scopes.push scope
  editWorld fun w => { w with moduleEnvs := scopes, namespaces := spaces }
  for (m, i) in p.modules.toList.zipIdx do
    discard <| phase i m.hoist (← atIndex scopes i)
  let entry ← atIndex scopes 0
  editWorld fun w => { w with
    moduleScope := entry
    moduleStates := Array.replicate p.modules.size {}, evaluationOrder := #[] }
  evaluate 0
  awaitEvaluation 0

def meta (file : Nat) : Eval Val := do
  if let some id := (← world).metaObjects.lookup file then return .obj id
  let id ← alloc {}
  let path := ((← program).modules[file]?.map (·.path)).getD "main.js"
  let url := ((← world).host.moduleURLs.lookup file).getD (utf16 ("leaner:/" ++ path))
  createData id (.name "url") (.string url)
  editWorld fun w => { w with metaObjects := (file, id) :: w.metaObjects }
  return .obj id

theorem meta_cached (c : Context) (file id : Nat)
    (h : c.world.metaObjects.lookup file = some id) :
    meta file c = .ok (.obj id) c := by
  simp [meta, world, bind, pure, Progress.bind, h]

end Leaner.Source.Heap.Modules
