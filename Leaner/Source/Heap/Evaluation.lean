import Leaner.Source.Heap.Functions

/-!
PerformEval, EvalDeclarationInstantiation (ECMA-262 §19.2.1) and
Annex B.3.2.3. Eval code has a separate instruction stream and result
slot. A non-strict direct call shares its caller's variable environment.
Bindings introduced by eval may be deleted and may become visible to
closures created before the call. They live in an unobservable dictionary
whose marker is captured by those closures.
-/
namespace Leaner.Source.Heap.Evaluation

def startScope (names barriers : List String) : Eval Unit := do
  let id ← alloc { proto := none } (some .evalEnvironment)
  reserve "*eval*" false (some (.obj id))
  let scope := (← frame).scope
  let vars := ("*eval*" :: names).filterMap fun k => (scope.resolve k).map (k, ·)
  editFrame fun f => { f with varScope := some vars, evalBarriers := barriers }

/-- B.3.4 permits var across a simple catch parameter. Retain the cell
identity so this exception never masks a distinct lexical declaration. -/
def simpleCatch (name : String) : Eval Unit := do
  let some binding := (← frame).scope.resolve name | block "missing catch binding"
  editFrame fun f => { f with scope := ("*catch*", binding) :: f.scope }

def conflict (f : Frame) (name : String) : Bool := Id.run do
  if f.evalBarriers.contains name then return true
  let boundary := f.varScope.bind (·.resolve "*eval*")
  let mut simple := none
  for (key, b) in f.scope do
    if key == "*eval*" && some b == boundary then return false
    if key == "*catch*" then simple := some b
    if key == name && some b != simple then return true
  return false

private def dictionary (vars : Lexical) : Eval Nat := do
  let some marker := vars.resolve "*eval*" | block "missing variable environment"
  requireObject (← checked ((← world).cells.readAt marker))

private def installGlobal (functions variables legacy : List String) : Eval Unit := do
  let id := (← world).global
  let extensible ← askBool (.extensible id)
  for name in functions.reverse do
    match ← own id (.name name) with
    | none => ensure extensible
    | some p => ensure (p.configurable || (p.writable && p.enumerable))
  for name in variables do
    if (← own id (.name name)).isNone then ensure extensible
  -- Legacy candidates which would fail CanDeclareGlobalVar stay lexical.
  for name in legacy do
    if (← own id (.name name)).isNone then
      if extensible then createData id (.name name) .undefined
      else editFrame fun f => { f with skipLegacy := name :: f.skipLegacy }
  for name in functions do
    let current ← own id (.name name)
    if (current.map (·.configurable)).getD true then
      createData id (.name name) .undefined
  for name in variables do
    if (← own id (.name name)).isNone then createData id (.name name) .undefined

def declarations (functions variables legacy : List String) : Eval Unit := do
  let f ← frame
  for name in functions ++ variables do
    if conflict f name then fault .syntaxError
  let (excluded, extra) := legacy.partition (conflict f)
  editFrame fun v => { v with skipLegacy := excluded }
  let some vars := f.varScope | return ← installGlobal functions variables extra
  let id ← dictionary vars
  for name in extra ++ functions ++ variables do
    if (vars.resolve name).isNone && ((← world).store.getOwn id (.name name)).isNone then
      createData id (.name name) .undefined

/-- Function declaration instantiation bypasses object environments.
Ordinary var initializers still evaluate the actual IdentifierReference. -/
def write (name : String) (value : Val) : Eval Unit := do
  let f ← frame
  if f.skipLegacy.contains name then return
  let some vars := f.varScope | return ← assignKey (← world).global (.name name) value
  if let some b := vars.resolve name then
    let cells ← checked ((← world).cells.writeAt b value)
    editWorld fun w => { w with cells }
  else
    setKey (← dictionary vars) (.name name) value

def lookup (p : Program) (owner : Nat) (strictCaller : Bool) (text : Units) : Option Fragment :=
  let goal := if strictCaller then FragmentGoal.strictEval else .eval
  p.fragments.find? fun f => f.goal == goal && f.owner == owner && f.source == text

theorem lookup_exact {p : Program} {owner : Nat} {strictCaller : Bool} {text : Units} {f : Fragment}
    (h : lookup p owner strictCaller text = some f) :
    f ∈ p.fragments ∧ f.goal = (if strictCaller then .strictEval else .eval) ∧
      f.owner = owner ∧ f.source = text := by
  unfold lookup at h
  refine ⟨Array.mem_of_find?_eq_some h, ?_⟩
  simpa [and_assoc] using Array.find?_some h

private def validate (scope : Lexical) (needs : EvalNeeds) : Eval Unit := do
  if needs.newTarget && (scope.resolve "*new.target*").isNone then fault .syntaxError
  if needs.superProperty then
    let .ok (.obj _) := (← world).cells.read scope "*home*" | fault .syntaxError
  if needs.superCall || needs.arguments then
    let callee := (← world).cells.read scope "*callee*"
    if let .ok (.obj id) := callee then
      let some (.function (.closure i ..)) ← getSlot id | block "missing eval caller"
      let fn ← functionAt i
      if needs.superCall && fn.form != .derivedClass then fault .syntaxError
      if needs.arguments && fn.classInitializer then fault .syntaxError
    else if needs.superCall then fault .syntaxError
  for key in needs.privateNames do
    if (scope.resolve key).isNone then fault .syntaxError

def perform (value : Val) (direct : Bool) : Eval Val := do
  let .prim (.string text) := value | return value
  if text.isEmpty then return .undefined
  let p ← program
  let caller ← frame
  let strictCaller ← if direct then strictCode else pure false
  let some source := lookup p (p.owner caller.index) strictCaller text | block "dynamic eval"
  let some index := source.entry | fault .syntaxError
  let w ← world
  let mut scope := caller.scope
  if !direct then
    scope ← if p.script then pure w.moduleScope else bindValue [] "*this*" false (some (.obj w.global))
  validate scope source.needs
  let varScope := if direct then caller.varScope else none
  let evalBarriers := if direct then caller.evalBarriers else []
  askValue (.enterUser { index, scope, varScope, evalBarriers })

theorem non_string (v : Val) (direct : Bool) (c : Context)
    (h : ∀ text, v ≠ .prim (.string text)) : perform v direct c = .ok v c := by
  unfold perform
  split
  · exact (h _ rfl).elim
  · rfl

end Leaner.Source.Heap.Evaluation
