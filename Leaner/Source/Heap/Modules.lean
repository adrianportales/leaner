import Leaner.Source.Heap.Functions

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
  for i in p.order do
    let m ← atIndex p.modules i
    discard <| phase i m.evaluate (← atIndex scopes i)
  let entry ← atIndex scopes 0
  editWorld fun w => { w with moduleScope := entry }
  return .undefined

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
