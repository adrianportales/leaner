import Leaner.Source.Heap.Machine
import Leaner.Source.Heap.Objects
import Leaner.Source.Heap.Arrays
import Leaner.Source.Heap.Dates
import Leaner.Source.Heap.JsonObjects
import Leaner.Source.Heap.Maps
import Leaner.Source.Heap.WeakRefs
import Leaner.Source.Heap.RegexObjects
import Leaner.Source.Heap.Binary
import Leaner.Source.Heap.Atomics
import Leaner.Source.Heap.Strings
import Leaner.Source.Heap.IteratorHelpers
import Leaner.Source.Heap.Promises

/-!
Executable reference-aware ECMAScript modules. Each entry starts a fresh
realm. Use instantiate, start or resumeCall with a previous outcome's world
to examine persistent state and sequences of calls. The finite driver has
a proof bridge to complete executions over this bytecode.
-/
namespace Leaner.Source.Heap

private def setup : Realm.Setup Unit := do
  Realm.core
  Realm.methods "Object" Objects.statics
  Realm.methods "Object.prototype" Objects.methods
  Realm.getter "Object.prototype" "__proto__" true
  discard <| Realm.singleton "Reflect" Objects.reflectMethods
  discard <| Realm.add "Array.prototype" (.array (some (← Realm.ref "Object.prototype")))
  discard <| Realm.attach "Array" 1
  Realm.methods "Array" Arrays.statics
  ArrayFromAsync.setup
  Realm.methods "Array.prototype" Arrays.methods
  Realm.symbolAlias "Array.prototype" "iterator" "Array.prototype.values"
  Realm.species "Array"
  Realm.iteratorPrototype "Array"
  let unscopables ← Realm.add "%Array.unscopables%" {}
  for name in Arrays.unscopables do
    Realm.install unscopables (.name name) (.data (.bool true) true true true)
  Realm.install (← Realm.ref "Array.prototype") (.sym (← Realm.sym "unscopables"))
    (.data (.obj unscopables) false false true)
  Dates.setup
  Json.setup
  Maps.setup
  WeakRefs.setup
  RegexObjects.setup
  Binary.setup
  Atomics.setup
  Strings.setup
  Proxies.setup
  Generators.setup
  IteratorHelpers.setup
  Promises.setup
  AsyncIterators.setup
  Disposal.setup
  AsyncGenerators.setup
  let ctor ← Realm.native "AsyncFunction" "AsyncFunction" 1 true "Function"
  let proto ← Realm.literal "AsyncFunction.prototype" "Function.prototype"
  Realm.value ctor "prototype" (.obj proto) false false
  Realm.value proto "constructor" (.obj ctor) false
  Realm.tag "AsyncFunction.prototype" "AsyncFunction"

private def native : Native := fun name receiver args newTarget =>
  if "Object".toList.isPrefixOf name.toList || "Reflect.".toList.isPrefixOf name.toList then
    Objects.run name receiver args newTarget
  else if name == "Array.get @@species" then pure receiver
  else if Atomics.handles name then Atomics.run name receiver args newTarget
  else if Binary.handles name then Binary.run name receiver args newTarget
  else if name == "Array.fromAsync" then ArrayFromAsync.run name receiver args newTarget
  else if "Array".toList.isPrefixOf name.toList then Arrays.run name receiver args newTarget
  else if "Date".toList.isPrefixOf name.toList then Dates.run name receiver args newTarget
  else if "JSON.".toList.isPrefixOf name.toList then Json.run name receiver args newTarget
  else if "RegExp".toList.isPrefixOf name.toList then RegexObjects.run name receiver args newTarget
  else if "Proxy".toList.isPrefixOf name.toList then Proxies.run name receiver args newTarget
  else if Strings.handles name then Strings.run name receiver args newTarget
  else if name == "Function" || name == "AsyncFunction" ||
      name == "GeneratorFunction" || name == "AsyncGeneratorFunction" then
    dynamicFunction name args newTarget
  else if "Generator".toList.isPrefixOf name.toList then Generators.run name receiver args newTarget
  else if Disposal.handles name then Disposal.run name receiver args newTarget
  else if IteratorHelpers.handles name then IteratorHelpers.run name receiver args newTarget
  else if Promises.handles name then Promises.run name receiver args newTarget
  else if "AsyncGenerator".toList.isPrefixOf name.toList then
    AsyncGenerators.run name receiver args newTarget
  else if "Async".toList.isPrefixOf name.toList then AsyncIterators.run name receiver args newTarget
  else if WeakRefs.handles name then WeakRefs.run name receiver args newTarget
  else if ["Map", "Set", "Weak"].any (fun p => p.toList.isPrefixOf name.toList) then
    Maps.run name receiver args newTarget
  else coreNative name receiver args newTarget

private def built : World := Realm.build setup
private def librarySize := 605
#guard Realm.validLayout built librarySize

def initialWorld : World := Realm.indexed built librarySize

def engine : Runtime := ⟨initialWorld, native, Objects.copyData⟩

def instantiate := engine.instantiate
def entry := engine.entry
def awaitEntry := engine.awaitEntry

def entryWith (host : Host) (p : Program) (name : String) (args : List Value) : State :=
  Runtime.entry { engine with initial.host := host } p name args

def readExport (p : Program) (name : String) : State :=
  start p initialWorld do
    discard initializeModule
    exported p name

def run := engine.run
def observe := engine.observe

def Returns (s : State) (v : Val) : Prop :=
  ∃ w, engine.Observes s ⟨.returned v, w⟩

def Throws (s : State) (v : Val) : Prop :=
  ∃ w, engine.Observes s ⟨.threw v, w⟩

theorem returns_unique {s : State} {x y : Val} (hx : Returns s x) (hy : Returns s y) : x = y := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  cases Runtime.deterministic hx hy
  rfl

theorem returns_excludes_throw {s : State} {x y : Val} (hx : Returns s x) : ¬ Throws s y := by
  rintro ⟨_,hy⟩
  obtain ⟨_,hx⟩ := hx
  cases Runtime.deterministic hx hy

theorem returns_of_observe {n : Nat} {s : State} {v : Val}
    (h : observe n s = .returned v) : Returns s v := by
  unfold observe Runtime.observe at h
  split at h <;> try contradiction
  rename_i o edge
  obtain ⟨r,w⟩ := o
  cases r with
  | threw => contradiction
  | returned x =>
    cases h
    exact ⟨w, Runtime.sound edge⟩

theorem throws_of_observe {n : Nat} {s : State} {v : Val} {name : Option String}
    (h : observe n s = .threw v name) : Throws s v := by
  unfold observe Runtime.observe at h
  split at h <;> try contradiction
  rename_i o edge
  obtain ⟨r,w⟩ := o
  cases r with
  | returned => contradiction
  | threw x =>
    cases h
    exact ⟨w, Runtime.sound edge⟩

theorem observes_return {s : State} {v : Val} (h : Returns s v) :
    ∃ n, ∀ k, observe (n+k) s = .returned v := by
  obtain ⟨w,h⟩ := h
  obtain ⟨n,replay⟩ := Runtime.replay h
  refine ⟨n, fun k => ?_⟩
  unfold observe Runtime.observe
  rw [replay k]

end Leaner.Source.Heap
