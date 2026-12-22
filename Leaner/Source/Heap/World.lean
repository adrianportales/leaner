import Leaner.Source.Heap.Code
import Leaner.Source.Heap.Cells
import Leaner.Source.Heap.Object
import Leaner.Source.Heap.Bytes
import Leaner.Source.Heap.Json
import Leaner.Source.Heap.Collection
import Leaner.Source.Heap.Regexp.Model

/-!
A realm records internal slots separately from ordinary properties. Replacing
a property cannot forge a brand or a call target. Captured lexical names
resolve to locations in the same realm as the caller, even on abrupt exit.
-/
namespace Leaner.Source.Heap

inductive Callable where
  | closure (index : Nat) (captured : Lexical) (home : Option Nat := none)
  | native (name : String) (constructable : Bool := false)
  | bound (target receiver : Val) (args : List Val) (constructable : Bool)

inductive IterKind where
  | keys | values | entries
  deriving DecidableEq, Repr

inductive PrivateMember where
  | field (value : Val)
  | method (id : Nat)
  | accessor (getter setter : Option Nat)
  deriving Repr

inductive Field where
  | field (k : Key) (initializerId : Option Nat)
  | staticBlock (id : Nat)
  deriving Repr

/-- Methods are installed as a group before any field initializer runs.
Both lists are accumulated in reverse order during class definition. -/
structure Elements where
  methods : List (Nat × PrivateMember) := []
  fields : List Field := []
  deriving Repr

structure ClassData where
  instances : Elements := {}
  statics : Elements := {}
  deriving Repr

inductive Abrupt where
  | returned (v : Val)
  | thrown (v : Val)
  | jump (target handlers : Nat)
  deriving Repr, DecidableEq

namespace Disposal

/-- The captured disposer is fixed at registration. An async fallback
adapts a synchronous method, and a nullish async binding still requests
an await. The arguments encode the private closure used by adopt. -/
inductive Resource where
  | call (isAsync : Bool) (method : Nat) (receiver : Val) (args : List Val)
  | fromSync (method : Nat) (receiver : Val)
  | empty
  deriving Repr, DecidableEq

/-- Resources are newest first. A normal completion needs no payload
here. The enclosing block retains its own normal value across disposal. -/
structure State where
  remaining : List Resource := []
  pending : Option Abrupt := none
  needsAwait : Bool := false
  hasAwaited : Bool := false
  deriving Repr, DecidableEq

/-- A move transfers the list itself. Retain a forwarding address for
registrations whose method getter reentered the stack and moved it. -/
inductive Stack where
  | pending (resources : List Resource)
  | moved (destination : Nat)
  | disposed
  deriving Repr, DecidableEq

end Disposal

structure Iterator where
  id : Nat
  next : Val
  deriving Repr, DecidableEq

structure Enumeration where
  target : Option Nat
  remaining : Option (List Key) := none
  seen : List Key := []
  deriving Repr

inductive Handler where
  | scope (outer : Lexical)
  | iterator (record : Option Iterator)
  /-- Errors during the next call, its await or reading done/value do not close. -/
  | asyncIterator (record : Iterator) (closePC : Nat) (stepping : Bool)
  | enumerate (record : Enumeration)
  | catchAt (pc : Nat) (outer : Lexical) (stack : List Val)
  | finallyAt (pc : Nat) (outer : Lexical) (stack : List Val)
  | restore (pending : Abrupt) (completion : Val)
  deriving Repr

inductive ResumeKind where
  | next | throwing | returning
  deriving Repr, DecidableEq, Inhabited

structure Sent where
  kind : ResumeKind := .next
  value : Val := .undefined
  deriving Repr

inductive DelegateStep where
  | forward | returning | missingReturn | missingThrow
  deriving Repr, DecidableEq

structure Frame where
  index : Nat := 0
  completion : Val := .undefined
  pc : Nat := 0
  stack : List Val := []
  scope : Lexical := []
  /-- The variable environment precedes body lexical declarations.
  None denotes the global object environment for Annex B publication. -/
  varScope : Option Lexical := none
  /-- Parameter initialization conflicts and blocked Annex B updates
  for the current non-strict eval activation. -/
  evalBarriers : List String := []
  skipLegacy : List String := []
  args : List Val := []
  handlers : List Handler := []
  generator : Option Nat := none
  asyncId : Option Nat := none
  sent : Sent := {}
  delegate : Option Iterator := none
  delegateStep : DelegateStep := .forward
  deriving Repr

inductive GeneratorState where
  | executing
  | paused (frame : Frame) (atStart : Bool)
  | completed

/-- A suspended synchronous helper needs exactly the state of its next
iteration. A missing limit means +∞. FlatMap may be partway through a
second iterator whose next method has also been captured. -/
inductive IteratorMode where
  | map (mapper : Val) (index : Nat)
  | filter (predicate : Val) (index : Nat)
  | flatMap (mapper : Val) (index : Nat) (inner : Option Iterator)
  | take (remaining : Option Nat)
  | drop (remaining : Option Nat)
  deriving Repr, DecidableEq

inductive IteratorState where
  | suspended (source : Iterator) (mode : IteratorMode) (started : Bool)
  /-- Remaining (iterable, opening method) pairs and the one active iterator. -/
  | concat (pending : List (Nat × Nat)) (current : Option Iterator)
  | executing
  | completed
  deriving Repr, DecidableEq

namespace Promises

structure Capability where
  promise : Val
  resolve : Val
  reject : Val
  deriving Repr, DecidableEq

inductive ArraySource where
  | iterable (it : Iterator)
  | arrayLike (source length : Nat)
  deriving Repr

/-- Array.fromAsync captures the iterator record or array-like length.
The referenced properties themselves remain live across awaits. -/
structure ArrayState where
  capability : Capability
  output : Nat
  source : ArraySource
  mapper : Val
  thisArg : Val
  index : Nat := 0
  deriving Repr

inductive ArrayAwait where
  | input (state : ArrayState)
  | mapped (state : ArrayState)
  | closing (capability : Capability) (reason : Val)
  deriving Repr

/-- Both handlers are registered together. Settlement selects one of them.
An await reaction resumes an existing context without a derived promise. -/
inductive Reaction where
  | handlers (capability : Capability) (onFulfilled onRejected : Option Val)
  | resume (contextId : Nat)
  | fromSync (capability : Capability) (done : Bool) (closeOnReject : Option Iterator)
  | moduleBody (index : Nat)
  | fromArray (continuation : ArrayAwait)
  | disposeJob (capability : Capability) (state : Disposal.State)
  deriving Repr

/-- Pending reactions are kept in reverse registration order. An empty
pending list means that no handler has been attached yet. -/
inductive Status where
  | pending (reactions : List Reaction)
  | fulfilled (value : Val)
  | rejected (reason : Val) (handled : Bool)
  deriving Repr

inductive Job where
  | thenable (promise : Nat) (receiver method : Val)
  | reaction (target : Reaction) (result : Except Val Val)
  | loadModule (index : Nat) (cap : Capability)
  | resolveImport (cap : Capability) (result : Except Val Val)
  deriving Repr

structure Jobs where
  front : List Job := []
  back : List Job := []
  deriving Repr

inductive Kind where
  | all | allSettled | any
  deriving Repr, DecidableEq

/-- The initial count reserves the unfinished iterator. An occupied
entry marks a completed element, including one resolved to undefined. -/
structure Group where
  kind : Kind
  capability : Capability
  remaining : Nat := 1
  entries : Array (Option Val) := #[]
  deriving Repr

/-- Private state for anonymous built-ins. The reject function refers to
its paired resolve function so both share a single AlreadyResolved flag. -/
inductive Callback where
  | resolve (promise : Nat) (used : Bool)
  | reject (resolveId : Nat)
  | executor (resolve reject : Val)
  | element (group index : Nat) (rejected : Bool)
  | onFinally (constructor handler : Val) (rejected : Bool)
  | restore (value : Val) (rejected : Bool)
  deriving Repr

end Promises

inductive ModuleStatus where
  | linked
  | visiting
  | waiting
  | running
  | done
  | failed (error : Val)
  deriving Repr, DecidableEq

structure ModuleState where
  status : ModuleStatus := .linked
  dfs : Nat := 0
  low : Nat := 0
  root : Option Nat := none
  pending : List Nat := []
  /-- Each import request wants its own member of a completed component. -/
  imports : List (Nat × Promises.Capability) := []
  deriving Repr

inductive AsyncTarget where
  | task (capability : Promises.Capability)
  | generator (id : Nat)
  | returning (id : Nat)

structure AsyncActivation where
  target : AsyncTarget
  suspended : Option Frame

structure AsyncRequest where
  sent : Sent
  capability : Promises.Capability

/-- Busy includes waiting for an await reaction or for an early return.
An idle generator with no remaining frame has completed. -/
structure AsyncGenerator where
  paused : Option Frame
  atStart : Bool := true
  busy : Bool := false
  front : List AsyncRequest := []
  back : List AsyncRequest := []

/-- A FinalizationRegistry cell. Each call to register creates a distinct
entry, even when all three fields coincide. -/
structure WeakRefs.Registration where
  target : Val
  heldValue : Val
  token : Option Val
  deriving Repr, DecidableEq

inductive Slot where
  /-- A null-prototype backing store for deletable eval variables.
  It is never exposed as the receiver of a source-level method call. -/
  | evalEnvironment
  | moduleNamespace (exports : List (Units × Binding))
  | generator (state : GeneratorState)
  | asyncGenerator (state : AsyncGenerator)
  | function (fn : Callable)
  /-- Target and handler are cleared together. The internal call and
  construct methods are fixed at creation, including after revocation. -/
  | proxy (objects : Option (Nat × Nat)) (canCall canConstruct : Bool)
  | revoker (proxy : Option Nat)
  | box (primitive : Val)
  | date (time : JS.Number)
  /-- Only a branded, frozen raw JSON object may emit the original text. -/
  | rawJSON (token : Json.Raw)
  | error (name : String)
  | buffer (b : Bytes.Buffer)
  | typed (buffer : Nat) (view : Bytes.TypedView)
  | view (buffer : Nat) (view : Bytes.DataView)
  | arrayIterator (target : Nat) (kind : IterKind) (cursor : Option Nat)
  | wrappedIterator (source : Iterator)
  | asyncFromSync (source : Iterator)
  | iteratorHelper (state : IteratorState)
  | stringIterator (rest : Units)
  | regexp (pattern : Regex.Pattern)
  | regexpIterator (matcher : Val) (text : Units) (global unicode done running : Bool)
  | promise (status : Promises.Status)
  | collection (brand : String) (table : Table)
  | collectionIterator (target : Nat) (kind : IterKind) (cursor : Option Nat)
  | weakRef (target : Val)
  | finalizationRegistry (callback : Nat) (cells : List WeakRefs.Registration)
  | disposable (isAsync : Bool) (state : Disposal.Stack)
  /-- A transient Reference Record held only by instructions. -/
  | superRef (parent receiver : Val)
  | arguments
  /-- Live formal parameter cells for a non-strict simple parameter list. -/
  | mappedArguments (entries : List (Key × Binding))

structure SymbolInfo where
  description : Option Units
  registered : Bool := false
  deriving Repr, DecidableEq

/-- Explicit host inputs keep executions reproducible. A caller can
quantify over clocks and random samples when stating a theorem. -/
structure Host where
  /-- Optional import.meta.url values, indexed by discovery order. -/
  moduleURLs : List (Nat × Units) := []
  clock : List Int := []
  random : List JS.Number := []
  deriving Repr, DecidableEq

structure World where
  host : Host := {}
  store : Store := {}
  cells : Cells := {}
  slots : HeapArray (Option Slot) := HeapArray.ofArray #[]
  /-- SharedArrayBuffer identities. All views use the same underlying
  buffer slot, and writing bytes preserves this internal brand. -/
  shared : List Nat := []
  symbols : Array SymbolInfo := #[]
  wellKnown : List (String × Nat) := []
  intrinsics : List (String × Nat) := []
  global : Nat := 0
  moduleScope : Lexical := []
  moduleEnvs : Array Lexical := #[]
  moduleStates : Array ModuleState := #[]
  evaluationOrder : Array Nat := #[]
  namespaces : Array Nat := #[]
  metaObjects : List (Nat × Nat) := []
  classes : List (Nat × ClassData) := []
  /-- Hidden tokens allocated afresh at each class evaluation. They
  cannot appear in descriptors, ownKeys or the global symbol registry. -/
  privateNames : List (Nat × Units) := []
  privateSlots : List ((Nat × Nat) × PrivateMember) := []
  templates : List ((Nat × Nat) × Nat) := []
  nativeNames : List (Nat × String) := []
  promiseJobs : Promises.Jobs := {}
  promiseCallbacks : Array (Option Promises.Callback) := #[]
  promiseGroups : Array Promises.Group := #[]
  asyncContexts : Array (Option AsyncActivation) := #[]
  /-- Arrays currently being converted to strings, for cyclic join. -/
  joining : List Nat := []
  setupError : Option String := none

namespace World

def alloc (w : World) (o : Object) (slot : Option Slot := none) : World × Nat :=
  let (store, id) := w.store.alloc o
  ({ w with store, slots := w.slots.push slot }, id)

def slot (w : World) (id : Nat) : Option Slot := w.slots[id]?.join

def update (w : World) (id : Nat) (slot : Slot) : World :=
  { w with slots := w.slots.setIfInBounds id (some slot) }

def callable (w : World) : Val → Option Callable
  | .obj id => match w.slot id with
    | some (.function fn) => some fn
    | some (.proxy _ true ctor) => some (.native "%Proxy%" ctor)
    | some (.revoker _) => some (.native "%ProxyRevoker%")
    | _ => none
  | _ => none

def hasCall (w : World) (v : Val) : Bool := (w.callable v).isSome

def intrinsic (w : World) (name : String) : Option Nat := w.intrinsics.lookup name

def proto (w : World) (name : String) : Option Nat := w.intrinsic (name ++ ".prototype")

def symbol (w : World) (info : SymbolInfo) : World × Nat :=
  ({ w with symbols := w.symbols.push info }, w.symbols.size)

def typeName (w : World) : Val → String
  | .prim v => v.typeName
  | .sym _ => "symbol"
  | .obj id => if w.hasCall (.obj id) then "function" else "object"

theorem alloc_slot (w : World) (o : Object) (s : Option Slot)
    (h : w.store.objects.size = w.slots.size) :
    (w.alloc o s).1.slot (w.alloc o s).2 = s := by
  simp only [alloc, Store.alloc, slot, h, HeapArray.getElem?_push_size]
  rfl

theorem alloc_preserves (w : World) (o : Object) (s : Option Slot)
    (h : w.store.objects.size = w.slots.size) :
    (w.alloc o s).1.store.objects.size = (w.alloc o s).1.slots.size := by
  simp [alloc, Store.alloc, h]

theorem update_here {w : World} {id : Nat} {old : Slot}
    (present : w.slot id = some old) (s : Slot) : (w.update id s).slot id = some s := by
  have bound : id < w.slots.size :=
    HeapArray.lt_of_present (Option.join_eq_some.mp present)
  simp [slot, update, Array.getElem?_setIfInBounds, bound]

theorem update_other (w : World) {id other : Nat} (different : id ≠ other) (s : Slot) :
    (w.update id s).slot other = w.slot other := by
  simp [slot, update, Array.getElem?_setIfInBounds, different]

end World

structure Context where
  program : Program
  world : World
  frame : Frame := {}

/-- A model limit cannot be turned into a JavaScript exception by catch. -/
inductive Signal where
  | abrupt (reason : Abrupt)
  | fault (f : Fault)
  | blocked (reason : String)
  deriving Repr, DecidableEq

def faultName : Fault → String
  | .referenceError => "ReferenceError"
  | .typeError => "TypeError"
  | .rangeError => "RangeError"
  | .syntaxError => "SyntaxError"
  | .uriError => "URIError"

end Leaner.Source.Heap
