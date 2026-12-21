import Leaner.Source.Heap.World

/-!
Actions can pause at every implicit or explicit call. The transition
relation stores the rest of the current action until the request finishes.
All continuations receive the *new* store, including on exceptions. No
nested evaluator or fuel parameter is needed for invoking an accessor.
-/
namespace Leaner.Source.Heap

inductive Hint where
  | defaultHint | string | number
  deriving DecidableEq, Repr

def Hint.name : Hint → String
  | .defaultHint => "default"
  | .number => "number"
  | .string => "string"

inductive Request where
  | runJob
  | moduleComplete (index : Nat) (result : Except Val Val)
  | loadModule (index : Nat) (cap : Promises.Capability)
  | fromArray (continuation : Promises.ArrayAwait) (result : Except Val Val)
  | disposeJob (capability : Promises.Capability) (state : Disposal.State) (result : Except Val Val)
  | call (fn receiver : Val) (args : List Val) (newTarget : Option Val)
  | enterUser (frame : Frame)
  | primitive (v : Val) (hint : Hint)
  | get (id : Nat) (k : Key) (receiver : Val)
  | set (id : Nat) (k : Key) (value receiver : Val)
  | define (id : Nat) (k : Key) (d : Descriptor)
  | delete (id : Nat) (k : Key)
  | has (id : Nat) (k : Key)
  | own (id : Nat) (k : Key)
  | keys (id : Nat)
  | prototype (id : Nat)
  | setPrototype (id : Nat) (proto : Option Nat)
  | extensible (id : Nat)
  | preventExtensions (id : Nat)

inductive Reply where
  | value (v : Val)
  | own (p : Option Property)
  | keys (ks : List Key)

inductive Progress (α : Type) where
  | ok (value : α) (ctx : Context)
  | error (exit : Signal) (ctx : Context)
  | suspend (q : Request) (ctx : Context) (resume : Except Signal Reply → Context → Progress α)

def Eval (α : Type) := Context → Progress α

variable {α β : Type}

def Progress.bind (f : α → Eval β) : Progress α → Progress β
  | .ok a ctx => f a ctx
  | .error exit ctx => .error exit ctx
  | .suspend q ctx k => .suspend q ctx (fun r c => bind f (k r c))

instance : Monad Eval where
  pure a := fun c => .ok a c
  bind act f := fun c => (act c).bind f

instance : MonadStateOf Context Eval where
  get := fun c => .ok c c
  set c := fun _ => .ok () c
  modifyGet f := fun c =>
    let (a, c') := f c
    .ok a c'

def Progress.recover (f : Signal → Eval α) : Progress α → Progress α
  | .ok a ctx => .ok a ctx
  | .error (.blocked why) ctx => .error (.blocked why) ctx
  | .error exit ctx => f exit ctx
  | .suspend q ctx k => .suspend q ctx (fun r c => recover f (k r c))

instance : MonadExceptOf Signal Eval where
  throw e := fun c => .error e c
  tryCatch act f := fun c => (act c).recover f

def request (q : Request) : Eval Reply := fun c =>
  .suspend q c fun r ctx => match r with
    | .ok v => .ok v ctx
    | .error e => .error e ctx

def block (reason : String) : Eval α := throw (.blocked reason)
def fault (f : Fault) : Eval α := throw (.fault f)
def abrupt (a : Abrupt) : Eval α := throw (.abrupt a)

def checked : Except Fault α → Eval α
  | .ok a => pure a
  | .error f => fault f

def askValue (q : Request) : Eval Val := do
  let .value v ← request q | block "expected a value"
  return v

def askBool (q : Request) : Eval Bool := do
  let .prim (.bool v) ← askValue q | block "expected a Boolean"
  return v

def world : Eval World := fun c => .ok c.world c
def frame : Eval Frame := fun c => .ok c.frame c
def program : Eval Program := fun c => .ok c.program c
def editWorld (f : World → World) : Eval Unit :=
  modify fun c => { c with world := f c.world }
def editFrame (f : Frame → Frame) : Eval Unit :=
  modify fun c => { c with frame := f c.frame }
def editStore (f : Store → Store × Bool) : Eval Bool :=
  modifyGet fun c =>
    let (store, ok) := f c.world.store
    (ok, { c with world.store := store })

def alloc (o : Object) (slot : Option Slot := none) : Eval Nat :=
  modifyGet fun c =>
    let (w, id) := c.world.alloc o slot
    (id, { c with world := w })

def make (className := "Object") (slot : Option Slot := none) : Eval Nat := do
  alloc { proto := (← world).proto className } slot

def putSlot (id : Nat) (s : Slot) : Eval Unit := editWorld (·.update id s)
def getSlot (id : Nat) : Eval (Option Slot) := do return (← world).slot id
def getIntrinsic (name : String) : Eval Nat := do
  let some id := (← world).intrinsic name | block ("missing intrinsic " ++ name)
  return id
def wellKnown (name : String) : Eval Key := do
  let some id := (← world).wellKnown.lookup name | block ("missing symbol " ++ name)
  return .sym id

def call (fn receiver : Val) (args : List Val := []) : Eval Val :=
  askValue (.call fn receiver args none)

def construct (fn : Val) (args : List Val := []) (newTarget : Option Val := none) : Eval Val :=
  askValue (.call fn .undefined args (some (newTarget.getD fn)))

def callable (v : Val) : Eval Bool := do return (← world).hasCall v

def requireCallable (v : Val) : Eval Nat := do
  let .obj id := v | fault .typeError
  if !(← callable v) then fault .typeError
  return id

def requireObject : Val → Eval Nat
  | .obj id => pure id
  | _ => fault .typeError

def requireProto : Val → Eval (Option Nat)
  | .obj id => pure (some id)
  | .null => pure none
  | _ => fault .typeError

def getKey (id : Nat) (k : Key) (receiver : Option Val := none) : Eval Val :=
  askValue (.get id k (receiver.getD (.obj id)))
def getName (id : Nat) (name : String) : Eval Val := getKey id (.name name)
def hasKey (id : Nat) (k : Key) : Eval Bool := askBool (.has id k)
def own (id : Nat) (k : Key) : Eval (Option Property) := do
  let .own p ← request (.own id k) | block "expected a property"
  return p
def keys (id : Nat) : Eval (List Key) := do
  let .keys ks ← request (.keys id) | block "expected property keys"
  return ks
def prototype (id : Nat) : Eval (Option Nat) := do requireProto (← askValue (.prototype id))
def define (id : Nat) (k : Key) (d : Descriptor) : Eval Bool := askBool (.define id k d)
def ensure (ok : Bool) : Eval Unit := if ok then pure () else fault .typeError
def createData (id : Nat) (k : Key) (v : Val) : Eval Unit := do
  ensure (← define id k (.data v))
def setKey (id : Nat) (k : Key) (v : Val) (receiver : Option Val := none) : Eval Unit := do
  ensure (← askBool (.set id k v (receiver.getD (.obj id))))
def deleteKey (id : Nat) (k : Key) : Eval Unit := do ensure (← askBool (.delete id k))

def arg (args : List Val) (i : Nat := 0) : Val := args[i]?.getD .undefined
def Key.index (i : Nat) : Key := .name (toString i)
def protoValue (id : Option Nat) : Val := (id.map Val.obj).getD .null

theorem request_resumes (q : Request) (ctx : Context) :
    request q ctx = .suspend q ctx (fun r c => match r with
      | .ok v => .ok v c
      | .error e => .error e c) := rfl

theorem blocked_cannot_recover (f : Signal → Eval α) (why : String) (c : Context) :
    Progress.recover f (.error (.blocked why) c) = .error (.blocked why) c := rfl

end Leaner.Source.Heap
