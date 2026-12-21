import Leaner.Source.Machine
import Leaner.Source.Heap.Instructions
import Leaner.Source.Heap.Proxies
import Leaner.Source.Heap.ArrayFromAsync
import Leaner.Source.Heap.Disposal

/-!
A deterministic small-step machine. The machine carries pending actions
across calls and always resumes them in the resulting world. The only
observable event is the terminal completion *including* its heap. A blocked
state and a finite prefix have no successful completion of their own.

The tail-recursive driver is proved equivalent to the generic runner, so
a completed run witnesses the unbounded relation and all longer runs agree.
-/
namespace Leaner.Source.Heap

structure Runtime where
  initial : World
  native : Native
  copyData : CopyData

inductive Result where
  | returned (v : Val)
  | threw (v : Val)
  deriving Repr, DecidableEq, Inhabited

structure Outcome where
  result : Result
  world : World

def Outcome.errorName (o : Outcome) : Option String := do
  let .threw (.obj id) := o.result | none
  let .error name ← o.world.slot id | none
  return name

abbrev Response := Except Signal Reply
abbrev Resume := Response → Context → Progress Reply

inductive Control where
  | fetch
  | perform (q : Request)
  | deliver (response : Response)
  | unwind (reason : Abrupt)

structure Caller where
  frame : Frame
  pending : List Resume

inductive State where
  | running (ctx : Context) (ctrl : Control) (pending : List Resume) (callers : List Caller)
  | blocked (why : String) (ctx : Context)
  | done

inductive Tick where
  | advance (next : State)
  | finish (outcome : Outcome)
  | stuck

private def progress (p : Progress Reply) (pending : List Resume) (callers : List Caller) : Tick :=
  match p with
  | .ok r ctx =>
    let ctrl := if pending.isEmpty then Control.fetch else .deliver (.ok r)
    .advance (.running ctx ctrl pending callers)
  | .error (.blocked why) ctx => .advance (.blocked why ctx)
  | .error e ctx => .advance (.running ctx (.deliver (.error e)) pending callers)
  | .suspend q ctx k => .advance (.running ctx (.perform q) (k :: pending) callers)

private def deliver (ctx : Context) (r : Response) (callers : List Caller) : Tick :=
  match r with
  | .ok _ => .advance (.running ctx .fetch [] callers)
  | .error (.abrupt reason) => .advance (.running ctx (.unwind reason) [] callers)
  | .error (.blocked why) => .advance (.blocked why ctx)
  | .error (.fault f) =>
    let name := faultName f
    let (w, id) := ctx.world.alloc { proto := ctx.world.proto name } (some (.error name))
    .advance (.running { ctx with world := w } (.unwind (.thrown (.obj id))) [] callers)

private def complete (ctx : Context) (r : Result) (callers : List Caller) : Tick :=
  match callers with
  | [] => .finish ⟨r, ctx.world⟩
  | c :: cs =>
    let response : Response := match r with
      | .returned v => .ok (.value v)
      | .threw v => .error (.abrupt (.thrown v))
    .advance (.running { ctx with frame := c.frame } (.deliver response) c.pending cs)

private def Abrupt.pop : Abrupt → Abrupt
  | .jump pc n => .jump pc (n - 1)
  | a => a

private def unwind (ctx : Context) (a : Abrupt) (callers : List Caller) : Tick := Id.run do
  if let .jump pc 0 := a then
    return .advance (.running { ctx with frame.pc := pc } .fetch [] callers)
  let h :: rest := ctx.frame.handlers | return match a with
    | .returned v => complete ctx (.returned v) callers
    | .thrown v => complete ctx (.threw v) callers
    | .jump .. => .advance (.blocked "jump leaves function" ctx)
  let c := { ctx with frame.handlers := rest }
  let next := a.pop
  match h with
  | .scope scope =>
    return .advance (.running { c with frame.scope := scope } (.unwind next) [] callers)
  | .catchAt pc scope stack =>
    if let .thrown v := a then
      let f := { c.frame with pc, scope, stack := v :: stack, completion := .undefined }
      return .advance (.running { c with frame := f } .fetch [] callers)
  | .finallyAt pc scope stack =>
    let f := { c.frame with
      pc, scope, stack, completion := .undefined
      handlers := .restore next c.frame.completion :: rest }
    return .advance (.running { c with frame := f } .fetch [] callers)
  | .iterator (some it) =>
    return progress (it.closeAbrupt (.abrupt next) c) [] callers
  | .asyncIterator it pc false =>
    let f := { c.frame with
      pc, stack := .obj it.id :: c.frame.stack
      handlers := .restore next c.frame.completion :: rest }
    return .advance (.running { c with frame := f } .fetch [] callers)
  | .asyncIterator _ _ true => pure ()
  | .restore .. | .iterator none | .enumerate _ => pure ()
  return .advance (.running c (.unwind next) [] callers)

def Runtime.perform (rt : Runtime) (q : Request) : Eval Reply := do
  match q with
  | .runJob => return .value (.bool (← Promises.runJob AsyncTasks.resume))
  | .moduleComplete index result =>
    Modules.complete index result
    return .value .undefined
  | .loadModule index cap =>
    Modules.load index cap
    return .value .undefined
  | .fromArray k result =>
    ArrayFromAsync.resume k result
    return .value .undefined
  | .disposeJob cap state result =>
    Disposal.resume cap state result
    return .value .undefined
  | .call fn receiver args newTarget => return .value (← Proxies.invoke rt.native fn receiver args newTarget)
  | .primitive v hint => return .value (← primitiveAction v hint)
  | .enterUser _ => block "call frame entered out of sequence"
  | _ => Proxies.action q

def Runtime.tick (rt : Runtime) : State → Tick
  | .done | .blocked .. => .stuck
  | .running c ctrl ks cs =>
    match ctrl with
    | .fetch => progress (Instructions.fetch rt.copyData c) ks cs
    | .perform (.enterUser frame) =>
      .advance (.running { c with frame } .fetch [] (⟨c.frame, ks⟩ :: cs))
    | .perform q => progress (rt.perform q c) ks cs
    | .deliver r => match ks with
      | [] => deliver c r cs
      | k :: rest => progress (k r c) rest cs
    | .unwind a => unwind c a cs

def Runtime.machine (rt : Runtime) : Machine State Outcome where
  step s := match rt.tick s with
    | .advance t => some ([], t)
    | .finish o => some ([o], .done)
    | .stuck => none
  done := .done
  terminal := rfl

def Runtime.run (rt : Runtime) : Nat → State → List Outcome × State
  | 0, s => ([], s)
  | n+1, s => match rt.tick s with
    | .advance t => rt.run n t
    | .finish o => ([o], .done)
    | .stuck => ([], s)

theorem Runtime.run_eq (rt : Runtime) (n : Nat) (s : State) :
    rt.run n s = rt.machine.run n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have terminal : rt.machine.run n .done = ([], .done) := by cases n <;> rfl
    rw [run, Machine.run]
    have step : rt.machine.step s = match rt.tick s with
      | .advance t => some ([], t)
      | .finish o => some ([o], .done)
      | .stuck => none := rfl
    rw [step]
    cases rt.tick s <;> simp [terminal, ih]

def Runtime.Observes (rt : Runtime) (s : State) (o : Outcome) : Prop :=
  rt.machine.Executes s [o]

theorem Runtime.deterministic {rt : Runtime} {s : State} {x y : Outcome}
    (hx : rt.Observes s x) (hy : rt.Observes s y) : x = y :=
  (List.cons.inj (Machine.Executes.unique hx hy)).1

theorem Runtime.sound {rt : Runtime} {n : Nat} {s : State} {o : Outcome}
    (h : rt.run n s = ([o], .done)) : rt.Observes s o := by
  rw [run_eq] at h
  exact Machine.run_sound h

theorem Runtime.replay {rt : Runtime} {s : State} {o : Outcome} (h : rt.Observes s o) :
    ∃ n, ∀ k, rt.run (n+k) s = ([o], .done) := by
  obtain ⟨n, hn⟩ := Machine.Executes.replay h
  exact ⟨n, fun k => (rt.run_eq _ _).trans (hn k)⟩

theorem Runtime.blocked_no_result (rt : Runtime) (why : String) (ctx : Context) (o : Outcome) :
    ¬ rt.Observes (.blocked why ctx) o := by
  intro h
  obtain ⟨n, hn⟩ := replay h
  specialize hn 0
  rw [Nat.add_zero] at hn
  cases n <;> simp [run, tick] at hn

def start (p : Program) (w : World) (action : Eval Val) : State :=
  let c : Context := { program := p, world := w }
  let endAction : Resume := fun r ctx => match r with
    | .ok (.value v) => .error (.abrupt (.returned v)) ctx
    | .ok _ => .error (.blocked "invalid entry result") ctx
    | .error e => .error e ctx
  let beginAction : Resume := fun _ ctx => (Reply.value <$> action) ctx
  match w.setupError with
  | some message => .blocked message c
  | none => .running c (.deliver (.ok (.value .undefined))) [beginAction, endAction] []

def initializeModule : Eval Val := do
  if !(← program).modules.isEmpty then return ← Modules.instantiate
  let global := (← world).global
  let receiver := if (← program).script then Val.obj global else .undefined
  let scope ← bindValue [] "*this*" false (some receiver)
  if (← program).asyncMain then return ← AsyncTasks.settle (← AsyncTasks.start { scope })
  askValue (.enterUser { scope })

def exported (p : Program) (name : String) : Eval Val := do
  let some localName := p.exports.lookup name | block ("unknown export " ++ name)
  if p.script then return ← getName (← world).global localName
  checked ((← world).cells.read (← world).moduleScope localName)

def Runtime.instantiate (rt : Runtime) (p : Program) : State := start p rt.initial initializeModule

def Runtime.entry (rt : Runtime) (p : Program) (name : String) (args : List Value) : State :=
  start p rt.initial do
    discard initializeModule
    call (← exported p name) .undefined (args.map Val.prim)

def resumeCall (p : Program) (w : World) (name : String) (args : List Val) : State :=
  start p w do call (← exported p name) .undefined args

def drain (p : Program) (w : World) : State := start p w do
  AsyncTasks.drain
  return .undefined

def awaitResult (p : Program) (w : World) (value : Val) : State :=
  start p w (AsyncTasks.waitFor value)

def awaitCall (p : Program) (w : World) (name : String) (args : List Val) : State :=
  start p w do AsyncTasks.waitFor (← call (← exported p name) .undefined args)

def Runtime.awaitEntry (rt : Runtime) (p : Program) (name : String) (args : List Value) : State :=
  start p rt.initial do
    discard initializeModule
    AsyncTasks.waitFor (← call (← exported p name) .undefined (args.map Val.prim))

inductive Observation where
  | returned (v : Val)
  | threw (v : Val) (errorName : Option String)
  | blocked (reason : String)
  | exhausted
  deriving Repr, DecidableEq, Inhabited

def Runtime.observe (rt : Runtime) (fuel : Nat) (s : State) : Observation :=
  match rt.run fuel s with
  | ([o], .done) => match o.result with
    | .returned v => .returned v
    | .threw v => .threw v o.errorName
  | (_, .blocked why _) => .blocked why
  | _ => .exhausted

end Leaner.Source.Heap
