import Lemma.Script.Eval
import Lemma.Script.Functions
import Lemma.Script.Data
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
  if bound name env.locals then some (env.locals.read name)
  else if bound name env.globals then some (env.globals.read name)
  else if name == "undefined" then some (.ok (.primitive .undefined))
  else none

private def Scope.store (env : Scope) (name : String) (v : Datum) (initializing : Bool) :
    Except Fault Scope := do
  if bound name env.locals then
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
    else (errorConstructor name).map Constructor.native

inductive Abrupt where
  | raised (v : Datum)
  | returned (v : Datum)

inductive Callback where
  | named (callee : Decl)
  | anonymous (body : List Stmt) (ownStrict : Bool)
  | nonCallable

inductive Kont where
  | hostArgs (name : String) (pending : List Term) (rev : List Datum) (next : List Stmt)
  | neg
  | choose (yes no : List Stmt)
  | print (span : Span) (next : List Stmt)
  | discard (next : List Stmt)
  | unpack (actions : Pattern) (initializing : Bool) (parents : List Datum)
  | beginBody (body : List Stmt)
  | beginCatch (body : List Stmt)
  | collect (array : Bool) (key : String) (tail : List (String × Term)) (rev : List (String × Datum))
  | property (span : Span) (key : String)
  | write (name : String)
  | leave (next : List Stmt)
  | right (span : Span) (op : Op) (rhs : Term)
  | apply (span : Span) (op : BinOp) (lhs : Datum)
  | invoke (callee : Option Decl)
  | resume (caller : Bindings) (strict : Bool)
  | raise
  | returning
  | handler (target : Pattern) (body : List Stmt)
  | finalize (body : List Stmt) (next : List Stmt)
  | pending (reason : Abrupt)
  | construct (span : Span) (id : Constructor)
  | setField (key : String) (next : List Stmt)
  | finishCtor
  | testCtor (rhs : Term)
  | checkInstance (lhs : Datum)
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
  | .leave _ => .abrupt reason { env with locals := env.locals.leave } rest
  | .resume caller strict =>
    let outer := { env with locals := caller, strict }
    match reason with
    | .raised _ => .abrupt reason outer rest
    | .returned v => .value v outer rest
  | .finishCtor =>
    match reason with
    | .returned v => .value v env (.finishCtor :: rest)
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
    (receiver : Option Datum := none) : Control :=
  let resumeStack := Kont.resume env.locals env.strict :: rest
  let (outer, cont) := match receiver with
    | none => (Env.empty, resumeStack)
    | some obj => (Env.bind "this" true (some obj) .empty, Kont.finishCtor :: resumeStack)
  let locals := outer.enter ((names d.param).map (·, true))
  let stack := Kont.unpack d.param true [] :: .beginBody d.body :: cont
  .value arg { env with locals, strict := d.strict } stack

private def construct (ds : List Decl) (span : Span) (id : Constructor) (arg : Datum)
    (env : Scope) (rest : List Kont) : Control :=
  let serial := env.nextId
  let env := { env with nextId := serial + 1 }
  match id with
  | .declared name =>
    match ds.find? (·.name == name) with
    | none => .rejected ⟨.unsupported, span, "unknown constructor"⟩
    | some d => invoke d arg env rest (some (.constructed id serial []))
  | .native _ | .derived .. =>
    match arg with
    | .primitive msg =>
      let units := if msg == .undefined then [] else msg.text
      .value (.constructed id serial [("message", .primitive (.string units))]) env rest
    | _ => .rejected ⟨.unsupported, span, "aggregate error message"⟩
  | .test262 =>
    let msg := if arg.truthy then arg else .primitive (.string [])
    .value (.constructed id serial [("message", msg)]) env rest

-- Nested f(x) = x + x can double a string on each call within the
-- step budget. Check every computed value before passing it to a caller.
def maxStringUnits := 16384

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
      | some xs => .value (.array xs) env next
      | none => raiseFault env rest .typeError
    | .requireObject =>
      if v.nullish then raiseFault env rest .typeError else .value v env next
    | .element i =>
      match v with
      | .array xs => select (xs[i]?.getD (.primitive .undefined))
      | _ => raiseFault env rest .typeError
    | .get span key =>
      match v.property key with
      | some child => select child
      | none => .rejected ⟨.unsupported, span, "unsupported property lookup"⟩
    | .arrayRest i =>
      match v with
      | .array xs => select (.array (xs.drop i))
      | _ => raiseFault env rest .typeError
    | .objectRest keys => select (v.excluding keys)
    | .pop =>
      match parents with
      | p :: ps => .value p env (.unpack tail initializing ps :: rest)
      | [] => raiseFault env rest .typeError

-- Evaluate every literal element before the first pattern write. Reversed
-- object fields also make the final definition of a duplicate key win.
private def collect (array : Bool) (pending : List (String × Term))
    (rev : List (String × Datum)) (env : Scope) (k : List Kont) : Control :=
  match pending with
  | [] =>
    let result := if array then Datum.array (rev.reverse.map Prod.snd) else Datum.object rev
    .value result env k
  | (key, expr) :: tail => .eval expr env (.collect array key tail rev :: k)

def step (host : Host) (ds : List Decl) : Control → Option (List Event × Control)
  | .done | .abrupt _ _ [] | .rejected _ | .hostCall .. => none
  | .abrupt _ _ (.hostGuard .. :: _) => none
  | .abrupt reason env (frame :: rest) => some ([], unwind reason env frame rest)
  | .ready [] env (.handler .. :: rest) => some ([], .ready [] env rest)
  | .ready [] env (.finalize body next :: rest) => some ([], enterBlock body env rest next)
  | .ready [] env (.pending reason :: rest) => some ([], .abrupt reason env rest)
  | .ready [] env (.finishCtor :: rest) => some ([], .value (.primitive .undefined) env (.finishCtor :: rest))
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
    | .setField span key rhs =>
      if bound "this" env.locals then some ([], .eval rhs env (.setField key next :: k))
      else some ([], .rejected ⟨.unsupported, span, "field assignment requires a constructor"⟩)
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
    | .literal _ array items => some ([], collect array items [] env k)
    | .property span base key => some ([], .eval base env (.property span key :: k))
    | .assign span name op rhs =>
      let write := Kont.write name :: k
      if !(bound name env.locals || bound name env.globals) && name != "undefined" then
        if (resolveCtor env ds name).isSome || (op == .set && !env.strict) then
          some ([], .rejected ⟨.unsupported, span, "assignment requires a lexical binding"⟩)
        else if op == .set then
          -- PutValue on an unresolvable strict reference follows RHS evaluation.
          some ([], .eval rhs env write)
        else some ([], raiseFault env k .referenceError)
      else if op == .set then some ([], .eval rhs env write)
      else
        -- Capture the left value before evaluating any RHS side effects.
        match env.lookup name with
        | some (.ok old) =>
          match op with
          | .binary fn => some ([], .eval rhs env (.apply span fn old :: write))
          | _ =>
            let skip := match op with
              | .logicalAnd => !old.truthy
              | .logicalOr => old.truthy
              | .nullish => !old.nullish
              | _ => false
            if skip then some ([], .value old env k)
            else some ([], .eval rhs env write)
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
        | none => some ([], raiseFault env k .referenceError)
    | .errorClass span name base =>
      match env.lookup base, resolveCtor env ds base with
      | some (.error err), _ => some ([], raiseFault env k err)
      | _, some (.native fault) => some ([], .value (.ctor (.derived name fault)) env k)
      | _, _ => some ([], .rejected ⟨.unsupported, span, "expected a native error base"⟩)
    | .instanceOf _ lhs rhs => some ([], .eval lhs env (.testCtor rhs :: k))
    | .call span name arg | .construct span name arg =>
      -- Resolve before argument evaluation, even when the argument
      -- overwrites a constructor alias or throws before invocation.
      match env.lookup name, resolveCtor env ds name with
      | some (.error err), _ => some ([], raiseFault env k err)
      | none, none =>
        if e matches .construct .. then
          some ([], .rejected ⟨.unsupported, span, "unknown constructor"⟩)
        else some ([], raiseFault env k .referenceError)
      | _, none => some ([], .eval arg env (.invoke none :: k))
      | _, some id =>
        let frame := match e, id with
          | .call .., .derived .. => Kont.invoke none
          | .call .., .declared fn => Kont.invoke (ds.find? (·.name == fn))
          | _, _ => Kont.construct span id
        some ([], .eval arg env (frame :: k))
  | .value v env k =>
    match k with
    | .hostStart .. :: _ | .hostGuard .. :: _ => none
    | .raise :: rest => some ([], .abrupt (.raised v) env rest)
    | .returning :: rest => some ([], .abrupt (.returned v) env rest)
    | .construct span id :: rest => some ([], construct ds span id v env rest)
    | .testCtor rhs :: rest => some ([], .eval rhs env (.checkInstance v :: rest))
    | .checkInstance lhs :: rest =>
      match v with
      | .ctor expected =>
        let matchesCtor := match lhs with
          | .constructed actual .. => actual == expected || actual.nativeBase.any fun base =>
              expected == .native base || expected == .native .genericError
          | _ => false
        some ([], .value (.primitive (.bool matchesCtor)) env rest)
      | _ => some ([], raiseFault env rest .typeError)
    | .setField key next :: rest =>
      match env.locals.read "this" with
      | .ok (.constructed id serial fields) =>
        let obj := Datum.constructed id serial ((key, v) :: fields)
        match env.locals.write "this" obj with
        | .ok locals => some ([], .ready next { env with locals } rest)
        | .error err => some ([], raiseFault env rest err)
      | _ => none
    | .finishCtor :: rest =>
      match v with
      | .primitive _ =>
        match env.locals.read "this" with
        | .ok obj => some ([], .value obj env rest)
        | .error err => some ([], raiseFault env rest err)
      | _ => some ([], .value v env rest)
    | .hostArgs name [] rev next :: rest =>
      some ([], .hostCall name (v :: rev).reverse next env rest)
    | .hostArgs name (arg :: args) rev next :: rest =>
      some ([], .eval arg env (.hostArgs name args (v :: rev) next :: rest))
    | .unpack actions initializing parents :: rest =>
      some ([], unpack ds v env rest initializing parents actions)
    | .collect array key tail rev :: rest =>
      some ([], collect array tail ((key, v) :: rev) env rest)
    | .property span key :: rest =>
      if v.nullish then some ([], raiseFault env k .typeError)
      else match v.property key with
        | some result => some ([], .value result env rest)
        | none => some ([], .rejected ⟨.unsupported, span, "unsupported property lookup"⟩)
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
    | .invoke none :: _ => some ([], raiseFault env k .typeError)
    | .invoke (some d) :: rest => some ([], invoke d v env rest)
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
theorem step_temporal_dead_zone (host : Host) (ds : List Decl) (outer globals : Bindings) (strict : Bool) (serial : Nat)
    (names : List (String × Bool)) (name : String) (span : Span) (k : List Kont)
    (h : name ∈ names.map Prod.fst) :
    step host ds (.eval (.ref span name) ⟨outer.enter names, globals, strict, serial⟩ k) =
      some ([], raiseFault ⟨outer.enter names, globals, strict, serial⟩ k .referenceError) := by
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
  let env : Scope := ⟨.empty, (Env.empty : Bindings).enter (declarations script.body), script.strict, 0⟩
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
