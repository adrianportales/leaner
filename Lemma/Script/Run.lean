import Lemma.Script.Eval
import Lemma.Script.Functions
import Lemma.Source.Env
import Lemma.Source.Operators

namespace Lemma.Script.Functions
open Source

-- A top-level function sees the script's live bindings, never the caller's
-- parameters or block locals. Save only the locals when suspending a call.
structure Scope where
  locals : Env
  globals : Env

private def declarations (body : List Stmt) : List (String × Bool) :=
  body.filterMap fun
    | .declare _ name writable _ => some (name, writable)
    | _ => none

-- Env.read reports ReferenceError for both missing names and uninitialized
-- cells. Only a genuinely absent name can resolve to a declared function.
private def bound (name : String) : Env → Bool
  | .empty => false
  | .bind key _ _ rest => key == name || bound name rest
  | .scope rest | .vector _ _ rest => bound name rest

private def Scope.lookup (env : Scope) (name : String) : Option (Except Fault Value) :=
  if bound name env.locals then some (env.locals.read name)
  else if bound name env.globals then some (env.globals.read name)
  else if name == "undefined" then some (.ok .undefined)
  else none

private def Scope.store (env : Scope) (name : String) (v : Value) (initializing : Bool) :
    Except Fault Scope := do
  if bound name env.locals then
    return { env with locals := ← env.locals.update name v initializing }
  return { env with globals := ← env.globals.update name v initializing }

inductive Kont where
  | neg
  | choose (yes no : List Stmt)
  | print (next : List Stmt)
  | discard (next : List Stmt)
  | store (name : String) (initializing : Bool) (next : List Stmt)
  | write (name : String)
  | leave (next : List Stmt)
  | right (span : Span) (op : Op) (rhs : Term)
  | apply (span : Span) (op : BinOp) (lhs : Value)
  | invoke (callee : Option Decl)
  | resume (caller : Env)

inductive Control where
  | ready (body : List Stmt) (env : Scope) (stack : List Kont)
  | eval (term : Term) (env : Scope) (stack : List Kont)
  | value (v : Value) (env : Scope) (stack : List Kont)
  | done
  | threw (fault : Fault)
  | rejected (diagnostic : Diagnostic)

-- Nested f(x) = x + x can double a string on each call within the
-- step budget. Check every computed value before passing it to a caller.
def maxStringUnits := 16384

def step (host : Host) (ds : List Decl) : Control → Option (List Event × Control)
  | .done | .threw _ | .rejected _ => none
  | .ready [] _ [] => some ([], .done)
  | .ready [] env (.leave next :: rest) =>
    some ([], .ready next { env with locals := env.locals.leave } rest)
  | .ready [] env (.resume caller :: rest) =>
    some ([], .value .undefined { env with locals := caller } rest)
  | .ready [] _ _ => none
  | .ready (stmt :: next) env k =>
    match stmt with
    | .empty _ => some ([], .ready next env k)
    | .block _ body =>
      let locals := env.locals.enter (declarations body)
      some ([], .ready body { env with locals } (.leave next :: k))
    | .declare _ name _ init =>
      let stack := Kont.store name true next :: k
      match init with
      | none => some ([], .value .undefined env stack)
      | some e => some ([], .eval e env stack)
    | .branch _ condition yes no =>
      let alternatives := Kont.choose (yes :: next) (no.toList ++ next)
      some ([], .eval condition env (alternatives :: k))
    -- Skip pending block tails, keeping their bindings for the return expression.
    | .ret _ result =>
      let caller := k.dropWhile (· matches .leave _)
      match result with
      | none => some ([], .ready [] env caller)
      | some e => some ([], .eval e env caller)
    | .discard _ call => some ([], .eval call env (.discard next :: k))
    | .print _ arg =>
      match host with
      | .missing => some ([], .threw .referenceError)
      | .console => some ([], .eval arg env (.print next :: k))
  | .eval e env k =>
    match e with
    | .number _ n => some ([], .value (.number (.ofNat n)) env k)
    | .string _ units => some ([], .value (.string units) env k)
    | .boolean _ b => some ([], .value (.bool b) env k)
    | .nullLit _ => some ([], .value .null env k)
    | .assign span name op rhs =>
      let write := Kont.write name :: k
      if !(bound name env.locals || bound name env.globals) then
        if op != .set && name != "undefined" && !ds.any (·.name == name) then
          some ([], .threw .referenceError)
        else some ([], .rejected ⟨.unsupported, span, "assignment requires a lexical binding"⟩)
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
        | _ => some ([], .threw .referenceError)
    | .group _ arg => some ([], .eval arg env k)
    | .neg _ arg => some ([], .eval arg env (.neg :: k))
    | .binary span op l r => some ([], .eval l env (.right span op r :: k))
    | .ref span name =>
      match env.lookup name with
      | some (.ok v) => some ([], .value v env k)
      | some (.error err) => some ([], .threw err)
      | none =>
        if ds.any (·.name == name) then
          some ([], .rejected ⟨.unsupported, span, "function values require direct calls"⟩)
        else some ([], .threw .referenceError)
    | .call _ name arg =>
      -- Resolve first. A parameter shadows a declaration, but even a
      -- non-callable value requires argument evaluation before TypeError.
      match env.lookup name with
      | some (.ok _) => some ([], .eval arg env (.invoke none :: k))
      | some (.error err) => some ([], .threw err)
      | none =>
        match ds.find? (·.name == name) with
        | none => some ([], .threw .referenceError)
        | some d => some ([], .eval arg env (.invoke (some d) :: k))
  | .value v env k =>
    match k with
    | .neg :: rest => some ([], .value (.bool (!v.truthy)) env rest)
    | .choose yes no :: rest => some ([], .ready (if v.truthy then yes else no) env rest)
    | .right span op r :: rest =>
      let fn : BinOp := match op with | .add => .add | .mul => .mul
      some ([], .eval r env (.apply span fn v :: rest))
    | .write name :: rest =>
      match env.store name v false with
      | .ok updated => some ([], .value v updated rest)
      | .error err => some ([], .threw err)
    | .apply span fn l :: rest =>
      match binary fn l v with
      | .error err => some ([], .threw err)
      | .ok (.string units) =>
        if units.length > maxStringUnits then
          some ([], .rejected ⟨.limit, span, "string exceeds 16384 code units"⟩)
        else some ([], .value (.string units) env rest)
      | .ok result => some ([], .value result env rest)
    | .invoke none :: _ => some ([], .threw .typeError)
    | .invoke (some d) :: rest =>
      let param := Env.bind d.param true (some v) .empty
      let locals := param.enter (declarations d.body)
      some ([], .ready d.body { env with locals } (.resume env.locals :: rest))
    | .resume caller :: rest => some ([], .value v { env with locals := caller } rest)
    | .store name initializing next :: rest =>
      match env.store name v initializing with
      | .ok updated => some ([], .ready next updated rest)
      | .error err => some ([], .threw err)
    | .discard next :: rest => some ([], .ready next env rest)
    | .print next :: rest =>
      let resume := Control.ready next env rest
      match v with
      | .undefined => some ([.undefined], resume)
      | .string units => some ([.string units], resume)
      | .bool b => some ([.boolean b], resume)
      | .number n => some ([.log n], resume)
      | _ => some ([], .threw .typeError)
    | .leave _ :: _ | [] => none

def machine (host : Host) (ds : List Decl) : Machine Control Event :=
  ⟨step host ds, .done, rfl⟩

private theorem bound_enter (outer : Env) (names : List (String × Bool)) (name : String)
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
theorem step_temporal_dead_zone (host : Host) (ds : List Decl) (outer globals : Env)
    (names : List (String × Bool)) (name : String) (span : Span) (k : List Kont)
    (h : name ∈ names.map Prod.fst) :
    step host ds (.eval (.ref span name) ⟨outer.enter names, globals⟩ k) =
      some ([], .threw .referenceError) := by
  simp [step, Scope.lookup, bound_enter outer names name h, Env.read_enter, h]

/-- Once the condition has a value, selecting a branch consumes one step.
The remaining run depends only on the selected arm, even if fuel runs out. -/
theorem run_choose (host : Host) (ds : List Decl) (fuel : Nat) (v : Value)
    (env : Scope) (yes no : List Stmt) (rest : List Kont) :
    (machine host ds).run (fuel + 1) (.value v env (.choose yes no :: rest)) =
    (machine host ds).run fuel (.ready (if v.truthy then yes else no) env rest) := by
  rfl

/-- Finishing a function body restores the caller and supplies undefined. -/
theorem run_fallthrough (host : Host) (ds : List Decl) (fuel : Nat)
    (env : Scope) (caller : Env) (rest : List Kont) :
    (machine host ds).run (fuel + 1) (.ready [] env (.resume caller :: rest)) =
    (machine host ds).run fuel (.value .undefined { env with locals := caller } rest) := by
  rfl

def evaluate (host : Host) (fuel : Nat) (script : ScriptBody) : Except Diagnostic Outcome :=
  let env : Scope := ⟨.empty, Env.empty.enter (declarations script.body)⟩
  let (events, state) := (machine host script.decls).run fuel (.ready script.body env [])
  match state with
  | .done => .ok ⟨events, .normal⟩
  | .threw fault => .ok ⟨events, .threw fault⟩
  | .rejected d => .error d
  | _ => .ok ⟨events, .exhausted⟩

end Lemma.Script.Functions

namespace Lemma.Script

def runFileBytes (bytes : List UInt8) (host : Host) (fuel : Nat) : Except Diagnostic Outcome := do
  match ← parseFile bytes with
  | .arithmetic p => return evaluate host fuel p
  | .functions p => Functions.evaluate host fuel p

end Lemma.Script
