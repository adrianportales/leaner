import Leaner.Source.Machine
import Leaner.Source.Env
import Leaner.Source.Operators
import Leaner.Source.StringOps
import Leaner.Source.ParsePrefix
import Leaner.Source.Decimal
import Leaner.Source.Radix
import Leaner.Source.Uri
import Leaner.Source.ArrayOps
import Leaner.Source.Vector
import Leaner.Source.Json
import Leaner.Source.TypedArray
import Leaner.Source.Regexp
import Leaner.Source.Date
import Leaner.Source.Keyed

/-!
Strict function bodies with primitive locals only. Expressions have no writes,
calls or loops, so one machine step may evaluate a whole expression. Statements
and loop back edges use the resumable machine. No source text parser is assumed.
-/
namespace Leaner.Source.Local

inductive Expr where
  | lit (v : Value)
  | read (name : String)
  | negated (e : Expr)
  | unary (op : UnaryOp) (e : Expr)
  | sameValue (left right : Expr)
  | numericIndex (base key : Expr)
  | parseInt (value radix : Expr)
  | parseFloat (value : Expr)
  | decimal (op : Decimal.Op) (receiver first : Expr)
  | toRadix (receiver first : Expr)
  | uriOp (op : Uri.Op) (value : Expr)
  | arrayOp (op : ArrayOp) (source : ArrayRef) (first second : Expr) (secondSupplied : Bool)
  | arrayLength (source : ArrayRef)
  /-- Exact private iterator bound. The source length property remains a Number. -/
  | arraySize (source : ArrayRef)
  | arrayIndex (source : ArrayRef) (index : Expr)
  | arrayOwn (source : ArrayRef) (key : Expr)
  | variadic (op : Variadic) (args : ArrayRef)
  | arrayApply (op : ArrayOp) (source args : ArrayRef)
  | jsonValue (value : Expr)
  | jsonArray (source : ArrayRef)
  | jsonRecord (fields : List (List UInt16 × String))
  | ownKey (keys : List (List UInt16)) (key : Expr)
  | primitiveOwn (base key : Expr)
  | typed (kind : TypedArray.Kind) (value : Expr)
  | regexTest (pattern : Regexp.Pattern) (input : Expr)
  | dateNew (args : ArrayRef)
  | dateUTC (args : ArrayRef)
  | dateParse (text : Expr)
  | dateGet (op : Date.Get) (time : Expr)
  | dateSet (op : Date.Set) (time : Expr) (args : ArrayRef)
  | collection (query : Collection.Query)
  | stringOp (op : StringOp) (receiver first second : Expr)
  | bin (op : BinOp) (left right : Expr)
  /-- Exponentiation restricted to a BigInt literal on the right. -/
  | powBigInt (base : Expr) (exponent : Int)
  | andThen (left right : Expr)
  | orElse (left right : Expr)
  | coalesce (left right : Expr)
  | comma (left right : Expr)
  | choose (test yes no : Expr)
  deriving Repr, DecidableEq

/-- Arithmetic operands evaluate left to right. Logical operators short
circuit and preserve the selected operand, including its original type. -/
def Expr.eval (env : Env) : Expr → Except Fault Value
  | .lit v => .ok v
  | .read name => env.read name
  | .negated e => do return .bool (!(← e.eval env).truthy)
  | .unary op e => do Leaner.Source.unary op (← e.eval env)
  | .parseInt value radix => do
    let x ← value.eval env
    let r ← radix.eval env
    ParsePrefix.parseInt x r
  | .parseFloat value => do ParsePrefix.parseFloat (← value.eval env)
  | .decimal op receiver first => do
    let value ← receiver.eval env
    let arg ← first.eval env
    Decimal.apply op value arg
  | .toRadix receiver first => do
    let value ← receiver.eval env
    let arg ← first.eval env
    Radix.apply value arg
  | .uriOp op value => do Uri.apply op (← value.eval env)
  | .arrayOp op source first second supplied => do
    let a ← first.eval env
    let b ← second.eval env
    let values ← source.read env
    op.apply values a b supplied
  | .arrayLength source => do return .number (.ofNat (← source.read env).length)
  | .arraySize source => do return .bigint (Int.ofNat (← source.read env).length)
  | .variadic op args => do op.apply (← args.read env)
  | .arrayApply op source args => do
    let xs ← args.read env
    op.apply (← source.read env) (xs[0]?.getD .undefined) (xs[1]?.getD .undefined) (xs.length ≥ 2)
  | .arrayIndex source index => do
    let key ← index.eval env
    return ArrayRef.item (← source.read env) key
  | .arrayOwn source key => do
    let name := (← key.eval env).text
    return .bool (ArrayRef.has (← source.read env).length name)
  | .jsonValue value => do Json.stringify (← value.eval env)
  | .jsonArray source => do Json.array (← source.read env)
  | .jsonRecord fields => do
    let values ← fields.mapM fun (key, slot) => do return (key, ← env.read slot)
    Json.record values
  | .ownKey keys key => do return .bool (keys.contains (← key.eval env).text)
  | .typed kind value => do TypedArray.convert kind (← value.eval env)
  | .regexTest pattern input => do Regexp.test pattern (← input.eval env)
  | .dateNew args => do Date.construct (← args.read env)
  | .dateUTC args => do Date.utc (← args.read env)
  | .dateParse text => do Date.parse (← text.eval env)
  | .dateGet op time => do Date.get op (← time.eval env)
  | .dateSet op time args => do Date.set op (← time.eval env) (← args.read env)
  | .collection query => query.eval env
  | .primitiveOwn base key => do
    let v ← base.eval env
    let name := (← key.eval env).text
    if v.nullish then throw .typeError
    let .string units := v | return .bool false
    return .bool (ArrayRef.has units.length name)
  | .stringOp op receiver first second => do
    let value ← receiver.eval env
    let a ← first.eval env
    let b ← second.eval env
    op.apply value a b
  | .numericIndex l r => do
    let base ← l.eval env
    let key ← r.eval env
    Leaner.Source.numericIndex base key
  | .sameValue l r => do
    let x ← l.eval env
    let y ← r.eval env
    return .bool (decide (x = y))
  | .bin op l r => do
    let x ← l.eval env
    let y ← r.eval env
    binary op x y
  | .powBigInt base exponent => do
    let .bigint x ← base.eval env | throw .typeError
    if exponent < 0 then throw .rangeError
    return .bigint (x ^ exponent.toNat)
  | .andThen l r => do
    let x ← l.eval env
    if x.truthy then r.eval env else return x
  | .orElse l r => do
    let x ← l.eval env
    if x.truthy then return x else r.eval env
  | .coalesce l r => do
    let x ← l.eval env
    if x.nullish then r.eval env else return x
  | .comma l r => do
    let _ ← l.eval env
    r.eval env
  | .choose g y n => do
    if (← g.eval env).truthy then y.eval env else n.eval env

theorem Expr.coalesce_value (env : Env) (x : Value) (r : Expr) :
    (coalesce (.lit x) r).eval env =
      if x.nullish then r.eval env else .ok x := by rfl

/-- Discarding the first operand never suppresses an abrupt completion. -/
theorem Expr.comma_fault {env : Env} {l : Expr} {f : Fault}
    (h : l.eval env = .error f) (r : Expr) :
    (comma l r).eval env = .error f := by
  rw [eval, h]
  rfl

example : (Expr.coalesce (.lit (.bool false)) (.read "absent")).eval .empty =
    .ok (.bool false) := rfl
example : (Expr.coalesce (.lit .null) (.read "absent")).eval .empty =
    .error .referenceError := rfl
example : (Expr.unary .voidOp (.read "absent")).eval .empty = .error .referenceError := rfl
example : (Expr.comma (.lit .null) (.lit (.bigint 3))).eval .empty = .ok (.bigint 3) := rfl
example : (Expr.bin .gt (.read "absent") (.unary .plus (.lit (.bigint 1)))).eval .empty =
    .error .referenceError := rfl

/-- Branches, loop bodies and exception clauses denote braced statement
lists. For `forLet`, the update assigns the header binding. For `forLoop`,
the enclosing scope supplies all bindings and the update is a lowered
statement. Combine catch and finally by wrapping tryCatch in tryFinally. -/
inductive Stmt where
  | skip
  | evaluate (e : Expr)
  | declare (name : String) (writable : Bool) (init : Expr)
  /-- A switch instantiates every case binding before testing cases. -/
  | reserve (name : String) (writable : Bool)
  /-- Reaching a lexical declaration in a selected case initializes its cell. -/
  | initialize (name : String) (value : Expr)
  | assign (name : String) (value : Expr)
  | makeArray (dest : ArrayRef) (source : ArraySource)
  | makeCollection (dest : ArrayRef) (source : Collection.Build)
  | seq (first rest : Stmt)
  | block (body : Stmt)
  | branch (guard : Expr) (yes no : Stmt)
  | switchDo (body : Stmt)
  | whileDo (guard : Expr) (body : Stmt)
  | doWhile (body : Stmt) (guard : Expr)
  | forLet (name : String) (init guard update : Expr) (body : Stmt)
  | forLoop (guard : Expr) (body update : Stmt)
  | breakLoop
  | continueLoop
  /-- Consecutive labels directly wrap their target statement. -/
  | label (name : String) (body : Stmt)
  | breakTo (name : String)
  | continueTo (name : String)
  | ret (value : Expr)
  | throwValue (value : Expr)
  | raise (fault : Fault)
  | tryCatch (body handler : Stmt)
  | tryFinally (body cleanup : Stmt)
  /-- Module definitions wrap the entry together, enabling mutual recursion.
  The body may refer to direct module names but captures no local cells. -/
  | withFunction (name : String) (params : List String) (body rest : Stmt)
  /-- The lowerer resolves the callee statically and supplies a fresh,
  initialized, writable temporary for the result. -/
  | call (dest name : String) (args : List Expr)
  /-- A call with a materialized list of actual arguments. The callee
  can read the original list independently of its mutable parameters. -/
  | callArray (dest name : String) (args : ArrayRef)
  deriving Repr, DecidableEq

/-- Instantiate the whole lexical scope before its first statement.
Declarations nested inside another block belong to its own frame. -/
def Stmt.bindings : Stmt → List (String × Bool)
  | .declare n w _ | .reserve n w => [(n, w)]
  | .seq l r => l.bindings ++ r.bindings
  | .label _ body => body.bindings
  | _ => []

private def Stmt.iterationTarget : Stmt → Bool
  | .label _ body => body.iterationTarget
  | .whileDo .. | .doWhile .. | .forLet .. | .forLoop .. => true
  | _ => false

/-- Active label names paired with whether they denote an iteration.
Only consecutive labels on the loop itself may target it with continue. -/
private def Stmt.validIn (canBreak inLoop : Bool) (labels : List (String × Bool)) : Stmt → Bool
  | .seq l r =>
    decide (((l.bindings ++ r.bindings).map Prod.fst).Nodup) &&
      l.validIn canBreak inLoop labels && r.validIn canBreak inLoop labels
  | .block b => b.validIn canBreak inLoop labels
  | .branch _ y n | .tryCatch y n | .tryFinally y n =>
    y.validIn canBreak inLoop labels && n.validIn canBreak inLoop labels
  | .switchDo b => b.validIn true inLoop labels
  | .whileDo _ b | .doWhile b _ | .forLet _ _ _ _ b => b.validIn true true labels
  | .forLoop _ b u => b.validIn true true labels && u.validIn false false []
  | .withFunction _ params body rest =>
    decide (params ++ body.bindings.map Prod.fst).Nodup &&
      body.validIn false false [] && rest.validIn canBreak inLoop labels
  | .breakLoop => canBreak
  | .continueLoop => inLoop
  | .label name body =>
    !labels.any (·.1 == name) &&
      body.validIn canBreak inLoop ((name, body.iterationTarget) :: labels)
  | .breakTo name => labels.any (·.1 == name)
  | .continueTo name => labels.contains (name, true)
  | _ => true

/-- Check early errors even in unreachable statements. Names in the tree
are assumed to be syntactically valid strict identifiers. A switch provides
a break target, while continue still needs an enclosing loop. -/
def Stmt.valid (inLoop : Bool) (s : Stmt) : Bool := s.validIn inLoop inLoop []

inductive Completion where
  | normal
  | returned (v : Value)
  | thrown (fault : Fault)
  | thrownValue (v : Value)
  | breaking
  | continuing
  | breakingTo (name : String)
  | continuingTo (name : String)
  deriving Repr, DecidableEq

inductive Event where
  | returned (v : Value)
  | threw (fault : Fault)
  | threwValue (v : Value)
  deriving Repr, DecidableEq

abbrev Update := Option (String × Expr)

inductive Kont where
  | halt
  | next (rest : Stmt) (k : Kont)
  | scope (k : Kont)
  | switchExit (k : Kont)
  | labelled (name : String) (k : Kont)
  | iteration (guard : Expr) (body : Stmt) (update : Update) (k : Kont)
  | forIteration (guard : Expr) (body update : Stmt) (k : Kont)
  | handle (handler : Stmt) (k : Kont)
  | cleanup (body : Stmt) (k : Kont)
  | resume (pending : Completion) (k : Kont)
  | definition (name : String) (params : List String) (body : Stmt) (k : Kont)
  | callReturn (caller : Env) (dest : String) (k : Kont)
  deriving Repr, DecidableEq

/-- Only module definitions are shared across calls. A caller's locals,
including its own parameters, cannot be read by a callee. -/
def Kont.lookup (name : String) : Kont → Option (List String × Stmt)
  | .halt => none
  | .definition key params body k =>
    if name = key then some (params, body) else k.lookup name
  | .scope k | .switchExit k | .labelled _ k | .next _ k | .iteration _ _ _ k | .forIteration _ _ _ k
  | .handle _ k | .cleanup _ k | .resume _ k | .callReturn _ _ k => k.lookup name

private def Kont.hasLabel (name : String) : Kont → Bool
  | .labelled key k => key == name || k.hasLabel name
  | _ => false

/-- ECMA-262 §14.7.1.1. An outer loop's label is invisible to an inner
iteration. The for-let header adds exactly one frame before its labels. -/
def Kont.loopContinues (k : Kont) (update : Update) : Completion → Bool
  | .normal | .continuing => true
  | .continuingTo name =>
    match update, k with
    | some _, .scope outer => outer.hasLabel name
    | _, _ => k.hasLabel name
  | _ => false

/-- Simple parameters in strict mode are writable, and missing arguments
bind undefined. Extra arguments have already been evaluated. -/
def bindParams : List String → List Value → Env
  | [], _ => .empty
  | param :: params, vs =>
    .bind param true (some (vs.head?.getD .undefined)) (bindParams params vs.tail)

inductive State where
  | exec (env : Env) (s : Stmt) (k : Kont)
  | guard (env : Env) (test : Expr) (body : Stmt) (update : Update) (k : Kont)
  | unwind (env : Env) (c : Completion) (k : Kont)
  | done
  deriving Repr, DecidableEq

def enter (env : Env) (s : Stmt) (k : Kont) : State :=
  .exec (env.enter s.bindings) s (.scope k)

def start (s : Stmt) : Option State :=
  if s.valid false then some (enter .empty s .halt) else none

private def change (env : Env) (k : Kont) (action : Except Fault Env) : State :=
  match action with
  | .ok updated => .unwind updated .normal k
  | .error f => .unwind env (.thrown f) k

/-- A lowered case branch adds a synthetic scope above the shared switch
bindings. Locate the nearest binding across these scopes and initialize
it exactly once. An initialized shadow prevents access to outer cells. -/
def initReserved (env : Env) (name : String) (v : Value) : Except Fault Env :=
  match env with
  | .empty => .error .referenceError
  | .scope outer => Except.map .scope (initReserved outer name v)
  | .vector key xs rest => Except.map (.vector key xs) (initReserved rest name v)
  | .bind key writable cell rest =>
    if key = name then env.init name v
    else Except.map (.bind key writable cell) (initReserved rest name v)

private def execute (env : Env) (k : Kont) : Stmt → State
  | .skip | .reserve _ _ => .unwind env .normal k
  | .evaluate e =>
    match e.eval env with
    | .ok _ => .unwind env .normal k
    | .error f => .unwind env (.thrown f) k
  | .declare name _ e => change env k (do env.init name (← e.eval env))
  | .initialize name e => change env k (do initReserved env name (← e.eval env))
  | .assign name e => change env k (do env.write name (← e.eval env))
  | .makeArray dest source => change env k (do dest.write env (← source.eval env))
  | .makeCollection dest source => change env k (do dest.write env (← source.eval env))
  | .seq s rest => .exec env s (.next rest k)
  | .block body => enter env body k
  | .switchDo body => enter env body (.switchExit k)
  | .branch g y n =>
    match g.eval env with
    | .ok v => enter env (if v.truthy then y else n) k
    | .error f => .unwind env (.thrown f) k
  | .whileDo g body => .guard env g body none k
  | .doWhile body g => enter env body (.iteration g body none k)
  | .forLet name init g update body =>
    let localEnv := env.enter [(name, true)]
    match (do localEnv.init name (← init.eval localEnv)) with
    | .ok frame => .guard frame g body (some (name, update)) (.scope k)
    | .error f => .unwind env (.thrown f) k
  | .forLoop g body update =>
    match g.eval env with
    | .error f => .unwind env (.thrown f) k
    | .ok v =>
      if v.truthy then enter env body (.forIteration g body update k)
      else .unwind env .normal k
  | .breakLoop => .unwind env .breaking k
  | .continueLoop => .unwind env .continuing k
  | .label name body => .exec env body (.labelled name k)
  | .breakTo name => .unwind env (.breakingTo name) k
  | .continueTo name => .unwind env (.continuingTo name) k
  | .ret e =>
    match e.eval env with
    | .ok v => .unwind env (.returned v) k
    | .error f => .unwind env (.thrown f) k
  | .throwValue e =>
    match e.eval env with
    | .ok v => .unwind env (.thrownValue v) k
    | .error f => .unwind env (.thrown f) k
  | .raise fault => .unwind env (.thrown fault) k
  | .tryCatch body handler => enter env body (.handle handler k)
  | .tryFinally body cleanup => enter env body (.cleanup cleanup k)
  | .withFunction name params body rest => enter env rest (.definition name params body k)
  | .call dest name args =>
    -- §13.3.6. Resolve the callee before evaluating all arguments, in order.
    match k.lookup name with
    | none => .unwind env (.thrown .referenceError) k
    | some (params, body) =>
      match args.mapM (Expr.eval env) with
      | .error f => .unwind env (.thrown f) k
      | .ok vs => enter (bindParams params vs) body (.callReturn env dest k)
  | .callArray dest name args =>
    match k.lookup name with
    | none => .unwind env (.thrown .referenceError) k
    | some (params, body) =>
      match args.read env with
      | .error f => .unwind env (.thrown f) k
      | .ok vs => enter (.vector "#actual" vs (bindParams params vs)) body (.callReturn env dest k)

/-- Refresh the loop cell before the update. The body frame has already
been removed, so updates see the header variable and surviving outer writes. -/
private def advance (env : Env) : Update → Except Fault Env
  | none => .ok env
  | some (name, update) => do
    let value ← env.read name
    let fresh ← (env.leave.enter [(name, true)]).init name value
    fresh.write name (← update.eval fresh)

private def silent (s : State) : Option (List Event × State) := some ([], s)

def step : State → Option (List Event × State)
  | .exec env s k => silent (execute env k s)
  | .guard env g body update k =>
    match g.eval env with
    | .error f => silent (.unwind env (.thrown f) k)
    | .ok v =>
      if v.truthy then silent (enter env body (.iteration g body update k))
      else silent (.unwind env .normal k)
  | .unwind env c (.scope k) => silent (.unwind env.leave c k)
  | .unwind env .breaking (.switchExit k) => silent (.unwind env .normal k)
  | .unwind env c (.switchExit k) => silent (.unwind env c k)
  | .unwind env (.breakingTo name) (.labelled target k) =>
    silent (.unwind env (if name = target then .normal else .breakingTo name) k)
  | .unwind env c (.labelled _ k) => silent (.unwind env c k)
  | .unwind env .normal (.next rest k) => silent (.exec env rest k)
  | .unwind env c (.next _ k) => silent (.unwind env c k)
  | .unwind env c (.iteration g body update k) =>
    if k.loopContinues update c then
      match advance env update with
      | .ok frame => silent (.guard frame g body update k)
      | .error f => silent (.unwind env (.thrown f) k)
    else
      match c with
      | .breaking => silent (.unwind env .normal k)
      | _ => silent (.unwind env c k)
  | .unwind env c (.forIteration g body update k) =>
    -- §14.7.4.3. Only normal completion and continue reach the update.
    -- A throwing update bypasses the next guard through the .next rule.
    if k.loopContinues none c then silent (enter env update (.next (.forLoop g body update) k))
    else
      match c with
      | .breaking => silent (.unwind env .normal k)
      | _ => silent (.unwind env c k)
  | .unwind env c (.handle handler k) =>
    -- §14.15.3. A binding-free catch handles both kinds of throw.
    match c with
    | .thrown _ | .thrownValue _ => silent (enter env handler k)
    | _ => silent (.unwind env c k)
  | .unwind env c (.cleanup body k) => silent (enter env body (.resume c k))
  | .unwind env .normal (.resume pending k) => silent (.unwind env pending k)
  | .unwind env c (.resume _ k) => silent (.unwind env c k)
  | .unwind env c (.definition _ _ _ k) => silent (.unwind env c k)
  | .unwind _ c (.callReturn caller dest k) =>
    match c with
    | .normal => silent (change caller k (caller.write dest .undefined))
    | .returned v => silent (change caller k (caller.write dest v))
    | .thrown _ | .thrownValue _ => silent (.unwind caller c k)
    -- No loop-control edge may cross a function boundary, even in a
    -- manually constructed state that bypasses Stmt.valid.
    | .breaking | .continuing | .breakingTo _ | .continuingTo _ => none
  | .unwind _ .normal .halt => some ([.returned .undefined], .done)
  | .unwind _ (.returned v) .halt => some ([.returned v], .done)
  | .unwind _ (.thrown f) .halt => some ([.threw f], .done)
  | .unwind _ (.thrownValue v) .halt => some ([.threwValue v], .done)
  | .unwind _ _ .halt | .done => none

def machine : Machine State Event := ⟨step, .done, rfl⟩

/-- Calls are ordinary machine transitions. The caller is saved before
the callee starts, and recursive calls consume the same shared budget. -/
theorem call_enter {k : Kont} {env : Env} {name : String} {params : List String}
    {body : Stmt} {args : List Expr} {vs : List Value} (dest : String)
    (resolved : k.lookup name = some (params, body))
    (evaluated : args.mapM (Expr.eval env) = .ok vs) :
    machine.step (.exec env (.call dest name args) k) =
      some ([], enter (bindParams params vs) body (.callReturn env dest k)) := by
  simp [machine, step, execute, silent, resolved, evaluated]

/-- Rejection by static checks is distinct from every runtime completion. -/
def Observes (s : Stmt) (xs : List Event) : Prop :=
  ∃ initial, start s = some initial ∧ machine.Executes initial xs

theorem Observes.unique {s : Stmt} {xs ys : List Event}
    (left : Observes s xs) (right : Observes s ys) : xs = ys := by
  obtain ⟨i, hi, h⟩ := left
  obtain ⟨j, hj, h'⟩ := right
  rw [hi] at hj
  cases hj
  exact h.unique h'

theorem observes_iff (s : Stmt) (xs : List Event) :
    Observes s xs ↔ ∃ n, (start s).map (machine.run n) = some (xs, .done) := by
  constructor
  · rintro ⟨i, hi, h⟩
    obtain ⟨n, replay⟩ := h.replay
    exact ⟨n, by rw [hi]; exact congrArg some (replay 0)⟩
  · rintro ⟨n, h⟩
    cases he : start s with
    | none => simp [he] at h
    | some i =>
      rw [he] at h
      exact ⟨i, he, Machine.run_sound (Option.some.inj h)⟩

end Leaner.Source.Local
