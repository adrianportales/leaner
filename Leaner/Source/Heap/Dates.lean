import Leaner.Source.Heap.Dates.Locale

/-!
Date internal slots in the UTC host profile. Conversion hooks run in
source order. Setters retain the incoming time value across argument
conversion, even when the receiver is mutated by the hook. No host time
is consulted by Lean.
-/
namespace Leaner.Source.Heap.Dates

private def getters : List (String × Date.Get) :=
  [("getTime", .time), ("valueOf", .time), ("getTimezoneOffset", .timezoneOffset),
   ("toISOString", .isoString), ("toString", .string), ("toUTCString", .utcString),
   ("toDateString", .dateString), ("toTimeString", .timeString)] ++
  [("FullYear", Date.Get.fullYear), ("Month", .month), ("Date", .date), ("Day", .day),
   ("Hours", .hours), ("Minutes", .minutes), ("Seconds", .seconds),
   ("Milliseconds", .milliseconds)].flatMap fun (field, op) =>
     [("get" ++ field, op), ("getUTC" ++ field, op)]

private def setters : List (String × Nat × Date.Set) :=
  [("setTime", 1, .time)] ++
  [("FullYear", 3, Date.Set.fullYear), ("Month", 2, .month), ("Date", 1, .date),
   ("Hours", 4, .hours), ("Minutes", 3, .minutes), ("Seconds", 2, .seconds),
   ("Milliseconds", 1, .milliseconds)].flatMap fun (field, len, op) =>
     [("set" ++ field, len, op), ("setUTC" ++ field, len, op)]

private def localeMethods : List (String × Locale.Required) :=
  [("toLocaleString", .any), ("toLocaleDateString", .date), ("toLocaleTimeString", .time)]

def setup : Realm.Setup Unit := do
  discard <| Realm.constructor "Date" 7
  Realm.methods "Date" (Primitive.date ++ [("now",0)])
  Realm.methods "Date.prototype" (getters.map fun (name,_) => (name,0))
  Realm.methods "Date.prototype" (setters.map fun (name,len,_) => (name,len))
  Realm.methods "Date.prototype" [("toJSON",1), ("getYear",0), ("setYear",1)]
  Realm.alias "Date.prototype" "toGMTString" "Date.prototype.toUTCString"
  Realm.methods "Date.prototype" (localeMethods.map fun (name,_) => (name,0))
  Realm.symbolMethod "Date.prototype" "toPrimitive" 1 false

private def now : Eval JS.Number := do
  let time :: rest := (← world).host.clock | block "missing clock sample"
  if time.natAbs > 8640000000000000 then block "invalid clock sample"
  editWorld fun w => { w with host.clock := rest }
  return .ofInt time

private def numbers (args : List Val) (limit : Nat) : Eval (List Value) :=
  (args.take limit).mapM fun v => do return .number (← toNumber v)

private def constructTime (args : List Val) : Eval JS.Number := do
  match args with
  | [] => now
  | [v] =>
    if let .obj id := v then
      if let some (.date n) ← getSlot id then return n
    let primitive ← scalar (← toPrimitive v)
    let .number n ← checked (Date.construct [primitive]) | fault .typeError
    return n
  | _ =>
    let .number n ← checked (Date.construct (← numbers args 7)) | fault .typeError
    return n

private def toJSON (receiver : Val) : Eval Val := do
  let id ← toObject receiver
  let v ← toPrimitive (.obj id) .number
  if let .prim (.number n) := v then
    if !n.isFinite then return .null
  call (← getName id "toISOString") (.obj id)

private def method (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  if name == "toJSON" then return ← toJSON receiver
  let id ← requireObject receiver
  if name == "@@toPrimitive" then
    let hint := arg args
    if hint == .str "number" then return ← ordinaryPrimitive id false
    if hint == .str "string" || hint == .str "default" then return ← ordinaryPrimitive id true
    fault .typeError
  let some (.date old) ← getSlot id | fault .typeError
  if let some need := localeMethods.lookup name then return ← Locale.format need old args
  if let some op := getters.lookup name then return .prim (← checked (Date.get op (.number old)))
  if name == "getYear" then
    let y ← checked (Date.get .fullYear (.number old))
    return .prim (← checked (binary .sub y (.number (.ofNat 1900))))
  let mut value := Value.undefined
  if name == "setYear" then
    let y ← toNumber (arg args)
    let full := if y.isFinite && y.truncInt ≥ 0 && y.truncInt ≤ 99 then
      JS.Number.ofInt (1900 + y.truncInt) else y
    value ← checked (Date.set .fullYear (.number old) [.number full])
  else
    let some (len,op) := setters.lookup name | block ("unsupported Date method " ++ name)
    value ← checked (Date.set op (.number old) (← numbers args len))
    -- The early return for an invalid incoming time leaves in place
    -- any writes performed while converting the supplied arguments.
    if old.isNaN && op != .fullYear && op != .time then return .prim value
  let .number n := value | fault .typeError
  putSlot id (.date n)
  return .prim value

def run : Native := fun name receiver args newTarget => do
  match name with
  | "Date" =>
    if let some ctor := newTarget then
      let n ← constructTime args
      return .obj (← makeFrom ctor "Date" (some (.date n)))
    return .prim (← checked (Date.get .string (.number (← now))))
  | "Date.now" => return .prim (.number (← now))
  | "Date.parse" | "Date.UTC" => scalarBuiltin name receiver args newTarget
  | _ => method (name.drop "Date.prototype.".length) receiver args

private def localeFixture (p : Program) (time : JS.Number) : Context :=
  { program := p, world := {
      store.objects := HeapArray.ofArray #[{},{}]
      slots := HeapArray.ofArray #[some (.date time), none] } }

-- Receiver validation and the invalid-date return precede all observable
-- locale lookups. A Date prototype impostor carries no Date slot.
example (p : Program) (args : List Val) :
    let c := localeFixture p .nan
    run "Date.prototype.toLocaleString" (.obj 0) args none c = .ok (.str "Invalid Date") c ∧
    run "Date.prototype.toLocaleString" (.obj 1) args none c = .error (.fault .typeError) c := by
  intro c
  exact ⟨rfl, rfl⟩

-- Mutating the object while retrieving locales.length cannot change
-- which instant is formatted. The mutation itself remains in the world.
set_option maxRecDepth 16384 in
example (p : Program) :
    let c := localeFixture p .zero
    let changed := localeFixture p .nan
    ∃ k, run "Date.prototype.toLocaleDateString" (.obj 0) [.obj 1] none c =
        .suspend (.get 1 .length (.obj 1)) c k ∧
      k (.ok (.value (.nat 0))) changed = .ok (.str "1/1/1970") changed := by
  intro c changed
  refine ⟨_, rfl, ?_⟩
  dsimp only [c, changed]
  rfl

example (p : Program) :
    let c := localeFixture p .zero
    run "Date.prototype.toLocaleTimeString" (.obj 0) [.str "en-US-u-hc-h23"] none c =
      .ok (.str "00:00:00") c := by
  dsimp only
  rfl

end Leaner.Source.Heap.Dates
