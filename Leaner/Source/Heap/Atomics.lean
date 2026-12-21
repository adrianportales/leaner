import Leaner.Source.Heap.Binary

/-!
ECMA-262 2025 §§25.2 and 25.4, restricted to a single agent. Each
SharedArrayBuffer owns one shared data block. There is no structured
cloning, external memory access or concurrent execution. All writes use
the live buffer slot, with implicit zeroes above the current length.

Two details follow the corrections in the living ECMA-262 draft.
DoWait uses the byte index returned by ValidateAtomicAccess directly.
RevalidateAtomicAccess checks the last byte of the requested element.

The agent permits synchronous waits and supports lock-free 1, 2, 4 and
8 byte accesses. Only immediate wait outcomes are modeled. Waiting for
a timer, a notification or an asynchronous promise blocks evaluation.
Consequently there are no queued waiters in any continuing execution.
-/
namespace Leaner.Source.Heap.Atomics

open TypedArray

inductive Access where
  | load | store | add | sub | bitAnd | bitOr | bitXor | exchange | compareExchange
  deriving Repr, DecidableEq

private inductive Method where
  | access (op : Access)
  | isLockFree | notify | wait (asynchronous : Bool)

private def rows : List (String × Nat × Method) :=
  [("load", 2, .access .load), ("store", 3, .access .store), ("add", 3, .access .add),
   ("sub", 3, .access .sub), ("and", 3, .access .bitAnd), ("or", 3, .access .bitOr),
   ("xor", 3, .access .bitXor), ("exchange", 3, .access .exchange),
   ("compareExchange", 4, .access .compareExchange), ("isLockFree", 1, .isLockFree),
   ("wait", 4, .wait false), ("waitAsync", 4, .wait true), ("notify", 3, .notify)]

private def dispatch := rows.map fun (key, _, op) => ("Atomics." ++ key, op)

/-- Install after Binary.setup in the same realm. -/
def setup : Realm.Setup Unit := do
  discard <| Realm.constructor "SharedArrayBuffer" 1
  Realm.species "SharedArrayBuffer"
  let proto := "SharedArrayBuffer.prototype"
  Realm.getter proto "byteLength"
  Realm.methods proto [("slice", 2)]
  Realm.getter proto "maxByteLength"
  Realm.getter proto "growable"
  Realm.methods proto [("grow", 1)]
  Realm.tag proto "SharedArrayBuffer"
  discard <| Realm.singleton "Atomics" (rows.map fun (key, n, _) => (key, n))

def handles (name : String) : Bool :=
  name == "SharedArrayBuffer" || "SharedArrayBuffer.".toList.isPrefixOf name.toList ||
  "Atomics.".toList.isPrefixOf name.toList

/-! SharedArrayBuffer -/

/-- A growable shared block reserves its maximum size on creation.
Changing the visible length cannot discard data or reveal an old write
because the length only increases. -/
def growTo (b : Bytes.Buffer) (n : Nat) : Except Fault Bytes.Buffer :=
  match b.capacity with
  | none => .error .typeError
  | some cap =>
    if b.detached then .error .typeError
    else if n < b.byteLength ∨ cap < n then .error .rangeError
    else .ok { b with byteLength := n }

private def sharedMethod (name : String) (receiver : Val) (args : List Val) : Eval Val := do
  let id ← requireObject receiver
  let b ← Binary.brandedBuffer id true
  match name with
  | "SharedArrayBuffer.prototype.get byteLength" => return .nat b.byteLength
  | "SharedArrayBuffer.prototype.get growable" => return .bool b.resizable
  | "SharedArrayBuffer.prototype.get maxByteLength" => return .nat b.maxByteLength
  | "SharedArrayBuffer.prototype.slice" => Binary.sliceBuffer id b args true
  | "SharedArrayBuffer.prototype.grow" =>
    ensure b.resizable
    let n ← toIndex (arg args)
    -- The conversion may itself have grown or written to the buffer.
    let current ← readBuffer id
    putSlot id (.buffer (← checked (growTo current n)))
    return .undefined
  | _ => block ("unknown SharedArrayBuffer method " ++ name)

/-! Index validation and coercion -/

def isAtomicKind : Kind → Bool
  | .int8 | .uint8 | .int16 | .uint16 | .int32 | .uint32 | .bigInt64 | .bigUint64 => true
  | _ => false

private def waitable : Kind → Bool
  | .int32 | .bigInt64 => true
  | _ => false

/-- Keep the index in elements. Bytes.typedGet and Bytes.typedSet apply
the view's byte offset and width once, including for BigInt64 waits. -/
private def locate (args : List Val) (forWait := false) (mustShare := false) :
    Eval (Binary.View × Nat) := do
  let v ← Binary.requireView (arg args)
  let len ← v.validate
  ensure (if forWait then waitable v.kind else isAtomicKind v.kind)
  if mustShare then ensure ((← world).shared.contains v.buffer)
  let i ← toIndex (arg args 1)
  if i ≥ len then fault .rangeError
  return (v, i)

/-- The return value of store is converted to an integer or infinity
before narrowing to the destination's element width. -/
private def operand (kind : Kind) (v : Val) : Eval Value := do
  let x ← Binary.elementInput kind v
  match x with
  | .number (.infinity _) => return x
  | .number n => return .number (.ofInt n.truncInt)
  | _ => return x

/-! Single-agent atomic transactions -/

private def combine (op : BinOp) (kind : Kind) (old x : Value) :
    Except Fault (Value × Option Value) := do
  -- Operand bytes are interpreted in the element type before addition
  -- or subtraction. This matters for large Numbers such as 2^60.
  let narrow ← TypedArray.convert kind x
  return (old, some (← binary op old narrow))

private def modifyValue (op : Access) (kind : Kind) (old x y : Value) :
    Except Fault (Value × Option Value) := do
  match op with
  | .load => return (old, none)
  | .store => return (x, some x)
  | .exchange => return (old, some x)
  | .compareExchange =>
    let expected ← TypedArray.convert kind x
    -- Integer element values uniquely determine the stored bytes.
    return (old, if old == expected then some y else none)
  | .add => combine .add kind old x
  | .sub => combine .sub kind old x
  | .bitAnd => combine .bitAnd kind old x
  | .bitOr => combine .bitOr kind old x
  | .bitXor => combine .bitXor kind old x

/-- Operands have been coerced and the original index checked. Revalidate
the live view and the full element after user code. A detached buffer or
an out-of-bounds view gives TypeError. A still valid length-tracking view
can have lost the indexed element, giving RangeError.

The transaction cannot suspend. Its second result is a new buffer only
for a write. A failed compareExchange leaves the old buffer untouched. -/
def transact (op : Access) (b : Bytes.Buffer) (view : Bytes.TypedView) (i : Nat)
    (x y : Value) : Except Fault (Value × Option Bytes.Buffer) := do
  if !isAtomicKind view.kind then throw .typeError
  let some len := Bytes.typedLength? b view | throw .typeError
  if i ≥ len then throw .rangeError
  let key := JS.Number.ofNat i
  let old := Bytes.typedGet b view key
  let (result, write) ← modifyValue op view.kind old x y
  let some value := write | return (result, none)
  return (result, some (← Bytes.typedSet b view key value))

private def access (op : Access) (args : List Val) : Eval Val := do
  let (v, i) ← locate args
  let x ← if op == .load then pure .undefined else operand v.kind (arg args 2)
  let y ← if op == .compareExchange then operand v.kind (arg args 3) else pure .undefined
  let (result, update) ← checked (transact op (← v.current) v.spec i x y)
  if let some b := update then putSlot v.buffer (.buffer b)
  return .prim result

/-! Wait and notify -/

private def immediate (asynchronous : Bool) (result : String) : Eval Val := do
  if !asynchronous then return .str result
  let id ← make
  createData id (.name "async") (.bool false)
  createData id (.name "value") (.str result)
  return .obj id

/-- Decide a wait once conversion and the atomic read have completed.
NaN behaves like an infinite timeout since NaN ≤ 0 is false. -/
def resolveWait (asynchronous : Bool) (witness expected : Value) (timeout : JS.Number) :
    Eval Val := do
  if witness != expected then return ← immediate asynchronous "not-equal"
  if timeout.le .zero then return ← immediate asynchronous "timed-out"
  if asynchronous then block "pending Atomics.waitAsync promise"
  else block "pending Atomics.wait"

private def wait (args : List Val) (asynchronous : Bool) : Eval Val := do
  let (v, i) ← locate args (forWait := true) (mustShare := true)
  let expected ← checked (TypedArray.convert v.kind (← Binary.elementInput v.kind (arg args 2)))
  let timeout ← toNumber (arg args 3)
  -- Value and timeout conversions may issue writes. Shared buffers
  -- cannot shrink or detach, so the original index remains valid.
  let witness := Bytes.typedGet (← v.current) v.spec (.ofNat i)
  resolveWait asynchronous witness expected timeout

private def method (op : Method) (args : List Val) : Eval Val := do
  match op with
  | .access action => access action args
  | .isLockFree =>
    let size := (← toNumber (arg args)).truncInt
    return .bool ([1, 2, 4, 8].contains size)
  | .wait asynchronous => wait args asynchronous
  | .notify =>
    discard <| locate args (forWait := true)
    -- Count conversion is observable even with an empty wait list
    -- or an unshared buffer. There is no revalidation after this step.
    if arg args 2 != .undefined then discard <| toNumber (arg args 2)
    return .nat 0

def run : Native := fun name receiver args newTarget => do
  if name == "SharedArrayBuffer" then
    let some ctor := newTarget | fault .typeError
    return ← Binary.createBuffer args ctor true
  if newTarget.isSome then fault .typeError
  if name == "SharedArrayBuffer.get @@species" then return receiver
  if "SharedArrayBuffer.prototype.".toList.isPrefixOf name.toList then
    return ← sharedMethod name receiver args
  let some op := dispatch.lookup name | block ("unknown Atomics method " ++ name)
  method op args

/-! Kernel-checked properties of shared growth and atomic access. -/

theorem growTo_bounds {b b' : Bytes.Buffer} {n : Nat} (h : growTo b n = .ok b') :
    b.byteLength ≤ n ∧ n ≤ b.maxByteLength ∧ b' = { b with byteLength := n } := by
  cases hc : b.capacity with
  | none => simp [growTo, hc] at h
  | some cap =>
    cases hd : b.detached with
    | true => simp [growTo, hc, hd] at h
    | false =>
      by_cases fail : n < b.byteLength ∨ cap < n
      · simp [growTo, hc, hd, fail] at h
      simp [growTo, hc, hd, fail] at h
      simp [Bytes.Buffer.maxByteLength, hc, hd, ← h]
      omega

theorem growTo_preserves {b b' : Bytes.Buffer} {n i : Nat} (h : growTo b n = .ok b')
    (old : i < b.byteLength) : b'.byteAt? i = b.byteAt? i := by
  obtain ⟨lo, _, rfl⟩ := growTo_bounds h
  simp [Bytes.Buffer.byteAt?, Nat.not_le_of_lt old, Nat.not_le_of_lt (Nat.lt_of_lt_of_le old lo)]

theorem shared_write (w : World) (id : Nat) (b : Bytes.Buffer) :
    (w.update id (.buffer b)).shared = w.shared := rfl

theorem float16_forbidden (op : Access) (b : Bytes.Buffer) (offset i : Nat)
    (len : Option Nat) (x y : Value) :
    transact op b ⟨.float16, offset, len⟩ i x y = .error .typeError := rfl

theorem revalidate_index (op : Access) (b : Bytes.Buffer) (view : Bytes.TypedView)
    (i n : Nat) (x y : Value) (kind : isAtomicKind view.kind = true)
    (valid : Bytes.typedLength? b view = some n) (outside : n ≤ i) :
    transact op b view i x y = .error .rangeError := by
  simp [transact, kind, valid, outside]
  rfl

theorem load_value (b : Bytes.Buffer) (view : Bytes.TypedView) (i n : Nat)
    (kind : isAtomicKind view.kind = true) (valid : Bytes.typedLength? b view = some n)
    (inside : i < n) :
    transact .load b view i .undefined .undefined =
      .ok (Bytes.typedGet b view (.ofNat i), none) := by
  simp [transact, kind, valid, Nat.not_le_of_lt inside, modifyValue]
  rfl

theorem store_value (b b' : Bytes.Buffer) (view : Bytes.TypedView) (i n : Nat)
    (x : Value) (kind : isAtomicKind view.kind = true)
    (valid : Bytes.typedLength? b view = some n) (inside : i < n)
    (write : Bytes.typedSet b view (.ofNat i) x = .ok b') :
    transact .store b view i x .undefined = .ok (x, some b') := by
  simp [transact, kind, valid, Nat.not_le_of_lt inside, modifyValue, write,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

theorem compare_miss (b : Bytes.Buffer) (view : Bytes.TypedView) (i n : Nat)
    (x y expected : Value) (kind : isAtomicKind view.kind = true)
    (valid : Bytes.typedLength? b view = some n) (inside : i < n)
    (narrow : TypedArray.convert view.kind x = .ok expected)
    (different : Bytes.typedGet b view (.ofNat i) ≠ expected) :
    transact .compareExchange b view i x y =
      .ok (Bytes.typedGet b view (.ofNat i), none) := by
  simp [transact, kind, valid, Nat.not_le_of_lt inside, modifyValue, narrow, different,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

theorem compare_hit (b b' : Bytes.Buffer) (view : Bytes.TypedView) (i n : Nat)
    (x y : Value) (kind : isAtomicKind view.kind = true)
    (valid : Bytes.typedLength? b view = some n) (inside : i < n)
    (matchesValue : TypedArray.convert view.kind x = .ok (Bytes.typedGet b view (.ofNat i)))
    (write : Bytes.typedSet b view (.ofNat i) y = .ok b') :
    transact .compareExchange b view i x y =
      .ok (Bytes.typedGet b view (.ofNat i), some b') := by
  simp [transact, kind, valid, Nat.not_le_of_lt inside, modifyValue, matchesValue, write,
    Bind.bind, Pure.pure, Except.bind, Except.pure]

theorem requires_new (receiver : Val) (args : List Val) (c : Context) :
    run "SharedArrayBuffer" receiver args none c = .error (.fault .typeError) c := rfl

theorem wait_requires_sharing (id buffer : Nat) (view : Bytes.TypedView)
    (index expected timeout : Val) (c : Context) (b : Bytes.Buffer) (n : Nat)
    (ht : c.world.slot id = some (.typed buffer view))
    (hb : c.world.slot buffer = some (.buffer b))
    (hv : Bytes.typedLength? b view = some n)
    (hs : c.world.shared.contains buffer = false) :
    run "Atomics.wait" .null [.obj id, index, expected, timeout] none c =
      .error (.fault .typeError) c ∧
    run "Atomics.waitAsync" .null [.obj id, index, expected, timeout] none c =
      .error (.fault .typeError) c := by
  have h : locate [.obj id, index, expected, timeout] true true c = .error (.fault .typeError) c := by
    simp only [locate, arg, Binary.requireView, Binary.asView, Binary.View.validate,
      Binary.View.current, readBuffer, getSlot, world, Bind.bind, Pure.pure, instMonadEval,
      Progress.bind, List.getElem?_cons_zero, Option.getD_some, ht, hb, hv, Binary.View.kind,
      ensure, if_true, hs]
    cases view.kind <;> simp only [waitable, if_true, Progress.bind, hs] <;> rfl
  change wait [.obj id, index, expected, timeout] false c = _ ∧
    wait [.obj id, index, expected, timeout] true c = _
  simp [wait, Bind.bind, instMonadEval, h, Progress.bind]

private def sample (p : Program) (b : Bytes.Buffer) (shared := true) : Context :=
  { program := p, world := {
      shared := if shared then [1] else []
      store.objects := HeapArray.ofArray #[{}, {}, {}, {}, {}]
      slots := HeapArray.ofArray #[some (.typed 1 ⟨.int32, 0, none⟩), some (.buffer b), none, none, none] } }

theorem grow_rechecks_length (p : Program) :
    let a := sample p ⟨4, some 12, false, []⟩
    let b := sample p ⟨12, some 12, false, []⟩
    ∃ k, run "SharedArrayBuffer.prototype.grow" (.obj 1) [.obj 2] none a =
      .suspend (.primitive (.obj 2) .number) a k ∧
      k (.ok (.value (.nat 8))) b = .error (.fault .rangeError) b := by
  intro a b
  exact ⟨_, rfl, rfl⟩

theorem waits_pending (v : Value) (timeout : JS.Number) (later : timeout.le .zero = false)
    (c : Context) :
    resolveWait false v v timeout c = .error (.blocked "pending Atomics.wait") c ∧
    resolveWait true v v timeout c = .error (.blocked "pending Atomics.waitAsync promise") c := by
  simp [resolveWait, later]
  exact ⟨rfl, rfl⟩

theorem wait_mismatch (x y : Value) (timeout : JS.Number) (different : x ≠ y) (c : Context) :
    resolveWait false x y timeout c = .ok (.str "not-equal") c := by
  simp [resolveWait, different]
  rfl

theorem wait_timeout (v : Value) (timeout : JS.Number) (now : timeout.le .zero = true)
    (c : Context) : resolveWait false v v timeout c = .ok (.str "timed-out") c := by
  simp [resolveWait, now]
  rfl

example (p : Program) :
    let c := sample p ⟨4, some 16, false, []⟩
    Binary.run "ArrayBuffer.prototype.transfer" (.obj 1) [.obj 2] none c =
      .error (.fault .typeError) c := by
  intro c
  rfl

theorem index_uses_initial_length (p : Program) :
    let a := sample p ⟨4, some 12, false, []⟩
    let b := sample p ⟨12, some 12, false, []⟩
    ∃ k, run "Atomics.store" .null [.obj 0, .obj 2, .obj 3] none a =
      .suspend (.primitive (.obj 2) .number) a k ∧
      k (.ok (.value (.nat 1))) b = .error (.fault .rangeError) b := by
  intro a b
  exact ⟨_, rfl, rfl⟩

theorem compare_argument_order (p : Program) :
    let a := sample p ⟨4, some 12, false, []⟩ false
    let b := sample p ⟨3, some 12, false, []⟩ false
    let c := sample p ⟨0, some 12, true, []⟩ false
    ∃ k l m, run "Atomics.compareExchange" .null [.obj 0, .obj 2, .obj 3, .obj 4] none a =
      .suspend (.primitive (.obj 2) .number) a k ∧
      k (.ok (.value (.nat 0))) b = .suspend (.primitive (.obj 3) .number) b l ∧
      l (.ok (.value (.nat 0))) b = .suspend (.primitive (.obj 4) .number) b m ∧
      m (.ok (.value (.nat 1))) b = .error (.fault .rangeError) b ∧
      m (.ok (.value (.nat 1))) c = .error (.fault .typeError) c := by
  intro a b c
  exact ⟨_, _, _, rfl, rfl, rfl, rfl, rfl⟩

example (c : Context) :
    run "Atomics.isLockFree" .null [.prim (.number (.ofBits 0x4010800000000000))] none c =
      .ok (.bool true) c := rfl

/-- AllocateSharedArrayBuffer rejects an insufficient maximum before
observing newTarget.prototype, after observing the maximum itself. -/
theorem max_before_prototype (ctor : Val) (options : Nat) (a b : Context) :
    ∃ k, run "SharedArrayBuffer" .undefined [.nat 4, .obj options] (some ctor) a =
      .suspend (.get options (.name "maxByteLength") (.obj options)) a k ∧
      k (.ok (.value (.nat 1))) b = .error (.fault .rangeError) b := ⟨_, rfl, rfl⟩

-- Nonzero view offsets and indices exercise both element widths. The
-- byte index is already scaled when passed to GetValueFromBuffer.
private def waitAtOffset (kind : Kind) (expected : Val) : Option Val :=
  let width := Bytes.bytesPerElement kind
  let b : Bytes.Buffer := ⟨4 * width, none, false, [⟨2 * width, [9]⟩]⟩
  let c : Context := { program := { code := #[], exports := [] }, world := {
    shared := [1], store.objects := HeapArray.ofArray #[{}, {}],
    slots := HeapArray.ofArray #[some (.typed 1 ⟨kind, width, some 3⟩), some (.buffer b)] } }
  match run "Atomics.wait" .undefined [.obj 0, .nat 1, expected, .nat 0] none c with
  | .ok v _ => some v
  | _ => none

example : waitAtOffset .int32 (.nat 9) = some (.str "timed-out") := by decide +kernel
example : waitAtOffset .bigInt64 (.prim (.bigint 9)) = some (.str "timed-out") := by decide +kernel

end Leaner.Source.Heap.Atomics
