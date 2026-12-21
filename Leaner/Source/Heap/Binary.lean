import Leaner.Source.Heap.Binary.Buffer
import Leaner.Source.Heap.Binary.Codecs
import Leaner.Source.Heap.Binary.Methods

/-!
Synchronous binary data built-ins including ECMA-262 2026 §23.3. Install
after the Array intrinsics, including Array.prototype.toString and
%ArrayIteratorPrototype%. Dispatch native names satisfying handles to run.

The agent uses little-endian typed arrays. DataView byte order depends
on the individual invocation. Allocation assumes sufficient storage up
to the modeled byte-length limit of 2^53 − 1. Atomics.setup additionally
installs shared buffers for this agent.
-/
namespace Leaner.Source.Heap.Binary

def setup : Realm.Setup Unit := do
  setupBuffers
  setupTyped typedMethods
  Codecs.setup

private def bufferName (name : String) : Bool :=
  name == "ArrayBuffer" || "ArrayBuffer.".toList.isPrefixOf name.toList ||
  name == "DataView" || "DataView.".toList.isPrefixOf name.toList

def handles (name : String) : Bool :=
  bufferName name || name == "TypedArray" || "TypedArray.".toList.isPrefixOf name.toList ||
  Codecs.handles name || (constructors.lookup name).isSome

def run : Native := fun name receiver args newTarget => do
  if bufferName name then return ← runBuffers name receiver args newTarget
  if let some kind := constructors.lookup name then
    let some ctor := newTarget | fault .typeError
    return ← createTyped kind args ctor
  if newTarget.isSome then fault .typeError
  if Codecs.handles name then return ← Codecs.run name receiver args
  match name with
  | "TypedArray" => fault .typeError
  | "TypedArray.get @@species" => return receiver
  | "TypedArray.from" => fromTyped receiver args
  | "TypedArray.of" => ofTyped receiver args
  | _ => typedMethod name receiver args

theorem handles_all_types (kind : TypedArray.Kind) : handles (typeName kind) = true := by
  simp [handles, lookup_constructor]

theorem requires_new (kind : TypedArray.Kind) (receiver : Val) (args : List Val) (c : Context) :
    run (typeName kind) receiver args none c = .error (.fault .typeError) c := by
  cases kind <;> rfl

theorem isView_primitive (x : Value) (c : Context) :
    run "ArrayBuffer.isView" .undefined [.prim x] none c = .ok (.bool false) c := rfl

example (c : Context) :
    run "TypedArray.prototype.get @@toStringTag" .null [] none c = .ok .undefined c := rfl

example (c : Context) :
    run "TypedArray.prototype.get length" .null [] none c = .error (.fault .typeError) c := rfl

-- Number source, species constructor, mapper and BigInt result with
-- valid lengths. The incompatible result rejects before mapper invocation.
private def mismatch (p : Program) : Context :=
  { program := p, world := {
      store.objects := HeapArray.ofArray #[{}, {}, {}, {}, {}, {}]
      wellKnown := [("species", 0)]
      slots := HeapArray.ofArray #[
        some (.typed 1 ⟨.int8, 0, some 1⟩), some (.buffer ⟨1, none, false, []⟩),
        some (.function (.native "ctor" true)), some (.function (.native "mapper")),
        some (.typed 5 ⟨.bigInt64, 0, some 1⟩), some (.buffer ⟨8, none, false, []⟩)] } }

example (p : Program) :
    let c := mismatch p
    ∃ k₀ k₁ k₂,
    run "TypedArray.prototype.map" (.obj 0) [.obj 3] none c =
      .suspend (.get 0 (.name "constructor") (.obj 0)) c k₀ ∧
    k₀ (.ok (.value (.obj 2))) c = .suspend (.get 2 (.sym 0) (.obj 2)) c k₁ ∧
    k₁ (.ok (.value (.obj 2))) c =
      .suspend (.call (.obj 2) .undefined [.nat 1] (some (.obj 2))) c k₂ ∧
    k₂ (.ok (.value (.obj 4))) c = .error (.fault .typeError) c := by
  intro c
  exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

-- An explicit undefined start does not suppress conversion of end.
example (p : Program) :
    let c := mismatch p
    ∃ k, run "TypedArray.prototype.fill" (.obj 0) [.nat 1, .undefined, .obj 2] none c =
      .suspend (.primitive (.obj 2) .number) c k := by
  intro c
  exact ⟨_, rfl⟩

private def dataExample (p : Program) (b : Bytes.Buffer) : Context :=
  { program := p, world := {
      store.objects := HeapArray.ofArray #[{}, {}, {}, {}]
      slots := HeapArray.ofArray #[some (.view 1 ⟨0, some 4⟩), some (.buffer b), none, none] } }

-- The offset and value conversions run in order. Either shrinkage or
-- detachment during the second conversion invalidates the fixed view.
example (p : Program) :
    let b : Bytes.Buffer := ⟨4, some 8, false, []⟩
    let c := dataExample p b
    let detached := dataExample p (Bytes.detach b)
    let shrunk := dataExample p { b with byteLength := 3 }
    ∃ k₀ k₁,
    run "DataView.prototype.setInt32" (.obj 0) [.obj 2, .obj 3] none c =
      .suspend (.primitive (.obj 2) .number) c k₀ ∧
    k₀ (.ok (.value (.nat 0))) c = .suspend (.primitive (.obj 3) .number) c k₁ ∧
    k₁ (.ok (.value (.nat 42))) detached = .error (.fault .typeError) detached ∧
    k₁ (.ok (.value (.nat 42))) shrunk = .error (.fault .typeError) shrunk := by
  intro b c detached shrunk
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

example (p : Program) :
    let c := dataExample p ⟨0, some 8, true, []⟩
    run "ArrayBuffer.prototype.resize" (.obj 1) [.prim (.number .negInf)] none c =
      .error (.fault .rangeError) c := by
  intro c
  rfl

end Leaner.Source.Heap.Binary
