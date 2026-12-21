import Leaner.Source.Heap.Certified.Expressions
import Leaner.Source.Heap.Proof

/-!
Connect the independent expression grammar to the actual heap VM. The
certificate checks full source bytes, parsed syntax, the complete emitted
program including function spans, and the specified export. Symbolic VM
execution covers every list of BigInts of the declared length. A bound
on steps witnesses termination and is absent from the conclusion.
-/
namespace Leaner.Source.Heap.Certified.Arithmetic
open Expressions

private def instruction : Op → Instr
  | .add => .binary .add
  | .sub => .binary .sub
  | .mul => .binary .mul

private def emit : Expressions.Expr → List Instr → List Instr
  | .literal n, rest => .lit (.bigint n) :: rest
  | .ref name, rest => .read name :: rest
  | .minus e, rest => emit e (.unary .minus :: rest)
  | .plus e, rest => emit e (.unary .plus :: rest)
  | .binary op a b, rest => emit a (emit b (instruction op :: rest))

private def body (f : Formula) : Array Instr :=
  let parameters := f.params.map (fun name => Instr.reserve name true)
  let inputs := f.params.zipIdx.flatMap fun (name, i) => [Instr.param i, .init name]
  let bindings := f.locals.map fun x => Instr.reserve x.name x.writable
  let initializers := f.locals.flatMap fun x => emit x.value [.init x.name]
  let finish := match f.exit with | .normal => Instr.ret | .abrupt => .raise
  (parameters ++ inputs ++ bindings ++ initializers ++
    emit f.value [finish, .lit .undefined, .ret]).toArray

def program (bytes : List UInt8) (f : Formula) : Program :=
  let root : Function := {
    name := "", form := .module, arity := 0
    body := #[.lit .undefined, .reserve f.name true, .init f.name,
      .closure 1, .write f.name, .moduleEnd] }
  let fn : Function := {
    name := f.name, form := .ordinary, arity := f.params.length
    source := some (0, f.start, f.length), body := body f }
  { code := #[root, fn], exports := [(f.name, f.name)], sources := #[text bytes] }

/-- Only an error object carrying the VM's internal error slot can give
an error name. Neither an ordinary object nor a blocked execution qualifies. -/
def project : Observation → Option (Except String (Exit × Int))
  | .returned (.prim (.bigint x)) => some (.ok (.normal, x))
  | .threw (.prim (.bigint x)) none => some (.ok (.abrupt, x))
  | .threw (.obj _) (some name) => some (.error name)
  | _ => none

def expected : Completion → Except String (Exit × Int)
  | .big how x => .ok (how, x)
  | .failed .typeError => .error "TypeError"
  | .failed .referenceError => .error "ReferenceError"

private theorem injective {a b : Completion} (h : expected a = expected b) : a = b := by
  cases a with
  | big how x =>
    cases b with
    | big => cases h; rfl
    | failed f => cases f <;> contradiction
  | failed f =>
    cases b with
    | big => cases f <;> contradiction
    | failed g => cases f <;> cases g <;> simp [expected] at h ⊢

private def view (o : Outcome) : Observation :=
  match o.result with
  | .returned v => .returned v
  | .threw v => .threw v o.errorName

def Realizes (s : State) (result : Completion) : Prop :=
  ∃ o, engine.Observes s o ∧ project (view o) = some (expected result)

private theorem unique {s : State} {result : Completion} {fuel : Nat}
    (done : project (observe fuel s) = some (expected result)) (r : Completion) :
    Realizes s r ↔ r = result := by
  unfold observe Runtime.observe at done
  split at done <;> try contradiction
  rename_i o ran
  have observed := Runtime.sound ran
  change project (view o) = some (expected result) at done
  constructor
  · rintro ⟨other, h, output⟩
    obtain rfl := Runtime.deterministic h observed
    exact injective (Option.some.inj (output.symm.trans done))
  · rintro rfl
    exact ⟨o, observed, done⟩

structure Correct (bytes : List UInt8) (f : Formula) (p : Program) (g : List Value → State) :
    Prop where
  parsed : Expressions.parse bytes = some f
  compiled : p = program bytes f
  exported : g = entry p f.name
  source : ∀ xs : List Int, xs.length = f.params.length → ∀ r,
    Expressions.Observes bytes f.name xs r ↔ r = f.answer xs
  target : ∀ xs : List Int, xs.length = f.params.length → ∀ r,
    Realizes (g (xs.map Value.bigint)) r ↔ r = f.answer xs

variable {bytes : List UInt8} {f : Formula} {p : Program} {g : List Value → State}

private theorem enumerate (xs : List Int) : List.ofFn xs.get = xs := by
  apply List.ext_getElem
  · exact List.length_ofFn
  · intro i hi _
    rw [List.getElem_ofFn hi]
    rfl

/-- The kernel can unfold the list spine from the known arity while
leaving each integer opaque. Recover unrestricted exact-arity lists
by indexing them at those same positions. -/
theorem certify {fuel : Nat} (parsed : Expressions.parse bytes = some f)
    (compiled : p = program bytes f) (exported : g = entry p f.name)
    (done : ∀ input : Fin f.params.length → Int,
      project (observe fuel (g ((List.ofFn input).map Value.bigint))) =
        some (expected (f.answer (List.ofFn input)))) : Correct bytes f p g := by
  refine ⟨parsed, compiled, exported, fun _ len => observes_iff parsed len, ?_⟩
  intro xs len
  rw [← len] at done
  specialize done xs.get
  rw [enumerate] at done
  exact unique done

theorem Correct.agrees (h : Correct bytes f p g) (xs : List Int)
    (size : xs.length = f.params.length) (r : Completion) :
    Expressions.Observes bytes f.name xs r ↔ Realizes (g (xs.map Value.bigint)) r :=
  (h.source xs size r).trans (h.target xs size r).symm

theorem Correct.returns (h : Correct bytes f p g) (xs : List Int)
    (size : xs.length = f.params.length) {z : Int} (answer : f.answer xs = .big .normal z) :
    Returns (g (xs.map Value.bigint)) (.prim (.bigint z)) := by
  obtain ⟨⟨r, w⟩, ran, output⟩ := (h.target xs size _).mpr answer.symm
  have eq : view ⟨r, w⟩ = .returned (.prim (.bigint z)) := by
    unfold project at output
    split at output <;> simp [expected] at output
    cases output
    assumption
  cases r <;> try contradiction
  cases eq
  exact ⟨w, ran⟩

theorem Correct.throws (h : Correct bytes f p g) (xs : List Int)
    (size : xs.length = f.params.length) {z : Int} (answer : f.answer xs = .big .abrupt z) :
    Throws (g (xs.map Value.bigint)) (.prim (.bigint z)) := by
  obtain ⟨⟨r, w⟩, ran, output⟩ := (h.target xs size _).mpr answer.symm
  have eq : view ⟨r, w⟩ = .threw (.prim (.bigint z)) none := by
    unfold project at output
    split at output <;> simp [expected] at output
    cases output
    assumption
  cases r <;> try contradiction
  cases eq
  exact ⟨w, ran⟩

def ThrowsTypeError (s : State) : Prop :=
  ∃ id w, engine.Observes s ⟨.threw (.obj id), w⟩ ∧
    (Outcome.mk (.threw (.obj id)) w).errorName = some "TypeError"

theorem ThrowsTypeError.throws {s : State} (h : ThrowsTypeError s) :
    ∃ id, Throws s (.obj id) := by
  obtain ⟨id, w, ran, _⟩ := h
  exact ⟨id, w, ran⟩

theorem Correct.typeError (h : Correct bytes f p g) (xs : List Int)
    (size : xs.length = f.params.length) (answer : f.answer xs = .failed .typeError) :
    ThrowsTypeError (g (xs.map Value.bigint)) := by
  obtain ⟨⟨r, w⟩, ran, output⟩ := (h.target xs size _).mpr answer.symm
  have eq : ∃ id, view ⟨r, w⟩ = .threw (.obj id) (some "TypeError") := by
    unfold project at output
    split at output <;> simp [expected] at output
    cases output
    rename_i id witness
    exact ⟨id, witness⟩
  obtain ⟨id, eq⟩ := eq
  cases r <;> try contradiction
  obtain ⟨rfl, brand⟩ := Observation.threw.inj eq
  exact ⟨id, w, ran, brand⟩

end Leaner.Source.Heap.Certified.Arithmetic
