import Leaner.Source.BigInt.Check
import Leaner.Source.Check
import Leaner.Source.Eval
import Leaner.Source.Heap.Certified.Arithmetic
import Leaner.Source.Heap.Certified.Control
import Leaner.Source.Heap.Certified.Source
import Leaner.Source.Heap.Proof

/-!
Exact source certificates for reference-aware ECMAScript programs.
The checker binds the original UTF-8 bytes to the complete emitted program
and its exported Lean wrapper. All target proofs use the ordinary heap VM
starting from a fresh realm, including module evaluation and export lookup.
-/
namespace Leaner.Source.Heap.Certified

private def single (name text : String) (arity : Nat) (body : Array Instr)
    (nested : Array Function := #[]) : Program :=
  let root : Function := {
    name := "", form := .module, arity := 0
    body := #[.lit .undefined, .reserve name true, .init name, .closure 1, .write name, .moduleEnd] }
  -- These grammars are ASCII, so character counts are UTF-16 counts.
  -- Skip "export " at the start and the final LF.
  let fn : Function := {
    name, form := .ordinary, arity, source := some (0, 7, text.length - 8)
    body := body ++ #[.lit .undefined, .ret] }
  { code := #[root, fn] ++ nested, exports := [(name, name)], sources := #[text] }

private def Op.instr : Op → Instr
  | .add => .binary .add
  | .sub => .binary .sub
  | .mul => .binary .mul

private def oneParam (x : String) : Array Instr :=
  #[.reserve x true, .param 0, .init x]

private def twoParams (x y : String) : Array Instr :=
  #[.reserve x true, .reserve y true, .param 0, .init x, .param 1, .init y]

private def updateBody (op : Op) (a : Amount) (how : Exit) : Array Instr :=
  let params := match a with
    | .delta => twoParams "start" "delta"
    | .literal _ => oneParam "start"
  let rhs : Instr := match a with
    | .delta => .read "delta"
    | .literal n => .lit (.bigint n)
  let finish : Instr := match how with | .normal => .ret | .abrupt => .raise
  let fieldName := Instr.lit (.string (utf16 "value"))
  params ++ #[.reserve "box" false, .reserve "alias" false,
    .object, fieldName, .read "start", .define .data true, .init "box", .read "box", .init "alias",
    .read "alias", fieldName, .getKeep, rhs, op.instr, .put, .pop,
    .read "box", fieldName, .get, finish]

private def twiceBody : Array Instr :=
  oneParam "start" ++ #[.reserve "n" true, .reserve "bump" false, .read "start", .init "n",
    .closure 2, .init "bump", .read "bump", .lit .undefined, .call 0, .pop,
    .read "bump", .lit .undefined, .call 0, .ret]

-- The two nine-character arrows in Shape.text have the same start.
private def arrow (inc : Bool) : Function :=
  { name := "bump", form := .arrow, arity := 0, source := some (0, 67, 9)
    body := #[.read "n", .unary .numeric, .unary (if inc then .inc else .dec),
      .dup 0, .write "n", .ret] }

def Shape.program (f : Shape) : Program :=
  match f with
  | .update op a how =>
    single f.name f.text (if a == .delta then 2 else 1) (updateBody op a how)
  | .twice inc => single f.name f.text 1 twiceBody #[arrow inc]

def Shape.args (f : Shape) (x y : Int) : List Value :=
  match f with
  | .update _ .delta _ => [.bigint x, .bigint y]
  | _ => [.bigint x]

def Exit.result (how : Exit) (n : Int) : Result :=
  match how with
  | .normal => .returned (.prim (.bigint n))
  | .abrupt => .threw (.prim (.bigint n))

def observation : Result → Observation
  | .returned v => .returned v
  | .threw v => .threw v none

/-- Characterize every complete execution by its result, abstracting
from the final world. A blocked state or an exhausted step budget
cannot witness completion. -/
def Exact (s : State) (result : Result) : Prop :=
  ∀ r, (∃ w, engine.Observes s ⟨r, w⟩) ↔ r = result

theorem exact_of_observe {n : Nat} {s : State} {result : Result}
    (done : observe n s = observation result) : Exact s result := by
  have h : ∃ w, engine.Observes s ⟨result, w⟩ := by
    cases result with
    | returned v => exact returns_of_observe done
    | threw v => exact throws_of_observe (name := none) done
  intro r
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨_, hr⟩ := h
    exact congrArg Outcome.result (Runtime.deterministic hw hr)
  · rintro rfl
    exact h

theorem Exact.returns {s : State} {v : Val} (h : Exact s (.returned v)) : Returns s v :=
  (h _).mpr rfl

theorem Exact.throws {s : State} {v : Val} (h : Exact s (.threw v)) : Throws s v :=
  (h _).mpr rfl

abbrev Wrapper := List Value → State

/-- Source and target share one exact result for all mathematical input
pairs. For a unary module the second variable is ignored on both sides.
The obligations identify the whole program and the actual wrapper. -/
structure Correct (bs : List UInt8) (f : Shape) (p : Program) (g : Wrapper) : Prop where
  parsed : parse bs = some f
  compiled : p = f.program
  exported : g = entry p f.name
  source : ∀ x y xs, Spec.Observes bs f.name x y xs ↔
    xs = [.initialized, .resolved f.name, .completed f.exit (f.answer x y)]
  target : ∀ x y, Exact (g (f.args x y)) (f.exit.result (f.answer x y))

variable {bs : List UInt8} {f : Shape} {p : Program} {g : Wrapper}

/-- Keep the two closure updates separate for symbolic reduction. -/
def Shape.reduced (f : Shape) (x y : Int) : Int :=
  match f with
  | .twice true => x + 1 + 1
  | .twice false => x - 1 - 1
  | .update .. => f.answer x y

private theorem reduced_eq (f : Shape) (x y : Int) : f.reduced x y = f.answer x y := by
  cases f with
  | update => rfl
  | twice inc => cases inc <;> simp [Shape.reduced, Shape.answer] <;> omega

/-- The generated proof checks one symbolic VM reduction for the chosen
shape. The step count witnesses termination and is absent from Correct. -/
theorem certify (parsed : parse bs = some f) (compiled : p = f.program)
    (exported : g = entry p f.name)
    (done : ∀ x y, observe 150 (g (f.args x y)) = observation (f.exit.result (f.reduced x y))) :
    Correct bs f p g := by
  refine ⟨parsed, compiled, exported, Spec.trace_iff parsed, fun x y => ?_⟩
  rw [← reduced_eq]
  exact exact_of_observe (done x y)

theorem Correct.returns (h : Correct bs f p g) (x y : Int) (how : f.exit = .normal) :
    Returns (g (f.args x y)) (.prim (.bigint (f.answer x y))) := by
  have target := h.target x y
  rw [how] at target
  exact Exact.returns target

theorem Correct.throws (h : Correct bs f p g) (x y : Int) (how : f.exit = .abrupt) :
    Throws (g (f.args x y)) (.prim (.bigint (f.answer x y))) := by
  have target := h.target x y
  rw [how] at target
  exact Exact.throws target

/-- Read either direction directly. A source termination with the given
exit kind and value holds exactly when the emitted wrapper has that
completion on the same input. -/
theorem Correct.agrees (h : Correct bs f p g) (x y : Int) (how : Exit) (z : Int) :
    Spec.Observes bs f.name x y [.initialized, .resolved f.name, .completed how z] ↔
    match how with
    | .normal => Returns (g (f.args x y)) (.prim (.bigint z))
    | .abrupt => Throws (g (f.args x y)) (.prim (.bigint z)) := by
  rw [h.source]
  have target := h.target x y (how.result z)
  have classified :
      [.initialized, .resolved f.name, Spec.Event.completed how z] =
        [.initialized, .resolved f.name, .completed f.exit (f.answer x y)] ↔
      how.result z = f.exit.result (f.answer x y) := by
    cases how <;> cases f.exit <;> simp [Exit.result]
  cases how <;> exact classified.trans target.symm

/-! Reuse the existing checked arithmetic and Boolean source profiles
for heap-mode calls. -/

private def arithmeticInstr : BigInt.Op → Instr
  | .add => .binary .add
  | .sub => .binary .sub
  | .mul => .binary .mul
  | .div => .binary .div
  | .rem => .binary .rem

def arithmeticProgram (op : BigInt.Op) : Program :=
  single "compute" (BigInt.Form.compute op).text 2
    (twoParams "a" "b" ++ #[.read "a", .read "b", arithmeticInstr op, .ret])

/-- The exception is an object with the RangeError internal slot.
An arbitrary thrown object with a similar name property cannot qualify. -/
def ThrowsRangeError (s : State) : Prop :=
  ∃ id w, engine.Observes s ⟨.threw (.obj id), w⟩ ∧
    (Outcome.mk (.threw (.obj id)) w).errorName = some "RangeError"

theorem ThrowsRangeError.throws {s : State} (h : ThrowsRangeError s) :
    ∃ id, Throws s (.obj id) := by
  obtain ⟨id, w, ran, _⟩ := h
  exact ⟨id, w, ran⟩

private theorem range_of_observe {s : State} {n id : Nat}
    (done : observe n s = .threw (.obj id) (some "RangeError")) : ThrowsRangeError s := by
  unfold observe Runtime.observe at done
  split at done <;> try contradiction
  rename_i o edge
  obtain ⟨r, w⟩ := o
  cases r with
  | returned => contradiction
  | threw v =>
    obtain ⟨rfl, kind⟩ := Observation.threw.inj done
    exact ⟨id, w, Runtime.sound edge, kind⟩

def ArithmeticResult (s : State) : Except Unit Int → Prop
  | .ok z => Exact s (.returned (.prim (.bigint z)))
  | .error () => ThrowsRangeError s

def arithmeticObservation : Observation → Option (Except Unit Int)
  | .returned (.prim (.bigint z)) => some (.ok z)
  | .threw (.obj _) name => if name = some "RangeError" then some (.error ()) else none
  | _ => none

private theorem arithmetic_of_observe {n : Nat} {s : State} {result : Except Unit Int}
    (done : arithmeticObservation (observe n s) = some result) : ArithmeticResult s result := by
  cases h : observe n s with
  | returned v =>
    rw [h] at done
    cases v with
    | prim x =>
      cases x <;> try contradiction
      cases done
      exact exact_of_observe (result := .returned _) h
    | _ => contradiction
  | threw v name =>
    rw [h] at done
    cases v with
    | obj id =>
      simp [arithmeticObservation] at done
      obtain ⟨rfl, rfl⟩ := done
      exact range_of_observe h
    | _ => contradiction
  | _ => rw [h] at done; contradiction

structure ArithmeticCorrect (bs : List UInt8) (op : BigInt.Op) (p : Program) (g : Wrapper) : Prop where
  parsed : BigInt.parse bs = some (.compute op)
  compiled : p = arithmeticProgram op
  exported : g = entry p "compute"
  source : ∀ x y xs, BigInt.ByteTrace bs "compute" ⟨x, y⟩ xs ↔
    xs = [.initialized, .resolved "compute", BigInt.outcome (BigInt.applyOp op x y)]
  target : ∀ x y, ArithmeticResult (g [.bigint x, .bigint y]) (BigInt.applyOp op x y)

theorem arithmetic {op : BigInt.Op} (parsed : BigInt.parse bs = some (.compute op))
    (compiled : p = arithmeticProgram op) (exported : g = entry p "compute")
    (done : ∀ x y, arithmeticObservation (observe 150 (g [.bigint x, .bigint y])) =
      some (BigInt.applyOp op x y)) :
    ArithmeticCorrect bs op p g := by
  exact ⟨parsed, compiled, exported, fun x y => BigInt.checked_trace parsed ⟨x, y⟩,
    fun x y => arithmetic_of_observe (done x y)⟩

theorem ArithmeticCorrect.returns {op : BigInt.Op} (h : ArithmeticCorrect bs op p g)
    (x y : Int) {z : Int} (ok : BigInt.applyOp op x y = .ok z) :
    Returns (g [.bigint x, .bigint y]) (.prim (.bigint z)) := by
  have target := h.target x y
  rw [ok] at target
  exact Exact.returns target

theorem ArithmeticCorrect.rangeError {op : BigInt.Op} (h : ArithmeticCorrect bs op p g)
    (x y : Int) (err : BigInt.applyOp op x y = .error ()) :
    ThrowsRangeError (g [.bigint x, .bigint y]) := by
  have target := h.target x y
  rw [err] at target
  exact target

def booleanProgram (name param : String) : Program :=
  single name (moduleText name param) 1 (oneParam param ++ #[.read param, .logicalNot, .ret])

/-- The Boolean source protocol makes two calls. The heap guarantee
covers a fresh call on every Boolean, in particular each argument
appearing in that protocol. -/
structure BooleanCorrect (bs : List UInt8) (name param : String) (p : Program) (g : Wrapper) :
    Prop where
  parsed : Parses bs ⟨name, param, param⟩
  compiled : p = booleanProgram name param
  exported : g = entry p name
  source : ∀ m, Parses bs m → ∀ b xs, Executes m (.initialize name b) xs ↔
    xs = [.initialized, .resolved name, .normal (!b), .normal b]
  target : ∀ b, Exact (g [.bool b]) (.returned (.bool (!b)))

theorem boolean {name param : String} (parsed : check bs ⟨name, param, param⟩ = true)
    (compiled : p = booleanProgram name param) (exported : g = entry p name)
    (done : ∀ b, observe 150 (g [.bool b]) = .returned (.bool (!b))) :
    BooleanCorrect bs name param p g := by
  refine ⟨check_sound parsed, compiled, exported, ?_, fun b => exact_of_observe (done b)⟩
  intro m hm b xs
  obtain rfl := check_unique parsed (check_complete hm)
  have ex := two_calls ⟨name, param, param⟩ rfl b
  exact ⟨fun h => h.unique ex, fun h => h.symm ▸ ex⟩

end Leaner.Source.Heap.Certified
