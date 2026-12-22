import Leaner.Source.Eval
import Leaner.Source.BigInt

/-!
Two exact TypeScript declaration forms under the strict ES2022 / ESNext
project profile. Share only the observation alphabets with the JS models.
There is no call to the JS parser, evaluator, compiler or source map reader.

One ordinary realm initializes the single export, resolves it and invokes
it with undefined receiver. Arguments are primitive booleans or mathematical
BigInts by the caller protocol. The annotations impose no runtime guard.
No decorators, metadata, imports, other statements, text reflection,
interference or resource exhaustion are in this fragment.
-/
namespace Leaner.Source.TypeScript

/-- Fixed ASCII tokens, LF layout and type annotations. Repeating the sole
binder in the operand position enforces lexical identity. -/
def boolean (bytes : List UInt8) (entry param : String) : Bool :=
  decide ((entry = "negate" ∨ entry = "flip") ∧ (param = "value" ∨ param = "x") ∧
    bytes = ("export function " ++ entry ++ "(" ++ param ++ ": boolean): boolean {\n" ++
      "  return !" ++ param ++ ";\n}\n").toUTF8.data.toList)

inductive Negates : Bool → Bool → Prop where
  | onTrue : Negates true false
  | onFalse : Negates false true

/-- One initialization and lookup. Bind the first return as the argument
of the second call, using the same declaration. -/
def BooleanTrace (bytes : List UInt8) (entry : String) (b : Bool) (xs : List Event) : Prop :=
  ∃ param first second, boolean bytes entry param = true ∧
    Negates b first ∧ Negates first second ∧
    xs = [.initialized, .resolved entry, .normal first, .normal second]

theorem boolean_trace {bytes entry param} (h : boolean bytes entry param = true)
    (b : Bool) (xs : List Event) :
    BooleanTrace bytes entry b xs ↔
    xs = [.initialized, .resolved entry, .normal (!b), .normal b] := by
  constructor
  · rintro ⟨_, _, _, _, first, second, rfl⟩
    cases first <;> cases second <;> rfl
  · intro trace
    refine ⟨param, !b, b, h, ?_, ?_, trace⟩ <;> cases b <;> constructor

/-- The isolated grant declaration fixes both binders and every use.
The Request interface and the allocation loop are outside these bytes. -/
def grantSource : List UInt8 :=
  ("export function grant(available: bigint, requested: bigint): bigint {\n" ++
   "  if (available <= 0n || requested <= 0n) return 0n;\n" ++
   "  return requested <= available ? requested : available;\n}\n").toUTF8.data.toList

/-- Evaluate the disjunction left to right. Only the two positive paths
reach the comparison in the final return. -/
inductive Grants (a r : Int) : Int → Prop where
  | depleted (ha : a ≤ 0) : Grants a r 0
  | nonpositive (ha : 0 < a) (hr : r ≤ 0) : Grants a r 0
  | fits (ha : 0 < a) (hr : 0 < r) (hle : r ≤ a) : Grants a r r
  | capped (ha : 0 < a) (hr : 0 < r) (hlt : a < r) : Grants a r a

def GrantTrace (bytes : List UInt8) (a r : Int) (xs : List BigInt.Event) : Prop :=
  bytes = grantSource ∧ ∃ result, Grants a r result ∧
    xs = [.initialized, .resolved "grant", .normal result]

theorem grant_trace {bytes} (h : bytes = grantSource) (a r : Int) (xs : List BigInt.Event) :
    GrantTrace bytes a r xs ↔
    xs = [.initialized, .resolved "grant", .normal (max 0 (min a r))] := by
  constructor
  · rintro ⟨_, result, choice, rfl⟩
    have eq : result = max 0 (min a r) := by cases choice <;> omega
    rw [eq]
  · intro trace
    refine ⟨h, _, ?_, trace⟩
    by_cases ha : a ≤ 0
    · rw [show max 0 (min a r) = 0 by omega]
      exact .depleted ha
    by_cases hr : r ≤ 0
    · rw [show max 0 (min a r) = 0 by omega]
      exact .nonpositive (by omega) hr
    by_cases hle : r ≤ a
    · rw [show max 0 (min a r) = r by omega]
      exact .fits (by omega) (by omega) hle
    · rw [show max 0 (min a r) = a by omega]
      exact .capped (by omega) (by omega) (by omega)

end Leaner.Source.TypeScript
