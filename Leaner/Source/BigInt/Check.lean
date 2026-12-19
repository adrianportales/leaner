import Leaner.Source.BigInt.Proofs

/-!
An exact byte grammar for six strict single-export modules. The two parameter
positions determine the binding of every reference. The machine handles more
terms than this grammar admits. A failed match only excludes these forms.
-/
namespace Leaner.Source.BigInt

inductive Form where
  | grant
  | compute (op : Op)
  deriving Repr, DecidableEq

def Op.token : Op → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"

def Form.text : Form → String
  | .grant =>
    "export function grant(available, requested) {\n" ++
    "    if (available <= 0n || requested <= 0n)\n" ++
    "        return 0n;\n" ++
    "    return requested <= available ? requested : available;\n}\n"
  | .compute op =>
    "export function compute(a, b) {\n    return a " ++ op.token ++ " b;\n}\n"

def Form.bytes (f : Form) := f.text.toUTF8.data.toList

def Form.tree : Form → Module
  | .grant => ⟨"grant",
      .early (.either (.le .first (.lit 0)) (.le .second (.lit 0))) (.lit 0)
        (.choose (.le .second .first) .second .first)⟩
  | .compute op => ⟨"compute", .ret (.binary op .first .second)⟩

def parse (bytes : List UInt8) : Option Form :=
  [Form.grant, .compute .add, .compute .sub, .compute .mul, .compute .div, .compute .rem].find?
    (fun form => decide (bytes = form.bytes))

set_option maxRecDepth 2048 in
theorem parse_iff (bytes : List UInt8) (form : Form) :
    parse bytes = some form ↔ bytes = form.bytes := by
  constructor
  · intro h
    unfold parse at h
    have matched := List.find?_some h
    exact of_decide_eq_true matched
  · rintro rfl
    cases form with
    | grant => decide
    | compute op => cases op <;> decide

def ByteTrace (bytes : List UInt8) (entry : String) (a : Args) (xs : List Event) : Prop :=
  ∃ form : Form, bytes = form.bytes ∧ entry = form.tree.name ∧ Observes form.tree a xs

theorem checked_trace {bytes : List UInt8} {form : Form} (h : parse bytes = some form)
    (a : Args) (xs : List Event) :
    ByteTrace bytes form.tree.name a xs ↔
      xs = [.initialized, .resolved form.tree.name, outcome (form.tree.body.eval a)] := by
  constructor
  · rintro ⟨other, hb, _, ex⟩
    have eq := h.symm.trans ((parse_iff bytes other).mpr hb)
    cases eq
    exact (trace_iff _ _ _).mp ex
  · exact fun hx => ⟨form, (parse_iff _ _).mp h, rfl, (trace_iff _ _ _).mpr hx⟩

/-- Exact grant policy even for negative inputs, beyond a bound on the result. -/
theorem grant_policy (x y : Int) :
    Form.grant.tree.body.eval ⟨x, y⟩ = .ok (max 0 (min x y)) := by
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0 <;> by_cases hxy : y ≤ x <;>
    simp [Form.tree, Body.eval, Test.eval, Term.eval, Bind.bind, Pure.pure,
      Except.bind, Except.pure, hx, hy, hxy] <;> omega

theorem grant_trace {bytes : List UInt8} (h : parse bytes = some .grant)
    (x y : Int) (trace : List Event) :
    ByteTrace bytes "grant" ⟨x, y⟩ trace ↔
      trace = [.initialized, .resolved "grant", .normal (max 0 (min x y))] := by
  have exactTrace := checked_trace h ⟨x, y⟩ trace
  rw [grant_policy] at exactTrace
  exact exactTrace

end Leaner.Source.BigInt
