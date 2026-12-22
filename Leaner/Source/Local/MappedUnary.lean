import Leaner.Source.Local.Unary

/-!
One strict unary export followed by the exact line comment emitted by the
project profile. The stem is a nonempty ASCII filename component, so it
cannot hide a line terminator or additional code. The map's contents and
the TypeScript source are outside the byte semantics.
-/
namespace Leaner.Source.Local.MappedUnary

def validStem (stem : String) : Bool :=
  !stem.isEmpty && stem.toList.all fun c =>
    c.toNat < 128 && (c.isAlphanum || c == '_' || c == '-' || c == '.')

def trailer (stem : String) : List UInt8 :=
  ("\n//# sourceMappingURL=" ++ stem ++ ".js.map").toUTF8.data.toList

def Mapped (bytes : List UInt8) (stem : String) (body : List UInt8) : Prop :=
  validStem stem ∧ bytes = body ++ trailer stem

def parse (bytes : List UInt8) (stem : String) : Option (String × String × Unary.Op) :=
  let body := bytes.take (bytes.length - (trailer stem).length)
  if validStem stem ∧ bytes = body ++ trailer stem then Unary.parse body else none

theorem parse_iff {bytes stem p} :
    parse bytes stem = some p ↔ ∃ body, Mapped bytes stem body ∧ Unary.parse body = some p := by
  constructor
  · intro h
    unfold parse at h
    dsimp only at h
    split at h
    · rename_i mapped
      exact ⟨_, mapped, h⟩
    · contradiction
  · rintro ⟨body, ⟨valid, rfl⟩, parsed⟩
    simp [parse, valid, parsed, List.take_left]

def ByteTrace (bytes : List UInt8) (stem entry : String) (v : Value)
    (xs : List Unary.Event) : Prop :=
  ∃ body, Mapped bytes stem body ∧ Unary.ByteTrace body entry v xs

theorem Mapped.trace_iff {bytes stem body} (h : Mapped bytes stem body)
    (entry : String) (v : Value) (xs : List Unary.Event) :
    ByteTrace bytes stem entry v xs ↔ Unary.ByteTrace body entry v xs := by
  constructor
  · rintro ⟨other, hx, trace⟩
    have eq : other = body := List.append_cancel_right (hx.2.symm.trans h.2)
    exact eq ▸ trace
  · exact fun trace => ⟨body, h, trace⟩

def Correct (bytes : List UInt8) (entry stem param : String) (op : Unary.Op)
    (f : List Value → Stmt) : Prop :=
  parse bytes stem = some (entry, param, op) ∧ ∀ v : Value,
    (∀ xs, ByteTrace bytes stem entry v xs ↔
      xs = [.initialized, .resolved entry, .normal (op.result v)]) ∧
    (∀ ys, Local.Observes (f [v]) ys ↔ ys = [.returned (op.result v)])

theorem certify {bytes entry stem param op} {f : List Value → Stmt}
    (parsed : parse bytes stem = some (entry, param, op)) (generated : f = Unary.target param op) :
    Correct bytes entry stem param op f := by
  obtain ⟨body, mapped, plain⟩ := parse_iff.mp parsed
  have direct := Unary.certify plain generated
  exact ⟨parsed, fun v => ⟨fun xs => (mapped.trace_iff entry v xs).trans ((direct.2 v).1 xs),
    (direct.2 v).2⟩⟩

theorem Correct.grammar {bytes entry stem param op f} (h : Correct bytes entry stem param op f) :
    ∃ body, Mapped bytes stem body ∧ Unary.Parses body entry param op := by
  obtain ⟨body, mapped, parsed⟩ := parse_iff.mp h.1
  exact ⟨body, mapped, Unary.parse_sound parsed⟩

theorem Correct.call {bytes entry stem param op f} (h : Correct bytes entry stem param op f)
    (v r : Value) :
    ByteTrace bytes stem entry v [.initialized, .resolved entry, .normal r] ↔
      Local.Observes (f [v]) [.returned r] := by
  rw [(h.2 v).1, (h.2 v).2]
  simp

/-- The Boolean protocol initializes once and calls the resolved function
twice. Use the strict source machine's parameter cells and continuations.
The unary grammar admits only a read of the parameter under the negation. -/
def TwoCalls (bytes : List UInt8) (stem entry : String) (input : Bool)
    (xs : List Source.Event) : Prop :=
  ∃ body param, Mapped bytes stem body ∧ Unary.Parses body entry param .neg ∧
    Source.Executes ⟨entry, param, param⟩ (.initialize entry input) xs

/-- Classify every complete trace, including effects, and pass the actual
first return to the second invocation of the generated definition. -/
theorem Correct.twice {bytes entry stem param f} (h : Correct bytes entry stem param .neg f)
    (b : Bool) :
    (∀ xs, TwoCalls bytes stem entry b xs ↔
      xs = [.initialized, .resolved entry, .normal (!b), .normal b]) ∧
    (∀ ys, Local.Observes (f [.bool b]) ys ↔ ys = [.returned (.bool (!b))]) ∧
    (∀ first, Local.Observes (f [.bool b]) [.returned first] →
      ∀ zs, Local.Observes (f [first]) zs ↔ zs = [.returned (.bool b)]) := by
  have call (v : Bool) (ys) :
      Local.Observes (f [.bool v]) ys ↔ ys = [.returned (.bool (!v))] := by
    rw [(h.2 _).2]
    cases v <;> rfl
  refine ⟨?_, call b, ?_⟩
  · intro xs
    constructor
    · rintro ⟨_, p, _, _, ran⟩
      exact ran.unique (Source.two_calls ⟨entry, p, p⟩ rfl b)
    · rintro rfl
      obtain ⟨body, mapped, parsed⟩ := h.grammar
      exact ⟨body, param, mapped, parsed, Source.two_calls ⟨entry, param, param⟩ rfl b⟩
  · intro first ran zs
    have eq := (call b _).mp ran
    cases eq
    rw [call, Bool.not_not]

end Leaner.Source.Local.MappedUnary
