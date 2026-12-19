import Leaner.Source.Check
import Leaner.Source.Eval
import Leaner.Source.BigInt.Check
import Leaner.Source.Local.Proofs
import Leaner.Source.Local.Compatibility

namespace Leaner.Source

/-- The behavior of a byte sequence under the strict two-call protocol.
Only a derivation for these exact bytes can supply the source tree. -/
def Observes (bytes : List UInt8) (entry : String) (input : Bool) (trace : List Event) : Prop :=
  ∃ m, Parses bytes m ∧ Executes m (.initialize entry input) trace

/-- Every checked module has exactly this complete trace at its own export. -/
theorem checked_trace {bytes : List UInt8} {m : Module}
    (h : check bytes m = true) (b : Bool) (trace : List Event) :
    Observes bytes m.name b trace ↔
      trace = [.initialized, .resolved m.name, .normal (!b), .normal b] := by
  have parsed := check_sound h
  have execution := two_calls m parsed.bound b
  constructor
  · rintro ⟨other, otherParsed, actual⟩
    obtain rfl := check_unique h (check_complete otherParsed)
    exact actual.unique execution
  · rintro rfl
    exact ⟨m, parsed, execution⟩

/-- The two linked Boolean calls have exactly the outcomes of running
the local body twice, passing the first result into the second call. -/
theorem checked_local_calls {bytes : List UInt8} {m : Module}
    (h : check bytes m = true) (b first second : Bool) :
    Observes bytes m.name b [.initialized, .resolved m.name, .normal first, .normal second] ↔
      Local.Observes (Local.negate b) [.returned (.bool first)] ∧
      Local.Observes (Local.negate first) [.returned (.bool second)] := by
  rw [checked_trace h, Local.negate_exact, Local.negate_exact]
  cases b <;> cases first <;> simp

/-- For every recognized BigInt module, the unified local body agrees
with its checked call on normal results and on RangeError. -/
theorem BigInt.checked_local_call {bytes : List UInt8} {form : BigInt.Form}
    (h : BigInt.parse bytes = some form) (a : BigInt.Args) (result : Except Unit Int) :
    BigInt.ByteTrace bytes form.tree.name a
        [.initialized, .resolved form.tree.name, BigInt.outcome result] ↔
      Local.Observes (Local.bigIntBody a form.tree.body) [Local.bigIntEvent result] := by
  rw [BigInt.checked_trace h, Local.bigIntBody_exact]
  cases result <;> cases form.tree.body.eval a <;> simp [BigInt.outcome, Local.bigIntEvent]

end Leaner.Source
