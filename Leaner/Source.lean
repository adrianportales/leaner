import Leaner.Source.Check
import Leaner.Source.Eval
import Leaner.Source.BigInt.Check
import Leaner.Source.Local.Proofs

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

end Leaner.Source
