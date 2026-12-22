import Leaner.Source.TypeScript
import Leaner.Source.Local.Certified

/-!
Check the complete JavaScript writes separately from the optional
TypeScript claims. Each checked body ends with LF. The only further
bytes are a fixed single-line comment up to EOF. The map is not loaded.
-/
namespace Leaner.Check.Erasure
open Leaner.Source Leaner.Source.Local

def booleanTrailer := "//# sourceMappingURL=Boolean.js.map".toUTF8.data.toList
def grantTrailer := "//# sourceMappingURL=Grant.js.map".toUTF8.data.toList

def BooleanTrace (write : List UInt8) (entry : String) (b : Bool) (xs : List Source.Event) : Prop :=
  ∃ body, write = body ++ booleanTrailer ∧ Source.Observes body entry b xs

def GrantTrace (write : List UInt8) (a r : Int) (xs : List BigInt.Event) : Prop :=
  ∃ body, write = body ++ grantTrailer ∧ BigInt.ByteTrace body "grant" ⟨a, r⟩ xs

private theorem suffix_iff {write body trailer : List UInt8} (mapped : write = body ++ trailer)
    (P : List UInt8 → Prop) : (∃ other, write = other ++ trailer ∧ P other) ↔ P body := by
  constructor
  · rintro ⟨other, eq, h⟩
    exact (List.append_cancel_right (eq.symm.trans mapped)) ▸ h
  · exact fun h => ⟨body, mapped, h⟩

theorem checkBoolean {body write entry param} {f : List Value → Stmt}
    (parsed : Source.check body ⟨entry, param, param⟩ = true)
    (mapped : write = body ++ booleanTrailer) (generated : f = Certified.booleanBody param)
    (b : Bool) :
    (∀ xs, BooleanTrace write entry b xs ↔
      xs = [.initialized, .resolved entry, .normal (!b), .normal b]) ∧
    (∀ ys, Local.Observes (f [.bool b]) ys ↔ ys = [.returned (.bool (!b))]) := by
  obtain ⟨src, tgt⟩ := Certified.boolean parsed generated b
  exact ⟨fun xs => (suffix_iff mapped (fun bytes => Source.Observes bytes entry b xs)).trans
    (src xs), tgt⟩

theorem eraseBoolean {ts body write entry param}
    (typed : TypeScript.boolean ts entry param = true)
    (parsed : Source.check body ⟨entry, param, param⟩ = true)
    (mapped : write = body ++ booleanTrailer) (b : Bool) (xs : List Source.Event) :
    TypeScript.BooleanTrace ts entry b xs ↔ BooleanTrace write entry b xs := by
  have split := suffix_iff mapped (fun bytes => Source.Observes bytes entry b xs)
  exact (TypeScript.boolean_trace typed b xs).trans (split.trans (Source.checked_trace parsed b xs)).symm

theorem checkGrant {body write} {f : List Value → Stmt}
    (parsed : BigInt.parse body = some .grant)
    (mapped : write = body ++ grantTrailer) (generated : f = Certified.bigintBody .grant)
    (a r : Int) :
    (∀ xs, GrantTrace write a r xs ↔
      xs = [.initialized, .resolved "grant", .normal (max 0 (min a r))]) ∧
    (∀ ys, Local.Observes (f [.bigint a, .bigint r]) ys ↔
      ys = [.returned (.bigint (max 0 (min a r)))]) := by
  have cert : Certified.BigIntCorrect body "grant" f := Certified.bigint parsed rfl generated
  exact ⟨fun xs => (suffix_iff mapped (fun bytes => BigInt.ByteTrace bytes "grant" ⟨a, r⟩ xs)).trans
    (BigInt.grant_trace parsed a r xs), cert.grant a r⟩

theorem eraseGrant {ts body write} (typed : ts = TypeScript.grantSource)
    (parsed : BigInt.parse body = some .grant)
    (mapped : write = body ++ grantTrailer) (a r : Int) (xs : List BigInt.Event) :
    TypeScript.GrantTrace ts a r xs ↔ GrantTrace write a r xs := by
  have split := suffix_iff mapped (fun bytes => BigInt.ByteTrace bytes "grant" ⟨a, r⟩ xs)
  exact (TypeScript.grant_trace typed a r xs).trans (split.trans (BigInt.grant_trace parsed a r xs)).symm

end Leaner.Check.Erasure
