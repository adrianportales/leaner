-- The typed input bytes are supplied separately from the imported artifact proofs.
namespace ErasureClaims
open Leaner.Source Leaner.Source.Local Leaner.Check.Erasure

set_option maxRecDepth 4096

theorem booleanErasure (b : Bool) (xs : List Leaner.Source.Event) :
    TypeScript.BooleanTrace booleanSource "negate" b xs ↔
    BooleanTrace booleanWrite "negate" b xs :=
  eraseBoolean (body := booleanBody) (param := "value")
    (by decide +kernel) (by decide +kernel) (by decide +kernel) b xs

theorem booleanPolicy (b : Bool) :
    (∀ xs, TypeScript.BooleanTrace booleanSource "negate" b xs ↔
      xs = [.initialized, .resolved "negate", .normal (!b), .normal b]) ∧
    (∀ ys, Local.Observes (BooleanProject.negate [.bool b]) ys ↔
      ys = [.returned (.bool (!b))]) ∧
    (∀ first, Local.Observes (BooleanProject.negate [.bool b]) [.returned first] →
      ∀ zs, Local.Observes (BooleanProject.negate [first]) zs ↔ zs = [.returned (.bool b)]) := by
  obtain ⟨source, target⟩ := booleanArtifact b
  refine ⟨fun xs => (booleanErasure b xs).trans (source xs), target, ?_⟩
  intro first observed zs
  have eq : first = .bool (!b) := by simpa using (target _).mp observed
  rw [eq]
  simpa using (booleanArtifact (!b)).2 zs

theorem grantErasure (a r : Int) (xs : List BigInt.Event) :
    TypeScript.GrantTrace grantSource a r xs ↔ GrantTrace grantWrite a r xs :=
  eraseGrant (body := grantBody)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) a r xs

theorem grantPolicy (a r : Int) :
    (∀ xs, TypeScript.GrantTrace grantSource a r xs ↔
      xs = [.initialized, .resolved "grant", .normal (Quota.grant a r)]) ∧
    (∀ ys, Local.Observes (GrantProject.grant [.bigint a, .bigint r]) ys ↔
      ys = [.returned (.bigint (Quota.grant a r))]) ∧
    Quota.grant a r = max 0 (min a r) := by
  have policy : Quota.grant a r = max 0 (min a r) := by
    unfold Quota.grant
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    split
    · omega
    · split <;> omega
  obtain ⟨source, target⟩ := grantArtifact a r
  rw [policy]
  exact ⟨fun xs => (grantErasure a r xs).trans (source xs), target, rfl⟩

-- Exercise both positive branches beyond the safe Number range.
example : Quota.grant (-7) 3 = 0 := by decide +kernel
example : Quota.grant 1 0 = 0 := by decide +kernel
example : Quota.grant (2^200) (2^200 + 1) = 2^200 := by decide +kernel
example : Quota.grant (2^200) (2^200 - 1) = 2^200 - 1 := by decide +kernel

#print axioms booleanErasure
#print axioms booleanPolicy
#print axioms grantErasure
#print axioms grantPolicy

end ErasureClaims
