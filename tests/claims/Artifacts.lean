/- The test supplies the frozen JS bodies and the
complete stock compiler writes as literal byte lists. The linked project
definitions and the readable quota definition are fresh imports. -/
namespace ErasureClaims
open Leaner.Source Leaner.Source.Local Leaner.Check.Erasure

set_option maxRecDepth 4096

-- The artifact roots deliberately require no typed source hypothesis.
theorem booleanArtifact (b : Bool) :
    (∀ xs, BooleanTrace booleanWrite "negate" b xs ↔
      xs = [.initialized, .resolved "negate", .normal (!b), .normal b]) ∧
    (∀ ys, Local.Observes (BooleanProject.negate [.bool b]) ys ↔
      ys = [.returned (.bool (!b))]) :=
  checkBoolean (body := booleanBody) (write := booleanWrite) (param := "value")
    (f := BooleanProject.negate) (by decide +kernel) (by decide +kernel) rfl b

theorem grantArtifact (a r : Int) :
    (∀ xs, GrantTrace grantWrite a r xs ↔
      xs = [.initialized, .resolved "grant", .normal (max 0 (min a r))]) ∧
    (∀ ys, Local.Observes (GrantProject.grant [.bigint a, .bigint r]) ys ↔
      ys = [.returned (.bigint (max 0 (min a r)))]) :=
  checkGrant (body := grantBody) (write := grantWrite) (f := GrantProject.grant)
    (by decide +kernel) (by decide +kernel) rfl a r

#print axioms booleanArtifact
#print axioms grantArtifact

end ErasureClaims
