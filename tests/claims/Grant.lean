/- The driver supplies the isolated helper's emitted bytes and generated
   definition, plus the reviewed Quota module. No claim about allocate. -/
open Leaner.Source.BigInt

set_option maxRecDepth 2048 in
private theorem accepted : parse jsBytes = some .grant := by decide

theorem generated_policy (x y : Int) : Grant.grant x y = max 0 (min x y) := by
  unfold Grant.grant
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split
  · omega
  · split <;> omega

example : Grant.grant = Quota.grant := by rfl

theorem modeled_grant (x y : Int) (xs : List Event) :
    ByteTrace jsBytes "grant" ⟨x, y⟩ xs ↔
      xs = [.initialized, .resolved "grant", .normal (Grant.grant x y)] := by
  rw [generated_policy]
  exact grant_trace accepted x y xs

#print axioms modeled_grant
