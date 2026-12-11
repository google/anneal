-- Lean 4 empirical probe: Positive-inhabitation non-degeneracy witnesses vs.
-- silent vacuity (False -> Claim, uninhabited precondition, empty-set quantification).
-- Run with: lean support/AntiVacuityProbe.lean

namespace AntiVacuityProbe

/-- A realistic claim with an inhabited precondition. -/
def ValidPre (x : Nat) : Prop := x ≥ 10 ∧ x < 100
def RealisticPost (x : Nat) : Prop := x + 1 ≤ 100

theorem valid_claim : ∀ x, ValidPre x → RealisticPost x := by
  intro x h
  unfold ValidPre at h
  unfold RealisticPost
  omega

/-- Positive-inhabitation witness certifying the precondition is non-empty and realistic. -/
theorem valid_pre_inhabited : ∃ x, ValidPre x ∧ x = 42 :=
  ⟨42, ⟨by decide, by decide⟩, rfl⟩

/-- Negative control 1: direct False -> Claim passes pure kernel check vacuously. -/
theorem vacuous_false_implies_absurd : False → (0 = 1) :=
  fun h => False.elim h

/-- Negative control 2: contradictory precondition proves an absurd postcondition. -/
def VacuousPre (x : Nat) : Prop := x < 5 ∧ x > 10

theorem vacuous_uninhabited_claim : ∀ x, VacuousPre x → (0 = 1) := by
  intro x h
  unfold VacuousPre at h
  omega

/-- Guard-mutation canary: replacing the postcondition with False STILL proves for VacuousPre. -/
theorem vacuous_mutation_canary_passes : ∀ x, VacuousPre x → False := by
  intro x h
  unfold VacuousPre at h
  omega

/-- For ValidPre, the inhabitation witness mathematically refutes the False-postcondition canary. -/
theorem valid_refutes_false_post : ¬ (∀ x, ValidPre x → False) := by
  intro h
  rcases valid_pre_inhabited with ⟨x, hpre, _⟩
  exact h x hpre

/-- Negative control 3: empty-set universal quantification (all([]) == true). -/
def EmptyItems : List Nat := []

theorem vacuous_empty_set_quantification : ∀ x ∈ EmptyItems, x = x + 1 := by
  intro x hx
  cases hx

#print axioms valid_claim
#print axioms valid_pre_inhabited
#print axioms vacuous_false_implies_absurd
#print axioms vacuous_uninhabited_claim
#print axioms vacuous_mutation_canary_passes
#print axioms valid_refutes_false_post
#print axioms vacuous_empty_set_quantification

end AntiVacuityProbe
