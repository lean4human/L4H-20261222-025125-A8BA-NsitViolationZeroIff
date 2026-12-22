import Target

open scoped BigOperators

-- The violation is a maximum of four absolute values, so it is nonnegative and bounds each
-- residual. It vanishes exactly when all four residuals vanish.

theorem wishpool_solution : wishpool_target_prop := by
  intro P Q
  have hnn : 0 ≤ nsitViolation P Q :=
    le_max_of_le_left (le_max_of_le_left (abs_nonneg _))
  refine ⟨hnn, ?_, ?_⟩
  · intro h a c
    have h1 : |nsitResidual P Q a c| ≤ nsitViolation P Q := by
      unfold nsitViolation
      cases a <;> cases c <;> simp
    have h2 : nsitResidual P Q a c = 0 := by
      have := abs_nonneg (nsitResidual P Q a c)
      exact abs_eq_zero.mp (le_antisymm (by linarith) this)
    unfold nsitResidual at h2
    linarith
  · intro h
    have hr : ∀ a c, nsitResidual P Q a c = 0 := by
      intro a c; unfold nsitResidual; rw [h a c]; ring
    unfold nsitViolation
    simp [hr]
