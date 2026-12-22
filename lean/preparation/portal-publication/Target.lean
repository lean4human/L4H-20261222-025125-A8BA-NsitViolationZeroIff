import Mathlib

open scoped BigOperators

noncomputable def nsitResidual (P : Bool → Bool → Bool → ℝ)
    (Q : Bool → Bool → ℝ) (a c : Bool) : ℝ :=
  (∑ b : Bool, P a b c) - Q a c

noncomputable def nsitViolation (P : Bool → Bool → Bool → ℝ)
    (Q : Bool → Bool → ℝ) : ℝ :=
  max (max |nsitResidual P Q false false| |nsitResidual P Q false true|)
      (max |nsitResidual P Q true false| |nsitResidual P Q true true|)

def wishpool_target_prop : Prop :=
  ∀ (P : Bool → Bool → Bool → ℝ) (Q : Bool → Bool → ℝ),
    0 ≤ nsitViolation P Q ∧
    (nsitViolation P Q = 0 ↔ ∀ a c, (∑ b : Bool, P a b c) = Q a c)
