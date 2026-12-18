import Litt.Unified.Binary

/-!
# Litt's game via closed walks and one-radius comparison

The two strict inequalities, the exact onset and the first one-string gap
are packaged in `FiniteHorizon`. Equality of autocorrelations is handled
directly by the score identities, without a positivity test.
-/

namespace Litt.Unified

/-- Unequal autocorrelations, on every finite alphabet. -/
theorem finiteHorizon (α : Type*) [Fintype α] [DecidableEq α] : FiniteHorizon α :=
  LittCheck.all_of_targets large coin

/-- Equal autocorrelations, on every finite alphabet. -/
theorem fair (α : Type*) [Fintype α] [DecidableEq α] : Fair α :=
  LittCheck.fair_all (targetFair partA partB partC) α

/-- Both branches of the uniform theorem together. -/
theorem uniform (α : Type*) [Fintype α] [DecidableEq α] : FiniteHorizon α ∧ Fair α :=
  ⟨finiteHorizon α, fair α⟩

#print axioms finiteHorizon
#print axioms fair
#print axioms uniform

end Litt.Unified
