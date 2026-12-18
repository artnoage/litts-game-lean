import Litt.Unified.Avoid
import Litt.Unified.Rate

/-!
# The circle formula

The coefficient of degree n of −D'/D is the probability mass of indexed closed
walks of length n+1 that avoid both target windows. Taking a logarithmic
derivative lets us work throughout with formal power series over the reals.
-/

open PowerSeries Finset
namespace Litt.Unified
open FirstHit
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {l : ℕ}

/-- The renewal denominator, in probability normalization. -/
def denom (p : α → ℝ) (A B : List α) : PowerSeries ℝ :=
  Dser (ov p A A) (ov p B B) (ov p A B) (ov p B A) (Sser p A)

theorem denom_one (p : α → ℝ) {A B : List α} (ha : A ≠ []) :
    constantCoeff (denom p A B) = 1 :=
  D_const (ov_zero _ _ _) (ov_zero _ _ _) (ov_zero _ _ _) (Sser_zero p A ha)

omit [Fintype α] in
theorem denom_eq (p : α → ℝ) (A B : Window α l) (hl : 0 < l) (hne : A ≠ B)
    (hw : wordProb p A.val = wordProb p B.val) :
    denom p A.val B.val = Lser * detVisits p A B := by
  have lab := A.property.trans B.property.symm
  have ha := A.property.symm ▸ hl
  have hb : 0 < B.val.length := by rwa [B.property]
  have h1 := allHits_mul p (T := A.val) (W := A.val) rfl ha
  have h2 := allHits_mul p (T := B.val) (W := B.val) rfl hb
  have h3 := allHits_mul p (T := A.val) (W := B.val) lab hb
  have h4 := allHits_mul p (T := B.val) (W := A.val) lab.symm ha
  have ne : A.val ≠ B.val := fun e ↦ hne (Subtype.ext e)
  have he : Sser p B.val = Sser p A.val := by rw [Sser, Sser, hw, lab]
  simp only [ite_true, ite_eq_right ne, ite_eq_right ne.symm, zero_add, he] at h1 h2 h3 h4
  have hL : Lser ≠ 0 := by
    intro e
    simpa [Lser] using congrArg constantCoeff e
  apply mul_left_cancel₀ hL
  unfold detVisits visits
  rw [show ∀ x a b u v : PowerSeries ℝ, x * (x * (a * b - u * v)) =
    (x * a) * (x * b) - (x * u) * (x * v) from fun _ _ _ _ _ ↦ by ring, h1, h2, h3, h4]
  unfold denom Dser Eser Rser
  ring

private theorem log_identity (D E m : PowerSeries ℝ) (hD : constantCoeff D = 1)
    (he : D = Lser * E) (hm : E * (m - 2) = X * PowerSeries.derivative E) :
    X * (-(PowerSeries.derivative D * D⁻¹)) = X * PowerSeries.mk 1 - (m - 2) := by
  have hL : PowerSeries.mk 1 * Lser = 1 := mk_one_mul_one_sub_eq_one ℝ
  have eL : PowerSeries.derivative Lser = -1 := by
    rw [Lser, map_sub, derivative_one, derivative_X, zero_sub]
  have hd : PowerSeries.derivative D = Lser * PowerSeries.derivative E - E := by
    rw [he, Derivation.leibniz, eL, smul_eq_mul, smul_eq_mul]
    ring
  have hi := PowerSeries.mul_inv_cancel D (by simp [hD])
  have dne : D ≠ 0 := fun h ↦ by simp [h] at hi
  apply mul_left_cancel₀ dne
  rw [hd]
  rw [he] at hi ⊢
  linear_combination -(X * (Lser * PowerSeries.derivative E - E)) * hi
    - (X * E) * hL + Lser * hm

/-- The circle formula in coefficient form. The starting window marks a position,
so the trace counts rotations with their actual multiplicities. -/
theorem weightedCircle (p : α → ℝ) (hp : IsLaw p) (A B : Window α l)
    (hl : 0 < l) (hne : A ≠ B) (hw : wordProb p A.val = wordProb p B.val) (n : ℕ) :
    let D := denom p A.val B.val
    coeff n (-(PowerSeries.derivative D * D⁻¹)) = circle p A B (n + 1) := by
  have ha : A.val ≠ [] := List.ne_nil_of_length_pos (by rwa [A.property])
  have h := log_identity _ _ _ (denom_one p ha) (denom_eq p A B hl hne hw)
    (removed_trace p A B hp hne)
  have htr : ∑ i : Window α l, coeff (n + 1) (visits p i i) = 1 := by
    simp only [visits_coeff p hp]
    exact trace_law p hp l n
  have h2 : coeff (n + 1) (2 : PowerSeries ℝ) = 0 := by
    rw [← one_add_one_eq_two, map_add]
    simp
  have hc := congrArg (coeff (n + 1)) h
  rw [coeff_succ_X_mul, map_sub, coeff_succ_X_mul, coeff_mk, Pi.one_apply,
    map_sub, h2, sub_zero, ← htr] at hc
  dsimp only
  rw [hc]
  simp only [removed, map_add, map_sum, circle, avoiding, map_sub, visits,
    sum_sub_distrib, sum_add_distrib]

/-- The uniform version requires only equality of the lengths. -/
theorem circleFormula (hq : 0 < Fintype.card α) (A B : Window α l) (hl : 0 < l)
    (hne : A ≠ B) (n : ℕ) :
    let D := denom (unif α) A.val B.val
    coeff n (-(PowerSeries.derivative D * D⁻¹)) = circle (unif α) A B (n + 1) := by
  apply weightedCircle _ (unif_law hq) A B hl hne _ n
  rw [wordProb_unif, wordProb_unif, A.property, B.property]

/-- Each indexed circle has a marked position. Dividing by the length
is the formal integration that removes the mark. -/
def circleLog (p : α → ℝ) (A B : Window α l) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ circle p A B n / (n : ℝ)

/-- The exponential form of the circle identity, with probability weights. -/
theorem circleExp (p : α → ℝ) (hp : IsLaw p) (A B : Window α l)
    (hl : 0 < l) (hne : A ≠ B) (hw : wordProb p A.val = wordProb p B.val) :
    (denom p A.val B.val)⁻¹ = (PowerSeries.exp ℝ).subst (circleLog p A B) := by
  let D := denom p A.val B.val
  let F := circleLog p A B
  have hd : constantCoeff D = 1 :=
    denom_one p (List.ne_nil_of_length_pos (by rwa [A.property]))
  have h0 : constantCoeff F = 0 := by
    unfold F circleLog
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
    simp
  have hF : PowerSeries.derivative F = -(PowerSeries.derivative D * D⁻¹) := by
    ext n
    rw [coeff_derivative, weightedCircle p hp A B hl hne hw n]
    unfold F circleLog
    rw [coeff_mk, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
  have he : constantCoeff ((PowerSeries.exp ℝ).subst F) = 1 := by
    rw [constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero h0, constantCoeff_exp,
      map_one]
  have prod : D * (PowerSeries.exp ℝ).subst F = 1 := by
    apply PowerSeries.derivative.ext
    · rw [Derivation.leibniz, derivative_subst (HasSubst.of_constantCoeff_zero' h0),
        derivative_exp, derivative_one, smul_eq_mul, smul_eq_mul, hF]
      linear_combination -((PowerSeries.exp ℝ).subst F * PowerSeries.derivative D) *
        PowerSeries.mul_inv_cancel D (by simp [hd])
    · rw [map_mul, hd, he, one_mul, map_one]
  show D⁻¹ = (PowerSeries.exp ℝ).subst F
  calc
    _ = D⁻¹ * (D * (PowerSeries.exp ℝ).subst F) := by rw [prod, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm D⁻¹, PowerSeries.mul_inv_cancel _ (by simp [hd]),
      one_mul]

/-- A growth lower bound for the avoiding walks yields a coefficientwise cut. -/
theorem cut_of_circle (hq : 0 < Fintype.card α) (A B : Window α l) (hl : 0 < l)
    (hne : A ≠ B) {μ : ℝ} (hμ : 0 < μ)
    (hr : ∀ n : ℕ, μ ^ (n + 1) ≤ circle (unif α) A B (n + 1)) :
    NN ((1 - C μ * X) * (denom (unif α) A.val B.val)⁻¹) := by
  refine circleRate (denom_one _ (List.ne_nil_of_length_pos (by rwa [A.property]))) hμ ?_
  intro n
  exact (hr n).trans_eq (circleFormula hq A B hl hne n).symm

#print axioms circleExp
#print axioms weightedCircle
#print axioms circleFormula
#print axioms cut_of_circle

end
end Litt.Unified
