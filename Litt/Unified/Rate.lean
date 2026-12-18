import Litt.PartD

/-!
# From circle counts to nonnegative coefficients

The logarithmic derivative turns a growth bound for closed walks into a
recursion with nonnegative terms. A weighted partial sum then controls the lead.
-/

open PowerSeries Finset

namespace Litt

namespace Unified

/-- Coefficients of `(1 - μ X)⁻¹` are `μ^n`. -/
theorem coeff_inv_geom (μ : ℝ) (n : ℕ) :
    coeff n ((1 - C μ * X : PowerSeries ℝ)⁻¹) = μ ^ n := by
  let H : PowerSeries ℝ := (1 - C μ * X)⁻¹
  have hH : (1 - C μ * X) * H = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  have hrec : H = 1 + C μ * (X * H) := by
    have h' := hH
    linear_combination h'
  have h0 : coeff 0 H = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply]
    have := congrArg constantCoeff hH
    simpa using this
  change coeff n H = μ ^ n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    conv_lhs => rw [hrec]
    rw [map_add, coeff_one]
    simp only [show n + 1 ≠ 0 by omega, ite_false, zero_add, coeff_C_mul]
    rw [coeff_succ_X_mul]
    rw [ih, pow_succ]
    ring

/-- Circle growth-rate reduction: nonnegative coefficients of
`-(D' / D)` dominating `μ^(n+1)` imply `(1 - μ z)/D ≥ 0` coefficientwise. -/
theorem circleRate {D : PowerSeries ℝ} {μ : ℝ}
    (hD : constantCoeff D = 1) (hμ : 0 < μ)
    (hr : ∀ n : ℕ, μ ^ (n + 1) ≤
      coeff n (-(PowerSeries.derivative D * D⁻¹))) :
    NN ((1 - C μ * X) * D⁻¹) := by
  have _ := hμ
  let F : PowerSeries ℝ := D⁻¹
  let K : PowerSeries ℝ := -(PowerSeries.derivative D * D⁻¹)
  let H : PowerSeries ℝ := 1 - C μ * X
  let L : PowerSeries ℝ := K - C μ * H⁻¹
  have HF : D * F = 1 := PowerSeries.mul_inv_cancel D (by rw [hD]; norm_num)
  have hHF : H * H⁻¹ = 1 := PowerSeries.mul_inv_cancel H (by simp [H])
  have nL : NN L := by
    intro n
    rw [map_sub, coeff_C_mul, coeff_inv_geom]
    have hpow : μ ^ (n + 1) = μ * μ ^ n := by rw [pow_succ']
    have := hr n
    rw [hpow] at this
    linarith
  -- F' = K F
  have hFderiv : PowerSeries.derivative D⁻¹ = K * D⁻¹ := by
    rw [PowerSeries.derivative_inv']
    dsimp only [K]
    ring
  have hHderiv : PowerSeries.derivative H = -(C μ) := by
    simp [H]
  -- Q = H F satisfies Q' = L Q
  let Q : PowerSeries ℝ := H * F
  have hQderiv : PowerSeries.derivative Q = L * Q := by
    have hd : PowerSeries.derivative Q =
        H * PowerSeries.derivative F + F * PowerSeries.derivative H := by
      dsimp only [Q]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hHinv : H⁻¹ * H = 1 := by rw [mul_comm, hHF]
    rw [hd, hHderiv, hFderiv]
    dsimp only [L, F]
    calc
      H * (K * D⁻¹) + D⁻¹ * (-(C μ))
          = K * (H * D⁻¹) - C μ * D⁻¹ := by ring
      _ = K * (H * D⁻¹) - C μ * (H⁻¹ * H) * D⁻¹ := by rw [hHinv]; ring
      _ = K * (H * D⁻¹) - (C μ * H⁻¹) * (H * D⁻¹) := by ring
      _ = (K - C μ * H⁻¹) * (H * D⁻¹) := by ring
  have Q0 : coeff 0 Q = 1 := by
    dsimp only [Q, H, F]
    rw [coeff_zero_eq_constantCoeff_apply, map_mul]
    have h1 : constantCoeff (1 - C μ * X) = 1 := by simp
    have h2 : constantCoeff (D⁻¹) = 1 := by simp [hD]
    rw [h1, h2]; norm_num
  have nQ : NN Q := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | n
      · rw [Q0]; norm_num
      · have hLQ : coeff n (L * Q) =
            ∑ i ∈ antidiagonal n, coeff i.1 L * coeff i.2 Q := by
          rw [coeff_mul]
        have hc : coeff (n + 1) Q * ((n : ℝ) + 1) =
            ∑ i ∈ antidiagonal n, coeff i.1 L * coeff i.2 Q := by
          have h := congrArg (fun f : PowerSeries ℝ ↦ coeff n f) hQderiv
          rw [PowerSeries.coeff_derivative, hLQ] at h
          simpa [Nat.cast_add, Nat.cast_one] using h
        have hsum : 0 ≤ ∑ i ∈ antidiagonal n, coeff i.1 L * coeff i.2 Q := by
          refine sum_nonneg fun i hi ↦ mul_nonneg (nL i.1) ?_
          exact ih i.2 (by have := mem_antidiagonal.1 hi; omega)
        have hprod : 0 ≤ coeff (n + 1) Q * ((n : ℝ) + 1) := hc ▸ hsum
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact nonneg_of_mul_nonneg_right (by rwa [mul_comm] at hprod) hpos
  dsimp only [Q, H, F] at nQ
  exact nQ

#print axioms circleRate

/-- Lead reduction: if the cut quotient is nonnegative and the partial sums
of `a - b` at `μ⁻¹` are nonnegative, then `(a - b)/D ≥ 0`. -/
theorem leadRate {D a b : PowerSeries ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hcut : NN ((1 - C μ * X) * D⁻¹))
    (hp : ∀ n, 0 ≤ psum μ⁻¹ (a - b) n) :
    NN ((a - b) * D⁻¹) := by
  let H : PowerSeries ℝ := 1 - C μ * X
  let G : PowerSeries ℝ := H⁻¹
  have HG : H * G = 1 := PowerSeries.mul_inv_cancel H (by simp [H])
  have heq : (a - b) * D⁻¹ = ((a - b) * G) * (H * D⁻¹) := by
    dsimp only [G]
    calc
      (a - b) * D⁻¹ = ((a - b) * D⁻¹) * (H * H⁻¹) := by rw [HG, mul_one]
      _ = ((a - b) * H⁻¹) * (H * D⁻¹) := by ring
  have hAG : NN ((a - b) * G) := by
    intro n
    rw [coeff_mul]
    have hsum : (∑ i ∈ antidiagonal n, coeff i.1 (a - b) * coeff i.2 G) =
        μ ^ n * psum μ⁻¹ (a - b) n := by
      rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [psum]
      rw [Finset.mul_sum]
      refine sum_congr rfl fun i hi ↦ ?_
      dsimp only [G]
      rw [coeff_inv_geom]
      have hin : i ≤ n := by have := mem_range.1 hi; omega
      symm
      have hsplit : μ ^ n = μ ^ (n - i) * μ ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hin]
      calc
        μ ^ n * (coeff i (a - b) * (μ⁻¹) ^ i)
            = (μ ^ (n - i) * μ ^ i) * (coeff i (a - b) * (μ⁻¹) ^ i) := by
              rw [hsplit]
        _ = μ ^ (n - i) * coeff i (a - b) * (μ ^ i * (μ⁻¹) ^ i) := by ring
        _ = μ ^ (n - i) * coeff i (a - b) := by
              rw [← mul_pow, mul_inv_cancel₀ hμ.ne', one_pow, mul_one]
        _ = coeff i (a - b) * μ ^ (n - i) := by ring
    rw [hsum]
    exact mul_nonneg (pow_nonneg hμ.le n) (hp n)
  have hprod : NN (((a - b) * G) * (H * D⁻¹)) := hAG.mul' hcut
  rwa [heq]

#print axioms leadRate

end Unified

end Litt
