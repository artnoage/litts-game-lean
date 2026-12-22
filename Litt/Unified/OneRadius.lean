module

public import Litt.PartD

@[expose] public section

/-!
# One-radius lemma for the unified proof

In probability normalization, if the partial sums of `R/G` at one
radius `ρ` lie in `[0,1]`, then with `D₀ = (1-z) + 2π z^l` and
`C₀ = (1-z)G + 2π z^l R`, both `G/C₀` and `R/C₀` have strictly positive
coefficients.
-/

open PowerSeries Finset

namespace Litt

namespace Unified

/-- Lemma 1 (one-radius margin): under the single radius condition
`1 - ρ + 2πρ^l ≤ 0` and `0 ≤ (R/G)_[n] ≤ 1` for all `n`,
both `G/C₀` and `R/C₀` are coefficientwise positive, where
`C₀ = (1-z)G + 2π z^l R`. -/
theorem oneRadius {G R : PowerSeries ℝ} {π ρ : ℝ} {l : ℕ}
    (hG : constantCoeff G = 1) (hR : constantCoeff R = 1)
    (hπ : 0 < π) (hl : 2 ≤ l) (hρ : 1 < ρ)
    (hrad : 1 - ρ + 2 * π * ρ ^ l ≤ 0)
    (hps : ∀ n, 0 ≤ psum ρ (R * G⁻¹) n ∧ psum ρ (R * G⁻¹) n ≤ 1) :
    let C₀ : PowerSeries ℝ := Lser * G + 2 * (C π * X ^ l) * R
    Pos (G * C₀⁻¹) ∧ Pos (R * C₀⁻¹) := by
  have ρ0 : 0 < ρ := by linarith
  set S : PowerSeries ℝ := C π * X ^ l with hSdef
  set D0 : PowerSeries ℝ := 1 - X + C (2 * π) * X ^ l with hD0
  have hC2 : (C (2 * π) : PowerSeries ℝ) = 2 * C π := by
    rw [map_mul, show (C (2 : ℝ) : PowerSeries ℝ) = 2 from map_ofNat _ 2]
  have D0L : D0 = Lser + 2 * S := by rw [hD0, hC2, hSdef, Lser]; ring
  have D0_1 : constantCoeff D0 = 1 := by
    rw [D0L]; simp [Lser, hSdef, show l ≠ 0 by omega]
  have S0 : constantCoeff S = 0 := by
    simp [hSdef, show l ≠ 0 by omega]
  have nS : NN S := fun n ↦ by
    simp only [hSdef, coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp [hπ.le]
  have dpos := D0_pos hπ hl hρ hrad
  rw [← hD0] at dpos
  have hD0i : D0 * D0⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [D0_1]; norm_num)

  -- nonnegative partial sums at ρ give nonnegative / positive quotients by D0
  have step : ∀ f : PowerSeries ℝ, (∀ n, 0 ≤ psum ρ f n) → NN (f * D0⁻¹) := by
    intro f hf
    rw [div_geom ρ0 f, mul_assoc]
    exact NN.mul' (fun n ↦ by rw [coeff_mk]; exact mul_nonneg (by positivity) (hf n))
      (fun n ↦ (dpos n).le)
  have stepP : ∀ f : PowerSeries ℝ, (∀ n, 0 ≤ psum ρ f n) →
      0 < constantCoeff f → Pos (f * D0⁻¹) := by
    intro f hf h0
    rw [div_geom ρ0 f, mul_assoc]
    refine Pos.mul' (fun n ↦ by rw [coeff_mk]; exact mul_nonneg (by positivity) (hf n)) ?_ dpos
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simpa [psum] using h0

  set f : PowerSeries ℝ := R * G⁻¹ with hfdef
  have f0 : constantCoeff f = 1 := by
    simp [hfdef, hG, hR]
  have f0pos : 0 < constantCoeff f := by rw [f0]; norm_num
  have f_ps : ∀ n, 0 ≤ psum ρ f n := fun n ↦ (hps n).1
  have psum_one : ∀ n : ℕ, psum ρ (1 : PowerSeries ℝ) n = 1 := by
    intro n
    simp only [psum, coeff_one]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro b _ hb0
      simp [hb0]
    · intro h0
      exact (h0 (Finset.mem_range.2 (Nat.succ_pos n))).elim
  have g_ps : ∀ n, 0 ≤ psum ρ (1 - f) n := by
    intro n
    have h1 : psum ρ ((1 : PowerSeries ℝ) - f) n = 1 - psum ρ f n := by
      have hs : psum ρ ((1 : PowerSeries ℝ) - f) n =
          psum ρ (1 : PowerSeries ℝ) n - psum ρ f n := by
        simp only [psum, map_sub, sub_mul, Finset.sum_sub_distrib]
      rw [hs, psum_one]
    rw [h1]
    linarith [(hps n).2]

  -- `D0⁻¹` is itself positive; the shifted positivity `dpos` plus recursion gives it.
  have D0inv_pos : Pos D0⁻¹ := by
    have h1 : Pos ((1 : PowerSeries ℝ) * D0⁻¹) :=
      stepP 1 (fun n ↦ by simp [psum]) (by simp)
    simpa using h1

  -- `C₀ = (1-z)G + 2π z^l R = G D0 (1 - Gamma)` with `Gamma ≥ 0`, constant term 0.
  set g : PowerSeries ℝ := 1 - f with hgdef
  set Γ : PowerSeries ℝ := (2 * S) * (g * D0⁻¹) with hΓ
  have gD_nn : NN (g * D0⁻¹) := step g g_ps
  have n2S : NN (2 * S) := by
    rw [two_mul]; exact nS.add' nS
  have nΓ : NN Γ := n2S.mul' gD_nn
  have Γ0 : constantCoeff Γ = 0 := by
    simp [hΓ, S0]
  have nΓinv : NN (1 - Γ)⁻¹ := NN.geom nΓ Γ0
  have iΓ : (1 - Γ) * (1 - Γ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [Γ0])
  have kΓ : 0 < constantCoeff (1 - Γ)⁻¹ := by
    simp [hΓ, S0]
  have GG : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hG]; norm_num)
  let C₀ : PowerSeries ℝ := Lser * G + 2 * (C π * X ^ l) * R
  have hS0 : constantCoeff (C π * X ^ l) = 0 := by simpa [hSdef] using S0
  have C₀_1 : constantCoeff C₀ = 1 := by
    change constantCoeff (Lser * G + 2 * (C π * X ^ l) * R) = 1
    simp only [map_add, map_mul, hS0, Lser, hG, hR]
    norm_num
  have hC₀ : C₀ = G * D0 * (1 - Γ) := by
    have e1 : G * D0 * Γ = 2 * S * (G - R) := by
      rw [hΓ]
      have hGg : G * g = G - R := by
        rw [hgdef, hfdef]
        calc
          G * (1 - R * G⁻¹) = G - R * (G * G⁻¹) := by ring
          _ = G - R := by rw [GG, mul_one]
      calc
        G * D0 * (2 * S * (g * D0⁻¹))
            = 2 * S * (G * (D0 * D0⁻¹) * g) := by ring
        _ = 2 * S * (G * g) := by rw [hD0i]; ring
        _ = 2 * S * (G - R) := by rw [hGg]
    rw [mul_sub, mul_one, e1]
    simp only [C₀, D0L, hSdef]
    ring
  have hC₀i : C₀ * C₀⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [C₀_1]; norm_num)

  have iC : ∀ X : PowerSeries ℝ, X * C₀⁻¹ = (1 - Γ)⁻¹ * (X * G⁻¹ * D0⁻¹) := by
    intro X
    symm
    rw [PowerSeries.eq_mul_inv_iff_mul_eq (by rw [C₀_1]; norm_num), hC₀]
    calc
      (1 - Γ)⁻¹ * (X * G⁻¹ * D0⁻¹) * (G * D0 * (1 - Γ))
          = X * (G⁻¹ * G) * (D0⁻¹ * D0) * ((1 - Γ)⁻¹ * (1 - Γ)) := by ring
      _ = X := by
        rw [mul_comm G⁻¹ G, GG, mul_one, mul_comm D0⁻¹ D0, hD0i, mul_one,
          mul_comm (1 - Γ)⁻¹ (1 - Γ), iΓ, mul_one]

  have hGC : G * C₀⁻¹ = (1 - Γ)⁻¹ * D0⁻¹ := by
    rw [iC G]
    simp [GG]
  have hRC : R * C₀⁻¹ = (1 - Γ)⁻¹ * (f * D0⁻¹) := by
    exact iC R

  constructor
  · rw [hGC]
    exact Pos.mul' nΓinv kΓ D0inv_pos
  · rw [hRC]
    exact Pos.mul' nΓinv kΓ (stepP f f_ps f0pos)


end Unified

end Litt
