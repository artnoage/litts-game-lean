module

public import Litt.Core

@[expose] public section

open PowerSeries Finset
set_option linter.deprecated false
namespace Litt
theorem NN.mul' {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f * g) := fun n => by
  rw [coeff_mul]; exact sum_nonneg fun i _ => mul_nonneg (hf _) (hg _)
theorem NN.add' {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf n) (hg n)
theorem NN.one : NN 1 := fun n => by rw [coeff_one]; split_ifs <;> simp

/-- geometric series of a nonnegative series without constant term -/
theorem NN.geom {g : PowerSeries ℝ} (hg : NN g) (h0 : constantCoeff g = 0) : NN (1 - g)⁻¹ := by
  have h : (1 - g) * (1 - g)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [h0])
  have h' : (1 - g)⁻¹ = 1 + g * (1 - g)⁻¹ := by linear_combination h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [h', map_add, coeff_mul]
    refine add_nonneg (NN.one n) (sum_nonneg fun i hi => ?_)
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · rw [h1, coeff_zero_eq_constantCoeff_apply, h0, zero_mul]
    · exact mul_nonneg (hg _) (ih _ (by have := mem_antidiagonal.1 hi; omega))

theorem eq_zero_of_dvd {f : PowerSeries ℝ} (h : ∀ n, (X : PowerSeries ℝ) ^ n ∣ f) : f = 0 := by
  ext n; exact X_pow_dvd_iff.1 (h (n+1)) n (Nat.lt_succ_self n)

theorem dvd_of_const {f : PowerSeries ℝ} (h : constantCoeff f = 0) : (X : PowerSeries ℝ) ∣ f := X_dvd_iff.2 h

/-- the series `H` -/
theorem exists_H {Z Q : PowerSeries ℝ} (hZ : NN Z) (hQ : NN Q) (z0 : constantCoeff Z = 0) (q0 : constantCoeff Q = 0) :
    ∃ H : PowerSeries ℝ, NN H ∧ constantCoeff H = 1 ∧ H = 1 + Z * H + Q * (H * (H - 1)) := by
  let Φ : PowerSeries ℝ → PowerSeries ℝ := fun h => 1 + Z * h + Q * (h * (h - 1))
  let h : ℕ → PowerSeries ℝ := fun m => Φ^[m] 1
  have hs : ∀ m, h (m+1) = Φ (h m) := fun m => Function.iterate_succ_apply' Φ m 1
  have hn : ∀ m, NN (h m) ∧ NN (h m - 1) := by
    intro m
    induction m with
    | zero => exact ⟨NN.one, by simp [h, NN]⟩
    | succ m ih =>
      have e : h (m+1) - 1 = Z * h m + Q * (h m * (h m - 1)) := by rw [hs]; simp only [Φ]; ring
      have h2 : NN (h (m+1) - 1) := e ▸ (hZ.mul' ih.1).add' (hQ.mul' (ih.1.mul' ih.2))
      exact ⟨by simpa using h2.add' NN.one, h2⟩
  have hd : ∀ f g : PowerSeries ℝ, ∀ n, (X : PowerSeries ℝ)^n ∣ f - g → (X : PowerSeries ℝ)^(n+1) ∣ Φ f - Φ g := by
    intro f g n hfg
    have e : Φ f - Φ g = (f - g) * (Z + Q * (f + g - 1)) := by simp only [Φ]; ring
    rw [e, pow_succ]
    exact mul_dvd_mul hfg (dvd_add (dvd_of_const z0) ((dvd_of_const q0).mul_right _))
  have hst : ∀ m, (X : PowerSeries ℝ)^(m+1) ∣ h (m+1) - h m := by
    intro m
    induction m with
    | zero =>
      have := hd (h 1) (h 0) 0 (by simp)
      have e : h 1 - h 0 = Z := by rw [hs]; simp [h, Φ]
      rw [e, pow_one]; exact dvd_of_const z0
    | succ m ih => rw [hs (m+1), hs m]; exact hd _ _ _ (by rwa [← hs m])
  have hst' : ∀ m k, (X : PowerSeries ℝ)^(m+1) ∣ h (m+k) - h m := by
    intro m k
    induction k with
    | zero => simp
    | succ k ih =>
      have := dvd_add ((pow_dvd_pow X (by omega : m+1 ≤ m+k+1)).trans (hst (m+k))) ih
      simpa [add_assoc] using this
  let H : PowerSeries ℝ := PowerSeries.mk fun n => coeff n (h n)
  have hH : ∀ n, (X : PowerSeries ℝ)^(n+1) ∣ H - h n := by
    intro n; rw [X_pow_dvd_iff]; intro m hm
    have := X_pow_dvd_iff.1 (hst' m (n-m)) m (Nat.lt_succ_self m)
    rw [show m + (n-m) = n by omega, map_sub] at this
    rw [map_sub, coeff_mk]; linarith
  refine ⟨H, fun n => by rw [coeff_mk]; exact (hn n).1 n, ?_, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simp [h]
  · refine sub_eq_zero.1 (eq_zero_of_dvd fun n => ?_)
    have h1 := (pow_dvd_pow X (by omega : n ≤ n+1+1)).trans (hH (n+1))
    have h2 := (pow_dvd_pow X (by omega : n ≤ n+1+1)).trans (hd _ _ _ (hH n))
    have := dvd_sub h1 h2
    rwa [hs, show H - Φ (h n) - (Φ H - Φ (h n)) = H - Φ H by ring] at this

/-- uniqueness for the score recurrence -/
theorem rec_unique {B U V : PowerSeries ℝ} (hB : constantCoeff B = 1) (hU : constantCoeff U = 0) (hV : constantCoeff V = 0)
    (f : ℤ → PowerSeries ℝ) (h : ∀ k, B * f k - U * f (k+1) - V * f (k-1) = 0) (k : ℤ) : f k = 0 := by
  refine eq_zero_of_dvd fun n => ?_
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have e : f k = f (k+1) * U + f (k-1) * V + f k * (1 - B) := by linear_combination h k
    rw [e, pow_succ]
    exact dvd_add (dvd_add (mul_dvd_mul (ih _) (dvd_of_const hU)) (mul_dvd_mul (ih _) (dvd_of_const hV)))
      (mul_dvd_mul (ih _) (dvd_of_const (by simp [hB])))

/-- summation over positive scores -/
theorem sum_pos {M N : PowerSeries ℝ} (Ψ K : ℤ → PowerSeries ℝ)
    (hs : ∀ (k : ℤ) (n : ℕ), (n : ℤ) < |k| → coeff n (Ψ k) = 0)
    (hK : ∀ m : ℕ, (X : PowerSeries ℝ)^m ∣ K m)
    (h : ∀ k : ℤ, 1 ≤ k → M * Ψ k = N * (K (k-1) + K (k+1) - 2 * K k)) :
    M * posPart Ψ = N * (K 0 - K 1) := by
  refine sub_eq_zero.1 (eq_zero_of_dvd fun n => ?_)
  have tel : ∀ m : ℕ, M * ∑ k ∈ Icc 1 m, Ψ (k:ℤ) = N * (K 0 - K 1 + (K (m+1) - K m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega), mul_add, ih, h _ (by push_cast; omega)]
      push_cast; rw [show (m:ℤ) + 1 - 1 = m by ring]; ring
  have hp : (X : PowerSeries ℝ)^n ∣ posPart Ψ - ∑ k ∈ Icc 1 n, Ψ (k:ℤ) := by
    rw [X_pow_dvd_iff]; intro m hm
    rw [map_sub, posPart, coeff_mk, map_sum, sub_eq_zero]
    refine sum_subset (Icc_subset_Icc_right hm.le) fun k hk hk' => hs _ _ ?_
    rw [mem_Icc] at hk hk'; rw [Nat.abs_cast]; omega
  have h1 := hp.mul_left M
  have h2 : (X : PowerSeries ℝ)^n ∣ N * (K (n+1) - K n) :=
    (dvd_sub ((pow_dvd_pow X (Nat.le_succ n)).trans (by simpa using hK (n+1))) (hK n)).mul_left N
  have := dvd_add h1 h2
  rwa [mul_sub, tel, show M * posPart Ψ - N * (K 0 - K 1 + (K (n+1) - K n)) + N * (K (n+1) - K n)
    = M * posPart Ψ - N * (K 0 - K 1) by ring] at this

theorem partC : PartC := by
  intro a b u v S U V F F' a0 b0 u0 v0 S0 nU nV nF nF' U0 V0 F0 F0' eU eV eF eF' Ψ hs hr
  obtain ⟨H, nH, H1, hH⟩ := exists_H (nF.mul' nF') (nU.mul' nV) (by simp [F0]) (by simp [U0])
  set D := Dser a b u v S with hD
  have D1 : constantCoeff D = 1 := by simp [hD, Dser, Lser, Eser, a0, b0, u0, S0]
  have Dne : D ≠ 0 := by intro h; rw [h] at D1; simp at D1
  have dZ : D * (U * V - F * F') = Lser - D + DU a b u v S + DV a b u v S := by
    apply mul_left_cancel₀ Dne
    have : D * (D * (U * V - F * F')) = (D * U) * (D * V) - (D * F) * (D * F') := by ring
    rw [this, eU, eV, eF, eF', hD]
    simp only [Dser, DU, DV, Eser, Pser, Rser]; ring
  have dC : D * (1 + U * V - F * F') = Cser a b u v S := by
    have : D * (1 + U * V - F * F') = D + D * (U * V - F * F') := by ring
    rw [this, dZ]; simp only [DU, DV, Cser, Gser, Pser, Rser]; ring
  set B := 1 + U * V - F * F' with hBd
  have hHB : H * B = 1 + U * V * H ^ 2 := by rw [hBd]; linear_combination hH
  have g0 : constantCoeff (U * H * (V * H)) = 0 := by simp [U0]
  set K := H * (1 - U * H * (V * H))⁻¹ with hKd
  have hinv := PowerSeries.mul_inv_cancel (1 - U * H * (V * H)) (by simp [U0])
  have nK : NN K := nH.mul' (NN.geom ((nU.mul' nH).mul' (nV.mul' nH)) g0)
  have K1 : constantCoeff K = 1 := by simp [hKd, H1, U0]
  have hK : K * (B - 2 * U * V * H) = 1 := by
    rw [hKd]; linear_combination hinv + (1 - U * H * (V * H))⁻¹ * hHB
  have ny : NN (V * H) := nV.mul' nH
  let κ : ℤ → PowerSeries ℝ := fun k => if 0 ≤ k then (V * H)^k.toNat * K else (U * H)^(-k).toNat * K
  have κp : ∀ m : ℕ, κ m = (V * H)^m * K := fun m => by simp [κ]
  have κn : ∀ m : ℕ, κ (-m) = (U * H)^m * K := fun m => by
    rcases m.eq_zero_or_pos with h | h
    · simp [κ, h]
    · simp only [κ]; rw [if_neg (by omega)]; simp
  have κr : ∀ k, B * κ k - U * κ (k+1) - V * κ (k-1) = if k = 0 then 1 else 0 := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · rcases m with _ | m
      · have e1 : κ 0 = K := by simpa using κp 0
        have e2 : κ (0+1) = V * H * K := by simpa using κp 1
        have e3 : κ (0-1) = U * H * K := by simpa using κn 1
        simp only [Nat.cast_zero]
        rw [e1, e2, e3, if_pos trivial]; linear_combination hK
      · rw [if_neg (by omega), show ((m+1 : ℕ) : ℤ) + 1 = ((m+2 : ℕ) : ℤ) by push_cast; ring,
          show ((m+1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, κp, κp, κp]
        linear_combination ((V*H)^m * K * V) * hHB
    · rcases m with _ | m
      · have e1 : κ 0 = K := by simpa using κp 0
        have e2 : κ (0+1) = V * H * K := by simpa using κp 1
        have e3 : κ (0-1) = U * H * K := by simpa using κn 1
        simp only [Nat.cast_zero, neg_zero]
        rw [e1, e2, e3, if_pos trivial]; linear_combination hK
      · rw [if_neg (by omega), show -((m+1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring,
          show -((m+1 : ℕ) : ℤ) - 1 = -((m+2 : ℕ) : ℤ) by push_cast; ring, κn, κn, κn]
        linear_combination ((U*H)^m * K * U) * hHB
  have expl : ∀ k, D * Lser * Ψ k = D * (if k = 0 then 1 else 0)
      + S * Rser a b u v * (κ (k-1) + κ (k+1) - 2 * κ k) := by
    intro k
    refine sub_eq_zero.1 (rec_unique (B := B) (U := U) (V := V) (by simp [hBd, U0, F0]) U0 V0
      (fun k => D * Lser * Ψ k - (D * (if k = 0 then 1 else 0)
      + S * Rser a b u v * (κ (k-1) + κ (k+1) - 2 * κ k))) (fun k => ?_) k)
    have h0 := hr k
    have r1 : (if k = 0 then Gser a b u v else if k = -1 then - Pser a b u v
          else if k = 1 then - Pser b a u v else 0) = Gser a b u v * (if k = 0 then 1 else 0)
          - Pser a b u v * (if k + 1 = 0 then 1 else 0) - Pser b a u v * (if k - 1 = 0 then 1 else 0) := by
      split_ifs <;> first | omega | simp
    rw [r1, ← dC, ← eU, ← eV] at h0
    have k0 := κr k; have k1 := κr (k+1); have k2 := κr (k-1)
    have c1 : D * B = Lser * Gser a b u v + 2 * S * Rser a b u v := dC
    have c2 : D * U = Lser * Pser a b u v + S * Rser a b u v := eU
    have c3 : D * V = Lser * Pser b a u v + S * Rser a b u v := eV
    generalize (if k = 0 then (1 : PowerSeries ℝ) else 0) = t0 at *
    generalize (if k + 1 = 0 then (1 : PowerSeries ℝ) else 0) = t1 at *
    generalize (if k - 1 = 0 then (1 : PowerSeries ℝ) else 0) = t2 at *
    simp only [show k + 1 - 1 = k by ring, show k - 1 + 1 = k by ring] at *
    linear_combination Lser * h0 - S * Rser a b u v * (k2 + k1 - 2 * k0) - t0 * c1 + t1 * c2 + t2 * c3
  have dvdx : (X : PowerSeries ℝ) ∣ U * H := (dvd_of_const U0).mul_right _
  have dvdy : (X : PowerSeries ℝ) ∣ V * H := (dvd_of_const V0).mul_right _
  have sB := sum_pos (M := D * Lser) (N := S * Rser a b u v) Ψ κ hs
    (fun m => by rw [κp]; exact (pow_dvd_pow_of_dvd dvdy m).mul_right _)
    (fun k hk => by rw [expl k, if_neg (by omega)]; ring)
  have sA := sum_pos (M := D * Lser) (N := S * Rser a b u v) (fun k => Ψ (-k)) (fun k => κ (-k))
    (fun k n h => hs _ _ (by rwa [abs_neg]))
    (fun m => by rw [κn]; exact (pow_dvd_pow_of_dvd dvdx m).mul_right _)
    (fun k hk => by
      rw [expl (-k), if_neg (by omega), show -(k-1) = -k+1 by ring, show -(k+1) = -k-1 by ring]; ring)
  have e0 : κ 0 = K := by simpa using κp 0
  have e1 : κ 1 = V * H * K := by simpa using κp 1
  have e2 : κ (-1) = U * H * K := by simpa using κn 1
  simp only [neg_zero] at sA
  rw [e0, e1] at sB
  rw [e0, e2] at sA
  have Lne : (Lser : PowerSeries ℝ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [Lser] at this
  have hUV : D * (U - V) = Lser * (a - b) := by
    rw [mul_sub, eU, eV]; simp only [DU, DV, Pser]; ring
  refine ⟨H, K, V * H, nH, nK, ny, H1, K1, ?_, ?_⟩
  · apply mul_left_cancel₀ Lne
    linear_combination D * sB - D * sA + S * Rser a b u v * K * H * hUV
  · have c1 : D * B = Lser * Gser a b u v + 2 * S * Rser a b u v := dC
    have c2 : D * U = Lser * Pser a b u v + S * Rser a b u v := eU
    have hG : Gser a b u v = 1 - a + b + 2 * Pser a b u v := by simp only [Gser, Pser]; ring
    have hQ : K * (D * B - 2 * (D * U) * (V * H)) = D := by linear_combination D * hK
    rw [← dC]
    have hJ : D * B - 2 * (D * U) = Lser * (1 - a + b) := by rw [c1, c2, hG]; ring
    linear_combination (-2 * B) * D * sB + D * c1 - 2 * S * Rser a b u v * hQ
      + 2 * S * Rser a b u v * K * (V * H) * hJ
end Litt
