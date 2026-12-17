import Litt.PartA
import Litt.PartB
import Litt.PartC
import Litt.CoinCore

/-!
# The positive score root for binary words

This strengthens the calculation in Part C while keeping its original interface available.
Retaining the identities for the same witnesses lets us shift the formula for the margin.
-/

open PowerSeries Finset
namespace Litt

theorem H_sub_one_nn {Z Q H : PowerSeries ℝ} (hZ : NN Z) (hQ : NN Q) (q0 : constantCoeff Q = 0)
    (nH : NN H) (hH : H = 1 + Z * H + Q * (H * (H - 1))) : NN (H - 1) := by
  have e : H - 1 = Z * H + Q * (H * (H - 1)) := by linear_combination hH
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [e, map_add]
    refine add_nonneg (hZ.mul' nH n) ?_
    rw [coeff_mul]
    refine sum_nonneg fun i hi => ?_
    rcases Nat.eq_zero_or_pos i.1 with h1 | h1
    · rw [h1, coeff_zero_eq_constantCoeff_apply, q0, zero_mul]
    · refine mul_nonneg (hQ _) ?_
      rw [coeff_mul]
      refine sum_nonneg fun j hj => mul_nonneg (nH _) (ih _ ?_)
      have := mem_antidiagonal.1 hi
      have := mem_antidiagonal.1 hj
      omega

/-- Part C with `y = V * H`, `K * Q(y) = D`, the quadratic and `H - 1 ≥ 0` kept. The witnesses also give both identities in `PartC`. -/
theorem partC_strong (a b u v S U V F F' : PowerSeries ℝ)
    (a0 : constantCoeff a = 0) (b0 : constantCoeff b = 0) (u0 : constantCoeff u = 0)
    (_v0 : constantCoeff v = 0) (S0 : constantCoeff S = 0) (nU : NN U) (nV : NN V) (nF : NN F) (nF' : NN F')
    (U0 : constantCoeff U = 0) (V0 : constantCoeff V = 0) (F0 : constantCoeff F = 0)
    (_F0' : constantCoeff F' = 0)
    (eU : Dser a b u v S * U = DU a b u v S) (eV : Dser a b u v S * V = DV a b u v S)
    (eF : Dser a b u v S * F = Lser * u + S) (eF' : Dser a b u v S * F' = Lser * v + S)
    (Ψ : ℤ → PowerSeries ℝ) (hs : ∀ (k : ℤ) (n : ℕ), (n : ℤ) < |k| → coeff n (Ψ k) = 0)
    (hr : ∀ k : ℤ, Cser a b u v S * Ψ k - DU a b u v S * Ψ (k + 1) - DV a b u v S * Ψ (k - 1)
        = if k = 0 then Gser a b u v else if k = -1 then - Pser a b u v
          else if k = 1 then - Pser b a u v else 0) :
    ∃ H K : PowerSeries ℝ, NN H ∧ NN (H - 1) ∧ NN K ∧ constantCoeff H = 1 ∧ constantCoeff K = 1 ∧
      K * (Cser a b u v S - 2 * DU a b u v S * (V * H)) = Dser a b u v S ∧
      Cser a b u v S * (V * H) = DV a b u v S + DU a b u v S * (V * H) ^ 2 ∧
      Dser a b u v S ^ 2 * (posPart Ψ - posPart fun k => Ψ (-k))
        = S * (a - b) * Rser a b u v * K * H ∧
      Cser a b u v S * Dser a b u v S * (1 - 2 * Lser * posPart Ψ)
        = Lser * (Gser a b u v * Dser a b u v S
            + 2 * S * Rser a b u v * (1 - a + b) * K * (V * H)) := by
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
    · simp only [κ]; rw [ite_eq_right (by omega)]; simp
  have κr : ∀ k, B * κ k - U * κ (k+1) - V * κ (k-1) = if k = 0 then 1 else 0 := by
    intro k
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · rcases m with _ | m
      · have e1 : κ 0 = K := by simpa using κp 0
        have e2 : κ (0+1) = V * H * K := by simpa using κp 1
        have e3 : κ (0-1) = U * H * K := by simpa using κn 1
        simp only [Nat.cast_zero]
        rw [e1, e2, e3, ite_eq_left trivial]; linear_combination hK
      · rw [ite_eq_right (by omega), show ((m+1 : ℕ) : ℤ) + 1 = ((m+2 : ℕ) : ℤ) by push_cast; ring,
          show ((m+1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring, κp, κp, κp]
        linear_combination ((V*H)^m * K * V) * hHB
    · rcases m with _ | m
      · have e1 : κ 0 = K := by simpa using κp 0
        have e2 : κ (0+1) = V * H * K := by simpa using κp 1
        have e3 : κ (0-1) = U * H * K := by simpa using κn 1
        simp only [Nat.cast_zero, neg_zero]
        rw [e1, e2, e3, ite_eq_left trivial]; linear_combination hK
      · rw [ite_eq_right (by omega), show -((m+1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring,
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
    (fun k hk => by rw [expl k, ite_eq_right (by omega)]; ring)
  have sA := sum_pos (M := D * Lser) (N := S * Rser a b u v) (fun k => Ψ (-k)) (fun k => κ (-k))
    (fun k n h => hs _ _ (by rwa [abs_neg]))
    (fun m => by rw [κn]; exact (pow_dvd_pow_of_dvd dvdx m).mul_right _)
    (fun k hk => by
      rw [expl (-k), ite_eq_right (by omega), show -(k-1) = -k+1 by ring, show -(k+1) = -k-1 by ring]; ring)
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
  have hQ' : K * (D * B - 2 * (D * U) * (V * H)) = D := by linear_combination D * hK
  refine ⟨H, K, nH, H_sub_one_nn (nF.mul' nF') (nU.mul' nV) (by simp [U0]) nH hH, nK, H1, K1, ?_, ?_, ?_, ?_⟩
  · rw [← dC, ← eU]; exact hQ'
  · rw [← dC, ← eU, ← eV]; linear_combination D * V * hHB
  · apply mul_left_cancel₀ Lne
    linear_combination D * sB - D * sA + S * Rser a b u v * K * H * hUV
  · have c1 : D * B = Lser * Gser a b u v + 2 * S * Rser a b u v := dC
    have c2 : D * U = Lser * Pser a b u v + S * Rser a b u v := eU
    have hG : Gser a b u v = 1 - a + b + 2 * Pser a b u v := by simp only [Gser, Pser]; ring
    rw [← dC]
    have hJ : D * B - 2 * (D * U) = Lser * (1 - a + b) := by rw [c1, c2, hG]; ring
    linear_combination (-2 * B) * D * sB + D * c1 - 2 * S * Rser a b u v * hQ'
      + 2 * S * Rser a b u v * K * (V * H) * hJ

theorem coinKernel : CoinKernel := by
  intro A B hord
  obtain ⟨hl, hlt⟩ := hord
  dsimp only
  have hAB : A ≠ B := by rintro rfl; exact lt_irrefl _ hlt
  have hp : IsLaw (unif (Fin 2)) := unif_law (by simp)
  have hw : wordProb (unif (Fin 2)) A = wordProb (unif (Fin 2)) B := by
    rw [wordProb_unif, wordProb_unif, hl]
  obtain ⟨nA, nB⟩ := ne_nil hAB hl
  obtain ⟨U, V, F, F', nU, nV, nF, nF', U0, V0, F0, F0', eU, eV, eF, eF'⟩ :=
    partB (Fin 2) (unif (Fin 2)) hp A B hAB hl hw
  have a0 := ov_zero (unif (Fin 2)) A A
  have b0 := ov_zero (unif (Fin 2)) B B
  have u0 := ov_zero (unif (Fin 2)) A B
  have v0 := ov_zero (unif (Fin 2)) B A
  have S0 := Sser_zero (unif (Fin 2)) A nA
  obtain ⟨H, K, nH, nH1, nK, H1, K1, hKQ, hroot, -, hmar⟩ :=
    partC_strong _ _ _ _ _ U V F F' a0 b0 u0 v0 S0 nU nV nF nF' U0 V0 F0 F0' eU eV eF eF'
      (Psi (unif (Fin 2)) A B) (Psi_support _ A B nA nB)
      (partA (Fin 2) _ hp.sum_eq_one A B hAB hl hw)
  rw [posPart_Psi _ A B nB] at hmar
  have hD1 := D_const (v := ov (unif (Fin 2)) B A) a0 b0 u0 S0
  have hC1 := C_const (v := ov (unif (Fin 2)) B A) a0 b0 u0 S0
  have hDi := PowerSeries.mul_inv_cancel _ (show constantCoeff (Dser (ov (unif (Fin 2)) A A)
    (ov (unif (Fin 2)) B B) (ov (unif (Fin 2)) A B) (ov (unif (Fin 2)) B A) (Sser (unif (Fin 2)) A)) ≠ 0 by
      rw [hD1]; simp)
  have hQ1 : constantCoeff (Cser (ov (unif (Fin 2)) A A) (ov (unif (Fin 2)) B B) (ov (unif (Fin 2)) A B)
      (ov (unif (Fin 2)) B A) (Sser (unif (Fin 2)) A) - 2 * DU (ov (unif (Fin 2)) A A) (ov (unif (Fin 2)) B B)
      (ov (unif (Fin 2)) A B) (ov (unif (Fin 2)) B A) (Sser (unif (Fin 2)) A) * (V * H)) = 1 := by
    simp [hC1, V0]
  have hQi := PowerSeries.mul_inv_cancel _ (show constantCoeff (Cser (ov (unif (Fin 2)) A A)
      (ov (unif (Fin 2)) B B) (ov (unif (Fin 2)) A B)
      (ov (unif (Fin 2)) B A) (Sser (unif (Fin 2)) A) - 2 * DU (ov (unif (Fin 2)) A A) (ov (unif (Fin 2)) B B)
      (ov (unif (Fin 2)) A B) (ov (unif (Fin 2)) B A) (Sser (unif (Fin 2)) A) * (V * H)) ≠ 0 by
        rw [hQ1]; simp)
  have hL : (PowerSeries.mk 1 : PowerSeries ℝ) * Lser = 1 := mk_one_mul_one_sub_eq_one ℝ
  simp only [Coin.Data.IsRoot, Coin.Data.Q, Coin.Data.C₀, Coin.Data.dU, Coin.Data.dV, Coin.Data.D,
    Coin.Data.V, Coin.Data.G, Coin.Data.P, Coin.data]
  generalize ov (unif (Fin 2)) A A = a at *
  generalize ov (unif (Fin 2)) B B = b at *
  generalize ov (unif (Fin 2)) A B = u at *
  generalize ov (unif (Fin 2)) B A = v at *
  generalize Sser (unif (Fin 2)) A = S at *
  have hV : DV a b u v S * (Dser a b u v S)⁻¹ = V := by rw [← eV]; linear_combination V * hDi
  refine ⟨V * H, ⟨by simp [V0], nV.mul' nH, ?_, ?_, hroot⟩, ?_⟩
  · show NN (V * H - DV a b u v S * (Dser a b u v S)⁻¹)
    rw [hV, show V * H - V = V * (H - 1) by ring]
    exact nV.mul' nH1
  · show NN (Dser a b u v S * (Cser a b u v S - 2 * DU a b u v S * (V * H))⁻¹)
    have : Dser a b u v S * (Cser a b u v S - 2 * DU a b u v S * (V * H))⁻¹ = K := by
      linear_combination (-(Cser a b u v S - 2 * DU a b u v S * (V * H))⁻¹) * hKQ + K * hQi
    rw [this]; exact nK
  · show (Cser a b u v S - 2 * DU a b u v S * (V * H)) *
        (PowerSeries.mk 1 - 2 * PowerSeries.mk (winProb (unif (Fin 2)) B A)) = Gser a b u v - 2 * Pser a b u v * (V * H)
    have hCD : Cser a b u v S * Dser a b u v S ≠ 0 := by
      intro h0
      have := congrArg constantCoeff h0
      simp [hC1, hD1] at this
    apply mul_left_cancel₀ hCD
    generalize PowerSeries.mk (winProb (unif (Fin 2)) B A) = W at *
    generalize (PowerSeries.mk 1 : PowerSeries ℝ) = M1 at *
    simp only [Cser, DU, Gser, Pser, Rser] at hmar hKQ ⊢
    linear_combination (M1 * (Lser * (1 + a + b + 2 * (a * b) - 2 * (u * v)) + 2 * S * (1 + a + b - u - v)
        - 2 * (Lser * (a + a * b - u * v) + S * (1 + a + b - u - v)) * (V * H))) * hmar
      + (2 * M1 * Lser * S * (1 + a + b - u - v) * (1 - a + b) * (V * H)) * hKQ
      + (2 * (Lser * (1 + a + b + 2 * (a * b) - 2 * (u * v)) + 2 * S * (1 + a + b - u - v)) * Dser a b u v S
          * (Lser * (1 + a + b + 2 * (a * b) - 2 * (u * v)) + 2 * S * (1 + a + b - u - v)
            - 2 * (Lser * (a + a * b - u * v) + S * (1 + a + b - u - v)) * (V * H)) * W
        + (Lser * (1 + a + b + 2 * (a * b) - 2 * (u * v)) + 2 * S * (1 + a + b - u - v)) * Dser a b u v S
          * ((1 + a + b + 2 * (a * b) - 2 * (u * v)) - 2 * (a + a * b - u * v) * (V * H))) * hL

/-- Forgetting the root recovers exactly the original Part C interface. -/
example : PartC := by
  intro a b u v S U V F F' a0 b0 u0 v0 S0 nU nV nF nF' U0 V0 F0 F0' eU eV eF eF' Ψ hs hr
  obtain ⟨H, K, nH, -, nK, H1, K1, -, -, h1, h2⟩ :=
    partC_strong a b u v S U V F F' a0 b0 u0 v0 S0 nU nV nF nF' U0 V0 F0 F0' eU eV eF eF' Ψ hs hr
  exact ⟨H, K, V * H, nH, nK, nV.mul' nH, H1, K1, h1, h2⟩

/-- The root is unique: `IsRoot` pins `y` down, so `∀ y, IsRoot y → …` in `CoinConst` is harmless. -/
theorem root_unique {C dU dV y y' : PowerSeries ℝ} (hC : constantCoeff C = 1) (hU : constantCoeff dU = 0)
    (h : C * y = dV + dU * y ^ 2) (h' : C * y' = dV + dU * y' ^ 2) : y = y' := by
  refine sub_eq_zero.1 (eq_zero_of_dvd fun n => ?_)
  induction n with
  | zero => simp
  | succ n ih =>
    have e : y - y' = (y - y') * ((1 - C) + dU * (y + y')) := by linear_combination h - h'
    rw [e, pow_succ]
    exact mul_dvd_mul ih (dvd_add (dvd_of_const (by simp [hC])) ((dvd_of_const hU).mul_right _))

#print axioms partC_strong
#print axioms root_unique
#print axioms coinKernel
end Litt
