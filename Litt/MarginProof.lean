import Litt.Final
import Litt.Margin

/-!
# Winning by a margin: proofs of `LawExcess`, `LawConvex`, `MarginLarge`

The score recurrence of part A and the first-passage series of part B give, as inside the proof of
part C, the explicit score series `D L Ψ_k = S R (κ_{k-1} + κ_{k+1} - 2 κ_k)` for `k ≠ 0`, with
`κ_k = y^k K` and `κ_{-k} = x^k K` for `k ≥ 0`, where `x = U H`, `y = V H` have nonnegative coefficients.
Summing with the weights `(k - m)^+` gives `D L ∑_n E(N_B - N_A - m)^+ z^n = S R y^m K` and the same with
`x` for the other player. Hence

  `∑_n (E(N_A - N_B - m)^+ - E(N_B - N_A - m)^+) z^n = (W_B - W_A) * ∑_{i < m} x^i y^(m-1-i)`,

and the second factor has nonnegative coefficients.
-/

open PowerSeries Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Litt

/-! ### the explicit score series (the construction inside `partC`, exported) -/

theorem score_explicit (a b u v S U V F F' : PowerSeries ℝ)
    (a0 : constantCoeff a = 0) (b0 : constantCoeff b = 0) (u0 : constantCoeff u = 0)
    (v0 : constantCoeff v = 0) (S0 : constantCoeff S = 0) (nU : NN U) (nV : NN V) (nF : NN F)
    (nF' : NN F') (U0 : constantCoeff U = 0) (V0 : constantCoeff V = 0) (F0 : constantCoeff F = 0)
    (F0' : constantCoeff F' = 0)
    (eU : Dser a b u v S * U = DU a b u v S) (eV : Dser a b u v S * V = DV a b u v S)
    (eF : Dser a b u v S * F = Lser * u + S) (eF' : Dser a b u v S * F' = Lser * v + S)
    (Ψ : ℤ → PowerSeries ℝ)
    (hr : ∀ k : ℤ, Cser a b u v S * Ψ k - DU a b u v S * Ψ (k + 1) - DV a b u v S * Ψ (k - 1)
        = if k = 0 then Gser a b u v else if k = -1 then - Pser a b u v
          else if k = 1 then - Pser b a u v else 0) :
    ∃ (x y K : PowerSeries ℝ) (κ : ℤ → PowerSeries ℝ), NN x ∧ NN y ∧
      (X : PowerSeries ℝ) ∣ x ∧ (X : PowerSeries ℝ) ∣ y ∧
      (∀ m : ℕ, κ m = y ^ m * K) ∧ (∀ m : ℕ, κ (-(m : ℤ)) = x ^ m * K) ∧
      ∀ k : ℤ, Dser a b u v S * Lser * Ψ k = Dser a b u v S * (if k = 0 then 1 else 0)
        + S * Rser a b u v * (κ (k-1) + κ (k+1) - 2 * κ k) := by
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
  have hK : K * (B - 2 * U * V * H) = 1 := by
    rw [hKd]; linear_combination hinv + (1 - U * H * (V * H))⁻¹ * hHB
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
  exact ⟨U * H, V * H, K, κ, nU.mul' nH, nV.mul' nH, (dvd_of_const U0).mul_right _,
    (dvd_of_const V0).mul_right _, κp, κn, expl⟩

/-! ### summation with the weights `(k - m)^+` -/

/-- The series `∑_n (∑_{j ≥ 1} j [z^n] Ψ_{m+j}) z^n`, for a family with `[z^n] Ψ_k = 0` for `k > n`. -/
noncomputable def exPart (Ψ : ℤ → PowerSeries ℝ) (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ j ∈ Icc 1 n, (j : ℝ) * coeff n (Ψ (m + j))

theorem coeff_natCast_mul (j n : ℕ) (f : PowerSeries ℝ) :
    coeff n ((j : PowerSeries ℝ) * f) = (j : ℝ) * coeff n f := by
  rw [← map_natCast (C : ℝ →+* PowerSeries ℝ), coeff_C_mul]

theorem sum_ex {M N : PowerSeries ℝ} (Ψ K : ℤ → PowerSeries ℝ) (m : ℕ)
    (hs : ∀ (k : ℤ) (n : ℕ), (n : ℤ) < |k| → coeff n (Ψ k) = 0)
    (hK : ∀ i : ℕ, (X : PowerSeries ℝ)^i ∣ K i)
    (h : ∀ k : ℤ, 1 ≤ k → M * Ψ k = N * (K (k-1) + K (k+1) - 2 * K k)) :
    M * exPart Ψ m = N * K m := by
  refine sub_eq_zero.1 (eq_zero_of_dvd fun n => ?_)
  have tel : ∀ J : ℕ, M * ∑ j ∈ Icc 1 J, (j : PowerSeries ℝ) * Ψ ((m : ℤ) + j)
      = N * (K m - ((J : PowerSeries ℝ) + 1) * K ((m : ℤ) + J) + (J : PowerSeries ℝ) * K ((m : ℤ) + J + 1)) := by
    intro J
    induction J with
    | zero => simp
    | succ J ih =>
      have h1 := h ((m : ℤ) + (J + 1 : ℕ)) (by push_cast; omega)
      push_cast at h1
      rw [show (m : ℤ) + (J + 1) - 1 = m + J by ring] at h1
      rw [sum_Icc_succ_top (by omega), mul_add, ih]
      push_cast
      simp only [← add_assoc] at h1 ⊢
      linear_combination ((J : PowerSeries ℝ) + 1) * h1
  have hp : (X : PowerSeries ℝ)^n ∣ exPart Ψ m - ∑ j ∈ Icc 1 n, (j : PowerSeries ℝ) * Ψ ((m : ℤ) + j) := by
    rw [X_pow_dvd_iff]; intro i hi
    rw [map_sub, exPart, coeff_mk, map_sum, sub_eq_zero]
    simp_rw [coeff_natCast_mul]
    refine sum_subset (Icc_subset_Icc_right hi.le) fun j hj hj' => ?_
    rw [mem_Icc] at hj hj'
    rw [hs _ _ ?_, mul_zero]
    rw [abs_of_nonneg (by positivity)]; omega
  have hKn : (X : PowerSeries ℝ)^n ∣ K ((m : ℤ) + n) := by
    have := hK (m + n); push_cast at this
    exact (pow_dvd_pow X (Nat.le_add_left n m)).trans this
  have hKn1 : (X : PowerSeries ℝ)^n ∣ K ((m : ℤ) + n + 1) := by
    have := hK (m + n + 1); push_cast at this
    exact (pow_dvd_pow X (by omega : n ≤ m + n + 1)).trans this
  have h1 := hp.mul_left M
  have h2 : (X : PowerSeries ℝ)^n ∣ N * (- (((n : PowerSeries ℝ) + 1) * K ((m : ℤ) + n))
      + (n : PowerSeries ℝ) * K ((m : ℤ) + n + 1)) :=
    (dvd_add ((hKn.mul_left _).neg_right) (hKn1.mul_left _)).mul_left N
  have := dvd_add h1 h2
  rwa [mul_sub, tel, show M * exPart Ψ m - N * (K m - ((n : PowerSeries ℝ) + 1) * K ((m : ℤ) + n)
      + (n : PowerSeries ℝ) * K ((m : ℤ) + n + 1)) + N * (- (((n : PowerSeries ℝ) + 1) * K ((m : ℤ) + n))
      + (n : PowerSeries ℝ) * K ((m : ℤ) + n + 1)) = M * exPart Ψ m - N * K m by ring] at this

/-! ### from strings to series -/
section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- The excess of `B` over level `m` is the weighted sum of the score probabilities. -/
theorem exPart_Psi (p : α → ℝ) (A B : List α) (hB : B ≠ []) (m : ℕ) :
    exPart (Psi p A B) m = mk fun n => excessMean p B A n m := by
  ext n
  simp only [exPart, Psi, coeff_mk, scoreProb, excessMean]
  symm
  rw [← sum_filter_of_ne (p := fun s : Fin n → α => 1 ≤ occ B (List.ofFn s) - occ A (List.ofFn s) - m)
    (fun s _ hne => by
      by_contra h0
      apply hne
      have : occ B (List.ofFn s) - occ A (List.ofFn s) - m = 0 := by omega
      rw [this]; simp)]
  rw [← sum_fiberwise_of_maps_to (t := Icc 1 n)
    (g := fun s : Fin n → α => occ B (List.ofFn s) - occ A (List.ofFn s) - m)]
  · refine sum_congr rfl fun j hj => ?_
    rw [mem_Icc] at hj
    have hset : (univ.filter fun s : Fin n → α => (occ B (List.ofFn s) : ℤ) - occ A (List.ofFn s) = m + j)
        = ((univ.filter fun s : Fin n → α => 1 ≤ occ B (List.ofFn s) - occ A (List.ofFn s) - m).filter
            fun s => occ B (List.ofFn s) - occ A (List.ofFn s) - m = j) := by
      ext s; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hset, mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [(mem_filter.1 hs).2]
  · intro s hs
    have h2 := occ_le B (List.ofFn s) hB
    rw [List.length_ofFn] at h2
    simp only [mem_filter, mem_univ, true_and, mem_Icc] at hs ⊢
    omega

/-- The margin series identity: for every law and `A ≠ B` of equal length and probability,
`∑_n (E(N_A - N_B - m)^+ - E(N_B - N_A - m)^+) z^n = (W_B - W_A) h_{m-1}(x, y)` with `x, y ≥ 0`. -/
theorem margin_series {p : α → ℝ} (hp : IsLaw p) {A B : List α} (hne : A ≠ B)
    (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) :
    ∃ x y : PowerSeries ℝ, NN x ∧ NN y ∧ ∀ m : ℕ,
      (mk fun n => excessMean p A B n m) - (mk fun n => excessMean p B A n m)
        = (mk (winProb p B A) - mk (winProb p A B)) * ∑ i ∈ range m, x ^ i * y ^ (m - 1 - i) := by
  obtain ⟨nA, nB⟩ := ne_nil hne hl
  obtain ⟨U, V, F, F', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := partB α p hp A B hne hl hw
  obtain ⟨x, y, K, κ, nx, ny, dx, dy, κp, κn, expl⟩ :=
    score_explicit (ov p A A) (ov p B B) (ov p A B) (ov p B A) (Sser p A) U V F F'
      (ov_zero ..) (ov_zero ..) (ov_zero ..) (ov_zero ..) (Sser_zero p A nA)
      h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (Psi p A B) (partA α p hp.sum_eq_one A B hne hl hw)
  have hs := Psi_support p A B nA nB
  have hDc : constantCoeff (Dser (ov p A A) (ov p B B) (ov p A B) (ov p B A) (Sser p A)) = 1 :=
    D_const (ov_zero ..) (ov_zero ..) (ov_zero ..) (Sser_zero p A nA)
  set D := Dser (ov p A A) (ov p B B) (ov p A B) (ov p B A) (Sser p A) with hD
  set R := Rser (ov p A A) (ov p B B) (ov p A B) (ov p B A) with hR
  set S := Sser p A with hS
  have Dne : D ≠ 0 := by intro h; rw [h] at hDc; simp at hDc
  have Lne : (Lser : PowerSeries ℝ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [Lser] at this
  have hKp : ∀ i : ℕ, (X : PowerSeries ℝ)^i ∣ κ i := fun i => by
    rw [κp]; exact (pow_dvd_pow_of_dvd dy i).mul_right _
  have hKn : ∀ i : ℕ, (X : PowerSeries ℝ)^i ∣ κ (-(i : ℤ)) := fun i => by
    rw [κn]; exact (pow_dvd_pow_of_dvd dx i).mul_right _
  have hpos : ∀ k : ℤ, 1 ≤ k → D * Lser * Psi p A B k = S * R * (κ (k-1) + κ (k+1) - 2 * κ k) := by
    intro k hk; rw [expl k, if_neg (by omega)]; ring
  have hneg : ∀ k : ℤ, 1 ≤ k → D * Lser * Psi p A B (-k)
      = S * R * (κ (-(k-1)) + κ (-(k+1)) - 2 * κ (-k)) := by
    intro k hk
    rw [expl (-k), if_neg (by omega), show -(k-1) = -k+1 by ring, show -(k+1) = -k-1 by ring]; ring
  have hs' : ∀ (k : ℤ) (n : ℕ), (n : ℤ) < |k| → coeff n (Psi p A B (-k)) = 0 :=
    fun k n h => hs _ _ (by rwa [abs_neg])
  -- the two strict-win series
  have sB := Litt.sum_pos (M := D * Lser) (N := S * R) (Psi p A B) κ hs hKp hpos
  have sA := Litt.sum_pos (M := D * Lser) (N := S * R) (fun k => Psi p A B (-k)) (fun k => κ (-k))
    hs' hKn hneg
  have e0 : κ 0 = K := by simpa using κp 0
  have e1 : κ 1 = y * K := by simpa using κp 1
  have e2 : κ (-1) = x * K := by simpa using κn 1
  simp only [neg_zero] at sA
  rw [e0, e1, posPart_Psi p A B nB] at sB
  simp only [Psi_neg] at sA
  rw [e0, e2, posPart_Psi p B A nA] at sA
  refine ⟨x, y, nx, ny, fun m => ?_⟩
  -- the two excess series
  have tB := sum_ex (M := D * Lser) (N := S * R) (Psi p A B) κ m hs hKp hpos
  have tA := sum_ex (M := D * Lser) (N := S * R) (fun k => Psi p A B (-k)) (fun k => κ (-k)) m
    hs' hKn hneg
  simp only [Psi_neg] at tA
  rw [exPart_Psi p A B nB, κp] at tB
  rw [exPart_Psi p B A nA, κn] at tA
  have hgeo := geom_sum₂_mul x y m
  apply mul_left_cancel₀ (mul_ne_zero Dne Lne)
  linear_combination tA - tB - (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) * (sB - sA) - S * R * K * hgeo

/-- All consequences at one length: the differences `g m = E(N_A - N_B - m)^+ - E(N_B - N_A - m)^+`
vanish for `m = 0`, equal the lead of `B` for `m = 1`, and are nonnegative if `B` was never behind. -/
theorem excess_facts {p : α → ℝ} (hp : IsLaw p) {A B : List α}
    (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) (n : ℕ) :
    excessMean p A B n 0 = excessMean p B A n 0 ∧
    excessMean p A B n 1 - excessMean p B A n 1 = winProb p B A n - winProb p A B n ∧
    ((∀ i ≤ n, winProb p A B i ≤ winProb p B A i) → ∀ m, excessMean p B A n m ≤ excessMean p A B n m) := by
  by_cases hne : A = B
  · subst hne; exact ⟨rfl, by simp, fun _ _ => le_rfl⟩
  obtain ⟨x, y, nx, ny, h⟩ := margin_series hp hne hl hw
  refine ⟨?_, ?_, fun hyp m => ?_⟩
  · have := congrArg (coeff n) (h 0)
    simp only [range_zero, sum_empty, mul_zero, map_sub, coeff_mk, map_zero] at this
    linarith
  · have := congrArg (coeff n) (h 1)
    simpa using this
  · have := congrArg (coeff n) (h m)
    rw [coeff_mul] at this
    simp only [map_sub, coeff_mk] at this
    have hnn : NN (∑ i ∈ range m, x ^ i * y ^ (m - 1 - i)) := fun k => by
      rw [map_sum]
      refine sum_nonneg fun i _ => ?_
      have hx : ∀ j : ℕ, NN (x ^ j) := fun j => by
        induction j with
        | zero => simpa using NN.one
        | succ j ih => rw [pow_succ]; exact ih.mul' nx
      have hy : ∀ j : ℕ, NN (y ^ j) := fun j => by
        induction j with
        | zero => simpa using NN.one
        | succ j ih => rw [pow_succ]; exact ih.mul' ny
      exact ((hx i).mul' (hy _)) k
    have : 0 ≤ excessMean p A B n m - excessMean p B A n m := by
      rw [this]
      refine sum_nonneg fun ij hij => mul_nonneg ?_ (hnn _)
      have := hyp ij.1 (by have := mem_antidiagonal.1 hij; omega)
      linarith
    linarith

theorem lawExcess : LawExcess := fun α _ _ p hp A B hl hw n hyp m =>
  (excess_facts hp hl hw n).2.2 hyp m

/-! ### convex functions -/

theorem second_diff_sum (f : ℕ → ℝ) (N : ℕ) :
    ∑ j ∈ Icc 1 N, (f (j + 1) - 2 * f j + f (j - 1)) = f (N + 1) - f N - f 1 + f 0 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]; ring

/-- `f d = f 1 * d + ∑_{j ≥ 1} (f (j+1) - 2 f j + f (j-1)) (d - j)^+` when `f 0 = 0`. -/
theorem convex_expand (f : ℕ → ℝ) (h0 : f 0 = 0) (N d : ℕ) (hd : d ≤ N + 1) :
    f d = f 1 * d + ∑ j ∈ Icc 1 N, (f (j + 1) - 2 * f j + f (j - 1)) * ((d - j : ℕ) : ℝ) := by
  induction N generalizing d with
  | zero =>
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> simp [h0]
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega)]
    rcases Nat.lt_or_ge d (N + 2) with h | h
    · rw [show d - (N + 1) = 0 by omega, Nat.cast_zero, mul_zero, add_zero]
      exact ih d (by omega)
    · have hdN : d = N + 2 := by omega
      subst hdN
      have e1 := ih (N + 1) le_rfl
      have e2 := second_diff_sum f N
      have e3 : ∑ j ∈ Icc 1 N, (f (j + 1) - 2 * f j + f (j - 1)) * ((N + 2 - j : ℕ) : ℝ)
          = ∑ j ∈ Icc 1 N, (f (j + 1) - 2 * f j + f (j - 1)) * ((N + 1 - j : ℕ) : ℝ)
            + ∑ j ∈ Icc 1 N, (f (j + 1) - 2 * f j + f (j - 1)) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun j hj => ?_
        rw [mem_Icc] at hj
        rw [show N + 2 - j = (N + 1 - j) + 1 by omega]; push_cast; ring
      rw [e3, e2, show N + 2 - (N + 1) = 1 by omega, show N + 1 + 1 = N + 2 by ring,
        Nat.add_sub_cancel]
      push_cast at e1 ⊢
      linarith

/-- `E f((N_X - N_Y)^+)` in terms of the excess means. -/
theorem marginMean_expand (p : α → ℝ) (f : ℕ → ℝ) (h0 : f 0 = 0) (X Y : List α) (hX : X ≠ []) (n : ℕ) :
    marginMean p f X Y n = f 1 * excessMean p X Y n 0
      + ∑ j ∈ Icc 1 (n + 1), (f (j + 1) - 2 * f j + f (j - 1)) * excessMean p X Y n j := by
  simp only [marginMean, excessMean]
  simp_rw [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  have h2 := occ_le X (List.ofFn s) hX
  rw [List.length_ofFn] at h2
  rw [convex_expand f h0 (n + 1) (occ X (List.ofFn s) - occ Y (List.ofFn s)) (by omega), add_mul,
    sum_mul, Nat.sub_zero]
  congr 1
  · ring
  · exact sum_congr rfl fun j _ => by ring

theorem lawConvex : LawConvex := by
  intro α _ _ p hp A B hl hw n hyp f h0 hconv
  by_cases hne : A = B
  · subst hne; simp
  obtain ⟨nA, nB⟩ := ne_nil hne hl
  obtain ⟨g0, g1, g⟩ := excess_facts hp hl hw n
  rw [marginMean_expand p f h0 A B nA n, marginMean_expand p f h0 B A nB n, g0]
  have hc : ∀ j ∈ Icc 1 (n + 1), 0 ≤ (f (j + 1) - 2 * f j + f (j - 1))
      * (excessMean p A B n j - excessMean p B A n j) := fun j hj => by
    rw [mem_Icc] at hj
    have := hconv j hj.1
    have := g hyp j
    exact mul_nonneg (by linarith) (by linarith)
  have h1 := single_le_sum hc (mem_Icc.2 ⟨le_rfl, by omega⟩ : 1 ∈ Icc 1 (n + 1))
  have e : ∑ j ∈ Icc 1 (n + 1), (f (j + 1) - 2 * f j + f (j - 1))
        * (excessMean p A B n j - excessMean p B A n j)
      = ∑ j ∈ Icc 1 (n + 1), (f (j + 1) - 2 * f j + f (j - 1)) * excessMean p A B n j
        - ∑ j ∈ Icc 1 (n + 1), (f (j + 1) - 2 * f j + f (j - 1)) * excessMean p B A n j := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun j _ => by ring
  rw [e, g1] at h1
  norm_num [h0] at h1
  linarith

/-! ### uniform letters, counts -/

theorem excessMean_unif (X Y : List α) (n m : ℕ) :
    excessMean (unif α) X Y n m
      = ((∑ s : Fin n → α, (occ X (List.ofFn s) - occ Y (List.ofFn s) - m) : ℕ) : ℝ)
        * (Fintype.card α : ℝ)⁻¹ ^ n := by
  simp [excessMean, unif, sum_mul]

theorem marginLarge : MarginLarge := by
  intro α _ _ hq A B hl hlt n m
  have hq0 : 0 < Fintype.card α := by omega
  have hp := unif_law hq0
  have hqR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hq0
  have hw : wordProb (unif α) A = wordProb (unif α) B := by rw [wordProb_unif, wordProb_unif, hl]
  obtain ⟨h1, h2, -⟩ := litt_large_alphabet α hq A B hl hlt
  have hyp : ∀ i ≤ n, winProb (unif α) A B i ≤ winProb (unif α) B A i := by
    intro i _
    rw [winProb_unif, winProb_unif]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rcases Nat.lt_or_ge i (firstHorizon A B) with h | h
    · exact_mod_cast (h1 i h).le
    · exact_mod_cast (h2 i h).le
  have := lawExcess α (unif α) hp A B hl hw n hyp m
  rw [excessMean_unif, excessMean_unif] at this
  have := le_of_mul_le_mul_right this (by positivity)
  exact_mod_cast this

end

/-! ### the three statements -/

theorem law_excess : LawExcess := lawExcess
theorem law_convex : LawConvex := lawConvex
theorem margin_large : MarginLarge := marginLarge

-- the statements, unfolded by hand, to guard against a changed definition
example (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p) (A B : List α)
    (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) (n : ℕ)
    (hyp : ∀ i ≤ n, (∑ s : Fin i → α with occ B (List.ofFn s) < occ A (List.ofFn s), ∏ k, p (s k))
      ≤ ∑ s : Fin i → α with occ A (List.ofFn s) < occ B (List.ofFn s), ∏ k, p (s k)) (m : ℕ) :
    (∑ s : Fin n → α, ((occ B (List.ofFn s) - occ A (List.ofFn s) - m : ℕ) : ℝ) * ∏ k, p (s k))
      ≤ ∑ s : Fin n → α, ((occ A (List.ofFn s) - occ B (List.ofFn s) - m : ℕ) : ℝ) * ∏ k, p (s k) :=
  law_excess α p hp A B hl hw n hyp m

example (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p) (A B : List α)
    (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) (n : ℕ)
    (hyp : ∀ i ≤ n, (∑ s : Fin i → α with occ B (List.ofFn s) < occ A (List.ofFn s), ∏ k, p (s k))
      ≤ ∑ s : Fin i → α with occ A (List.ofFn s) < occ B (List.ofFn s), ∏ k, p (s k))
    (f : ℕ → ℝ) (h0 : f 0 = 0) (hc : ∀ j, 1 ≤ j → 2 * f j ≤ f (j + 1) + f (j - 1)) :
    (∑ s : Fin n → α, f (occ B (List.ofFn s) - occ A (List.ofFn s)) * ∏ k, p (s k))
      + (f 2 - 2 * f 1) *
        ((∑ s : Fin n → α with occ A (List.ofFn s) < occ B (List.ofFn s), ∏ k, p (s k))
          - ∑ s : Fin n → α with occ B (List.ofFn s) < occ A (List.ofFn s), ∏ k, p (s k))
      ≤ ∑ s : Fin n → α, f (occ A (List.ofFn s) - occ B (List.ofFn s)) * ∏ k, p (s k) :=
  law_convex α p hp A B hl hw n hyp f h0 hc

example (α : Type) [Fintype α] [DecidableEq α] (hq : 3 ≤ Fintype.card α) (A B : List α)
    (hl : A.length = B.length) (hc : autocorr B < autocorr A) (n m : ℕ) :
    (∑ s : Fin n → α, (occ B (List.ofFn s) - occ A (List.ofFn s) - m))
      ≤ ∑ s : Fin n → α, (occ A (List.ofFn s) - occ B (List.ofFn s) - m) :=
  margin_large α hq A B hl hc n m

#print axioms law_excess
#print axioms law_convex
#print axioms margin_large

end Litt
