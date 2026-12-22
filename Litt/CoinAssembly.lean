module

public import Litt.CoinCore

@[expose] public section

/-!
# Assembly of the binary theorem from the five cases

The ordering and the first gap use the original factorization of the lead.
The three margin formulas allow separate treatments of short and constant words.
-/

open PowerSeries Finset
namespace Litt

theorem Pos.add_nn {f g : PowerSeries ℝ} (hf : Pos f) (hg : NN g) : Pos (f + g) := fun n => by
  rw [map_add]; exact add_pos_of_pos_of_nonneg (hf n) (hg n)

/-! ### the three margin identities, as identities between series

`C = L G + 2 S R`, `DU = L P + S R`, `G = J + 2 P`, `Q(t) = C - 2 DU t`. -/
section identities
variable {L G P R S J y V M Qi Ci QVi : PowerSeries ℝ}

/-- Alternative identity for the margin. `DU M = P + S R J / Q`. Uses `G DU - P C = S R J`. -/
theorem margin_alt (hG : G = J + 2 * P)
    (hQM : (L * G + 2 * S * R - 2 * (L * P + S * R) * y) * M = G - 2 * P * y)
    (hQi : (L * G + 2 * S * R - 2 * (L * P + S * R) * y) * Qi = 1) :
    (L * P + S * R) * M = P + S * R * (J * Qi) := by
  subst hG
  linear_combination (Qi * (L * P + S * R)) * hQM + (P - (L * P + S * R) * M) * hQi

/-- Regular identity for the margin. `M = G / C + 2 S (R / C) (J / Q) y`. -/
theorem margin_regular (hG : G = J + 2 * P)
    (hQM : (L * G + 2 * S * R - 2 * (L * P + S * R) * y) * M = G - 2 * P * y)
    (hQi : (L * G + 2 * S * R - 2 * (L * P + S * R) * y) * Qi = 1)
    (hCi : (L * G + 2 * S * R) * Ci = 1) :
    M = G * Ci + (S + S) * (R * Ci) * (J * Qi) * y := by
  subst hG
  linear_combination (Ci * Qi * (L * (J + 2 * P) + 2 * S * R)) * hQM
    - (M * (L * (J + 2 * P) + 2 * S * R - 2 * (L * P + S * R) * y) * Qi) * hCi
    + ((J + 2 * P) * Ci - M) * hQi

/-- Shifted identity for the margin. `M = (G - 2 P V) / Q(V) + 2 S (R / Q(V)) (J / Q) (y - V)`. -/
theorem margin_shifted (hG : G = J + 2 * P)
    (hQM : (L * G + 2 * S * R - 2 * (L * P + S * R) * y) * M = G - 2 * P * y)
    (hQi : (L * G + 2 * S * R - 2 * (L * P + S * R) * y) * Qi = 1)
    (hQVi : (L * G + 2 * S * R - 2 * (L * P + S * R) * V) * QVi = 1) :
    M = (G - 2 * P * V) * QVi + (S + S) * (R * QVi) * (J * Qi) * (y - V) := by
  have halt := margin_alt hG hQM hQi
  linear_combination QVi * hQM + 2 * QVi * (y - V) * halt - M * hQVi
end identities

/-! ### positivity of the margin from the three alternatives -/
namespace Coin
namespace Data
variable (d : Data)

theorem G_eq : d.G = d.J + 2 * d.P := by simp only [Data.G, Data.J, Data.P, Gser, Pser]; ring

theorem pos_via {y M : Series} (hQ1 : constantCoeff (d.Q y) = 1) (hQM : d.Q y * M = d.G - 2 * d.P * y)
    (hJQ : NN (d.J * (d.Q y)⁻¹)) (h : d.ViaDU) : Pos M := by
  have hQi := PowerSeries.mul_inv_cancel (d.Q y) (by rw [hQ1]; simp)
  have halt : d.dU * M = d.P + d.S * d.R * (d.J * (d.Q y)⁻¹) := margin_alt d.G_eq hQM hQi
  obtain ⟨hne, f, g, hf, hg, ef, eg⟩ := h
  have : M = f + g * (d.J * (d.Q y)⁻¹) :=
    mul_left_cancel₀ hne (by linear_combination halt - ef - (d.J * (d.Q y)⁻¹) * eg)
  rw [this]; exact hf.add_nn (hg.mul hJQ)

theorem pos_regular {y M : Series} (hC1 : constantCoeff d.C₀ = 1) (hQ1 : constantCoeff (d.Q y) = 1)
    (hQM : d.Q y * M = d.G - 2 * d.P * y) (hS : NN d.S) (ny : NN y)
    (hJQ : NN (d.J * (d.Q y)⁻¹)) (h : d.Regular) : Pos M := by
  have hQi := PowerSeries.mul_inv_cancel (d.Q y) (by rw [hQ1]; simp)
  have hCi := PowerSeries.mul_inv_cancel d.C₀ (by rw [hC1]; simp)
  have : M = d.G * d.C₀⁻¹ + (d.S + d.S) * (d.R * d.C₀⁻¹) * (d.J * (d.Q y)⁻¹) * y :=
    margin_regular d.G_eq hQM hQi hCi
  rw [this]; exact h.1.add_nn ((((hS.add hS).mul h.2).mul hJQ).mul ny)

theorem pos_shifted {y M : Series} (hQ1 : constantCoeff (d.Q y) = 1) (hQV1 : constantCoeff (d.Q d.V) = 1)
    (hQM : d.Q y * M = d.G - 2 * d.P * y) (hS : NN d.S) (nyV : NN (y - d.V))
    (hJQ : NN (d.J * (d.Q y)⁻¹)) (h : d.Shifted) : Pos M := by
  have hQi := PowerSeries.mul_inv_cancel (d.Q y) (by rw [hQ1]; simp)
  have hQVi := PowerSeries.mul_inv_cancel (d.Q d.V) (by rw [hQV1]; simp)
  have : M = (d.G - 2 * d.P * d.V) * (d.Q d.V)⁻¹
      + (d.S + d.S) * (d.R * (d.Q d.V)⁻¹) * (d.J * (d.Q y)⁻¹) * (y - d.V) :=
    margin_shifted d.G_eq hQM hQi hQVi
  rw [this]; exact h.1.add_nn ((((hS.add hS).mul h.2).mul hJQ).mul nyV)

end Data
end Coin
open Coin

/-- The three facts about an ordered pair that the finite-horizon statement needs. -/
theorem coin_facts (hK : CoinKernel) (hConst : CoinConst) (hJ : CoinJ) (hSelf : CoinSelf)
    (hLong : CoinLong) (hShort : CoinShort) {A B : Word} (hord : Ordered A B) :
    (data A B).SelfNN ∧ Pos ((data A B).R * (data A B).D⁻¹) ∧
      Pos (PowerSeries.mk 1 - 2 * PowerSeries.mk (winProb (unif (Fin 2)) B A)) := by
  obtain ⟨y, ⟨y0, ny, nyV, nK, hroot⟩, hQM⟩ := hK A B hord
  have hAB : A ≠ B := by rintro rfl; exact lt_irrefl _ hord.2
  obtain ⟨nA, -⟩ := ne_nil hAB hord.1
  have hp : IsLaw (unif (Fin 2)) := unif_law (by simp)
  have a0 : constantCoeff (data A B).a = 0 := ov_zero _ A A
  have b0 : constantCoeff (data A B).b = 0 := ov_zero _ B B
  have u0 : constantCoeff (data A B).u = 0 := ov_zero _ A B
  have S0 : constantCoeff (data A B).S = 0 := Sser_zero _ A nA
  have hS : NN (data A B).S := (NN.C (wordProb_pos hp A).le).mul (NN.Xpow _)
  have hD1 : constantCoeff (data A B).D = 1 := D_const a0 b0 u0 S0
  have hC1 : constantCoeff (data A B).C₀ = 1 := C_const a0 b0 u0 S0
  have hdU0 : constantCoeff (data A B).dU = 0 := by
    simp [Data.dU, DU, Pser, Lser, a0, u0, S0]
  have hQ1 : ∀ t : Series, constantCoeff ((data A B).Q t) = 1 := fun t => by
    simp [Data.Q, hC1, hdU0]
  have hDi := PowerSeries.mul_inv_cancel (data A B).D (by rw [hD1]; simp)
  -- `J / Q = (J / D) (D / Q)`
  have JQ : NN ((data A B).J * (data A B).D⁻¹) → NN ((data A B).J * ((data A B).Q y)⁻¹) := fun h => by
    have : (data A B).J * ((data A B).Q y)⁻¹
        = ((data A B).J * (data A B).D⁻¹) * ((data A B).D * ((data A B).Q y)⁻¹) := by
      linear_combination (-((data A B).J * ((data A B).Q y)⁻¹)) * hDi
    rw [this]; exact h.mul nK
  by_cases hc : HasConstant A B
  · obtain ⟨h1, h2, h3, h4⟩ := hConst A B hord hc
    exact ⟨h1, h2, (data A B).pos_via (hQ1 y) hQM (h4 y ⟨y0, ny, nyV, nK, hroot⟩) h3⟩
  · rcases Nat.lt_or_ge A.length 5 with h5 | h5
    · obtain ⟨h1, h2, h3, h4⟩ := hShort A B hord hc h5
      refine ⟨h1, h2, ?_⟩
      rcases h4 with h4 | h4 | h4
      · exact (data A B).pos_via (hQ1 y) hQM (JQ h3) h4
      · exact (data A B).pos_regular hC1 (hQ1 y) hQM hS ny (JQ h3) h4
      · exact (data A B).pos_shifted (hQ1 y) (hQ1 _) hQM hS nyV (JQ h3) h4
    · obtain ⟨h2, h4⟩ := hLong A B hord hc h5
      exact ⟨hSelf A B hord hc h5, h2,
        (data A B).pos_regular hC1 (hQ1 y) hQM hS ny (JQ (hJ A B hord hc h5)) h4⟩

/-- From the three facts to the finite-horizon statement, for uniform letters on any alphabet. This is the
proof of `targetLarge` with Parts D and E replaced by their three outputs. -/
theorem finiteHorizon_of_facts (hA : PartA) (hB : PartB) (hC : PartC) {α : Type} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {A B : List α} (hl : A.length = B.length) (hlt : autocorr B < autocorr A)
    (hself : NN ((ov (unif α) A A - ov (unif α) B B) *
      (Dser (ov (unif α) A A) (ov (unif α) B B) (ov (unif α) A B) (ov (unif α) B A) (Sser (unif α) A))⁻¹))
    (hRD : Pos (Rser (ov (unif α) A A) (ov (unif α) B B) (ov (unif α) A B) (ov (unif α) B A) *
      (Dser (ov (unif α) A A) (ov (unif α) B B) (ov (unif α) A B) (ov (unif α) B A) (Sser (unif α) A))⁻¹))
    (hM : Pos (PowerSeries.mk 1 - 2 * PowerSeries.mk (winProb (unif α) B A))) :
    (∀ n < firstHorizon A B, wins A B n = wins B A n) ∧
    (∀ n, firstHorizon A B ≤ n → wins A B n < wins B A n) ∧
    wins B A (firstHorizon A B) = wins A B (firstHorizon A B) + 1 ∧
    (∀ n, 2 * wins B A n < Fintype.card α ^ n) ∧
    (∀ n, Fintype.card α ^ n < 2 * winsOrTies A B n) := by
  have hq0 : 0 < Fintype.card α := by omega
  have hp := unif_law hq0
  have hqR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hq0
  have hw : wordProb (unif α) A = wordProb (unif α) B := by rw [wordProb_unif, wordProb_unif, hl]
  obtain ⟨m, hm1, hm2, hmA, hmB, hfh, hmax⟩ := top_border hq hl hlt
  have hs1 : 1 ≤ A.length - m := by omega
  have hs2 : A.length - m < A.length := by omega
  have e : A.length - (A.length - m) = m := by omega
  have heq : ∀ j, 1 ≤ j → j < A.length - m → selfOverlap (unif α) A j = selfOverlap (unif α) B j :=
    fun j h1 h2 => (self_unif_iff hq0 hl j h1 (by omega)).2 (hmax _ (by omega))
  have sA : selfOverlap (unif α) A (A.length - m) = (Fintype.card α : ℝ)⁻¹ ^ (A.length - m) := by
    rw [selfOverlap_unif _ _ hs1 hs2, e, ite_eq_left hmA]
  have sB : selfOverlap (unif α) B (A.length - m) = 0 := by
    rw [selfOverlap_unif _ _ hs1 (hl ▸ hs2), ← hl, e, ite_eq_right hmB]
  have hsl : selfOverlap (unif α) B (A.length - m) < selfOverlap (unif α) A (A.length - m) := by
    rw [sA, sB]; positivity
  have hfh' : firstHorizon A B = A.length + (A.length - m) := by omega
  have hAB : A ≠ B := by rintro rfl; exact lt_irrefl _ hlt
  have nA : A ≠ [] := (ne_nil hAB hl).1
  obtain ⟨f1, f2⟩ := lawFirstDifference hA hB hC α _ hp A B hl hw _ hs1 hs2 heq hsl.ne'
  -- the ordering, from `lead`
  have f3 : ∀ n, A.length + (A.length - m) ≤ n → winProb (unif α) A B n < winProb (unif α) B A n := by
    intro n hn
    obtain ⟨g, H, K, hg, hgab, hH, hK, hH1, hK1, h⟩ := lead hA hB hC hp hl hw hs1 hs2 heq hsl.ne'
    have hc : 0 < selfOverlap (unif α) A (A.length - m) - selfOverlap (unif α) B (A.length - m) :=
      sub_pos.2 hsl
    have hgD : NN (g * (Dser (ov (unif α) A A) (ov (unif α) B B) (ov (unif α) A B) (ov (unif α) B A)
        (Sser (unif α) A))⁻¹) := by
      intro k
      have h1 := hself (k + (A.length - m))
      rw [hgab, show ∀ c x f Di : PowerSeries ℝ, c * x * f * Di = c * (x * (f * Di)) from
        fun _ _ _ _ => by ring, coeff_C_mul, coeff_X_pow_mul] at h1
      exact nonneg_of_mul_nonneg_right h1 hc
    have hDc := D_const (v := ov (unif α) B A) (ov_zero (unif α) A A) (ov_zero (unif α) B B)
      (ov_zero (unif α) A B) (Sser_zero (unif α) A nA)
    have key := Pos.mul_nn (hK.mul hH) (by simp [hK1, hH1]) (Pos.mul_nn hgD (by simp [hg, hDc]) hRD)
    have := congrArg (coeff n) h
    rw [coeff_X_pow_mul', ite_eq_left hn, coeff_C_mul] at this
    simp only [map_sub, coeff_mk] at this
    have h5 := mul_pos (mul_pos (wordProb_pos hp A) hc) (key (n - (A.length + (A.length - m))))
    have h6 := this.trans_gt h5
    linarith
  -- the half bound, from the margin
  have f4 : ∀ n, winProb (unif α) B A n < 1 / 2 := by
    intro n
    have := hM n
    simp only [map_sub, coeff_mk, Pi.one_apply] at this
    rw [show (2 : PowerSeries ℝ) = C 2 from rfl, coeff_C_mul, coeff_mk] at this
    linarith
  have half : ∀ n, 2 * wins B A n < Fintype.card α ^ n := by
    intro n
    have := f4 n
    rw [winProb_unif, inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at this
    have : (2 * wins B A n : ℝ) < (Fintype.card α : ℝ) ^ n := by linarith
    exact_mod_cast this
  rw [hfh']
  refine ⟨fun n hn => ?_, fun n hn => ?_, ?_, half, fun n => (LittCheck.last_two_equiv A B n).1 (half n)⟩
  · have := f1 n hn
    rw [winProb_unif, winProb_unif] at this
    exact_mod_cast mul_right_cancel₀ (by positivity) this
  · have := f3 n hn
    rw [winProb_unif, winProb_unif] at this
    exact_mod_cast lt_of_mul_lt_mul_right this (by positivity)
  · rw [sA, sB, sub_zero, wordProb_unif, winProb_unif, winProb_unif, ← sub_mul, ← pow_add] at f2
    have := mul_right_cancel₀ (b := (Fintype.card α : ℝ)⁻¹ ^ (A.length + (A.length - m))) (by positivity)
      (f2.trans (one_mul _).symm)
    have : (wins B A (A.length + (A.length - m)) : ℝ) = wins A B (A.length + (A.length - m)) + 1 := by linarith
    exact_mod_cast this

theorem coinAssembly : CoinAssembly := by
  intro hA hB hC hK hConst hJ hSelf hLong hShort A B hl hlt
  obtain ⟨h1, h2, h3⟩ := coin_facts hK hConst hJ hSelf hLong hShort (A := A) (B := B) ⟨hl, hlt⟩
  exact finiteHorizon_of_facts hA hB hC (by simp) hl hlt h1 h2 h3

end Litt
