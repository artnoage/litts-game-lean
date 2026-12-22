module

public import Litt.Assembly
public import Litt.PartC

@[expose] public section

/-!
# Numerator of `J/T` and `J/Q` for the uniform law

The first-return formula separates the missing shifts of A from all other terms.
Writing `q = |α|` and `w = z/q`, the overlap polynomials have weight
`q^{-j}`, and
`A_* = w + ... + w^{l-1}`, `S = w^l`.
Then
`J - (L W + 2S) = (q-2) w W + 2 w b + 2(1-w)(A_* - a)`.
Multiplication by `D⁻¹` makes all three terms nonnegative. The cut estimate
absorbs `1-w` and the other two terms use nonnegativity of `D⁻¹`.
-/

open PowerSeries Finset

namespace Litt

namespace Unified

theorem coeff_w_pow (q : ℝ) (k n : ℕ) :
    coeff n ((C q⁻¹ * X : PowerSeries ℝ) ^ k) =
      if n = k then (q⁻¹) ^ k else 0 := by
  have h : (C q⁻¹ * X : PowerSeries ℝ) ^ k = C ((q⁻¹) ^ k) * X ^ k := by
    rw [mul_pow, ← map_pow]
  rw [h, coeff_C_mul, coeff_X_pow]
  split_ifs <;> simp

/-- `NN D⁻¹` follows from the cut hypothesis `NN ((1 - z/q) D⁻¹)`. -/
theorem NN_inv_of_cut {D : PowerSeries ℝ} {q : ℝ} (hq : 0 < q)
    (hcut : NN ((1 - C q⁻¹ * X) * D⁻¹)) : NN D⁻¹ := by
  let w : PowerSeries ℝ := C q⁻¹ * X
  have hw : NN w := fun n ↦ by
    simp only [w, coeff_C_mul, coeff_X]
    split_ifs <;> positivity
  have hw0 : constantCoeff w = 0 := by simp [w]
  have hwinv : NN ((1 - w)⁻¹) := NN.geom hw hw0
  have hcut' : NN ((1 - w) * D⁻¹) := by simpa [w] using hcut
  have heq : ((1 - w) * D⁻¹) * (1 - w)⁻¹ = D⁻¹ := by
    have hunit : (1 - w) * (1 - w)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by simp [hw0])
    calc
      ((1 - w) * D⁻¹) * (1 - w)⁻¹ = D⁻¹ * ((1 - w) * (1 - w)⁻¹) := by ring
      _ = D⁻¹ := by rw [hunit, mul_one]
  rw [← heq]
  exact hcut'.mul' hwinv

/-- Uniform-law numerator: `(1-a+b) - ((1-z)(1+a+b) + 2π z^l)` divided by
`D` has nonnegative coefficients, assuming the cut quotient `(1-z/q)/D` has
nonnegative coefficients. -/
theorem numerator {α : Type} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) (A B : List α) (hA : A ≠ [])
    (D : PowerSeries ℝ) (hD : constantCoeff D = 1)
    (hcut : NN ((1 - C ((Fintype.card α : ℝ)⁻¹) * X) * D⁻¹)) :
    let a := ov (unif α) A A
    let b := ov (unif α) B B
    NN (((1 - a + b) - (Lser * (1 + a + b) + 2 * Sser (unif α) A)) * D⁻¹) := by
  let q : ℝ := (Fintype.card α : ℝ)
  have hq0 : 0 < Fintype.card α := by omega
  have hqpos : 0 < q := by
    dsimp only [q]
    exact_mod_cast hq0
  have hqge : (2 : ℝ) ≤ q := by
    dsimp only [q]
    exact_mod_cast hq
  have hqne : q ≠ 0 := hqpos.ne'
  let w : PowerSeries ℝ := C q⁻¹ * X
  let a : PowerSeries ℝ := ov (unif α) A A
  let b : PowerSeries ℝ := ov (unif α) B B
  let S : PowerSeries ℝ := Sser (unif α) A
  let Astar : PowerSeries ℝ := ∑ j ∈ Finset.range (A.length - 1), w ^ (j + 1)
  change NN (((1 - a + b) - (Lser * (1 + a + b) + 2 * S)) * D⁻¹)
  have _ := hD

  have hp : IsLaw (unif α) := unif_law hq0
  have na : NN a := ov_nn hp A A
  have nb : NN b := ov_nn hp B B
  have nW : NN (1 + a + b) := NN.one.add' na |>.add' nb
  have nS_h : constantCoeff S = 0 := Sser_zero (unif α) A hA

  -- w is nonnegative and `D⁻¹` is nonnegative under the cut hypothesis
  have nw : NN w := fun n ↦ by
    simp only [w, coeff_C_mul, coeff_X]
    split_ifs <;> positivity
  have hcut' : NN ((1 - w) * D⁻¹) := by simpa [w, q] using hcut
  have nDinv : NN D⁻¹ := NN_inv_of_cut hqpos hcut'
  -- coefficient formula for A_*
  have hcoeff_wpow : ∀ k n : ℕ, coeff n (w ^ k) =
      if n = k then (q⁻¹) ^ k else 0 := fun k n ↦ by
    simpa [w] using coeff_w_pow q k n
  have hAstar_coeff : ∀ n, coeff n Astar =
      if 1 ≤ n ∧ n < A.length then (q⁻¹) ^ n else 0 := by
    intro n
    dsimp only [Astar]
    rw [map_sum]
    simp_rw [hcoeff_wpow]
    by_cases hn : 1 ≤ n ∧ n < A.length
    · rw [ite_eq_left hn]
      have hmem : n - 1 ∈ range (A.length - 1) := by
        rw [mem_range]; omega
      rw [Finset.sum_eq_single (n - 1)]
      · rw [ite_eq_left (by omega)]
        congr 1
        omega
      · intro b hb hbn
        rw [ite_eq_right]
        intro hb1
        apply hbn
        omega
      · intro hnmem
        exfalso; exact hnmem hmem
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [ite_eq_right]
      intro hbn
      exact hn ⟨by have := mem_range.1 hb; omega, by have := mem_range.1 hb; omega⟩

  have hAsub : NN (Astar - a) := by
    intro n
    rw [map_sub, hAstar_coeff, coeff_ov]
    by_cases hn : 1 ≤ n ∧ n < A.length
    · rw [ite_eq_left hn, ite_eq_left hn, selfOverlap_unif A n hn.1 hn.2]
      split_ifs
      · have hqc : q = (Fintype.card α : ℝ) := rfl
        rw [hqc]
        norm_num
      · simp [pow_nonneg hqpos.le]
    · rw [ite_eq_right hn, ite_eq_right hn]
      simp

  -- w = z^l relation for S and the geometric telescoping identity
  have hS_eq : S = w ^ A.length := by
    dsimp only [S]
    rw [Sser, wordProb_unif]
    dsimp only [w, q]
    rw [mul_pow, ← map_pow]
  have hAstar_eq : Astar = w * (∑ i ∈ range (A.length - 1), w ^ i) := by
    dsimp only [Astar]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← pow_succ']
  have hAstar_rel : w + w * Astar = Astar + w ^ A.length := by
    rw [hAstar_eq]
    have hG := geom_sum_mul_neg w (A.length - 1)
    -- hG : (sum range) * (1 - w) = 1 - w^(l-1)
    have hlen : 1 ≤ A.length := List.length_pos_iff.2 hA
    let G := ∑ i ∈ range (A.length - 1), w ^ i
    have hstep : w * G * (1 - w) = w - w ^ A.length := by
      have hpow : w * w ^ (A.length - 1) = w ^ A.length := by
        rw [← pow_succ', Nat.sub_add_cancel hlen]
      calc
        w * G * (1 - w) = w * (G * (1 - w)) := by ring
        _ = w * (1 - w ^ (A.length - 1)) := by rw [hG]
        _ = w - w ^ A.length := by rw [mul_sub, mul_one, hpow]
    change w + w * (w * G) = w * G + w ^ A.length
    linear_combination -hstep

  -- the key coefficient identity
  have hqw : (C q : PowerSeries ℝ) * w = X := by
    dsimp only [w]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hqne, map_one, one_mul]
  have hL : Lser = 1 - C q * w := by
    dsimp only [Lser]
    rw [hqw]
  have hN : (1 - a + b) - (Lser * (1 + a + b) + 2 * S) =
      -2 * a + C q * w * (1 + a + b) - 2 * w ^ A.length := by
    rw [hL, hS_eq]
    ring
  have hCqsub : (C (q - 2) : PowerSeries ℝ) = C q - 2 := by
    rw [map_sub, show (C (2 : ℝ) : PowerSeries ℝ) = 2 from map_ofNat _ 2]
  have hdiff : -2 * a + (C q : PowerSeries ℝ) * w * (1 + a + b) - 2 * w ^ A.length =
      C (q - 2) * w * (1 + a + b) + 2 * w * b + 2 * (1 - w) * (Astar - a) := by
    rw [hCqsub]
    linear_combination 2 * hAstar_rel
  have hid : (1 - a + b) - (Lser * (1 + a + b) + 2 * S) =
      C (q - 2) * w * (1 + a + b) + 2 * w * b + 2 * (1 - w) * (Astar - a) := by
    rw [hN, hdiff]

  -- nonnegative pieces
  have nCq2 : NN (C (q - 2) : PowerSeries ℝ) := NN.C (by linarith)
  have nT1 : NN (C (q - 2) * w * (1 + a + b)) := (nCq2.mul' nw).mul' nW
  have nTwo : NN (2 : PowerSeries ℝ) := by
    rw [show (2 : PowerSeries ℝ) = 1 + 1 from (by norm_num)]
    exact NN.one.add' NN.one
  have nT2 : NN (2 * w * b) := (nTwo.mul' nw).mul' nb
  have nDiff : NN (2 * (Astar - a)) := nTwo.mul' hAsub
  have hpart : NN ((C (q - 2) * w * (1 + a + b) + 2 * w * b) * D⁻¹) :=
    (nT1.add' nT2).mul' nDinv
  have hpart2 : NN ((2 * (Astar - a)) * ((1 - w) * D⁻¹)) :=
    nDiff.mul' hcut'
  have hadd : NN ((C (q - 2) * w * (1 + a + b) + 2 * w * b) * D⁻¹ +
      2 * (Astar - a) * ((1 - w) * D⁻¹)) := hpart.add' hpart2
  have hfinal : (((1 - a + b) - (Lser * (1 + a + b) + 2 * S)) * D⁻¹) =
      ((C (q - 2) * w * (1 + a + b) + 2 * w * b) * D⁻¹ +
        2 * (Astar - a) * ((1 - w) * D⁻¹)) := by
    rw [hid]
    ring
  rwa [hfinal]


end Unified

end Litt
