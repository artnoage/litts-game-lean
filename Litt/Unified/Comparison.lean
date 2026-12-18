import Litt.Unified.OneRadius

/-!
# From the paper's one-point overlap bounds to the one-radius condition

`onePoint` is the i = j = 2 comparison of `PartD`: the two numerical
inequalities on `a,b,u,v` give `0 ≤ (R/G)_[n] ≤ 1` at the test radius.
`regularAt` feeds this into `oneRadius` and gives positivity of `Gser/Cser`
and `Rser/Cser` with the same hypotheses as `PartD`.
-/

open PowerSeries Finset

namespace Litt

namespace Unified

/-- The single-radius partial-sum condition `0 ≤ (R/G)_[n] ≤ 1` from the
two numerical inequalities of `PartD` (the `i = j = 2` comparison). -/
theorem onePoint (a b u v : PowerSeries ℝ) (π ρ pa pb pu pv : ℝ) (l : ℕ)
    (na : NN a) (nb : NN b) (nu : NN u) (nv : NN v)
    (a0 : constantCoeff a = 0) (b0 : constantCoeff b = 0)
    (u0 : constantCoeff u = 0) (v0 : constantCoeff v = 0)
    (hπ : 0 < π) (hl : 2 ≤ l) (hρ : 1 < ρ)
    (hrad : 1 - ρ + 2 * π * ρ ^ l ≤ 0)
    (ha : ∀ n, psum ρ a n ≤ pa) (hb : ∀ n, psum ρ b n ≤ pb)
    (hu : ∀ n, psum ρ u n ≤ pu) (hv : ∀ n, psum ρ v n ≤ pv)
    (t1 : pu + pv + 2 * pa * pb ≤ 1)
    (t2 : pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1) :
    ∀ n, 0 ≤ psum ρ (Rser a b u v * (Gser a b u v)⁻¹) n ∧
      psum ρ (Rser a b u v * (Gser a b u v)⁻¹) n ≤ 1 := by
  have ρ0 : 0 < ρ := by linarith
  have _ := hπ
  have _ := hl
  have _ := hrad
  set G := Gser a b u v with hG
  set R := Rser a b u v with hR
  have G1 : constantCoeff G = 1 := by simp [hG, Gser, a0, b0, u0]
  have GG : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [G1]; simp)
  have nres : ∀ f : PowerSeries ℝ, NN f → NN (rescale ρ f) := fun f hf n ↦ by
    rw [coeff_rescale]; exact mul_nonneg (by positivity) (hf n)
  have cres : ∀ f : PowerSeries ℝ, constantCoeff (rescale ρ f) = constantCoeff f := fun f ↦ by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
  simp only [psum_eq] at ha hb hu hv
  have eG : rescale ρ G =
      1 + (rescale ρ a + rescale ρ b + 2 * (rescale ρ a * rescale ρ b)) -
        2 * (rescale ρ u * rescale ρ v) := by
    simp only [hG, Gser, map_sub, map_add, map_mul, map_one, map_ofNat]; ring
  have eR : rescale ρ R = 1 + rescale ρ a + rescale ρ b - rescale ρ u - rescale ρ v := by
    simp only [hR, Rser, map_sub, map_add, map_one]
  have GGr : rescale ρ G * rescale ρ G⁻¹ = 1 := by rw [← map_mul, GG, map_one]
  have na' := nres a na; have nb' := nres b nb; have nu' := nres u nu; have nv' := nres v nv
  have a0' := (cres a).trans a0; have b0' := (cres b).trans b0
  have u0' := (cres u).trans u0; have v0' := (cres v).trans v0
  have pa0 : 0 ≤ pa := (rs_nn na' 0).trans (ha 0)
  have pb0 : 0 ≤ pb := (rs_nn nb' 0).trans (hb 0)
  have pu0 : 0 ≤ pu := (rs_nn nu' 0).trans (hu 0)
  have pv0 : 0 ≤ pv := (rs_nn nv' 0).trans (hv 0)
  have F2 : ∀ f : PowerSeries ℝ, rescale ρ (f * G⁻¹) = rescale ρ f * rescale ρ G⁻¹ :=
    fun f ↦ map_mul _ _ _
  generalize rescale ρ a = a' at *
  generalize rescale ρ b = b' at *
  generalize rescale ρ u = u' at *
  generalize rescale ρ v = v' at *
  have nab := na'.mul' nb'; have nuv := nu'.mul' nv'
  have hab : ∀ n, rs (a' * b') n ≤ pa * pb := fun n ↦ (rs_mul_le na' a0' fun m _ ↦ hb m).trans
    (mul_le_mul_of_nonneg_right (ha n) pb0)
  have uv1 : ∀ n, rs (u' * v') n ≤ rs u' n * pv := fun n ↦ rs_mul_le nu' u0' fun m _ ↦ hv m
  have uv2 : ∀ n, rs (u' * v') n ≤ rs v' n * pu := fun n ↦ by
    rw [mul_comm]; exact rs_mul_le nv' v0' fun m _ ↦ hu m
  set M := 2 * pu * pv / (pu + pv) with hM
  have M0 : 0 ≤ M := by positivity
  have hMm : M * (pu + pv) = 2 * pu * pv := by
    rcases (add_nonneg pu0 pv0).eq_or_lt with h | h
    · have : pu = 0 := by linarith
      rw [← h, this]; ring
    · rw [hM]; field_simp
  have uvM : ∀ n, 2 * rs (u' * v') n ≤ M * (rs u' n + rs v' n) := by
    intro n
    have x1 := uv1 n; have x2 := uv2 n; have un := rs_nn nu' n; have vn := rs_nn nv' n
    rcases (add_nonneg pu0 pv0).eq_or_lt with h | h
    · have h1 : pu = 0 := by linarith
      have h2 : pv = 0 := by linarith
      rw [h2, mul_zero] at x1
      have := mul_nonneg M0 (add_nonneg un vn); linarith
    · have y1 := mul_le_mul_of_nonneg_left x1 pu0
      have y2 := mul_le_mul_of_nonneg_left x2 pv0
      refine le_of_mul_le_mul_right ?_ h
      calc _ = 2 * (pu * rs (u' * v') n) + 2 * (pv * rs (u' * v') n) := by ring
        _ ≤ 2 * (pu * (rs u' n * pv)) + 2 * (pv * (rs v' n * pu)) := by linarith
        _ = (M * (pu + pv)) * (rs u' n + rs v' n) := by rw [hMm]; ring
        _ = _ := by ring
  have r2 : ∀ f n, rs (2 * f) n = 2 * rs f n := fun f n ↦ by
    rw [← rs_smul]; congr 2
  have nn2 : ∀ f, NN f → NN (2 * f) := fun f hf ↦ by rw [two_mul]; exact hf.add' hf
  have c2 : (C (2:ℝ) : PowerSeries ℝ) = 2 := map_ofNat _ 2
  have nA2 : NN (a' + b' + 2 * (a' * b')) := (na'.add' nb').add' (nn2 _ nab)
  have nK2 : NN (u' + v' + 2 * (a' * b')) := (nu'.add' nv').add' (nn2 _ nab)
  have key : ∀ (n : ℕ) (j s α : ℝ), j ≤ 2 → 0 ≤ s → α ≤ pa + pb + 2 * pa * pb →
      j * rs (u' * v') n ≤ (1 - α) * (rs u' n + rs v' n + s) := by
    intro n j s α hj hs hα
    have un := rs_nn nu' n; have vn := rs_nn nv' n
    have x1 := mul_le_mul_of_nonneg_right hj (rs_nn nuv n)
    have x2 : M ≤ 1 - α := by linarith
    have x3 := mul_le_mul_of_nonneg_right x2 (by positivity : 0 ≤ rs u' n + rs v' n + s)
    have x4 := mul_nonneg M0 hs
    have := uvM n; nlinarith
  have q22 := fun n ↦ compare (A := a' + b' + 2 * (a' * b')) (M := u' * v')
    (K := u' + v' + 2 * (a' * b'))
    (q := rescale ρ ((G - R) * G⁻¹)) (i := 2) (j := 2) (α := pa + pb + 2 * pa * pb)
    nA2 nuv nK2 (by simp [a0', b0'])
    (by simp [u0']) (by norm_num) le_rfl
    (fun n ↦ by rw [rs_add, rs_add, r2]; nlinarith [hu n, hv n, hab n])
    (fun n ↦ by rw [rs_add, rs_add, r2]; linarith [ha n, hb n, hab n])
    (fun n ↦ by rw [rs_add, rs_add]; exact key n _ _ _ le_rfl (rs_nn (nn2 _ nab) n) le_rfl)
    (by
      rw [F2, map_sub, eR, c2]
      rw [eG] at GGr ⊢
      linear_combination (u' + v' + 2 * (a' * b') - 2 * (u' * v')) * GGr) n
  have K2 : ∀ n, rs (u' + v' + 2 * (a' * b')) n ≤ 1 := fun n ↦ by
    rw [rs_add, rs_add, r2]; nlinarith [hu n, hv n, hab n]
  have RG : R * G⁻¹ = 1 - (G - R) * G⁻¹ := by linear_combination GG
  simp only [psum_eq]
  intro n
  have hs : rs (rescale ρ (R * G⁻¹)) n =
      1 - rs (rescale ρ ((G - R) * G⁻¹)) n := by
    rw [RG, map_sub, map_one, rs_sub, rs_one]
  constructor
  · rw [hs]; linarith [(q22 n).2, K2 n]
  · rw [hs]; linarith [(q22 n).1]

#print axioms onePoint

/-- `regularAt`: combine `onePoint` with the one-radius lemma to get
positivity of `Gser/Cser` and `Rser/Cser` under exactly the `PartD`
hypotheses. -/
theorem regularAt (a b u v : PowerSeries ℝ) (π ρ pa pb pu pv : ℝ) (l : ℕ)
    (na : NN a) (nb : NN b) (nu : NN u) (nv : NN v)
    (a0 : constantCoeff a = 0) (b0 : constantCoeff b = 0)
    (u0 : constantCoeff u = 0) (v0 : constantCoeff v = 0)
    (hπ : 0 < π) (hl : 2 ≤ l) (hρ : 1 < ρ)
    (hrad : 1 - ρ + 2 * π * ρ ^ l ≤ 0)
    (ha : ∀ n, psum ρ a n ≤ pa) (hb : ∀ n, psum ρ b n ≤ pb)
    (hu : ∀ n, psum ρ u n ≤ pu) (hv : ∀ n, psum ρ v n ≤ pv)
    (t1 : pu + pv + 2 * pa * pb ≤ 1)
    (t2 : pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1) :
    let S : PowerSeries ℝ := C π * X ^ l
    Pos (Gser a b u v * (Cser a b u v S)⁻¹) ∧
      Pos (Rser a b u v * (Cser a b u v S)⁻¹) := by
  have ρ0 : 0 < ρ := by linarith
  have G1 : constantCoeff (Gser a b u v) = 1 := by simp [Gser, a0, b0, u0]
  have R1 : constantCoeff (Rser a b u v) = 1 := by simp [Rser, a0, b0, u0, v0]
  have hps := onePoint a b u v π ρ pa pb pu pv l na nb nu nv a0 b0 u0 v0
    hπ hl hρ hrad ha hb hu hv t1 t2
  let S : PowerSeries ℝ := C π * X ^ l
  have hC : Cser a b u v S = Lser * Gser a b u v + 2 * (C π * X ^ l) * Rser a b u v := by
    simp [Cser, S]
  have h := oneRadius (G := Gser a b u v) (R := Rser a b u v) (π := π) (ρ := ρ) (l := l)
    G1 R1 hπ hl hρ hrad hps
  change Pos (Gser a b u v * (Cser a b u v S)⁻¹) ∧
    Pos (Rser a b u v * (Cser a b u v S)⁻¹)
  rw [hC]
  dsimp only at h
  exact h

#print axioms regularAt

end Unified

end Litt
