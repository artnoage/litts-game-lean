module

public import Litt.Core
public import Litt.PartC

@[expose] public section

open PowerSeries Finset
set_option linter.deprecated false
namespace Litt
/-- running sums of coefficients -/
noncomputable def rs (f : PowerSeries ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+1), coeff j f

theorem psum_eq (ρ : ℝ) (f : PowerSeries ℝ) (n : ℕ) : psum ρ f n = rs (rescale ρ f) n := by
  simp only [psum, rs, coeff_rescale, mul_comm]
theorem rs_eq (f : PowerSeries ℝ) (n : ℕ) : rs f n = coeff n (f * PowerSeries.mk 1) := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, rs]; simp
theorem rs_mul (f g : PowerSeries ℝ) (n : ℕ) :
    rs (f * g) n = ∑ i ∈ antidiagonal n, coeff i.1 f * rs g i.2 := by
  rw [rs_eq, mul_assoc, coeff_mul]; simp only [rs_eq]
theorem rs_add (f g : PowerSeries ℝ) (n : ℕ) : rs (f + g) n = rs f n + rs g n := by simp [rs, sum_add_distrib]
theorem rs_sub (f g : PowerSeries ℝ) (n : ℕ) : rs (f - g) n = rs f n - rs g n := by simp [rs, sum_sub_distrib]
theorem rs_smul (c : ℝ) (f : PowerSeries ℝ) (n : ℕ) : rs (C c * f) n = c * rs f n := by simp [rs, mul_sum]
theorem rs_one (n : ℕ) : rs 1 n = 1 := by simp [rs, coeff_one]
theorem rs_nn {f : PowerSeries ℝ} (h : NN f) (n : ℕ) : 0 ≤ rs f n := sum_nonneg fun _ _ => h _
theorem rs_mono {f : PowerSeries ℝ} (h : NN f) {m n : ℕ} (hmn : m ≤ n) : rs f m ≤ rs f n :=
  sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun _ _ _ => h _
theorem rs_fst (f : PowerSeries ℝ) (n : ℕ) : ∑ i ∈ antidiagonal n, coeff i.1 f = rs f n := by
  rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, rs]
/-- bounds of a convolution by bounds of the earlier partial sums -/
theorem rs_mul_le {f g : PowerSeries ℝ} (hf : NN f) (f0 : constantCoeff f = 0) {n : ℕ} {M : ℝ}
    (h : ∀ m < n, rs g m ≤ M) : rs (f * g) n ≤ rs f n * M := by
  rw [rs_mul, ← rs_fst, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rcases Nat.eq_zero_or_pos i.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, f0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h _ (by have := mem_antidiagonal.1 hi; omega)) (hf _)
theorem le_rs_mul {f g : PowerSeries ℝ} (hf : NN f) (f0 : constantCoeff f = 0) {n : ℕ} {M : ℝ}
    (h : ∀ m < n, M ≤ rs g m) : rs f n * M ≤ rs (f * g) n := by
  rw [rs_mul, ← rs_fst, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rcases Nat.eq_zero_or_pos i.1 with h1 | h1
  · rw [h1, coeff_zero_eq_constantCoeff_apply, f0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h _ (by have := mem_antidiagonal.1 hi; omega)) (hf _)

/-- the comparison: `(1 + A - i M) q = K - j M` -/
theorem compare {A M K q : PowerSeries ℝ} {i j α : ℝ} (nA : NN A) (nM : NN M) (nK : NN K)
    (A0 : constantCoeff A = 0) (M0 : constantCoeff M = 0) (hi : 0 ≤ i) (hij : i ≤ j)
    (hK1 : ∀ n, rs K n ≤ 1) (hA : ∀ n, rs A n ≤ α) (hα : ∀ n, j * rs M n ≤ (1 - α) * rs K n)
    (h : (1 + A - C i * M) * q = K - C j * M) (n : ℕ) : 0 ≤ rs q n ∧ rs q n ≤ rs K n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e : rs q n = rs K n - j * rs M n - rs (A * q) n + i * rs (M * q) n := by
      have h' : q = K - C j * M - A * q + C i * (M * q) := by linear_combination h
      conv_lhs => rw [h']
      rw [rs_add, rs_sub, rs_sub, rs_smul, rs_smul]
    have a1 := rs_mul_le nA A0 (n := n) fun m hm => (ih m hm).2.trans (rs_mono nK hm.le)
    have a2 := le_rs_mul nA A0 (n := n) fun m hm => (ih m hm).1
    have m1 := rs_mul_le nM M0 (n := n) fun m hm => (ih m hm).2.trans (hK1 m)
    have m2 := le_rs_mul nM M0 (n := n) fun m hm => (ih m hm).1
    have a3 := mul_le_mul_of_nonneg_right (hA n) (rs_nn nK n)
    have m3 := mul_le_mul_of_nonneg_right hij (rs_nn nM n)
    have m4 := mul_le_mul_of_nonneg_left m1 hi
    have m5 := mul_le_mul_of_nonneg_left m2 hi
    have := hα n
    constructor <;> rw [e] <;> nlinarith

/-- `(1 + A - M) c = g` -/
theorem compare' {A M g c : PowerSeries ℝ} {α β : ℝ} (nA : NN A) (nM : NN M) (ng : NN g)
    (A0 : constantCoeff A = 0) (M0 : constantCoeff M = 0) (hA : ∀ n, rs A n ≤ α) (hM : ∀ n, rs M n ≤ β)
    (hβ : β < 1) (hαβ : α + β ≤ 1) (h : (1 + A - M) * c = g) (n : ℕ) :
    0 ≤ rs c n ∧ rs c n ≤ rs g n / (1 - β) := by
  have hb : 0 < 1 - β := by linarith
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e : rs c n = rs g n - rs (A * c) n + rs (M * c) n := by
      have h' : c = g - A * c + M * c := by linear_combination h
      conv_lhs => rw [h']
      rw [rs_add, rs_sub]
    have up : ∀ m < n, rs c m ≤ rs g n / (1 - β) := fun m hm => (ih m hm).2.trans
      (div_le_div_of_nonneg_right (rs_mono ng hm.le) hb.le)
    have a1 := rs_mul_le nA A0 (n := n) up
    have a2 := le_rs_mul nA A0 (n := n) fun m hm => (ih m hm).1
    have m1 := rs_mul_le nM M0 (n := n) up
    have m2 := le_rs_mul nM M0 (n := n) fun m hm => (ih m hm).1
    set t := rs g n / (1 - β) with ht
    have hg : rs g n = t * (1 - β) := by rw [ht]; field_simp
    have t0 : 0 ≤ t := div_nonneg (rs_nn ng n) hb.le
    have a3 := mul_le_mul_of_nonneg_right (hA n) t0
    have m3 := mul_le_mul_of_nonneg_right (hM n) t0
    have := mul_le_mul_of_nonneg_right hαβ t0
    constructor <;> rw [e, hg] <;> nlinarith

/-- `(1 - z/ρ)/(1 - z + 2π z^l) > 0`, by the ratio bound `c (n+1) > c n / ρ` -/
theorem D0_pos {π ρ : ℝ} {l : ℕ} (hπ : 0 < π) (hl : 2 ≤ l) (hρ : 1 < ρ) (h : 1 - ρ + 2 * π * ρ ^ l ≤ 0) :
    Pos ((1 - C ρ⁻¹ * X) * (1 - X + C (2 * π) * X ^ l)⁻¹) := by
  have ρ0 : 0 < ρ := by linarith
  set f : PowerSeries ℝ := (1 - X + C (2 * π) * X ^ l)⁻¹ with hf
  have hm : (1 - X + C (2 * π) * X ^ l) * f = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [show l ≠ 0 by omega])
  have hm' : f = 1 + X * f - C (2 * π) * (X ^ l * f) := by linear_combination hm
  have c0 : coeff 0 f = 1 := by
    rw [hm']; simp [coeff_X_pow_mul', show l ≠ 0 by omega]
  have cs : ∀ n, coeff (n+1) f = coeff n f - 2 * π * (if l ≤ n + 1 then coeff (n+1-l) f else 0) := by
    intro n
    conv_lhs => rw [hm']
    rw [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_succ_X_mul, coeff_one]; simp
  have key : ∀ n, 0 < coeff n f ∧ coeff n f < ρ * coeff (n+1) f := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have pn : 0 < coeff n f := by
        rcases n with _ | n
        · rw [c0]; norm_num
        · have := ih n (Nat.lt_succ_self n)
          exact pos_of_mul_pos_right (this.1.trans this.2) ρ0.le
      refine ⟨pn, ?_⟩
      rw [cs]
      split_ifs with hln
      · -- `coeff (n+1-l) < ρ^(l-1) coeff n`
        have ch : ∀ d, 1 ≤ d → d ≤ n → coeff (n - d) f < ρ ^ d * coeff n f := by
          intro d hd1
          induction d, hd1 using Nat.le_induction with
          | base => intro hd; have := (ih (n-1) (by omega)).2; rw [show n-1+1 = n by omega] at this; simpa using this
          | succ d hd1 ihd =>
            intro hd
            have h1 := (ih (n-(d+1)) (by omega)).2
            rw [show n-(d+1)+1 = n-d by omega] at h1
            have h2 := mul_lt_mul_of_pos_left (ihd (by omega)) ρ0
            calc _ < _ := h1
              _ < _ := h2
              _ = _ := by ring
        have h1 := ch (l-1) (by omega) (by omega)
        rw [show n - (l-1) = n+1-l by omega] at h1
        have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < 2 * π * ρ)
        have h3 : 2 * π * ρ * (ρ^(l-1) * coeff n f) = 2 * π * ρ^l * coeff n f := by
          conv_rhs => rw [show l = (l-1)+1 by omega, pow_succ]
          ring
        have h4 := mul_le_mul_of_nonneg_right h pn.le
        rw [h3] at h2; nlinarith
      · nlinarith
  intro n
  have e : (1 - C ρ⁻¹ * X) * f = f - C ρ⁻¹ * (X * f) := by ring
  rw [e, map_sub, coeff_C_mul]
  rcases n with _ | n
  · rw [c0]; simp
  · rw [coeff_succ_X_mul]
    have := (key n).2
    have h2 := mul_lt_mul_of_pos_left this (inv_pos.2 ρ0)
    rw [← mul_assoc, inv_mul_cancel₀ ρ0.ne', one_mul] at h2; linarith

theorem div_geom {ρ : ℝ} (hρ : 0 < ρ) (f : PowerSeries ℝ) :
    f = PowerSeries.mk (fun n => ρ⁻¹ ^ n * psum ρ f n) * (1 - C ρ⁻¹ * X) := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mk, mul_left_comm, coeff_C_mul]
  have hc : ∀ n, ρ⁻¹ ^ n * ρ ^ n = 1 := fun n => by rw [← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow]
  rcases n with _ | n
  · simp [psum]
  · rw [coeff_succ_mul_X, coeff_mk]
    have : psum ρ f (n+1) = psum ρ f n + coeff (n+1) f * ρ^(n+1) := by simp only [psum]; rw [sum_range_succ]
    rw [this]
    linear_combination (-coeff (n+1) f) * hc (n+1)

theorem Pos.mul' {f g : PowerSeries ℝ} (hf : NN f) (h0 : 0 < constantCoeff f) (hg : Pos g) :
    Pos (f * g) := fun n => by
  rw [coeff_mul]
  refine sum_pos' (fun i _ => mul_nonneg (hf _) (hg _).le) ⟨(0, n), by simp, ?_⟩
  exact mul_pos (by simpa using h0) (hg n)

set_option maxHeartbeats 2000000 in
theorem partD : PartD := by
  intro a b u v π ρ pa pb pu pv l na nb nu nv a0 b0 u0 v0 hπ hl hρ hρ2 ha hb hu hv t1 t2 S
  have ρ0 : 0 < ρ := by linarith
  set D0 : PowerSeries ℝ := 1 - X + C (2 * π) * X ^ l with hD0
  have hC2 : (C (2 * π) : PowerSeries ℝ) = 2 * C π := by rw [map_mul, show (C (2:ℝ) : PowerSeries ℝ) = 2 from map_ofNat _ 2]
  have D0S : D0 = Lser + 2 * S := by rw [hD0, hC2, Lser]; ring
  have S0 : constantCoeff S = 0 := by simp [S, show l ≠ 0 by omega]
  have nS : NN S := fun n => by
    simp only [S, coeff_C_mul, coeff_X_pow]; split_ifs <;> simp [hπ.le]
  have dpos := D0_pos hπ hl hρ hρ2
  rw [← hD0] at dpos
  have hDD : D0 * D0⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hD0, show l ≠ 0 by omega])
  -- nonnegative partial sums give nonnegative quotients by `D0`
  have step : ∀ f : PowerSeries ℝ, (∀ n, 0 ≤ psum ρ f n) → NN (f * D0⁻¹) := by
    intro f hf
    rw [div_geom ρ0 f, mul_assoc]
    exact NN.mul' (fun n => by rw [coeff_mk]; exact mul_nonneg (by positivity) (hf n)) (fun n => (dpos n).le)
  have stepP : ∀ f : PowerSeries ℝ, (∀ n, 0 ≤ psum ρ f n) → 0 < constantCoeff f → Pos (f * D0⁻¹) := by
    intro f hf h0
    rw [div_geom ρ0 f, mul_assoc]
    refine Pos.mul' (fun n => by rw [coeff_mk]; exact mul_nonneg (by positivity) (hf n)) ?_ dpos
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]; simpa [psum] using h0
  set E := Eser a b u v with hE
  set G := Gser a b u v with hG
  set R := Rser a b u v with hR
  have E1 : constantCoeff E = 1 := by simp [hE, Eser, a0, b0, u0]
  have G1 : constantCoeff G = 1 := by simp [hG, Gser, a0, b0, u0]
  have R1 : constantCoeff R = 1 := by simp [hR, Rser, a0, b0, u0, v0]
  have EE : E * E⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [E1]; simp)
  have GG : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [G1]; simp)
  -- rescaled data
  have nres : ∀ f : PowerSeries ℝ, NN f → NN (rescale ρ f) := fun f hf n => by
    rw [coeff_rescale]; exact mul_nonneg (by positivity) (hf n)
  have cres : ∀ f : PowerSeries ℝ, constantCoeff (rescale ρ f) = constantCoeff f := fun f => by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]; simp
  simp only [psum_eq] at ha hb hu hv step stepP ⊢
  have eE : rescale ρ E = 1 + (rescale ρ a + rescale ρ b + rescale ρ a * rescale ρ b) - rescale ρ u * rescale ρ v := by
    simp only [hE, Eser, map_sub, map_add, map_mul, map_one]; ring
  have eG : rescale ρ G = 1 + (rescale ρ a + rescale ρ b + 2 * (rescale ρ a * rescale ρ b)) - 2 * (rescale ρ u * rescale ρ v) := by
    simp only [hG, Gser, map_sub, map_add, map_mul, map_one, map_ofNat]; ring
  have eR : rescale ρ R = 1 + rescale ρ a + rescale ρ b - rescale ρ u - rescale ρ v := by
    simp only [hR, Rser, map_sub, map_add, map_one]
  have EEr : rescale ρ E * rescale ρ E⁻¹ = 1 := by rw [← map_mul, EE, map_one]
  have GGr : rescale ρ G * rescale ρ G⁻¹ = 1 := by rw [← map_mul, GG, map_one]
  have na' := nres a na; have nb' := nres b nb; have nu' := nres u nu; have nv' := nres v nv
  have a0' := (cres a).trans a0; have b0' := (cres b).trans b0
  have u0' := (cres u).trans u0; have v0' := (cres v).trans v0
  have pa0 : 0 ≤ pa := (rs_nn na' 0).trans (ha 0)
  have pb0 : 0 ≤ pb := (rs_nn nb' 0).trans (hb 0)
  have pu0 : 0 ≤ pu := (rs_nn nu' 0).trans (hu 0)
  have pv0 : 0 ≤ pv := (rs_nn nv' 0).trans (hv 0)
  have hsum : rescale ρ (a + b) = rescale ρ a + rescale ρ b := map_add _ _ _
  have F1 : ∀ f : PowerSeries ℝ, rescale ρ (f * E⁻¹) = rescale ρ f * rescale ρ E⁻¹ := fun f => map_mul _ _ _
  have F2 : ∀ f : PowerSeries ℝ, rescale ρ (f * G⁻¹) = rescale ρ f * rescale ρ G⁻¹ := fun f => map_mul _ _ _
  generalize rescale ρ a = a' at *
  generalize rescale ρ b = b' at *
  generalize rescale ρ u = u' at *
  generalize rescale ρ v = v' at *
  have nab := na'.mul' nb'; have nuv := nu'.mul' nv'
  have hab : ∀ n, rs (a' * b') n ≤ pa * pb := fun n => (rs_mul_le na' a0' fun m _ => hb m).trans
    (mul_le_mul_of_nonneg_right (ha n) pb0)
  have uv1 : ∀ n, rs (u' * v') n ≤ rs u' n * pv := fun n => rs_mul_le nu' u0' fun m _ => hv m
  have uv2 : ∀ n, rs (u' * v') n ≤ rs v' n * pu := fun n => by
    rw [mul_comm]; exact rs_mul_le nv' v0' fun m _ => hu m
  -- mean `M = 2 pu pv / (pu + pv)`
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
  have r2 : ∀ f n, rs (2 * f) n = 2 * rs f n := fun f n => by
    rw [← rs_smul]; congr 2
  have nn2 : ∀ f, NN f → NN (2 * f) := fun f hf => by rw [two_mul]; exact hf.add' hf
  have c1 : (C (1:ℝ) : PowerSeries ℝ) = 1 := map_one _
  have c2 : (C (2:ℝ) : PowerSeries ℝ) = 2 := map_ofNat _ 2
  have nA1 : NN (a' + b' + a' * b') := (na'.add' nb').add' nab
  have nA2 : NN (a' + b' + 2 * (a' * b')) := (na'.add' nb').add' (nn2 _ nab)
  have nK1 : NN (u' + v' + a' * b') := (nu'.add' nv').add' nab
  have nK2 : NN (u' + v' + 2 * (a' * b')) := (nu'.add' nv').add' (nn2 _ nab)
  have pab := mul_nonneg pa0 pb0
  have key : ∀ (n : ℕ) (j s α : ℝ), j ≤ 2 → 0 ≤ s → α ≤ pa + pb + 2 * pa * pb →
      j * rs (u' * v') n ≤ (1 - α) * (rs u' n + rs v' n + s) := by
    intro n j s α hj hs hα
    have un := rs_nn nu' n; have vn := rs_nn nv' n
    have x1 := mul_le_mul_of_nonneg_right hj (rs_nn nuv n)
    have x2 : M ≤ 1 - α := by linarith
    have x3 := mul_le_mul_of_nonneg_right x2 (by positivity : 0 ≤ rs u' n + rs v' n + s)
    have x4 := mul_nonneg M0 hs
    have := uvM n; nlinarith
  -- the three comparisons
  have q11 := fun n => compare (A := a' + b' + a' * b') (M := u' * v') (K := u' + v' + a' * b')
    (q := rescale ρ ((E - R) * E⁻¹)) (i := 1) (j := 1) (α := pa + pb + pa * pb) nA1 nuv nK1 (by simp [a0', b0'])
    (by simp [u0']) (by norm_num) le_rfl
    (fun n => by rw [rs_add, rs_add]; nlinarith [hu n, hv n, hab n])
    (fun n => by rw [rs_add, rs_add]; linarith [ha n, hb n, hab n])
    (fun n => by rw [rs_add, rs_add]; exact key n _ _ _ (by norm_num) (rs_nn nab n) (by nlinarith))
    (by rw [F1, map_sub, eR, c1]; rw [eE] at EEr ⊢; linear_combination (u' + v' + a' * b' - u' * v') * EEr) n
  have q12 := fun n => compare (A := a' + b' + a' * b') (M := u' * v') (K := u' + v' + 2 * (a' * b'))
    (q := rescale ρ ((G - R) * E⁻¹)) (i := 1) (j := 2) (α := pa + pb + pa * pb) nA1 nuv nK2 (by simp [a0', b0'])
    (by simp [u0']) (by norm_num) (by norm_num)
    (fun n => by rw [rs_add, rs_add, r2]; nlinarith [hu n, hv n, hab n])
    (fun n => by rw [rs_add, rs_add]; linarith [ha n, hb n, hab n])
    (fun n => by rw [rs_add, rs_add]; exact key n _ _ _ le_rfl (rs_nn (nn2 _ nab) n) (by nlinarith))
    (by rw [F1, map_sub, eR, eG, c1, c2]; rw [eE] at EEr; linear_combination (u' + v' + 2 * (a' * b') - 2 * (u' * v')) * EEr) n
  have q22 := fun n => compare (A := a' + b' + 2 * (a' * b')) (M := u' * v') (K := u' + v' + 2 * (a' * b'))
    (q := rescale ρ ((G - R) * G⁻¹)) (i := 2) (j := 2) (α := pa + pb + 2 * pa * pb) nA2 nuv nK2 (by simp [a0', b0'])
    (by simp [u0']) (by norm_num) le_rfl
    (fun n => by rw [rs_add, rs_add, r2]; nlinarith [hu n, hv n, hab n])
    (fun n => by rw [rs_add, rs_add, r2]; linarith [ha n, hb n, hab n])
    (fun n => by rw [rs_add, rs_add]; exact key n _ _ _ le_rfl (rs_nn (nn2 _ nab) n) le_rfl)
    (by rw [F2, map_sub, eR, c2]; rw [eG] at GGr ⊢; linear_combination (u' + v' + 2 * (a' * b') - 2 * (u' * v')) * GGr) n
  have huv1 : 2 * (pu * pv) ≤ M := by
    have : M * (pu + pv) ≤ M * 1 := mul_le_mul_of_nonneg_left (by linarith) M0
    linarith
  have cab := fun n => compare' (A := a' + b' + a' * b') (M := u' * v') (g := a' + b')
    (c := rescale ρ ((a + b) * E⁻¹)) (α := pa + pb + pa * pb) (β := pu * pv) nA1 nuv (na'.add' nb')
    (by simp [a0', b0']) (by simp [u0'])
    (fun n => by rw [rs_add, rs_add]; linarith [ha n, hb n, hab n])
    (fun n => (uv1 n).trans (mul_le_mul_of_nonneg_right (hu n) pv0))
    (by nlinarith) (by nlinarith [mul_nonneg pu0 pv0])
    (by rw [F1]; rw [eE] at EEr; rw [mul_comm (rescale ρ (a + b)), ← mul_assoc, EEr, one_mul]; exact hsum) n
  have g1 := step _ fun n => (q12 n).1
  have g2 := step _ fun n => (cab n).1
  have g3 := step _ fun n => (q22 n).1
  have cG : constantCoeff (G - R) = 0 := by rw [map_sub, G1, R1, sub_self]
  -- the two geometric series
  set Γ := S * ((G - R) * E⁻¹ * D0⁻¹ + (a + b) * E⁻¹ * D0⁻¹) with hΓ
  set Γ' := (2 * S) * ((G - R) * G⁻¹ * D0⁻¹) with hΓ'
  have nΓ : NN (1 - Γ)⁻¹ := NN.geom (nS.mul' (g1.add' g2)) (by simp [hΓ, S0])
  have nΓ' : NN (1 - Γ')⁻¹ := NN.geom ((nn2 _ nS).mul' g3) (by simp [hΓ', S0])
  have iΓ : (1 - Γ) * (1 - Γ)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hΓ, S0])
  have iΓ' : (1 - Γ') * (1 - Γ')⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hΓ', S0])
  have hD : Dser a b u v S = D0 * E * (1 - Γ) := by
    have e1 : D0 * E * Γ = S * ((G - R) + (a + b)) := by
      rw [hΓ]; linear_combination (S * ((G - R) + (a + b)) * E * E⁻¹) * hDD + (S * ((G - R) + (a + b))) * EE
    rw [mul_sub, mul_one, e1, D0S, Dser, ← hE, ← hR]
    simp only [hE, hG, hR, Eser, Gser, Rser]; ring
  have hC : Cser a b u v S = D0 * G * (1 - Γ') := by
    have e1 : D0 * G * Γ' = 2 * S * (G - R) := by
      rw [hΓ']; linear_combination (2 * S * (G - R) * G * G⁻¹) * hDD + (2 * S * (G - R)) * GG
    rw [mul_sub, mul_one, e1, D0S, Cser, ← hG, ← hR]; ring
  have D1 : constantCoeff (Dser a b u v S) = 1 := by simp [Dser, Lser, Eser, a0, b0, u0, S0]
  have C1 : constantCoeff (Cser a b u v S) = 1 := by simp [Cser, Lser, Gser, a0, b0, u0, S0]
  have iD : ∀ f : PowerSeries ℝ, f * (Dser a b u v S)⁻¹ = (1 - Γ)⁻¹ * (f * E⁻¹ * D0⁻¹) := by
    intro f
    symm; rw [PowerSeries.eq_mul_inv_iff_mul_eq (by rw [D1]; simp), hD]
    linear_combination (f * E * E⁻¹ * D0 * D0⁻¹) * iΓ + (f * E * E⁻¹) * hDD + f * EE
  have iC : ∀ f : PowerSeries ℝ, f * (Cser a b u v S)⁻¹ = (1 - Γ')⁻¹ * (f * G⁻¹ * D0⁻¹) := by
    intro f
    symm; rw [PowerSeries.eq_mul_inv_iff_mul_eq (by rw [C1]; simp), hC]
    linear_combination (f * G * G⁻¹ * D0 * D0⁻¹) * iΓ' + (f * G * G⁻¹) * hDD + f * GG
  have kΓ : 0 < constantCoeff (1 - Γ)⁻¹ := by simp [hΓ, S0]
  have kΓ' : 0 < constantCoeff (1 - Γ')⁻¹ := by simp [hΓ', S0]
  have K1 : ∀ n, rs (u' + v' + a' * b') n ≤ 1 := fun n => by
    rw [rs_add, rs_add]; nlinarith [hu n, hv n, hab n]
  have K2 : ∀ n, rs (u' + v' + 2 * (a' * b')) n ≤ 1 := fun n => by
    rw [rs_add, rs_add, r2]; nlinarith [hu n, hv n, hab n]
  have RE : R * E⁻¹ = 1 - (E - R) * E⁻¹ := by linear_combination EE
  have RG : R * G⁻¹ = 1 - (G - R) * G⁻¹ := by linear_combination GG
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [iD]
    refine Pos.mul' nΓ kΓ (stepP _ (fun n => ?_) (by simp [R1, E1]))
    rw [RE, map_sub, map_one, rs_sub, rs_one]; linarith [(q11 n).2, K1 n]
  · rw [iC, GG]
    exact Pos.mul' nΓ' kΓ' (stepP _ (fun n => by rw [map_one, rs_one]; norm_num) (by simp))
  · rw [iC]
    refine nΓ'.mul' (step _ fun n => ?_)
    rw [RG, map_sub, map_one, rs_sub, rs_one]; linarith [(q22 n).2, K2 n]
  · intro f hf
    rw [iD]; exact nΓ.mul' (step _ hf)
end Litt
