import Litt.Core
import Litt.Bridge
open PowerSeries Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Litt

/-! ### nonnegativity calculus -/
theorem NN.mul {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f * g) := fun n => by
  rw [coeff_mul]; exact sum_nonneg fun i _ => mul_nonneg (hf _) (hg _)
theorem NN.add {f g : PowerSeries ℝ} (hf : NN f) (hg : NN g) : NN (f + g) := fun n => by
  rw [map_add]; exact add_nonneg (hf n) (hg n)
theorem NN.C {c : ℝ} (hc : 0 ≤ c) : NN (PowerSeries.C c) := fun n => by
  rw [coeff_C]; split_ifs <;> simp [hc]
theorem NN.Xpow (k : ℕ) : NN ((X : PowerSeries ℝ) ^ k) := fun n => by
  rw [coeff_X_pow]; split_ifs <;> simp
theorem Pos.nn {f : PowerSeries ℝ} (hf : Pos f) : NN f := fun n => (hf n).le
/-- `f ≥ 0` with positive constant term times `g > 0` is `> 0`. -/
theorem Pos.mul_nn {f g : PowerSeries ℝ} (hf : NN f) (h0 : 0 < constantCoeff f) (hg : Pos g) :
    Pos (f * g) := fun n => by
  rw [coeff_mul]
  refine sum_pos' (fun i _ => mul_nonneg (hf _) (hg _).le) ⟨(0, n), by simp, ?_⟩
  exact mul_pos (by simpa using h0) (hg n)

/-! ### counting -/
section
variable {α : Type} [Fintype α] [DecidableEq α]

theorem occ_le (w s : List α) (hw : w ≠ []) : occ w s ≤ s.length := by
  unfold occ
  induction s with
  | nil => cases w <;> simp_all [List.isPrefixOf]
  | cons a s ih =>
    rw [List.tails_cons, List.countP_cons, List.length_cons]
    split_ifs <;> omega

theorem ne_nil {A B : List α} (h : A ≠ B) (hl : A.length = B.length) : A ≠ [] ∧ B ≠ [] := by
  constructor
  · rintro rfl; exact h (List.length_eq_zero_iff.1 hl.symm).symm
  · rintro rfl; exact h (List.length_eq_zero_iff.1 hl)

theorem Psi_support (p : α → ℝ) (A B : List α) (hA : A ≠ []) (hB : B ≠ []) (k : ℤ) (n : ℕ)
    (h : (n : ℤ) < |k|) : coeff n (Psi p A B k) = 0 := by
  rw [Psi, coeff_mk, scoreProb, filter_false_of_mem, sum_empty]
  intro s _ hs
  have h1 := occ_le A (List.ofFn s) hA
  have h2 := occ_le B (List.ofFn s) hB
  rw [List.length_ofFn] at h1 h2
  rw [lt_abs] at h; omega

theorem posPart_Psi (p : α → ℝ) (A B : List α) (hB : B ≠ []) :
    posPart (Psi p A B) = mk (winProb p B A) := by
  ext n
  simp only [posPart, Psi, coeff_mk, scoreProb, winProb]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun s : Fin n → α =>
      occ A (List.ofFn s) < occ B (List.ofFn s)) (t := Icc 1 n)
      (g := fun s => occ B (List.ofFn s) - occ A (List.ofFn s))]
  · refine sum_congr rfl fun k hk => sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, mem_univ, true_and]
    rw [mem_Icc] at hk
    omega
  · intro s hs
    have h2 := occ_le B (List.ofFn s) hB
    rw [List.length_ofFn] at h2
    simp only [mem_filter, mem_univ, true_and, mem_Icc] at hs ⊢
    omega

theorem Psi_neg (p : α → ℝ) (A B : List α) (k : ℤ) : Psi p A B (-k) = Psi p B A k := by
  ext n
  simp only [Psi, coeff_mk, scoreProb]
  refine sum_congr ?_ fun _ _ => rfl
  ext s; simp only [mem_filter, mem_univ, true_and]; omega

theorem wordProb_pos {p : α → ℝ} (hp : IsLaw p) (w : List α) : 0 < wordProb p w := by
  unfold wordProb
  apply List.prod_pos
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact hp.pos y

theorem ov_nn {p : α → ℝ} (hp : IsLaw p) (V W : List α) : NN (ov p V W) := fun n => by
  rw [ov, coeff_mk]; split_ifs
  · exact (wordProb_pos hp _).le
  · exact le_rfl

theorem ov_zero (p : α → ℝ) (V W : List α) : constantCoeff (ov p V W) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ov, coeff_mk]; simp

theorem coeff_ov (p : α → ℝ) (A : List α) (j : ℕ) :
    coeff j (ov p A A) = if 1 ≤ j ∧ j < A.length then selfOverlap p A j else 0 := by
  rw [ov, coeff_mk, selfOverlap]
  by_cases h : 1 ≤ j ∧ j < A.length
  · simp [h.1, h.2]
  · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]

theorem Sser_zero (p : α → ℝ) (A : List α) (hA : A ≠ []) : constantCoeff (Sser p A) = 0 := by
  simp [Sser, hA]

end

theorem D_const {a b u v S : PowerSeries ℝ} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hu : constantCoeff u = 0) (hS : constantCoeff S = 0) : constantCoeff (Dser a b u v S) = 1 := by
  simp [Dser, Lser, Eser, ha, hb, hu, hS]
theorem C_const {a b u v S : PowerSeries ℝ} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hu : constantCoeff u = 0) (hS : constantCoeff S = 0) : constantCoeff (Cser a b u v S) = 1 := by
  simp [Cser, Lser, Gser, ha, hb, hu, hS]
theorem R_const {a b u v : PowerSeries ℝ} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hu : constantCoeff u = 0) (hv : constantCoeff v = 0) : constantCoeff (Rser a b u v) = 1 := by
  simp [Rser, ha, hb, hu, hv]

/-- Output of parts A, B, C for a pair of words. -/
theorem abc (hA : PartA) (hB : PartB) (hC : PartC) {α : Type} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : IsLaw p) {A B : List α} (hne : A ≠ B) (hl : A.length = B.length)
    (hw : wordProb p A = wordProb p B) :
    let a := ov p A A; let b := ov p B B; let u := ov p A B; let v := ov p B A; let S := Sser p A
    ∃ H K y : PowerSeries ℝ, NN H ∧ NN K ∧ NN y ∧ constantCoeff H = 1 ∧ constantCoeff K = 1 ∧
      Dser a b u v S ^ 2 * (mk (winProb p B A) - mk (winProb p A B))
        = S * (a - b) * Rser a b u v * K * H ∧
      Cser a b u v S * Dser a b u v S * (1 - 2 * Lser * mk (winProb p B A))
        = Lser * (Gser a b u v * Dser a b u v S + 2 * S * Rser a b u v * (1 - a + b) * K * y) := by
  intro a b u v S
  obtain ⟨nA, nB⟩ := ne_nil hne hl
  obtain ⟨U, V, F, F', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hB α p hp A B hne hl hw
  have := hC a b u v S U V F F' (ov_zero ..) (ov_zero ..) (ov_zero ..) (ov_zero ..) (Sser_zero p A nA)
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 (Psi p A B) (Psi_support p A B nA nB)
    (hA α p hp.sum_eq_one A B hne hl hw)
  simpa only [Psi_neg, posPart_Psi p A B nB, posPart_Psi p B A nA] using this

theorem self_ne {α : Type} [Fintype α] [DecidableEq α] {p : α → ℝ} {A B : List α}
    (hl : A.length = B.length) : (∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j) ↔
      ov p A A = ov p B B := by
  constructor
  · intro h; ext j; rw [coeff_ov, coeff_ov, ← hl]
    split_ifs with hj
    · exact h j hj.1 hj.2
    · rfl
  · intro h j h1 h2
    have := congrArg (coeff j) h
    rwa [coeff_ov, coeff_ov, ← hl, if_pos ⟨h1, h2⟩, if_pos ⟨h1, h2⟩] at this

theorem lawFair (hA : PartA) (hB : PartB) (hC : PartC) : LawFair := by
  intro α _ _ p hp A B hl hw h n
  by_cases hne : A = B
  · rw [hne]
  obtain ⟨nA, nB⟩ := ne_nil hne hl
  obtain ⟨H, K, y, -, -, -, -, -, h1, -⟩ := abc hA hB hC hp hne hl hw
  rw [(self_ne hl).1 h, sub_self, mul_zero, zero_mul, zero_mul, zero_mul] at h1
  have hD : Dser (ov p B B) (ov p B B) (ov p A B) (ov p B A) (Sser p A) ≠ 0 := by
    intro h0
    have := D_const (a := ov p B B) (b := ov p B B) (u := ov p A B) (v := ov p B A) (ov_zero ..)
      (ov_zero ..) (ov_zero ..) (Sser_zero p A nA)
    rw [h0] at this; simp at this
  have h2 := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 hD)
  have := congrArg (coeff n) h2
  simp only [map_sub, coeff_mk, map_zero] at this
  linarith

/-- The lead as `X^(ℓ+s)` times a series, for the first differing shift `s`. -/
theorem lead (hA : PartA) (hB : PartB) (hC : PartC) {α : Type} [Fintype α] [DecidableEq α]
    {p : α → ℝ} (hp : IsLaw p) {A B : List α} (hl : A.length = B.length)
    (hw : wordProb p A = wordProb p B) {s : ℕ} (hs1 : 1 ≤ s) (hs : s < A.length)
    (heq : ∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j)
    (hne : selfOverlap p A s ≠ selfOverlap p B s) :
    let a := ov p A A; let b := ov p B B; let u := ov p A B; let v := ov p B A; let S := Sser p A
    let c := selfOverlap p A s - selfOverlap p B s
    ∃ g H K : PowerSeries ℝ, constantCoeff g = 1 ∧ a - b = C c * X ^ s * g ∧ NN H ∧ NN K ∧
      constantCoeff H = 1 ∧ constantCoeff K = 1 ∧
      mk (winProb p B A) - mk (winProb p A B) = X ^ (A.length + s) * (C (wordProb p A * c) *
        (K * H * ((g * (Dser a b u v S)⁻¹) * (Rser a b u v * (Dser a b u v S)⁻¹)))) := by
  intro a b u v S c
  have hc : c ≠ 0 := sub_ne_zero.2 hne
  have hcs : coeff s (a - b) = c := by
    rw [map_sub, coeff_ov, coeff_ov, ← hl, if_pos ⟨hs1, hs⟩, if_pos ⟨hs1, hs⟩]
  have hAB : A ≠ B := by rintro rfl; exact hne rfl
  obtain ⟨nA, nB⟩ := ne_nil hAB hl
  have hdvd : (X : PowerSeries ℝ) ^ s ∣ a - b := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, coeff_ov, coeff_ov, ← hl]
    split_ifs with h
    · rw [heq m h.1 hm, sub_self]
    · simp
  obtain ⟨g₀, hg₀⟩ := hdvd
  have hg0 : constantCoeff g₀ = c := by
    rw [← hcs, hg₀]
    have := coeff_X_pow_mul g₀ s 0
    simpa using this.symm
  obtain ⟨H, K, y, hH, hK, -, hH1, hK1, h1, -⟩ := abc hA hB hC hp hAB hl hw
  have hcc : (C c : PowerSeries ℝ) * C c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  have hg : a - b = C c * X ^ s * (C c⁻¹ * g₀) := by
    rw [hg₀]; linear_combination (-(X : PowerSeries ℝ) ^ s * g₀) * hcc
  refine ⟨C c⁻¹ * g₀, H, K, by simp [hg0, hc], hg, hH, hK, hH1, hK1, ?_⟩
  have hDc : constantCoeff (Dser a b u v S) = 1 :=
    D_const (ov_zero ..) (ov_zero ..) (ov_zero ..) (Sser_zero p A nA)
  have hDi : Dser a b u v S * (Dser a b u v S)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by rw [hDc]; simp)
  change Dser a b u v S ^ 2 * _ = S * (a - b) * Rser a b u v * K * H at h1
  rw [hg] at h1
  have hS : S = C (wordProb p A) * X ^ A.length := rfl
  set Di := (Dser a b u v S)⁻¹
  set D := Dser a b u v S
  rw [map_mul, pow_add]
  generalize mk (winProb p B A) - mk (winProb p A B) = W at *
  have e : W = Di ^ 2 * (D ^ 2 * W) := by
    linear_combination (-(D * Di + 1) * W) * hDi
  rw [e, h1]
  conv_lhs => rw [hS]
  ring

theorem lawFirstDifference (hA : PartA) (hB : PartB) (hC : PartC) : LawFirstDifference := by
  intro α _ _ p hp A B hl hw s hs1 hs heq hne
  obtain ⟨g, H, K, hg, -, -, -, hH, hK, h⟩ := lead hA hB hC hp hl hw hs1 hs heq hne
  have nA : A ≠ [] := by rintro rfl; simp at hs
  constructor
  · intro n hn
    have := congrArg (coeff n) h
    rw [coeff_X_pow_mul', if_neg (by omega)] at this
    simp only [map_sub, coeff_mk] at this
    linarith
  · have := congrArg (coeff (A.length + s)) h
    rw [coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self] at this
    have hDc := D_const (v := ov p B A) (ov_zero p A A) (ov_zero p B B) (ov_zero p A B) (Sser_zero p A nA)
    have hRc := R_const (ov_zero p A A) (ov_zero p B B) (ov_zero p A B) (ov_zero p B A)
    simpa [hg, hH, hK, hDc, hRc] using this

theorem E_const {a b u v : PowerSeries ℝ} (ha : constantCoeff a = 0) (hb : constantCoeff b = 0)
    (hu : constantCoeff u = 0) : constantCoeff (Eser a b u v) = 1 := by
  simp [Eser, ha, hb, hu]

theorem lawOrdering (hA : PartA) (hB : PartB) (hC : PartC) (hD : PartD) (hE : PartE) : LawOrdering := by
  intro α _ _ p hp h3 A B hl hw hor s hs1 hs heq hlt n hn
  have hab : ov p A A ≠ ov p B B := fun h => hlt.ne' ((self_ne hl).2 h s hs1 hs)
  have nA : A ≠ [] := by rintro rfl; simp at hs
  obtain ⟨g, H, K, hg, hgab, hH, hK, hH1, hK1, h⟩ := lead hA hB hC hp hl hw hs1 hs heq hlt.ne'
  obtain ⟨hl2, ρ, pa, pb, pu, pv, hρ, hρ2, ha, hb, hu, hv, t1, t2, e1, -, -, e4⟩ := hE α p hp h3 A B hl hw hab
  obtain ⟨d1, -, -, d4⟩ := hD _ _ _ _ (wordProb p A) ρ pa pb pu pv A.length (ov_nn hp A A) (ov_nn hp B B)
    (ov_nn hp A B) (ov_nn hp B A) (ov_zero ..) (ov_zero ..) (ov_zero ..) (ov_zero ..) (wordProb_pos hp A)
    hl2 hρ hρ2 ha hb hu hv t1 t2
  have hc : 0 < selfOverlap p A s - selfOverlap p B s := sub_pos.2 hlt
  have hcs : coeff s (ov p A A - ov p B B) = selfOverlap p A s - selfOverlap p B s := by
    rw [map_sub, coeff_ov, coeff_ov, ← hl, if_pos ⟨hs1, hs⟩, if_pos ⟨hs1, hs⟩]
  have hgD : NN (g * (Dser (ov p A A) (ov p B B) (ov p A B) (ov p B A) (Sser p A))⁻¹) := by
    rcases hor with hu' | hco
    · exact d4 g (e4 hu' s g (hcs ▸ hc) (hcs ▸ hgab))
    · refine NN.mul (fun m => ?_) (by have := d4 1 (by rw [one_mul]; exact e1); rwa [one_mul] at this)
      have := congrArg (coeff (m + s)) hgab
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul, map_sub, coeff_ov, coeff_ov, ← hl] at this
      have h0 : 0 ≤ (selfOverlap p A s - selfOverlap p B s) * coeff m g := by
        rw [← this]; split_ifs with hj
        · exact sub_nonneg.2 (hco _ hj.1 hj.2)
        · simp
      exact nonneg_of_mul_nonneg_right h0 hc
  have hDc := D_const (v := ov p B A) (ov_zero p A A) (ov_zero p B B) (ov_zero p A B) (Sser_zero p A nA)
  have key := Pos.mul_nn (hK.mul hH) (by simp [hK1, hH1]) (Pos.mul_nn hgD (by simp [hg, hDc]) d1)
  have := congrArg (coeff n) h
  rw [coeff_X_pow_mul', if_pos hn, coeff_C_mul] at this
  simp only [map_sub, coeff_mk] at this
  have h5 := mul_pos (mul_pos (wordProb_pos hp A) hc) (key (n - (A.length + s)))
  have h6 := this.trans_gt h5
  linarith

/-- half bound for the second word when the self-overlaps differ -/
theorem half_ne (hA : PartA) (hB : PartB) (hC : PartC) (hD : PartD) (hE : PartE) {α : Type} [Fintype α]
    [DecidableEq α] {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α}
    (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) (hab : ov p A A ≠ ov p B B) (n : ℕ) :
    winProb p B A n < 1 / 2 := by
  have hAB : A ≠ B := by rintro rfl; exact hab rfl
  obtain ⟨nA, nB⟩ := ne_nil hAB hl
  obtain ⟨H, K, y, hH, hK, hy, hH1, hK1, -, h⟩ := abc hA hB hC hp hAB hl hw
  obtain ⟨hl2, ρ, pa, pb, pu, pv, hρ, hρ2, ha, hb, hu, hv, t1, t2, e1, e2, -, -⟩ := hE α p hp h3 A B hl hw hab
  obtain ⟨-, d2, d3, d4⟩ := hD _ _ _ _ (wordProb p A) ρ pa pb pu pv A.length (ov_nn hp A A) (ov_nn hp B B)
    (ov_nn hp A B) (ov_nn hp B A) (ov_zero ..) (ov_zero ..) (ov_zero ..) (ov_zero ..) (wordProb_pos hp A)
    hl2 hρ hρ2 ha hb hu hv t1 t2
  have d5 := d4 _ e2
  have hDc := D_const (v := ov p B A) (ov_zero p A A) (ov_zero p B B) (ov_zero p A B) (Sser_zero p A nA)
  have hCc := C_const (v := ov p B A) (ov_zero p A A) (ov_zero p B B) (ov_zero p A B) (Sser_zero p A nA)
  have hDi := PowerSeries.mul_inv_cancel _ (show constantCoeff (Dser (ov p A A) (ov p B B) (ov p A B) (ov p B A)
    (Sser p A)) ≠ 0 by rw [hDc]; simp)
  have hCi := PowerSeries.mul_inv_cancel _ (show constantCoeff (Cser (ov p A A) (ov p B B) (ov p A B) (ov p B A)
    (Sser p A)) ≠ 0 by rw [hCc]; simp)
  have hS : NN (Sser p A) := (NN.C (wordProb_pos hp A).le).mul (NN.Xpow _)
  change NN (_ * (Dser _ _ _ _ (Sser p A))⁻¹) at d5
  change Pos (_ * (Cser _ _ _ _ (Sser p A))⁻¹) at d2
  change NN (_ * (Cser _ _ _ _ (Sser p A))⁻¹) at d3
  generalize ov p A A = a at *
  generalize ov p B B = b at *
  generalize ov p A B = u at *
  generalize ov p B A = v at *
  generalize Sser p A = S at *
  set W := mk (winProb p B A) with hWdef
  set Di := (Dser a b u v S)⁻¹
  set Ci := (Cser a b u v S)⁻¹
  have hL : (mk 1 : PowerSeries ℝ) * Lser = 1 := mk_one_mul_one_sub_eq_one ℝ
  have hfin : PowerSeries.mk 1 - (W + W) = Gser a b u v * Ci
      + (S + S) * (Rser a b u v * Ci) * ((1 - a + b) * Di) * K * y := by
    linear_combination (PowerSeries.mk 1 * Ci * Di) * h
      + (Gser a b u v * Ci * Dser a b u v S * Di + 2 * S * Rser a b u v * Ci * (1 - a + b) * Di * K * y
          + 2 * Cser a b u v S * Ci * Dser a b u v S * Di * W) * hL
      + (- PowerSeries.mk 1 * Dser a b u v S * Di + 2 * W * Dser a b u v S * Di) * hCi
      + (Gser a b u v * Ci - PowerSeries.mk 1 + 2 * W) * hDi
  have hpos := d2 n
  have hnn := ((((hS.add hS).mul d3).mul d5).mul hK).mul hy n
  have := congrArg (coeff n) hfin
  rw [map_add] at this
  simp only [hWdef, map_sub, map_add, coeff_mk, Pi.one_apply] at this hnn
  linarith

theorem occ_const_zero {α : Type} [Fintype α] [DecidableEq α] (x : α) (w : List α)
    (h : w ≠ List.replicate w.length x) (n : ℕ) : occ w (List.ofFn fun _ : Fin n => x) = 0 := by
  unfold occ
  rw [List.countP_eq_zero]
  intro t ht hp
  apply h
  rw [List.isPrefixOf_iff_prefix] at hp
  rw [List.mem_tails] at ht
  rw [List.eq_replicate_iff]
  refine ⟨rfl, fun b hb => ?_⟩
  have := ht.subset (hp.subset hb)
  simp at this; exact this.2

/-- a tie has positive probability when there are three letters -/
theorem sum_lt_one {α : Type} [Fintype α] [DecidableEq α] {p : α → ℝ} (hp : IsLaw p)
    (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α} (hA : A ≠ []) (hB : B ≠ []) (n : ℕ) :
    winProb p A B n + winProb p B A n < 1 := by
  have hcard : 3 ≤ Fintype.card α := by
    have : (1 : ℝ) ≤ Fintype.card α * (1 / 3) := by
      have := sum_le_sum fun x (_ : x ∈ univ) => h3 x
      rwa [hp.sum_eq_one, sum_const, card_univ, nsmul_eq_mul] at this
    have : (3 : ℝ) ≤ Fintype.card α := by linarith
    exact_mod_cast this
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ({A.head hA, B.head hB} : Finset α) := by
    by_contra hcon; push Not at hcon
    have : univ ⊆ ({A.head hA, B.head hB} : Finset α) := fun x _ => hcon x
    have := card_le_card this
    have := card_le_two (a := A.head hA) (b := B.head hB)
    rw [card_univ] at *; omega
  simp only [mem_insert, mem_singleton, not_or] at hx
  have key : ∀ (w : List α) (hw : w ≠ []), x ≠ w.head hw → w ≠ List.replicate w.length x := by
    intro w hw hne h
    have h2 := List.head_mem hw
    generalize w.head hw = c at *
    rw [h] at h2; exact hne (List.eq_of_mem_replicate h2).symm
  have tA := occ_const_zero x A (key A hA hx.1) n
  have tB := occ_const_zero x B (key B hB hx.2) n
  have tot : ∑ s : Fin n → α, ∏ i, p (s i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin n) y => p y)]; simp [hp.sum_eq_one]
  rw [winProb, winProb, ← sum_union (disjoint_filter.2 fun s _ h => by omega), ← tot]
  refine sum_lt_sum_of_subset (subset_univ _) (mem_univ (fun _ => x)) ?_ (prod_pos fun i _ => hp.pos _)
    (fun s _ _ => (prod_pos fun i _ => hp.pos _).le)
  simp only [mem_union, mem_filter, mem_univ, true_and, tA, tB, lt_irrefl, or_self, not_false_eq_true]

theorem lawHalf (hA : PartA) (hB : PartB) (hC : PartC) (hD : PartD) (hE : PartE) : LawHalf := by
  intro α _ _ p hp h3 A B hne hl hw n
  by_cases hab : ov p A A = ov p B B
  · have h1 := lawFair hA hB hC α p hp A B hl hw ((self_ne hl).2 hab) n
    obtain ⟨nA, nB⟩ := ne_nil hne hl
    have := sum_lt_one hp h3 nA nB n
    linarith
  · exact half_ne hA hB hC hD hE hp h3 hl.symm hw.symm (Ne.symm hab) n

/-! ### uniform letters: from probabilities to counts, from border lengths to shifts -/
section uniform
variable {α : Type} [Fintype α] [DecidableEq α]

/-- uniform law -/
noncomputable def unif (α : Type) [Fintype α] : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹

theorem unif_law (h : 0 < Fintype.card α) : IsLaw (unif α) :=
  ⟨fun _ => by unfold unif; positivity, by
    have : (Fintype.card α : ℝ) ≠ 0 := by positivity
    simp [unif, this]⟩

theorem wordProb_unif (w : List α) : wordProb (unif α) w = (Fintype.card α : ℝ)⁻¹ ^ w.length := by
  have : w.map (unif α) = List.replicate w.length (Fintype.card α : ℝ)⁻¹ := by
    rw [List.eq_replicate_iff]; simp [unif]
  rw [wordProb, this, List.prod_replicate]

theorem winProb_unif (A B : List α) (n : ℕ) :
    winProb (unif α) A B n = wins A B n * (Fintype.card α : ℝ)⁻¹ ^ n := by
  simp [winProb, wins, unif]

theorem selfOverlap_unif (w : List α) (j : ℕ) (h1 : 1 ≤ j) (h2 : j < w.length) :
    selfOverlap (unif α) w j = if w.length - j ∈ borders w then (Fintype.card α : ℝ)⁻¹ ^ j else 0 := by
  have e : w.length - (w.length - j) = j := by omega
  simp only [selfOverlap, borders, mem_filter, mem_Icc, wordProb_unif, List.length_drop, e]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h; exact ⟨by omega, h.symm⟩
  · intro h; exact h.2.symm

theorem self_unif_iff (hq : 0 < Fintype.card α) {A B : List α} (hl : A.length = B.length) (j : ℕ) (h1 : 1 ≤ j)
    (h2 : j < A.length) : selfOverlap (unif α) A j = selfOverlap (unif α) B j ↔
      (A.length - j ∈ borders A ↔ A.length - j ∈ borders B) := by
  have : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ ^ j := by positivity
  rw [selfOverlap_unif A j h1 h2, selfOverlap_unif B j h1 (hl ▸ h2), ← hl]
  split_ifs with h h' h' <;> simp only [h, h', this.ne', this.ne, true_iff, iff_true, iff_false, false_iff, not_true, not_false_eq_true]

theorem full_border {w : List α} (h : w ≠ []) : w.length ∈ borders w := by
  have := List.length_pos_iff.2 h
  simp [borders]; omega

/-- the largest differing border decides the order, `q ≥ 2` -/
theorem top_border (hq : 2 ≤ Fintype.card α) {A B : List α} (hl : A.length = B.length)
    (hlt : autocorr B < autocorr A) :
    ∃ m, 1 ≤ m ∧ m < A.length ∧ m ∈ borders A ∧ m ∉ borders B ∧ firstHorizon A B = 2 * A.length - m ∧
      ∀ k, m < k → (k ∈ borders A ↔ k ∈ borders B) := by
  obtain ⟨hne, hsup, -⟩ := LittCheck.horizon_ok A B hl hlt
  obtain ⟨m, hm, hm'⟩ := Finset.exists_mem_eq_sup _ hne id
  have hmax : ∀ k, m < k → (k ∈ borders A ↔ k ∈ borders B) := by
    intro k hk
    by_contra hcon
    have : k ∈ symmDiff (borders A) (borders B) := by rw [Finset.mem_symmDiff]; tauto
    have := Finset.le_sup (f := id) this
    rw [hm'] at this; simp only [id] at this; omega
  have hmA : m ∈ borders A := by
    by_contra hnA
    have hmB : m ∈ borders B := by rw [Finset.mem_symmDiff] at hm; tauto
    have : toColex (borders A) < toColex (borders B) := by
      rw [Finset.Colex.toColex_lt_toColex_iff_exists_forall_lt]
      refine ⟨m, hmB, hnA, fun b hb hb' => ?_⟩
      by_contra hcon
      rcases (not_lt.1 hcon).eq_or_lt with h | h
      · subst h; exact hnA hb
      · exact hb' ((hmax b h).1 hb)
    exact absurd ((LittCheck.order_colex B A hq).2 this) (by omega)
  have hmB : m ∉ borders B := by rw [Finset.mem_symmDiff] at hm; tauto
  have h1 : 1 ≤ m := by simp only [borders, mem_filter, mem_Icc] at hmA; omega
  rw [hm'] at hsup
  exact ⟨m, h1, hsup, hmA, hmB, by rw [firstHorizon, hm']; rfl, hmax⟩

end uniform

theorem targetLarge (hA : PartA) (hB : PartB) (hC : PartC) (hD : PartD) (hE : PartE) : TargetLarge := by
  intro α _ _ hq A B hl hlt
  have hq0 : 0 < Fintype.card α := by omega
  have hp := unif_law hq0
  have hqR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hq0
  have hqi : (0 : ℝ) < (Fintype.card α : ℝ)⁻¹ := inv_pos.2 hqR
  have h3 : ∀ x, unif α x ≤ 1 / 3 := fun _ => by
    rw [unif, one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast hq)
  have hw : wordProb (unif α) A = wordProb (unif α) B := by rw [wordProb_unif, wordProb_unif, hl]
  obtain ⟨m, hm1, hm2, hmA, hmB, hfh, hmax⟩ := top_border (by omega) hl hlt
  have hs1 : 1 ≤ A.length - m := by omega
  have hs2 : A.length - m < A.length := by omega
  have e : A.length - (A.length - m) = m := by omega
  have heq : ∀ j, 1 ≤ j → j < A.length - m → selfOverlap (unif α) A j = selfOverlap (unif α) B j :=
    fun j h1 h2 => (self_unif_iff hq0 hl j h1 (by omega)).2 (hmax _ (by omega))
  have sA : selfOverlap (unif α) A (A.length - m) = (Fintype.card α : ℝ)⁻¹ ^ (A.length - m) := by
    rw [selfOverlap_unif _ _ hs1 hs2, e, if_pos hmA]
  have sB : selfOverlap (unif α) B (A.length - m) = 0 := by
    rw [selfOverlap_unif _ _ hs1 (hl ▸ hs2), ← hl, e, if_neg hmB]
  have hsl : selfOverlap (unif α) B (A.length - m) < selfOverlap (unif α) A (A.length - m) := by
    rw [sA, sB]; positivity
  have hfh' : firstHorizon A B = A.length + (A.length - m) := by omega
  have hAB : A ≠ B := by rintro rfl; exact lt_irrefl _ hlt
  obtain ⟨f1, f2⟩ := lawFirstDifference hA hB hC α _ hp A B hl hw _ hs1 hs2 heq hsl.ne'
  have f3 := lawOrdering hA hB hC hD hE α _ hp h3 A B hl hw (Or.inl fun _ _ => rfl) _ hs1 hs2 heq hsl
  have f4 := lawHalf hA hB hC hD hE α _ hp h3 B A hAB.symm hl.symm hw.symm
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

theorem targetFair (hA : PartA) (hB : PartB) (hC : PartC) : TargetFair := by
  intro α _ _ A B hl hc n
  rcases Nat.lt_or_ge (Fintype.card α) 2 with hq | hq
  · exact LittCheck.fair_small (by omega) A B hl hc n
  have hq0 : 0 < Fintype.card α := by omega
  have hbor : borders A = borders B := by
    have h1 := (LittCheck.order_colex A B hq).not.1 (by omega)
    have h2 := (LittCheck.order_colex B A hq).not.1 (by omega)
    exact toColex_inj.1 (le_antisymm (not_lt.1 h1) (not_lt.1 h2))
  have := lawFair hA hB hC α _ (unif_law hq0) A B hl (by rw [wordProb_unif, wordProb_unif, hl])
    (fun j h1 h2 => (self_unif_iff hq0 hl j h1 h2).2 (by rw [hbor])) n
  rw [winProb_unif, winProb_unif] at this
  have hqR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hq0
  exact_mod_cast mul_right_cancel₀ (by positivity) this

#print axioms targetLarge
#print axioms targetFair
#print axioms lawHalf
#print axioms lawOrdering
#print axioms lawFirstDifference
end Litt
