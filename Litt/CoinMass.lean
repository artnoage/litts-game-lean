module

public import Litt.CoinOverlap
public import Litt.CoinRows

@[expose] public section

/-!
# Weighted overlap sets for binary words

At radius 2r in probability normalization each shift j has weight r^j.
Use finite sets of shifts for both numerical comparisons and series identities.
-/

open PowerSeries Finset
namespace Litt.Coin.Long

def mask (V W : Word) : Finset ℕ := (Short.shifts V W).toFinset

theorem mem_mask {V W : Word} (hl : V.length = W.length) (j : ℕ) :
    j ∈ mask V W ↔ 1 ≤ j ∧ j < W.length ∧ PE.Ov V W j := by
  simp [mask, Short.shifts, PE.ov_iff hl, and_left_comm]

@[simp] theorem zero_mask (V W : Word) : 0 ∉ mask V W := by simp [mask, Short.shifts]

noncomputable def wt (r : ℝ) (S : Finset ℕ) := ∑ j ∈ S, r ^ j

noncomputable def series (r : ℝ) (S : Finset ℕ) : Series :=
  PowerSeries.mk fun j => if j ∈ S then r ^ j else 0

variable {r : ℝ} {S T : Finset ℕ}

theorem wt_nonneg (hr : 0 ≤ r) (S : Finset ℕ) : 0 ≤ wt r S :=
  sum_nonneg fun j _ => pow_nonneg hr j

theorem wt_mono (hr : 0 ≤ r) (e : S ⊆ T) : wt r S ≤ wt r T :=
  sum_le_sum_of_subset_of_nonneg e (fun j _ _ => pow_nonneg hr j)

theorem wt_subset (h : S ⊆ T) : wt r (T \ S) = wt r T - wt r S := by
  unfold wt
  rw [← sum_sdiff h (f := fun i => r ^ i), add_sub_cancel_right]

@[simp] theorem wt_single (r : ℝ) (j : ℕ) : wt r {j} = r ^ j := by simp [wt]

theorem wt_term (hr : 0 ≤ r) {i : ℕ} (hi : i ∈ S) : r ^ i ≤ wt r S := by
  simpa using wt_mono hr (singleton_subset_iff.mpr hi)

theorem wt_bound (hr : 0 ≤ r) (hr' : r < 1) (T : Finset ℕ) (m : ℕ)
    (e : ∀ j ∈ S, j ∈ T ∨ m ≤ j) :
    wt r S ≤ wt r T + r ^ m / (1 - r) := by
  have em : S ⊆ T ∪ Ico m (S.sup id + 1) := by
    intro i hi
    rcases e i hi with h | h
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_Ico.mpr ⟨h, Nat.lt_succ_of_le (le_sup (f := id) hi)⟩)
  refine (wt_mono hr em).trans (le_trans ?_ (add_le_add le_rfl
    (geom_sum_Ico_le_of_lt_one (m := m) (n := S.sup id + 1) hr hr')))
  unfold wt
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => pow_nonneg hr i)

theorem series_nn (hr : 0 ≤ r) (S : Finset ℕ) : NN (series r S) := by
  intro i
  rw [series, coeff_mk]; split <;> simp [pow_nonneg hr]

theorem series_zero (r : ℝ) (h : 0 ∉ S) : constantCoeff (series r S) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [series, h]

theorem series_sub (h : S ⊆ T) : series r T - series r S = series r (T \ S) := by
  ext i
  simp only [map_sub, series, coeff_mk, mem_sdiff]
  have := @h i
  split_ifs <;> first | tauto | simp

theorem series_rs (r : ℝ) (S : Finset ℕ) (n : ℕ) :
    rs (series r S) n = wt r (S ∩ range (n+1)) := by
  simp only [rs, series, coeff_mk, ← sum_filter, wt]
  congr 1; ext; simp [and_comm]

theorem rs_le (hr : 0 ≤ r) (S : Finset ℕ) (n : ℕ) : rs (series r S) n ≤ wt r S := by
  rw [series_rs]; exact wt_mono hr inter_subset_left

theorem rs_term (r : ℝ) {j n : ℕ} (h : j ≤ n) : rs (series r {j}) n = r ^ j := by
  rw [series_rs, inter_eq_left.mpr (singleton_subset_iff.mpr (mem_range.mpr (by omega))), wt_single]

theorem rs_before {j n : ℕ} (h : n < j) (hm : ∀ i ∈ S, j ≤ i) :
    rs (series r S) n = 0 := by
  rw [series_rs]
  exact sum_eq_zero fun i hi => by
    rw [mem_inter, mem_range] at hi
    have := hm i hi.1
    omega

theorem rescale_o {V W : Word} (hl : V.length = W.length) (r : ℝ) :
    rescale (2 * r) (o V W) = series r (mask V W) := by
  classical
  ext j
  rw [coeff_rescale, coeff_o hl, series, coeff_mk]
  simp only [mem_mask hl]
  split
  · rw [← mul_pow]; congr 1; ring
  · rw [mul_zero]

theorem psum_o {V W : Word} (hl : V.length = W.length) (hr : 0 ≤ r) (n : ℕ) :
    psum (2 * r) (o V W) n ≤ wt r (mask V W) := by
  rw [psum_eq, rescale_o hl]; exact rs_le hr _ n

/-- The mask of A has the first unmatched shift. -/
structure First (a b : Finset ℕ) (i : ℕ) : Prop where
  pos : 1 ≤ i
  yes : i ∈ a
  no : i ∉ b
  early : ∀ j < i, j ∈ a ↔ j ∈ b

theorem first_of_ordered {A B : Word} (ho : Ordered A B) :
    ∃ i, First (mask A A) (mask B B) i := by
  obtain ⟨hl, lt⟩ := ho
  obtain ⟨m, hm, hm', ha, hb, -, e⟩ := top_border (by simp) hl lt
  have f (V : Word) (hv : V.length = A.length) (j : ℕ) (hj : 1 ≤ j)
      (hj' : j < A.length) : j ∈ mask V V ↔ A.length - j ∈ borders V := by
    rw [mem_mask rfl, ← PE.ov_iff rfl, borders, mem_filter, mem_Icc, hv,
      Nat.sub_sub_self hj'.le]
    exact ⟨fun h => ⟨by omega, h.2.2.symm⟩, fun h => ⟨hj, hj', h.2.symm⟩⟩
  have hi : 1 ≤ A.length - m := by omega
  have hi' : A.length - m < A.length := by omega
  refine ⟨_, hi, ?_, ?_, ?_⟩
  · rw [f _ rfl _ hi hi', Nat.sub_sub_self hm'.le]; exact ha
  · rw [f _ hl.symm _ hi hi', Nat.sub_sub_self hm'.le]; exact hb
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | h
    · simp
    rw [f _ rfl _ h (by omega), f _ hl.symm _ h (by omega)]
    exact e _ (by omega)

end Litt.Coin.Long
