module

public import Litt.Unified.Rate
public import Litt.Unified.Numerator
public import Litt.Assembly

@[expose] public section

/-!
# Two letters that avoid both words

Each nonconstant word can exclude at most one two-letter alphabet. The first
unmatched border then dominates the weighted sum of all later shifts.
-/

open PowerSeries Finset

namespace Litt

namespace Unified

/-- Embedding of `Fin 2` with image a given unordered pair. -/
theorem emb_pair {α : Type} [DecidableEq α] (u v : α) (huv : u ≠ v) :
    ∃ e : Fin 2 ↪ α, Set.range e = (↑({u, v} : Finset α) : Set α) := by
  let e : Fin 2 ↪ α :=
    { toFun := fun i ↦ if i = 0 then u else v
      inj' := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all }
  refine ⟨e, ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    change (if i = 0 then u else v) = u ∨ (if i = 0 then u else v) = v
    fin_cases i
    · left; simp
    · right; simp
  · intro hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx
    · refine ⟨0, ?_⟩
      change (if (0 : Fin 2) = 0 then u else v) = x
      simp [hx]
    · refine ⟨1, ?_⟩
      change (if (1 : Fin 2) = 0 then u else v) = x
      simp [hx]

/-- A nonconstant word cannot be contained in two distinct pairs from a
three-letter alphabet: the intersection is a singleton and the word would be
constant. -/
theorem bad_pair_unique {α : Type} [DecidableEq α] (W : List α)
    (hW : ∀ x, W ≠ List.replicate W.length x) (u v w : α) (hvw : v ≠ w) :
    ¬ ((∀ x ∈ W, x ∈ ({u, v} : Finset α)) ∧
        (∀ x ∈ W, x ∈ ({u, w} : Finset α))) := by
  rintro ⟨h1, h2⟩
  have hall : ∀ x ∈ W, x = u := by
    intro x hx
    have a := h1 x hx
    have b := h2 x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at a b
    rcases a with rfl | rfl
    · rfl
    · rcases b with rfl | rfl
      · rfl
      · exact absurd rfl hvw
  have hrep : W = List.replicate W.length u := by
    rw [List.eq_replicate_iff]
    exact ⟨rfl, hall⟩
  exact hW u hrep

/-- Among three distinct letters, two of them avoid at least one letter of
each nonconstant word. -/
theorem twoLetters {α : Type} [Fintype α] [DecidableEq α]
    (hq : 3 ≤ Fintype.card α) (A B : List α)
    (ha : ∀ x, A ≠ List.replicate A.length x)
    (hb : ∀ x, B ≠ List.replicate B.length x) :
    ∃ e : Fin 2 ↪ α, (∃ x ∈ A, x ∉ Set.range e) ∧
      (∃ x ∈ B, x ∉ Set.range e) := by
  classical
  obtain ⟨p, q, hpq⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card α)
  -- choose a third letter r different from p and q
  have hcard_pair : ({p, q} : Finset α).card = 2 := by simp [hpq]
  have hcard_sdiff : 1 ≤ (Finset.univ \ ({p, q} : Finset α)).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), hcard_pair]
    have : 3 ≤ (Finset.univ : Finset α).card := by simpa using hq
    omega
  obtain ⟨r, hr⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({p, q} : Finset α)).card)
  have hr' := Finset.mem_sdiff.mp hr
  have hpr : p ≠ r := by intro h; apply hr'.2; simp [h]
  have hqr : q ≠ r := by intro h; apply hr'.2; simp [h]
  let Bad : List α → Finset α → Prop := fun W S ↦ ∀ x ∈ W, x ∈ S
  have use_pair : ∀ (u v : α), u ≠ v →
      ¬ Bad A ({u, v} : Finset α) → ¬ Bad B ({u, v} : Finset α) →
      ∃ e : Fin 2 ↪ α, (∃ x ∈ A, x ∉ Set.range e) ∧
        (∃ x ∈ B, x ∉ Set.range e) := by
    intro u v huv hA hB
    obtain ⟨e, he⟩ := emb_pair u v huv
    have hAout : ∃ x ∈ A, x ∉ Set.range e := by
      by_contra hcon
      push Not at hcon
      apply hA
      intro x hx
      have hxr := hcon x hx
      rw [he] at hxr
      simpa using hxr
    have hBout : ∃ x ∈ B, x ∉ Set.range e := by
      by_contra hcon
      push Not at hcon
      apply hB
      intro x hx
      have hxr := hcon x hx
      rw [he] at hxr
      simpa using hxr
    exact ⟨e, hAout, hBout⟩
  have hA01 := bad_pair_unique A ha p q r hqr
  have hA02 := bad_pair_unique A ha q p r hpr
  have hA12 := bad_pair_unique A ha r p q hpq
  have hB01 := bad_pair_unique B hb p q r hqr
  have hB02 := bad_pair_unique B hb q p r hpr
  have hB12 := bad_pair_unique B hb r p q hpq

  by_cases hA0 : Bad A ({p, q} : Finset α)
  · have hA1 : ¬ Bad A ({p, r} : Finset α) := fun h ↦ hA01 ⟨hA0, h⟩
    have hA0qp : Bad A ({q, p} : Finset α) := by simpa [Finset.pair_comm p q] using hA0
    have hA2 : ¬ Bad A ({q, r} : Finset α) := fun h ↦ hA02 ⟨hA0qp, h⟩
    by_cases hB1 : Bad B ({p, r} : Finset α)
    · have hB1rp : Bad B ({r, p} : Finset α) := by simpa [Finset.pair_comm p r] using hB1
      have hB2 : ¬ Bad B ({q, r} : Finset α) := fun h ↦ hB12 ⟨hB1rp, by
        intro x hx
        have := h x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        tauto⟩
      exact use_pair q r hqr hA2 hB2
    · exact use_pair p r hpr hA1 hB1
  · by_cases hB0 : Bad B ({p, q} : Finset α)
    · have hB1 : ¬ Bad B ({p, r} : Finset α) := fun h ↦ hB01 ⟨hB0, h⟩
      have hB0qp : Bad B ({q, p} : Finset α) := by simpa [Finset.pair_comm p q] using hB0
      have hB2 : ¬ Bad B ({q, r} : Finset α) := fun h ↦ hB02 ⟨hB0qp, h⟩
      by_cases hA1 : Bad A ({p, r} : Finset α)
      · have hA1rp : Bad A ({r, p} : Finset α) := by simpa [Finset.pair_comm p r] using hA1
        have hA2 : ¬ Bad A ({q, r} : Finset α) := fun h ↦ hA12 ⟨hA1rp, by
        intro x hx
        have := h x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
        tauto⟩
        exact use_pair q r hqr hA2 hB2
      · exact use_pair p r hpr hA1 hB1
    · exact use_pair p q hpq hA0 hB0


/-- The uniform partial sums needed by `leadRate`: at the radius `q/2` the
weighted overlap coefficients become `2^{-j}`, and the top differing border wins
against the geometric tail. -/
theorem halfPartial {α : Type} [Fintype α] [DecidableEq α]
    (hq : 2 ≤ Fintype.card α) {A B : List α} (hl : A.length = B.length)
    (ho : autocorr B < autocorr A) (n : ℕ) :
    0 ≤ psum ((2 : ℝ) * (Fintype.card α : ℝ)⁻¹)⁻¹
      (ov (unif α) A A - ov (unif α) B B) n := by
  let q : ℝ := (Fintype.card α : ℝ)
  have hq0nat : 0 < Fintype.card α := by omega
  have hqpos : 0 < q := by
    dsimp only [q]
    exact_mod_cast hq0nat
  have hqne : q ≠ 0 := hqpos.ne'
  let ρ : ℝ := (2 * q⁻¹)⁻¹
  have hρ_eq : ρ = q / 2 := by
    dsimp only [ρ]
    field_simp
  have hρq : q⁻¹ * ρ = (2 : ℝ)⁻¹ := by
    rw [hρ_eq]
    field_simp
  -- coefficient formula at this radius
  have coeff_radius (W : List α) (j : ℕ) :
      coeff j (ov (unif α) W W) * ρ ^ j =
        if 1 ≤ j ∧ j < W.length ∧ W.length - j ∈ borders W
        then (2 : ℝ)⁻¹ ^ j else 0 := by
    rw [coeff_ov]
    by_cases hj : 1 ≤ j ∧ j < W.length
    · have hif : (if 1 ≤ j ∧ j < W.length ∧ W.length - j ∈ borders W
          then (2 : ℝ)⁻¹ ^ j else 0) =
          (if W.length - j ∈ borders W then (2 : ℝ)⁻¹ ^ j else 0) := by
        by_cases hb : W.length - j ∈ borders W <;> simp [hj, hb]
      rw [ite_eq_left hj, selfOverlap_unif W j hj.1 hj.2, hif]
      by_cases hb : W.length - j ∈ borders W
      · rw [ite_eq_left hb, ite_eq_left hb, ← mul_pow]
        have hqeq : (Fintype.card α : ℝ) = q := rfl
        rw [hqeq, hρq]
      · rw [ite_eq_right hb, ite_eq_right hb]; simp
    · rw [ite_eq_right hj, zero_mul]
      rw [ite_eq_right]
      intro h; exact hj ⟨h.1, h.2.1⟩
  let tA : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j < A.length ∧ A.length - j ∈ borders A then (2 : ℝ)⁻¹ ^ j else 0
  let tB : ℕ → ℝ := fun j ↦
    if 1 ≤ j ∧ j < B.length ∧ B.length - j ∈ borders B then (2 : ℝ)⁻¹ ^ j else 0
  let t : ℕ → ℝ := fun j ↦ tA j - tB j
  have hpsum : psum ρ (ov (unif α) A A - ov (unif α) B B) n =
      ∑ j ∈ range (n + 1), t j := by
    unfold psum
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sub, sub_mul, coeff_radius A j, coeff_radius B j]
  obtain ⟨m, hm1, hmlt, hmA, hmB, -, hmax⟩ := top_border hq hl ho
  let J : ℕ := A.length - m
  have hJpos : 1 ≤ J := by dsimp only [J]; omega
  have hJlt : J < A.length := by dsimp only [J]; omega
  have hzero : ∀ j < J, t j = 0 := by
    intro j hj
    by_cases h1 : 1 ≤ j ∧ j < A.length
    · have hk : m < A.length - j := by omega
      have hborder : A.length - j ∈ borders A ↔ A.length - j ∈ borders B := hmax _ hk
      dsimp only [t, tA, tB]
      rw [show B.length = A.length from hl.symm]
      by_cases hb : A.length - j ∈ borders A
      · have hbB : A.length - j ∈ borders B := hborder.mp hb
        simp [h1, hb, hbB]
      · have hbB : A.length - j ∉ borders B := fun h ↦ hb (hborder.mpr h)
        simp [h1, hb, hbB]
    · have hB : ¬ (1 ≤ j ∧ j < B.length) := by
        intro h
        apply h1
        refine ⟨h.1, ?_⟩
        rw [hl]
        exact h.2
      dsimp only [t, tA, tB]
      rw [ite_eq_right (fun h ↦ h1 ⟨h.1, h.2.1⟩),
        ite_eq_right (fun h ↦ hB ⟨h.1, h.2.1⟩)]
      ring
  have hJval : t J = (2 : ℝ)⁻¹ ^ J := by
    have hJcond : 1 ≤ J ∧ J < A.length ∧ A.length - J ∈ borders A := by
      refine ⟨hJpos, hJlt, ?_⟩
      have hAJ : A.length - J = m := by
        dsimp only [J]
        exact Nat.sub_sub_self (Nat.le_of_lt hmlt)
      rw [hAJ]; exact hmA
    have hJcondB : ¬ (1 ≤ J ∧ J < B.length ∧ B.length - J ∈ borders B) := by
      intro h
      apply hmB
      have hBJ : B.length - J = m := by
        rw [← hl]
        dsimp only [J]
        exact Nat.sub_sub_self (Nat.le_of_lt hmlt)
      rw [← hBJ]; exact h.2.2
    dsimp only [t, tA, tB]
    rw [ite_eq_left hJcond, ite_eq_right hJcondB]
    ring
  have htbound : ∀ j, -( (2 : ℝ)⁻¹ ^ j) ≤ t j := by
    intro j
    dsimp only [t, tA, tB]
    split_ifs <;> linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ (2:ℝ)⁻¹) j]
  have hterm_lower : ∀ j, t j ≥
      (if j = J then (2 : ℝ)⁻¹ ^ J else 0) -
        (if J < j then (2 : ℝ)⁻¹ ^ j else 0) := by
    intro j
    by_cases hj : j < J
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), hzero j hj]; simp
    · by_cases hj2 : J < j
      · rw [ite_eq_right (by omega), ite_eq_left hj2]
        have := htbound j
        linarith
      · have hjJ : j = J := by omega
        subst j
        rw [ite_eq_left rfl, ite_eq_right (by omega)]
        simpa using le_of_eq hJval.symm
  have hsum_lower : ∑ j ∈ range (n + 1),
      ((if j = J then (2 : ℝ)⁻¹ ^ J else 0) -
        (if J < j then (2 : ℝ)⁻¹ ^ j else 0)) ≤
      ∑ j ∈ range (n + 1), t j :=
    Finset.sum_le_sum fun j _ ↦ hterm_lower j
  rw [hpsum]
  rcases le_or_gt J n with hJn | hJn
  · have hsum_pos : ∑ j ∈ range (n + 1),
        (if j = J then (2 : ℝ)⁻¹ ^ J else 0) = (2 : ℝ)⁻¹ ^ J := by
      rw [Finset.sum_eq_single J]
      · simp
      · intro b _ hb; simp [hb]
      · intro hnot
        exfalso
        exact hnot (mem_range.mpr (by omega))
    have hsum_neg : ∑ j ∈ range (n + 1),
          (if J < j then (2 : ℝ)⁻¹ ^ j else 0) =
        ∑ j ∈ Ico (J + 1) (n + 1), (2 : ℝ)⁻¹ ^ j := by
      rw [← Finset.sum_filter]
      congr 1
      ext j
      simp only [mem_filter, mem_range, mem_Ico]
      omega
    have hgeo : ∑ j ∈ Ico (J + 1) (n + 1), (2 : ℝ)⁻¹ ^ j ≤ (2 : ℝ)⁻¹ ^ J := by
      have h0 := geom_sum_Ico_le_of_lt_one (x := (2 : ℝ)⁻¹) (m := J + 1) (n := n + 1)
        (by norm_num) (by norm_num)
      have hval : (2 : ℝ)⁻¹ ^ (J + 1) / (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ ^ J := by
        rw [div_eq_mul_inv, pow_succ, mul_assoc]
        norm_num
      rwa [hval] at h0
    have hsum_nonneg : 0 ≤ ∑ j ∈ range (n + 1),
        ((if j = J then (2 : ℝ)⁻¹ ^ J else 0) -
          (if J < j then (2 : ℝ)⁻¹ ^ j else 0)) := by
      rw [Finset.sum_sub_distrib, hsum_pos, hsum_neg]
      linarith
    linarith
  · have hallzero : ∑ j ∈ range (n + 1), t j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      exact hzero j (by have := mem_range.mp hj; omega)
    rw [hallzero]


end Unified

end Litt
