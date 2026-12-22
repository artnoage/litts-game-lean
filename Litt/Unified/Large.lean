module

public import Litt.PartE
public import Litt.Unified.Uniform
public import Litt.Unified.Comparison
public import Litt.Unified.TwoLetters

@[expose] public section

/-!
# Uniform alphabets of size at least three

Two safe letters are enough to pay for every later negative self-overlap.
The one-radius argument uses only the first two numerical overlap estimates.
-/

open PowerSeries
namespace Litt.Unified

variable {α : Type} [Fintype α] [DecidableEq α] {A B : List α}

/-- A constant word has every proper border, so there is no negative term to pay for. -/
theorem constant_self (hq : 2 ≤ Fintype.card α)
    (hl : A.length = B.length) (ho : autocorr B < autocorr A)
    {x : α} (ha : A = List.replicate A.length x) : (game A B).SelfNN := by
  have hq' : 0 < (Fintype.card α : ℝ) := by exact_mod_cast (show 0 < Fintype.card α by omega)
  have he : NN (ov (unif α) A A - ov (unif α) B B) := by
    intro n
    rw [map_sub, coeff_ov, coeff_ov, ← hl]
    by_cases h : 1 ≤ n ∧ n < A.length
    · have hA : A.length - n ∈ borders A := by
        rw [borders, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨by omega, ?_⟩
        conv_lhs => arg 2; rw [ha]
        conv_rhs => arg 2; rw [ha]
        rw [List.take_replicate, List.drop_replicate]
        congr 1
        omega
      rw [ite_eq_left h, ite_eq_left h, selfOverlap_unif _ _ h.1 h.2, ite_eq_left hA,
        selfOverlap_unif _ _ h.1 (hl ▸ h.2)]
      split <;> simp
    · simp [h]
  exact he.mul (NN_inv_of_cut hq' (singleCut hq hl ho))

theorem large_self (hq : 3 ≤ Fintype.card α) (hl : A.length = B.length)
    (ho : autocorr B < autocorr A) : (game A B).SelfNN := by
  have hq' : 2 ≤ Fintype.card α := by omega
  by_cases ha : ∃ x, A = List.replicate A.length x
  · obtain ⟨_, hx⟩ := ha
    exact constant_self hq' hl ho hx
  push Not at ha
  have hne : A ≠ B := by rintro rfl; exact lt_irrefl _ ho
  obtain ⟨e, hA, hB⟩ := twoLetters hq A B ha (smaller_nonconstant hq' hl ho)
  have hc := alphabetCut e (by omega) (by simp) hne hl hA hB
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at hc
  have hq0 : 0 < Fintype.card α := by omega
  exact leadRate (by positivity) hc (halfPartial hq' hl ho)

/-- The only use of Part E here is to supply a radius and two inequalities. -/
theorem large_tests (hq : 3 ≤ Fintype.card α) (hl : A.length = B.length)
    (ho : autocorr B < autocorr A) : Tests (game A B) := by
  have hq0 : 0 < Fintype.card α := by omega
  have hp := unif_law hq0
  have h3 : ∀ x, unif α x ≤ 1 / 3 := fun _ ↦ by
    rw [unif, one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hq)
  have hw : wordProb (unif α) A = wordProb (unif α) B := by rw [wordProb_unif, wordProb_unif, hl]
  have hne : ov (unif α) A A ≠ ov (unif α) B B := by
    obtain ⟨m, hm, hm', ha, hb, _⟩ := top_border (by omega) hl ho
    intro h
    have e := (self_unif_iff hq0 hl (A.length - m) (by omega) (by omega)).mp
      ((self_ne hl).mpr h _ (by omega) (by omega))
    rw [show A.length - (A.length - m) = m by omega] at e
    exact hb (e.mp ha)
  obtain ⟨h2, r, a, b, u, v, hr, hrad, ha, hb, hu, hv, h1, h2', _⟩ :=
    partE α _ hp h3 A B hl hw hne
  obtain ⟨g, t⟩ := regularAt _ _ _ _ _ r a b u v A.length (ov_nn hp A A) (ov_nn hp B B)
    (ov_nn hp A B) (ov_nn hp B A) (ov_zero ..) (ov_zero ..) (ov_zero ..) (ov_zero ..)
    (wordProb_pos hp A) h2 hr hrad ha hb hu hv h1 h2'
  exact ⟨large_self hq hl ho, .inl t, .inl ⟨g, t.nn⟩⟩

theorem large : TargetLarge := by
  intro α _ _ hq
  exact of_tests (by omega) fun _ _ hl ho ↦ large_tests hq hl ho


end Litt.Unified
