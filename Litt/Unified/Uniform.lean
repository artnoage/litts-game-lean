module

public import Litt.Unified.Factors

@[expose] public section

/-!
# From coefficient tests to the finite-horizon statement

The first differing border fixes the first strict comparison and its size.
To keep it strict forever, a single positive term in a convolution suffices.
Neither the degree of that term nor the size of its coefficient is needed.
-/

open PowerSeries Finset
namespace Litt.Unified
open Coin

/-- A nonnegative series times a strictly positive series stays positive
after the first positive coefficient. -/
theorem persists {f g : Series} (hf : NN f) (hg : Pos g)
    {m n : ℕ} (hm : 0 < coeff m (f * g)) (h : m ≤ n) : 0 < coeff n (f * g) := by
  rw [coeff_mul] at hm ⊢
  obtain ⟨i, hi, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm.ne'
  have hk : 0 < coeff i.1 f :=
    lt_of_le_of_ne (hf _) (fun e ↦ he (by rw [← e, zero_mul]))
  have hle : i.1 ≤ n := by have := mem_antidiagonal.mp hi; omega
  exact sum_pos' (fun t _ ↦ mul_nonneg (hf _) (hg _).le)
    ⟨(i.1, n - i.1), mem_antidiagonal.mpr (Nat.add_sub_of_le hle), mul_pos hk (hg _)⟩

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Supply only the word-specific tests. The circle comparison and the
passage from probabilities to exact counts are common to all alphabets. -/
theorem of_tests (hq : 2 ≤ Fintype.card α)
    (test : ∀ A B : List α, A.length = B.length → autocorr B < autocorr A → Tests (game A B)) :
    FiniteHorizon α := by
  intro A B hl ho
  have hq0 : 0 < Fintype.card α := by omega
  have hp := unif_law hq0
  have hqR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hq0
  have hw : wordProb (unif α) A = wordProb (unif α) B := by rw [wordProb_unif, wordProb_unif, hl]
  have hne : A ≠ B := by rintro rfl; exact lt_irrefl _ ho
  have ha := (ne_nil hne hl).1
  have t := test A B hl ho
  obtain ⟨U, V, Z, H, K, ker⟩ := kernel_exists hq0 hne hl
  have hs : NN (game A B).S := (NN.C (wordProb_pos hp A).le).mul (NN.Xpow _)
  have hj := numerator hq A B ha _ ker.d1 (singleCut hq hl ho)
  obtain ⟨hm, P, pos, factor⟩ := ker.compare t hs hj
  -- Extract the first shift where the self-overlaps differ.
  obtain ⟨m, hm1, hm2, hmA, hmB, hfh, hmax⟩ := top_border hq hl ho
  let s := A.length - m
  have hs1 : 1 ≤ s := by unfold s; omega
  have hs2 : s < A.length := by unfold s; omega
  have e : A.length - s = m := by unfold s; omega
  have early : ∀ j, 1 ≤ j → j < s → selfOverlap (unif α) A j = selfOverlap (unif α) B j :=
    fun j h1 h2 ↦ (self_unif_iff hq0 hl j h1 (by omega)).2 (hmax _ (by omega))
  have sA : selfOverlap (unif α) A s = (Fintype.card α : ℝ)⁻¹ ^ s := by
    rw [selfOverlap_unif _ _ hs1 hs2, e, ite_eq_left hmA]
  have sB : selfOverlap (unif α) B s = 0 := by
    rw [selfOverlap_unif _ _ hs1 (hl ▸ hs2), ← hl, e, ite_eq_right hmB]
  have more : selfOverlap (unif α) B s < selfOverlap (unif α) A s := by
    rw [sA, sB]; positivity
  obtain ⟨even, first⟩ :=
    lawFirstDifference partA partB partC α _ hp A B hl hw _ hs1 hs2 early more.ne'
  have onset : firstHorizon A B = A.length + s := by unfold s; omega
  -- The factorization propagates strictness. The margin controls the other side.
  have strict : ∀ n ≥ A.length + s, winProb (unif α) A B n < winProb (unif α) B A n := by
    intro n hn
    have seed : 0 < winProb (unif α) B A (A.length + s) -
        winProb (unif α) A B (A.length + s) := by
      rw [first]
      exact mul_pos (wordProb_pos hp A) (sub_pos.mpr more)
    apply sub_pos.mp
    have he (j : ℕ) := congrArg (coeff j) factor
    simp only [map_sub, coeff_mk] at he
    rw [he] at seed ⊢
    exact persists (hs.mul t.1) pos seed hn
  have half : ∀ n, 2 * wins B A n < Fintype.card α ^ n := by
    intro n
    have h := hm n
    simp only [map_sub, coeff_mk, Pi.one_apply] at h
    rw [show (2 : Series) = C 2 from rfl, coeff_C_mul, coeff_mk, winProb_unif,
      inv_pow, ← div_eq_mul_inv, ← mul_div_assoc] at h
    have h' := (div_lt_iff₀ (by positivity)).mp (sub_pos.mp h)
    rw [one_mul] at h'
    exact_mod_cast h'
  rw [onset]
  refine ⟨fun n hn ↦ ?_, fun n hn ↦ ?_, ?_, half,
    fun n ↦ (LittCheck.last_two_equiv A B n).1 (half n)⟩
  · have h := even n hn
    rw [winProb_unif, winProb_unif] at h
    exact_mod_cast mul_right_cancel₀ (by positivity) h
  · have h := strict n hn
    rw [winProb_unif, winProb_unif] at h
    exact_mod_cast lt_of_mul_lt_mul_right h (by positivity)
  · rw [sA, sB, sub_zero, wordProb_unif, winProb_unif, winProb_unif, ← sub_mul, ← pow_add] at first
    have h := mul_right_cancel₀ (b := (Fintype.card α : ℝ)⁻¹ ^ (A.length + s))
      (by positivity) (first.trans (one_mul _).symm)
    have h' : (wins B A (A.length + s) : ℝ) = wins A B (A.length + s) + 1 := by linarith
    exact_mod_cast h'


end Litt.Unified
