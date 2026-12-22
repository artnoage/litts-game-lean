module

public import Litt.JointAlg

@[expose] public section

/-! The combinatorial half of the joint exchangeability theorem: the argument of `PartA.lean` with the score
`N_B - N_A` replaced by the pair of counts `(N_A, N_B)`; then the theorem `LawExchangeable`. -/

open Finset PowerSeries
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Litt
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Indicator of the counts `(i, j)`. -/
noncomputable def J (A B : List α) (i j : ℤ) (s : List α) : ℝ :=
  if (occ A s : ℤ) = i ∧ (occ B s : ℤ) = j then 1 else 0

/-- Indicator of the counts `(i, j)` among strings that end in `W`. -/
noncomputable def J' (A B W : List α) (i j : ℤ) (s : List α) : ℝ := if W <:+ s then J A B i j s else 0

/-- Change of the indicator when the last letter is added. -/
noncomputable def Dj (A B : List α) (i j : ℤ) (s : List α) : ℝ :=
  (J' A B A i j s - J' A B A (i + 1) j s) + (J' A B B i j s - J' A B B i (j + 1) s)

/-- Series in the horizon of the probabilities of the counts `(i, j)`. -/
noncomputable def jPsi (p : α → ℝ) (A B : List α) (i j : ℤ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ES p n (J A B i j)

/-- The same for strings that end in `W`. -/
noncomputable def jEnd (p : α → ℝ) (A B W : List α) (i j : ℤ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ES p n (J' A B W i j)

theorem jointProb_eq (p : α → ℝ) (A B : List α) (n i j : ℕ) :
    jointProb p A B n i j = coeff n (jPsi p A B i j) := by
  rw [jPsi, coeff_mk, jointProb, ES, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  unfold J
  by_cases h : occ A (List.ofFn s) = i ∧ occ B (List.ofFn s) = j
  · rw [if_pos h, if_pos (by exact_mod_cast h), mul_one]
  · rw [if_neg h, if_neg (by exact_mod_cast h), mul_zero]

theorem J_concat {A B : List α} (hne : A ≠ B) (hl : A.length = B.length) (i j : ℤ) (s : List α) (x : α) :
    J A B i j (s ++ [x]) = J A B i j s + Dj A B i j (s ++ [x]) := by
  have hnb := not_both hne hl (s ++ [x])
  have hA' := occ_concat A s x
  have hB' := occ_concat B s x
  unfold Dj J' J
  by_cases hA : A <:+ s ++ [x]
  · have hB : ¬ B <:+ s ++ [x] := fun h => hnb ⟨hA, h⟩
    rw [if_pos hA] at hA'; rw [if_neg hB] at hB'
    simp only [hA, hB, if_true, if_false]
    have e1 : ((occ A (s ++ [x]) : ℤ) = i + 1 ∧ (occ B (s ++ [x]) : ℤ) = j)
        ↔ ((occ A s : ℤ) = i ∧ (occ B s : ℤ) = j) := by omega
    simp only [e1]; ring
  · by_cases hB : B <:+ s ++ [x]
    · rw [if_neg hA] at hA'; rw [if_pos hB] at hB'
      simp only [hA, hB, if_true, if_false]
      have e1 : ((occ A (s ++ [x]) : ℤ) = i ∧ (occ B (s ++ [x]) : ℤ) = j + 1)
          ↔ ((occ A s : ℤ) = i ∧ (occ B s : ℤ) = j) := by omega
      simp only [e1]; ring
    · rw [if_neg hA] at hA'; rw [if_neg hB] at hB'
      simp only [hA, hB, if_false]
      have e1 : ((occ A (s ++ [x]) : ℤ) = i ∧ (occ B (s ++ [x]) : ℤ) = j)
          ↔ ((occ A s : ℤ) = i ∧ (occ B s : ℤ) = j) := by omega
      simp only [e1]; ring

theorem ES_J'_short (p : α → ℝ) (A B W : List α) (i j : ℤ) (n : ℕ) (h : n < W.length) :
    ES p n (J' A B W i j) = 0 := by
  rw [ES]; refine sum_eq_zero fun s _ => ?_
  rw [J', if_neg, mul_zero]
  intro h'; have := h'.length_le; simp at this; omega

theorem ES_Dj (p : α → ℝ) (A B : List α) (i j : ℤ) (n : ℕ) :
    ES p n (Dj A B i j) = (ES p n (J' A B A i j) - ES p n (J' A B A (i + 1) j))
      + (ES p n (J' A B B i j) - ES p n (J' A B B i (j + 1))) := by
  unfold Dj; rw [ES_add_fun, ES_sub_fun, ES_sub_fun]

/-- A1 for the pair of counts: append one letter. Only `∑ p = 1` is used. -/
theorem jointA1 (p : α → ℝ) (hp : ∑ x, p x = 1) (A B : List α) (hne : A ≠ B) (hl : A.length = B.length)
    (i j : ℤ) :
    Lser * jPsi p A B i j = (if i = 0 ∧ j = 0 then 1 else 0)
      - (jEnd p A B A (i + 1) j - jEnd p A B A i j) - (jEnd p A B B i (j + 1) - jEnd p A B B i j) := by
  obtain ⟨hA, hB⟩ := ne_nil hne hl
  have hA0 := List.length_pos_iff.2 hA
  have hB0 := List.length_pos_iff.2 hB
  ext n
  have hL : ∀ f : PowerSeries ℝ, coeff n (Lser * f) = coeff n f - coeff n (X * f) := fun f => by
    rw [Lser, sub_mul, one_mul, map_sub]
  have hx : ∀ W i j m, coeff m (jEnd p A B W i j) = ES p m (J' A B W i j) := fun W i j m => coeff_mk ..
  have hf : ∀ i j m, coeff m (jPsi p A B i j) = ES p m (J A B i j) := fun i j m => coeff_mk ..
  rw [hL]
  simp only [map_sub, hx, hf]
  rcases n with _ | n
  · rw [ES_J'_short _ _ _ _ _ _ _ hA0, ES_J'_short _ _ _ _ _ _ _ hA0, ES_J'_short _ _ _ _ _ _ _ hB0,
      ES_J'_short _ _ _ _ _ _ _ hB0, ES_zero]
    have h1 := occ_le A [] hA; have h2 := occ_le B [] hB
    simp only [List.length_nil, Nat.le_zero] at h1 h2
    have e : J A B i j [] = if i = 0 ∧ j = 0 then 1 else 0 := by
      unfold J; rw [h1, h2]
      exact if_congr (by constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> simp_all) rfl rfl
    rw [e]
    by_cases hk : i = 0 ∧ j = 0
    · simp [hk]
    · simp [hk]
  · rw [coeff_succ_X_mul, hf]
    have h1 : ES p (n + 1) (J A B i j) = ES p n (J A B i j) + ES p (n + 1) (Dj A B i j) := by
      have : ES p n (J A B i j) = ES p (n + 1) (fun r => J A B i j (r.take n)) := by
        rw [ES_append]
        refine ES_congr p n fun s hs => ?_
        have h2 : ES p 1 (fun t => J A B i j ((s ++ t).take n)) = ES p 1 (fun t => J A B i j s * 1) :=
          ES_congr p 1 fun t _ => by rw [List.take_left' hs, mul_one]
        rw [h2, ES_mul_left]
        have h3 : ES p 1 (fun _ => (1 : ℝ)) = 1 := by
          have e : ES p 1 (fun _ => (1 : ℝ)) = ∑ x, p x := by
            rw [ES]; exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ fun s => by simp
          rw [e, hp]
        rw [h3, mul_one]
      rw [this, ← ES_add_fun]
      refine ES_congr p _ fun r hr => ?_
      have hr' : r ≠ [] := by rintro rfl; simp at hr
      obtain ⟨s, c, rfl⟩ : ∃ s c, r = s ++ [c] :=
        ⟨r.dropLast, r.getLast hr', (List.dropLast_append_getLast hr').symm⟩
      have hs : s.length = n := by simpa using hr
      rw [J_concat hne hl, List.take_left' hs]
    rw [h1, ES_Dj]
    have : coeff (n + 1) (if i = 0 ∧ j = 0 then (1 : PowerSeries ℝ) else 0) = 0 := by
      split_ifs <;> simp [coeff_one]
    rw [this]; ring

/-- Strings of length `n` followed by the first `m` letters of `W`, the result ending in `V`. -/
theorem ES_overlapJ (p : α → ℝ) (A B V W : List α) (hV : V.length = W.length) (i j : ℤ) (n m : ℕ)
    (hm : m ≤ W.length) (hm0 : 0 < m) :
    wordProb p W * ES p n (fun s => J' A B V i j (s ++ W.take m))
      = ovc p V W (W.length - m) * ES p (n + m) (J' A B V i j) := by
  have hlen : (W.take m).length = m := by simp [hm]
  have hsplit : wordProb p W = wordProb p (W.take m) * wordProb p (W.drop m) := by
    rw [wordProb, wordProb, wordProb, ← List.prod_append, ← List.map_append, List.take_append_drop]
  have h1 := ES_suffix p n (W.take m) (J' A B V i j)
  rw [hlen] at h1
  rw [hsplit, mul_right_comm, ← h1, mul_comm]
  have hsub : W.length - (W.length - m) = m := by omega
  rw [ovc, hsub]
  by_cases h : V.drop (W.length - m) = W.take m
  · rw [if_pos ⟨by omega, h⟩]
    congr 1
    refine ES_congr p _ fun r _ => ?_
    by_cases hr : V <:+ r
    · rw [if_pos (h ▸ (List.drop_suffix _ _).trans hr)]
    · rw [J', if_neg hr]; simp
  · rw [if_neg (fun h' => h h'.2), zero_mul]
    have : ES p (n + m) (fun r => if W.take m <:+ r then J' A B V i j r else 0)
        = ES p (n + m) (fun _ => 0 * 0) := by
      refine ES_congr p _ fun r _ => ?_
      by_cases hr : V <:+ r
      · rw [if_neg, mul_zero]
        intro h2; apply h
        have h3 : V.drop (W.length - m) <:+ r := (List.drop_suffix _ _).trans hr
        refine (List.suffix_of_suffix_length_le h3 h2 ?_).eq_of_length ?_ <;> simp <;> omega
      · rw [J', if_neg hr]; simp
    rw [this, ES_mul_left]; simp

theorem J_append {A B : List α} (hne : A ≠ B) (hl : A.length = B.length) (i j : ℤ) (s W : List α) (m : ℕ)
    (hm : m ≤ W.length) :
    J A B i j (s ++ W.take m) = J A B i j s + ∑ t ∈ range m, Dj A B i j (s ++ W.take (t + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc, ← ih (by omega)]
    have : W.take (m + 1) = W.take m ++ [W[m]] := (List.take_concat_get' W m (by omega)).symm
    rw [this, ← List.append_assoc, J_concat hne hl]

/-- A2 for the pair of counts: append a whole word `W ∈ {A, B}`. No hypothesis on `p`. -/
theorem jointA2 (p : α → ℝ) (A B W : List α) (hne : A ≠ B) (hl : A.length = B.length)
    (hW : W = A ∨ W = B) (i j : ℤ) :
    Sser p W * jPsi p A B i j = jEnd p A B W i j
      + (jEnd p A B A (i + 1) j - jEnd p A B A i j) * ((if A = W then 1 else 0) + ov p A W)
      + (jEnd p A B B i (j + 1) - jEnd p A B B i j) * ((if B = W then 1 else 0) + ov p B W) := by
  obtain ⟨hA, hB⟩ := ne_nil hne hl
  have hlA : A.length = W.length := by rcases hW with rfl | rfl <;> simp [hl]
  have hlB : B.length = W.length := by rcases hW with rfl | rfl <;> simp [hl]
  have hW0 : W ≠ [] := by rcases hW with rfl | rfl <;> assumption
  have hx : ∀ V i j m, coeff m (jEnd p A B V i j) = ES p m (J' A B V i j) := fun V i j m => coeff_mk ..
  have hf : ∀ i j m, coeff m (jPsi p A B i j) = ES p m (J A B i j) := fun i j m => coeff_mk ..
  ext m
  rw [Sser, mul_assoc, coeff_C_mul, coeff_X_pow_mul', map_add, map_add, hx]
  by_cases hm : W.length ≤ m
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [if_pos hm, Nat.add_sub_cancel, hf, conv_long p A W _ _ (coeff_ovc p A W hlA hW0),
      conv_long p B W _ _ (coeff_ovc p B W hlB hW0)]
    have h1 : wordProb p W * ES p n (fun s => J A B i j (s ++ W)) = ES p (n + W.length) (J' A B W i j) :=
      (ES_suffix p n W (J A B i j)).symm
    have h2 : ES p n (fun s => J A B i j (s ++ W)) = ES p n (J A B i j)
        + ∑ t ∈ range W.length, ES p n (fun s => Dj A B i j (s ++ W.take (t + 1))) := by
      rw [← ES_sum, ← ES_add_fun]
      refine ES_congr p n fun s _ => ?_
      have := J_append hne hl i j s W W.length le_rfl
      rwa [List.take_length] at this
    have h3 : ∀ t ∈ range W.length, wordProb p W * ES p n (fun s => Dj A B i j (s ++ W.take (t + 1)))
        = - (ovc p A W (W.length - (t + 1)) * coeff (n + (t + 1)) (jEnd p A B A (i + 1) j - jEnd p A B A i j))
          - ovc p B W (W.length - (t + 1)) * coeff (n + (t + 1)) (jEnd p A B B i (j + 1) - jEnd p A B B i j) := by
      intro t ht
      have ht := mem_range.1 ht
      have e := fun V hV i j => ES_overlapJ p A B V W hV i j n (t + 1) (by omega) (by omega)
      unfold Dj
      rw [ES_add_fun, ES_sub_fun, ES_sub_fun, mul_add, mul_sub, mul_sub, e A hlA, e A hlA, e B hlB, e B hlB,
        map_sub, map_sub, hx, hx, hx, hx]
      ring
    rw [← h1, h2, mul_add, mul_sum, sum_congr rfl h3, sum_sub_distrib, sum_neg_distrib]
    ring
  · have hm := not_le.1 hm
    rw [if_neg (not_le.2 hm), mul_zero, ES_J'_short _ _ _ _ _ _ _ hm, conv_short _ _ m W.length hm,
      conv_short _ _ m W.length hm]
    · ring
    · intro t ht
      rw [map_sub, hx, hx, ES_J'_short _ _ _ _ _ _ _ (hlB ▸ ht), ES_J'_short _ _ _ _ _ _ _ (hlB ▸ ht), sub_zero]
    · intro t ht
      rw [map_sub, hx, hx, ES_J'_short _ _ _ _ _ _ _ (hlA ▸ ht), ES_J'_short _ _ _ _ _ _ _ (hlA ▸ ht), sub_zero]

/-- The exchangeability theorem without positivity: only `∑ p = 1` is used. -/
theorem exchangeable_of_sum (p : α → ℝ) (hp : ∑ x, p x = 1) (A B : List α) (hl : A.length = B.length)
    (hw : wordProb p A = wordProb p B)
    (h : ∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j) (n i j : ℕ) :
    jointProb p A B n i j = jointProb p A B n j i := by
  by_cases hne : A = B
  · subst hne
    unfold jointProb
    refine sum_congr ?_ fun _ _ => rfl
    ext s; simp only [mem_filter, mem_univ, true_and]; exact and_comm
  have hne : A ≠ B := hne
  obtain ⟨nA, nB⟩ := ne_nil hne hl
  have hab : ov p A A = ov p B B := (self_ne hl).1 h
  have hS : Sser p B = Sser p A := by rw [Sser, Sser, hw, hl]
  rw [jointProb_eq, jointProb_eq]
  refine congrArg (coeff n) (joint_symm (ov p A A) (ov p A B) (ov p B A) (Sser p A) (ov_zero ..) (ov_zero ..)
    (Sser_zero p A nA) (jPsi p A B) (jEnd p A B A) (jEnd p A B B)
    (jointA1 p hp A B hne hl) (fun i j => ?_) (fun i j => ?_) i j)
  · have := jointA2 p A B A hne hl (Or.inl rfl) i j
    simpa [hne.symm] using this
  · have := jointA2 p A B B hne hl (Or.inr rfl) i j
    rw [hS, ← hab] at this; simpa [hne, add_assoc] using this

theorem lawExchangeable : LawExchangeable := fun α _ _ p hp A B hl hw h n i j =>
  exchangeable_of_sum p hp.sum_eq_one A B hl hw h n i j


end Litt
