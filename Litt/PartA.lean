module

public import Litt.Strings
public import Litt.Algebra

@[expose] public section

/-! Part A: the score recurrence, from adding one letter (A1) and from adding a whole word (A2). -/

open Finset PowerSeries
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Litt
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Score of a string. -/
def sc (A B s : List α) : ℤ := (occ B s : ℤ) - occ A s

/-- Indicator of score `k`. -/
noncomputable def I (A B : List α) (k : ℤ) (s : List α) : ℝ := if sc A B s = k then 1 else 0

/-- Indicator of score `k` among strings that end in `W`. -/
noncomputable def I' (A B W : List α) (k : ℤ) (s : List α) : ℝ := if W <:+ s then I A B k s else 0

/-- Change of the indicator when the last letter is added. -/
noncomputable def Dl (A B : List α) (k : ℤ) (s : List α) : ℝ :=
  (I' A B A k s - I' A B A (k - 1) s) + (I' A B B k s - I' A B B (k + 1) s)

theorem coeff_Psi (p : α → ℝ) (A B : List α) (k : ℤ) (n : ℕ) :
    coeff n (Psi p A B k) = ES p n (I A B k) := by
  rw [Psi, coeff_mk, scoreProb, ES, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  have e : I A B k (List.ofFn s)
      = if (occ B (List.ofFn s) : ℤ) - occ A (List.ofFn s) = k then 1 else 0 := if_congr Iff.rfl rfl rfl
  rw [e]; split_ifs <;> simp

theorem coeff_endPsi (p : α → ℝ) (A B W : List α) (k : ℤ) (n : ℕ) :
    coeff n (endPsi p A B W k) = ES p n (I' A B W k) := by
  rw [endPsi, coeff_mk, ES, sum_filter]
  refine sum_congr rfl fun s _ => ?_
  by_cases h1 : W <:+ List.ofFn s <;> by_cases h2 : sc A B (List.ofFn s) = k <;>
    simp_all [I, I', sc]

theorem not_both {A B : List α} (hne : A ≠ B) (hl : A.length = B.length) (s : List α) :
    ¬ (A <:+ s ∧ B <:+ s) := fun ⟨h1, h2⟩ =>
  hne ((List.suffix_of_suffix_length_le h1 h2 hl.le).eq_of_length hl)

theorem I_concat {A B : List α} (hne : A ≠ B) (hl : A.length = B.length) (k : ℤ) (s : List α) (x : α) :
    I A B k (s ++ [x]) = I A B k s + Dl A B k (s ++ [x]) := by
  have hs : sc A B (s ++ [x]) = sc A B s + (if B <:+ s ++ [x] then 1 else 0)
      - (if A <:+ s ++ [x] then 1 else 0) := by
    simp only [sc, occ_concat]; push_cast; ring
  have hnb := not_both hne hl (s ++ [x])
  unfold Dl I' I
  by_cases hA : A <:+ s ++ [x]
  · have hB : ¬ B <:+ s ++ [x] := fun h => hnb ⟨hA, h⟩
    simp only [hA, hB, if_true, if_false] at hs ⊢
    have e1 : (sc A B (s ++ [x]) = k - 1) ↔ sc A B s = k := by omega
    simp only [e1]; ring
  · by_cases hB : B <:+ s ++ [x]
    · simp only [hA, hB, if_true, if_false] at hs ⊢
      have e1 : (sc A B (s ++ [x]) = k + 1) ↔ sc A B s = k := by omega
      simp only [e1]; ring
    · simp only [hA, hB, if_false] at hs ⊢
      have e1 : (sc A B (s ++ [x]) = k) ↔ sc A B s = k := by omega
      simp only [e1]; ring

theorem ES_I'_short (p : α → ℝ) (A B W : List α) (k : ℤ) (n : ℕ) (h : n < W.length) :
    ES p n (I' A B W k) = 0 := by
  rw [ES]; refine sum_eq_zero fun s _ => ?_
  rw [I', if_neg, mul_zero]
  intro h'; have := h'.length_le; simp at this; omega

theorem ES_Dl (p : α → ℝ) (A B : List α) (k : ℤ) (n : ℕ) :
    ES p n (Dl A B k) = (ES p n (I' A B A k) - ES p n (I' A B A (k - 1)))
      + (ES p n (I' A B B k) - ES p n (I' A B B (k + 1))) := by
  unfold Dl; rw [ES_add_fun, ES_sub_fun, ES_sub_fun]

theorem partA1 : PartA1 := by
  intro α _ _ p hp A B hne hl k x y
  obtain ⟨hA, hB⟩ := ne_nil hne hl
  have hA0 := List.length_pos_iff.2 hA
  have hB0 := List.length_pos_iff.2 hB
  ext n
  have hL : ∀ f : PowerSeries ℝ, coeff n (Lser * f) = coeff n f - coeff n (X * f) := fun f => by
    rw [Lser, sub_mul, one_mul, map_sub]
  have hx : ∀ j m, coeff m (x j) = ES p m (I' A B A j) := fun j m => coeff_endPsi ..
  have hy : ∀ j m, coeff m (y j) = ES p m (I' A B B j) := fun j m => coeff_endPsi ..
  rw [hL]
  simp only [map_sub, hx, hy, coeff_Psi]
  rcases n with _ | n
  · rw [ES_I'_short _ _ _ _ _ _ hA0, ES_I'_short _ _ _ _ _ _ hA0, ES_I'_short _ _ _ _ _ _ hB0,
      ES_I'_short _ _ _ _ _ _ hB0, ES_zero]
    have : sc A B [] = 0 := by
      have h1 := occ_le A [] hA; have h2 := occ_le B [] hB
      simp only [List.length_nil, Nat.le_zero] at h1 h2; simp [sc, h1, h2]
    by_cases hk : k = 0
    · subst hk; simp [I, this]
    · simp [I, this, hk, Ne.symm hk]
  · rw [coeff_succ_X_mul, coeff_Psi]
    have h1 : ES p (n + 1) (I A B k) = ES p n (I A B k) + ES p (n + 1) (Dl A B k) := by
      have : ES p n (I A B k) = ES p (n + 1) (fun r => I A B k (r.take n)) := by
        rw [ES_append]
        refine ES_congr p n fun s hs => ?_
        have h2 : ES p 1 (fun t => I A B k ((s ++ t).take n)) = ES p 1 (fun t => I A B k s * 1) :=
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
      obtain ⟨s, c, rfl⟩ : ∃ s c, r = s ++ [c] := ⟨r.dropLast, r.getLast hr', (List.dropLast_append_getLast hr').symm⟩
      have hs : s.length = n := by simpa using hr
      rw [I_concat hne hl, List.take_left' hs]
    rw [h1, ES_Dl]
    have : coeff (n + 1) (if k = 0 then (1 : PowerSeries ℝ) else 0) = 0 := by
      split_ifs <;> simp [coeff_one]
    rw [this]; ring

/-- The overlap coefficient including shift `0`. -/
noncomputable def ovc (p : α → ℝ) (V W : List α) (j : ℕ) : ℝ :=
  if j < W.length ∧ V.drop j = W.take (W.length - j) then wordProb p (W.drop (W.length - j)) else 0

theorem coeff_ovc (p : α → ℝ) (V W : List α) (hV : V.length = W.length) (hW : W ≠ []) (j : ℕ) :
    coeff j ((if V = W then (1 : PowerSeries ℝ) else 0) + ov p V W) = ovc p V W j := by
  have h0 := List.length_pos_iff.2 hW
  rw [map_add, ov, coeff_mk, ovc]
  rcases j with _ | j
  · have e : (V.drop 0 = W.take (W.length - 0)) ↔ V = W := by simp
    by_cases h : V = W
    · simp [h, h0, wordProb]
    · simp [h, h0]
  · have e : coeff (j + 1) (if V = W then (1 : PowerSeries ℝ) else 0) = 0 := by
      split_ifs <;> simp [coeff_one]
    rw [e, zero_add]; simp

/-- Strings of length `n` followed by the first `i` letters of `W`, the result ending in `V`. -/
theorem ES_overlap (p : α → ℝ) (A B V W : List α) (hV : V.length = W.length) (k : ℤ) (n i : ℕ)
    (hi : i ≤ W.length) (hi0 : 0 < i) :
    wordProb p W * ES p n (fun s => I' A B V k (s ++ W.take i))
      = ovc p V W (W.length - i) * ES p (n + i) (I' A B V k) := by
  have hlen : (W.take i).length = i := by simp [hi]
  have hsplit : wordProb p W = wordProb p (W.take i) * wordProb p (W.drop i) := by
    rw [wordProb, wordProb, wordProb, ← List.prod_append, ← List.map_append, List.take_append_drop]
  have h1 := ES_suffix p n (W.take i) (I' A B V k)
  rw [hlen] at h1
  rw [hsplit, mul_right_comm, ← h1, mul_comm]
  have hsub : W.length - (W.length - i) = i := by omega
  rw [ovc, hsub]
  by_cases h : V.drop (W.length - i) = W.take i
  · rw [if_pos ⟨by omega, h⟩]
    congr 1
    refine ES_congr p _ fun r _ => ?_
    by_cases hr : V <:+ r
    · rw [if_pos (h ▸ (List.drop_suffix _ _).trans hr)]
    · rw [I', if_neg hr]; simp
  · rw [if_neg (fun h' => h h'.2), zero_mul]
    have : ES p (n + i) (fun r => if W.take i <:+ r then I' A B V k r else 0) = ES p (n + i) (fun _ => 0 * 0) := by
      refine ES_congr p _ fun r _ => ?_
      by_cases hr : V <:+ r
      · rw [if_neg, mul_zero]
        intro h2; apply h
        have h3 : V.drop (W.length - i) <:+ r := (List.drop_suffix _ _).trans hr
        refine (List.suffix_of_suffix_length_le h3 h2 ?_).eq_of_length ?_ <;> simp <;> omega
      · rw [I', if_neg hr]; simp
    rw [this, ES_mul_left]; simp

theorem I_append {A B : List α} (hne : A ≠ B) (hl : A.length = B.length) (k : ℤ) (s W : List α) (i : ℕ)
    (hi : i ≤ W.length) :
    I A B k (s ++ W.take i) = I A B k s + ∑ j ∈ range i, Dl A B k (s ++ W.take (j + 1)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, ← add_assoc, ← ih (by omega)]
    have : W.take (i + 1) = W.take i ++ [W[i]] := (List.take_concat_get' W i (by omega)).symm
    rw [this, ← List.append_assoc, I_concat hne hl]


/-- Coefficients of a product with the overlap series, at `n + ℓ`. -/
theorem conv_long (p : α → ℝ) (V W : List α) (f g : PowerSeries ℝ) (hg : ∀ j, coeff j g = ovc p V W j)
    (n : ℕ) : coeff (n + W.length) (f * g)
      = ∑ i ∈ range W.length, ovc p V W (W.length - (i + 1)) * coeff (n + (i + 1)) f := by
  rw [mul_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have h1 : ∑ j ∈ range (n + W.length).succ, coeff j g * coeff (n + W.length - j) f
      = ∑ j ∈ range W.length, ovc p V W j * coeff (n + W.length - j) f := by
    simp only [hg]
    refine (sum_subset (fun j hj => ?_) fun j _ hj => ?_).symm
    · simp only [mem_range] at hj ⊢; omega
    · rw [ovc, if_neg, zero_mul]; rintro ⟨h, -⟩; exact hj (mem_range.2 h)
  rw [h1, ← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [show W.length - 1 - i = W.length - (i + 1) by omega,
    show n + W.length - (W.length - (i + 1)) = n + (i + 1) by omega]

theorem conv_short (f g : PowerSeries ℝ) (m l : ℕ) (hm : m < l) (hf : ∀ j < l, coeff j f = 0) :
    coeff m (f * g) = 0 := by
  rw [coeff_mul]; refine sum_eq_zero fun q hq => ?_
  rw [hf _ (by have := mem_antidiagonal.1 hq; omega), zero_mul]

theorem partA2 : PartA2 := by
  intro α _ _ p A B W hne hl hW k x y
  obtain ⟨hA, hB⟩ := ne_nil hne hl
  have hlA : A.length = W.length := by rcases hW with rfl | rfl <;> simp [hl]
  have hlB : B.length = W.length := by rcases hW with rfl | rfl <;> simp [hl]
  have hW0 : W ≠ [] := by rcases hW with rfl | rfl <;> assumption
  have hx : ∀ j m, coeff m (x j) = ES p m (I' A B A j) := fun j m => coeff_endPsi ..
  have hy : ∀ j m, coeff m (y j) = ES p m (I' A B B j) := fun j m => coeff_endPsi ..
  ext m
  rw [Sser, mul_assoc, coeff_C_mul, coeff_X_pow_mul', map_add, map_add, coeff_endPsi]
  by_cases hm : W.length ≤ m
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [if_pos hm, Nat.add_sub_cancel, coeff_Psi, conv_long p A W _ _ (coeff_ovc p A W hlA hW0),
      conv_long p B W _ _ (coeff_ovc p B W hlB hW0)]
    have h1 : wordProb p W * ES p n (fun s => I A B k (s ++ W)) = ES p (n + W.length) (I' A B W k) :=
      (ES_suffix p n W (I A B k)).symm
    have h2 : ES p n (fun s => I A B k (s ++ W)) = ES p n (I A B k)
        + ∑ i ∈ range W.length, ES p n (fun s => Dl A B k (s ++ W.take (i + 1))) := by
      rw [← ES_sum, ← ES_add_fun]
      refine ES_congr p n fun s _ => ?_
      have := I_append hne hl k s W W.length le_rfl
      rwa [List.take_length] at this
    have h3 : ∀ i ∈ range W.length, wordProb p W * ES p n (fun s => Dl A B k (s ++ W.take (i + 1)))
        = - (ovc p A W (W.length - (i + 1)) * coeff (n + (i + 1)) (x (k - 1) - x k))
          - ovc p B W (W.length - (i + 1)) * coeff (n + (i + 1)) (y (k + 1) - y k) := by
      intro i hi
      have hi := mem_range.1 hi
      have e := fun V hV j => ES_overlap p A B V W hV j n (i + 1) (by omega) (by omega)
      unfold Dl
      rw [ES_add_fun, ES_sub_fun, ES_sub_fun, mul_add, mul_sub, mul_sub, e A hlA, e A hlA, e B hlB, e B hlB,
        map_sub, map_sub, hx, hx, hy, hy]
      ring
    rw [← h1, h2, mul_add, mul_sum, sum_congr rfl h3, sum_sub_distrib, sum_neg_distrib]
    ring
  · have hm := not_le.1 hm
    rw [if_neg (not_le.2 hm), mul_zero, ES_I'_short _ _ _ _ _ _ hm, conv_short _ _ m W.length hm,
      conv_short _ _ m W.length hm]
    · ring
    · intro j hj; rw [map_sub, hy, hy, ES_I'_short _ _ _ _ _ _ (hlB ▸ hj), ES_I'_short _ _ _ _ _ _ (hlB ▸ hj), sub_zero]
    · intro j hj; rw [map_sub, hx, hx, ES_I'_short _ _ _ _ _ _ (hlA ▸ hj), ES_I'_short _ _ _ _ _ _ (hlA ▸ hj), sub_zero]

theorem partA : PartA := partA_of partA1 partA2


end Litt
