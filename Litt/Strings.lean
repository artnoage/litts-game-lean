module

public import Litt.Assembly

@[expose] public section

/-! Weighted sums over strings, splitting at a position, and occurrences when one letter is added. -/

open Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace Litt
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Weighted sum of `f` over all strings of length `n`. -/
noncomputable def ES (p : α → ℝ) (n : ℕ) (f : List α → ℝ) : ℝ :=
  ∑ s : Fin n → α, (∏ i, p (s i)) * f (List.ofFn s)

theorem ES_congr (p : α → ℝ) (n : ℕ) {f g : List α → ℝ} (h : ∀ s, s.length = n → f s = g s) :
    ES p n f = ES p n g :=
  sum_congr rfl fun s _ => by rw [h _ (by simp)]

theorem ES_add_fun (p : α → ℝ) (n : ℕ) (f g : List α → ℝ) :
    ES p n (fun s => f s + g s) = ES p n f + ES p n g := by
  simp only [ES, mul_add, sum_add_distrib]

theorem ES_sub_fun (p : α → ℝ) (n : ℕ) (f g : List α → ℝ) :
    ES p n (fun s => f s - g s) = ES p n f - ES p n g := by
  simp only [ES, mul_sub, sum_sub_distrib]

theorem ES_mul_left (p : α → ℝ) (n : ℕ) (c : ℝ) (f : List α → ℝ) :
    ES p n (fun s => c * f s) = c * ES p n f := by
  simp only [ES, mul_sum]; exact sum_congr rfl fun s _ => by ring

theorem ES_sum {ι : Type} (p : α → ℝ) (n : ℕ) (t : Finset ι) (f : ι → List α → ℝ) :
    ES p n (fun s => ∑ i ∈ t, f i s) = ∑ i ∈ t, ES p n (f i) := by
  simp only [ES, mul_sum]; exact sum_comm

theorem ES_nonneg {p : α → ℝ} (hp : ∀ x, 0 ≤ p x) (n : ℕ) {f : List α → ℝ} (hf : ∀ s, 0 ≤ f s) :
    0 ≤ ES p n f :=
  sum_nonneg fun s _ => mul_nonneg (prod_nonneg fun i _ => hp _) (hf _)

theorem ES_zero (p : α → ℝ) (f : List α → ℝ) : ES p 0 f = f [] := by
  simp [ES]

/-- Splitting a string at position `n`. -/
theorem ES_append (p : α → ℝ) (n m : ℕ) (f : List α → ℝ) :
    ES p (n + m) f = ES p n fun s => ES p m fun t => f (s ++ t) := by
  simp only [ES, mul_sum]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (Fin.appendEquiv n m) _ _ fun x => ?_).symm
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    List.ofFn_fin_append]
  ring

theorem wordProb_ofFn (p : α → ℝ) {n : ℕ} (s : Fin n → α) : wordProb p (List.ofFn s) = ∏ i, p (s i) := by
  simp [wordProb, List.map_ofFn, List.prod_ofFn]

/-- Only the string `w` contributes. -/
theorem ES_single (p : α → ℝ) (w : List α) (f : List α → ℝ) :
    ES p w.length (fun t => if t = w then f t else 0) = wordProb p w * f w := by
  rw [ES, sum_eq_single w.get]
  · rw [List.ofFn_get, if_pos rfl, ← wordProb_ofFn, List.ofFn_get]
  · intro s _ hs
    rw [if_neg, mul_zero]
    intro h; apply hs
    apply List.ofFn_injective; rw [h, List.ofFn_get]
  · simp

/-- Strings that end in `w`: remove the suffix. -/
theorem ES_suffix (p : α → ℝ) (n : ℕ) (w : List α) (f : List α → ℝ) :
    ES p (n + w.length) (fun r => if w <:+ r then f r else 0) = wordProb p w * ES p n fun s => f (s ++ w) := by
  rw [ES_append, ← ES_mul_left]
  refine ES_congr p n fun s _ => ?_
  rw [← ES_single p w (fun t => f (s ++ t))]
  refine ES_congr p _ fun t ht => ?_
  have : w <:+ s ++ t ↔ t = w := by
    constructor
    · intro h
      exact ((List.suffix_of_suffix_length_le h (List.suffix_append s t) ht.ge).eq_of_length ht.symm).symm
    · rintro rfl; exact List.suffix_append _ _
  simp only [this]

theorem occ_cons (w : List α) (a : α) (s : List α) :
    occ w (a :: s) = occ w s + if w <+: a :: s then 1 else 0 := by
  simp [occ, List.tails_cons, List.countP_cons, List.isPrefixOf_iff_prefix]

/-- Adding a letter at the end creates one occurrence if the new string ends in `w`, otherwise none. -/
theorem occ_concat (w s : List α) (x : α) :
    occ w (s ++ [x]) = occ w s + if w <:+ s ++ [x] then 1 else 0 := by
  induction s with
  | nil =>
    rw [List.nil_append, occ_cons]
    congr 1
    refine if_congr ?_ rfl rfl
    constructor
    · rintro ⟨t, h⟩
      rcases w with _ | ⟨b, w⟩
      · exact List.nil_suffix
      · simp at h; obtain ⟨rfl, rfl, -⟩ := h; exact List.suffix_rfl
    · rintro ⟨t, h⟩
      rcases List.append_eq_singleton_iff.1 h with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact List.prefix_rfl
      · exact List.nil_prefix
  | cons a s ih =>
    rw [List.cons_append, occ_cons, occ_cons, ih]
    have h1 : w <+: a :: (s ++ [x]) ↔ w = a :: (s ++ [x]) ∨ w <+: a :: s := by
      rw [← List.cons_append, List.prefix_concat_iff]
    have h2 : w <:+ a :: (s ++ [x]) ↔ w = a :: (s ++ [x]) ∨ w <:+ s ++ [x] := List.suffix_cons_iff
    by_cases h : w = a :: (s ++ [x])
    · have h3 : ¬ w <+: a :: s := fun h' => by have := h'.length_le; simp [h] at this
      have h4 : ¬ w <:+ s ++ [x] := fun h' => by have := h'.length_le; simp [h] at this
      rw [if_neg h4, if_neg h3, if_pos (h1.2 (Or.inl h)), if_pos (h2.2 (Or.inl h))]
    · simp only [h1, h2, h, false_or]; omega

end Litt
