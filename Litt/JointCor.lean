import Litt.Final
import Litt.Bridge

/-!
# Two consequences of the exchangeability theorem

* `uniform_joint`: for uniform letters on any finite alphabet, equal autocorrelations make the joint
  counts symmetric. For two letters this is Theorem 1 of Basdevant, Hénard, Maurel-Segala and Singh.
* `exchangeable_converse`: for a positive letter law, a symmetric joint law at every length forces
  equal weighted self-overlaps.
-/

open Finset
namespace Litt

theorem jointProb_unif {α : Type} [Fintype α] [DecidableEq α] (A B : List α) (n i j : ℕ) :
    jointProb (unif α) A B n i j
      = (univ.filter fun s : Fin n → α => occ A (List.ofFn s) = i ∧ occ B (List.ofFn s) = j).card
        * (Fintype.card α : ℝ)⁻¹ ^ n := by
  simp [jointProb, unif]

/-- Uniform letters: equal autocorrelations give a symmetric joint law of the two counts. -/
theorem uniform_joint (α : Type) [Fintype α] [DecidableEq α] : LittCheck.FairJoint α := by
  intro A B hl hc n i j
  rcases Nat.lt_or_ge (Fintype.card α) 2 with hq | hq
  · have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hAB : A = B := List.ext_get hl fun _ _ _ => Subsingleton.elim _ _
    subst hAB
    congr 1; ext s; simp [and_comm]
  have hq0 : 0 < Fintype.card α := by omega
  have hbor : borders A = borders B := by
    have h1 := (LittCheck.order_colex A B hq).not.1 (by omega)
    have h2 := (LittCheck.order_colex B A hq).not.1 (by omega)
    exact toColex_inj.1 (le_antisymm (not_lt.1 h1) (not_lt.1 h2))
  have := law_exchangeable α _ (unif_law hq0) A B hl (by rw [wordProb_unif, wordProb_unif, hl])
    (fun j h1 h2 => (self_unif_iff hq0 hl j h1 h2).2 (by rw [hbor])) n i j
  rw [jointProb_unif, jointProb_unif] at this
  have hqR : (0 : ℝ) < Fintype.card α := by exact_mod_cast hq0
  exact_mod_cast mul_right_cancel₀ (by positivity) this

theorem winProb_eq_sum {α : Type} [Fintype α] [DecidableEq α] (p : α → ℝ) (A B : List α) (n : ℕ) :
    winProb p A B n = ∑ q ∈ ((range (n+2)) ×ˢ (range (n+2))).filter (fun q => q.2 < q.1),
      jointProb p A B n q.1 q.2 := by
  have hb : ∀ (w : List α) (s : Fin n → α), occ w (List.ofFn s) < n + 2 := fun w s => by
    have : occ w (List.ofFn s) ≤ _ := List.countP_le_length
    simp at this; omega
  unfold winProb jointProb
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun s => (occ A (List.ofFn s), occ B (List.ofFn s)))
    (t := ((range (n+2)) ×ˢ (range (n+2))).filter (fun q => q.2 < q.1))]
  · refine sum_congr rfl ?_
    rintro ⟨i, j⟩ hq
    simp only [mem_filter] at hq
    refine sum_congr ?_ fun _ _ => rfl
    ext s
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; exact hq.2, h1, h2⟩
  · intro s hs
    simp only [mem_filter, mem_univ, true_and] at hs
    simp [hb, hs]

/-- Converse: for a positive law, a symmetric joint law at every length forces equal weighted self-overlaps. -/
theorem exchangeable_converse (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (h : ∀ n i j, jointProb p A B n i j = jointProb p A B n j i) :
    ∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j := by
  have hwin : ∀ n, winProb p A B n = winProb p B A n := by
    intro n
    rw [winProb_eq_sum, winProb_eq_sum]
    refine sum_congr rfl ?_
    rintro ⟨i, j⟩ _
    rw [h n i j]
    unfold jointProb
    refine sum_congr ?_ fun _ _ => rfl
    ext s; simp [and_comm]
  by_contra hcon
  have hex : ∃ s, 1 ≤ s ∧ s < A.length ∧ selfOverlap p A s ≠ selfOverlap p B s := by
    push_neg at hcon; exact hcon
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  have hmin : ∀ j, 1 ≤ j → j < Nat.find hex → selfOverlap p A j = selfOverlap p B j := by
    intro j hj1 hj2
    by_contra hne
    exact Nat.find_min hex hj2 ⟨hj1, lt_trans hj2 h2, hne⟩
  have key := (law_first_difference α p hp A B hl hw _ h1 h2 hmin h3).2
  rw [hwin, sub_self] at key
  rcases mul_eq_zero.1 key.symm with h0 | h0
  · exact (wordProb_pos hp A).ne' h0
  · exact h3 (sub_eq_zero.1 h0)

#print axioms uniform_joint
#print axioms exchangeable_converse

end Litt
