module

public import Litt.Unified.Circle

@[expose] public section

/-!
# A smaller alphabet gives a lower bound for all circle coefficients

If each target uses a letter outside a given subalphabet, every closed walk
on that subalphabet survives. The change in its probability is just a power
of the ratio of the two alphabet sizes.
-/

open PowerSeries Finset
namespace Litt.Unified
open FirstHit
noncomputable section

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {l : ℕ}

omit [DecidableEq α] [DecidableEq β] in
private theorem sub_sum (e : β ↪ α) (f : α → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ ↦ hf j)

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private theorem no_suffix (e : β ↪ α) {W : List α} (hw : ∃ x ∈ W, x ∉ Set.range e)
    (s : List β) : ¬ W <:+ s.map e := by
  obtain ⟨x, hx, hn⟩ := hw
  intro h
  obtain ⟨i, _, he⟩ := List.mem_map.mp (h.subset hx)
  exact hn ⟨i, he⟩

private theorem compare_visits (e : β ↪ α)
    (hq : 0 < Fintype.card α) (hb : 0 < Fintype.card β)
    {A B : List α} (hne : A ≠ B) (hl : A.length = B.length)
    (ha : ∃ x ∈ A, x ∉ Set.range e) (hc : ∃ x ∈ B, x ∉ Set.range e)
    (W s : List β) (hw : W.length = A.length) (n : ℕ) :
    ((Fintype.card β : ℝ) * (Fintype.card α : ℝ)⁻¹) ^ n *
        coeff n (allHits (unif β) W s) ≤
      coeff n (avoiding (unif α) A B (W.map e) (s.map e)) := by
  have hp := unif_law hq
  have hp' := unif_law hb
  have hw' : (W.map e).length = A.length := by simpa using hw
  induction n generalizing s with
  | zero =>
    rw [avoiding_miss hp (not_or.mpr ⟨no_suffix e ha s, no_suffix e hc s⟩),
      allHits_step _ hp', map_add, map_add]
    simp only [step, coeff_zero_X_mul, add_zero, pow_zero, one_mul]
    by_cases h : W <:+ s
    · rw [ite_eq_left h, ite_eq_left (h.map e)]
    · rw [ite_eq_right h]
      split <;> simp
  | succ n ih =>
    rw [avoiding_miss hp (not_or.mpr ⟨no_suffix e ha s, no_suffix e hc s⟩),
      allHits_step _ hp', map_add, map_add, step_coeff, step_coeff]
    have z (P : Prop) [Decidable P] :
        coeff (n + 1) (if P then (1 : PowerSeries ℝ) else 0) = 0 := by split <;> simp
    rw [z, z, zero_add, zero_add, mul_sum]
    refine le_trans ?_ (sub_sum e (fun x ↦ unif α x * coeff n
      (avoiding (unif α) A B (W.map e) (s.map e ++ [x])))
      (fun x ↦ mul_nonneg (hp.pos _).le (avoiding_nn hp hne hl hw' _ _)))
    apply sum_le_sum
    intro x _
    have hb' : (Fintype.card β : ℝ) ≠ 0 := by positivity
    have h := mul_le_mul_of_nonneg_left (ih (s ++ [x])) (hp.pos (e x)).le
    rw [List.map_append, List.map_singleton] at h
    refine le_trans (le_of_eq ?_) h
    unfold unif at *
    rw [pow_succ]
    field_simp

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] in
private def mapWindows (e : β ↪ α) (l : ℕ) : Window β l ↪ Window α l where
  toFun w := ⟨w.val.map e, by simp [w.property]⟩
  inj' := fun _ _ h ↦ Subtype.ext (List.map_injective_iff.mpr e.injective (congrArg Subtype.val h))

/-- The subalphabet may be as small as a single safe letter. -/
theorem subalphabet (e : β ↪ α) (hq : 0 < Fintype.card α) (hb : 0 < Fintype.card β)
    (A B : Window α l) (hne : A ≠ B) (ha : ∃ x ∈ A.val, x ∉ Set.range e)
    (hc : ∃ x ∈ B.val, x ∉ Set.range e) (n : ℕ) :
    ((Fintype.card β : ℝ) * (Fintype.card α : ℝ)⁻¹) ^ (n + 1) ≤
      circle (unif α) A B (n + 1) := by
  have ne : A.val ≠ B.val := fun h ↦ hne (Subtype.ext h)
  have hl := A.property.trans B.property.symm
  have htr : ∑ i : Window β l, coeff (n + 1) (visits (unif β) i i) = 1 := by
    simp only [visits_coeff _ (unif_law hb)]
    exact trace_unif hb l n
  unfold circle
  refine le_trans ?_ (sub_sum (mapWindows e l) _
    (fun i ↦ avoiding_nn (unif_law hq) ne hl (i.property.trans A.property.symm) i.val (n + 1)))
  rw [← mul_one (_ ^ _), ← htr, mul_sum]
  exact sum_le_sum fun i _ ↦ compare_visits e hq hb ne hl ha hc i.val i.val
    (i.property.trans A.property.symm) _

/-- Turn the restricted alphabet into the geometric factor used in the proof. -/
theorem alphabetCut (e : β ↪ α) (hq : 0 < Fintype.card α) (hb : 0 < Fintype.card β)
    {A B : List α} (hne : A ≠ B) (hl : A.length = B.length)
    (ha : ∃ x ∈ A, x ∉ Set.range e) (hc : ∃ x ∈ B, x ∉ Set.range e) :
    NN ((1 - C ((Fintype.card β : ℝ) * (Fintype.card α : ℝ)⁻¹) * X) *
      (denom (unif α) A B)⁻¹) := by
  let a : Window α A.length := ⟨A, rfl⟩
  let b : Window α A.length := ⟨B, hl.symm⟩
  have ne : a ≠ b := fun h ↦ hne (congrArg Subtype.val h)
  have pos := List.length_pos_iff.mpr (ne_nil hne hl).1
  exact cut_of_circle hq a b pos ne (by positivity) (subalphabet e hq hb a b ne ha hc)


/-- Bob lacks a border that a constant word would have. -/
theorem smaller_nonconstant (hq : 2 ≤ Fintype.card α) {A B : List α}
    (hl : A.length = B.length) (ho : autocorr B < autocorr A) :
    ∀ x, B ≠ List.replicate B.length x := by
  obtain ⟨m, hm, hm', _, hb, _⟩ := top_border hq hl ho
  intro x hx
  apply hb
  rw [borders, mem_filter, mem_Icc]
  refine ⟨by omega, ?_⟩
  conv_lhs => rw [hx]
  conv_rhs => arg 2; rw [hx]
  rw [List.take_replicate, List.drop_replicate]
  congr 1
  omega

/-- A constant circle always survives for an ordered pair. -/
theorem singleCut (hq : 2 ≤ Fintype.card α) {A B : List α}
    (hl : A.length = B.length) (ho : autocorr B < autocorr A) :
    NN ((1 - C ((Fintype.card α : ℝ)⁻¹) * X) * (denom (unif α) A B)⁻¹) := by
  have hn : A ≠ B := by rintro rfl; exact lt_irrefl _ ho
  have ha := (ne_nil hn hl).1
  have : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp hq
  obtain ⟨x, hx⟩ := exists_ne (A.head ha)
  let e : Fin 1 ↪ α := ⟨fun _ ↦ x, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hxA : ∃ y ∈ A, y ∉ Set.range e :=
    ⟨A.head ha, List.head_mem ha, fun ⟨_, h⟩ ↦ hx h⟩
  have hxB : ∃ y ∈ B, y ∉ Set.range e := by
    by_contra h
    push Not at h
    apply smaller_nonconstant hq hl ho x
    rw [List.eq_replicate_iff]
    exact ⟨rfl, fun y hy ↦ (h y hy).choose_spec.symm⟩
  simpa using alphabetCut e (by omega) (by simp) hn hl hxA hxB


end
end Litt.Unified
