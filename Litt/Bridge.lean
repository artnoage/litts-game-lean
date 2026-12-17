import Litt.Statement

/-! Links between the statement file and the published formulation. -/
namespace LittCheck
open Litt Finset
#check @occ
#check @wins
#check @winsOrTies
#check @borders
#check @autocorr
#check @firstHorizon
#print TargetLarge
#print TargetFair
set_option linter.unusedSectionVars false
variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- occurrences by starting position -/
theorem occ_eq_pos (w s : List α) :
    occ w s = ((range (s.length + 1)).filter fun i => (s.drop i).take w.length = w).card := by
  unfold occ
  induction s with
  | nil =>
    cases w <;> simp [List.isPrefixOf, Finset.filter_singleton]
  | cons a s ih =>
    rw [List.tails_cons, List.countP_cons, ih, Finset.card_filter, Finset.card_filter,
      List.length_cons, Finset.sum_range_succ' _ (s.length + 1)]
    congr 1
    simp only [List.drop_zero, List.isPrefixOf_iff_prefix, List.prefix_iff_eq_take]
    simp only [eq_comm]

/-- the definition printed in the source: end positions `ℓ ≤ k ≤ n` -/
theorem occ_eq_source (w s : List α) :
    occ w s = ((Icc w.length s.length).filter fun k => (s.take k).drop (k - w.length) = w).card := by
  rw [occ_eq_pos]
  symm
  apply Finset.card_bij (fun k _ => k - w.length)
  · intro k hk
    simp only [mem_filter, mem_Icc, mem_range] at hk ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hk
    refine ⟨by omega, ?_⟩
    rw [List.drop_take] at h3
    rwa [show k - (k - w.length) = w.length by omega] at h3
  · intro a ha b hb h
    simp only [mem_filter, mem_Icc] at ha hb
    omega
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    obtain ⟨h1, h3⟩ := hi
    have hl := congrArg List.length h3
    simp only [List.length_take, List.length_drop] at hl
    refine ⟨i + w.length, ?_, by omega⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [List.drop_take, show i + w.length - w.length = i by omega,
      show i + w.length - i = w.length by omega]
    exact h3

/-- index-function version -/
def occF {l n : ℕ} (A : Fin l → α) (s : Fin n → α) : ℕ :=
  (univ.filter fun i : Fin (n + 1) => ∃ h : i.1 + l ≤ n, ∀ j : Fin l, s ⟨i.1 + j.1, by omega⟩ = A j).card

theorem occF_eq {l n : ℕ} (A : Fin l → α) (s : Fin n → α) :
    occF A s = occ (List.ofFn A) (List.ofFn s) := by
  rw [occ_eq_pos, occF]
  apply Finset.card_bij (fun i _ => i.1)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, mem_range, List.length_ofFn] at hi ⊢
    obtain ⟨h, hj⟩ := hi
    refine ⟨i.2, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro m h1 h2
      simp only [List.length_ofFn] at h2
      simpa using hj ⟨m, h2⟩
  · intro a _ b _ h; exact Fin.ext h
  · intro i hi
    simp only [mem_filter, mem_range, List.length_ofFn] at hi
    obtain ⟨h1, h3⟩ := hi
    have hl := congrArg List.length h3
    simp only [List.length_take, List.length_drop, List.length_ofFn] at hl
    refine ⟨⟨i, h1⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨by omega, fun j => ?_⟩
    have := List.getElem_of_eq h3 (i := j.1) (by simp; omega)
    simpa using this

theorem mem_borders (w : List α) (k : ℕ) :
    k ∈ borders w ↔ 1 ≤ k ∧ ∃ u : List α, u.length = k ∧ u <+: w ∧ u <:+ w := by
  simp only [borders, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, w.take k, by simp [h2], List.take_prefix _ _, h3 ▸ List.drop_suffix _ _⟩
  · rintro ⟨h1, u, rfl, hp, hs⟩
    exact ⟨⟨h1, hp.length_le⟩, by
      rw [← List.prefix_iff_eq_take.1 hp, ← List.suffix_iff_eq_drop.1 hs]⟩

/-- proper borders, the convention of the source -/
def cor (w : List α) : Finset ℕ :=
  (Finset.Icc 1 (w.length - 1)).filter fun k => w.take k = w.drop (w.length - k)

theorem borders_eq (w : List α) (h : w ≠ []) : borders w = insert w.length (cor w) := by
  have := List.length_pos_iff.2 h
  ext k
  simp only [borders, cor, mem_filter, mem_insert, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hk : k = w.length
    · exact Or.inl hk
    · exact Or.inr ⟨⟨h1, by omega⟩, h3⟩
  · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨⟨by omega, le_rfl⟩, by simp⟩
    · exact ⟨⟨h1, by omega⟩, h3⟩

theorem not_mem_cor (w : List α) (h : w ≠ []) : w.length ∉ cor w := by
  have := List.length_pos_iff.2 h
  simp [cor]; omega

theorem autocorr_eq (w : List α) (h : w ≠ []) :
    autocorr w = Fintype.card α ^ w.length + ∑ k ∈ cor w, Fintype.card α ^ k := by
  rw [autocorr, borders_eq w h, sum_insert (not_mem_cor w h)]

/-- including the full length changes neither the hypothesis nor the horizon -/
theorem hyp_same (A B : List α) (h : A.length = B.length) :
    autocorr B < autocorr A ↔ ∑ k ∈ cor B, Fintype.card α ^ k < ∑ k ∈ cor A, Fintype.card α ^ k := by
  by_cases hA : A = []
  · subst hA
    have : B = [] := List.length_eq_zero_iff.1 h.symm
    subst this; simp
  · have hB : B ≠ [] := by rintro rfl; exact hA (List.length_eq_zero_iff.1 h)
    rw [autocorr_eq A hA, autocorr_eq B hB, h]; omega

theorem horizon_same (A B : List α) (h : A.length = B.length) :
    symmDiff (borders A) (borders B) = symmDiff (cor A) (cor B) := by
  by_cases hA : A = []
  · subst hA
    have : B = [] := List.length_eq_zero_iff.1 h.symm
    subst this; simp
  · have hB : B ≠ [] := by rintro rfl; exact hA (List.length_eq_zero_iff.1 h)
    have h1 := not_mem_cor A hA
    have h2 := not_mem_cor B hB
    rw [borders_eq A hA, borders_eq B hB]
    ext k
    simp only [Finset.mem_symmDiff, mem_insert]
    by_cases hk : k = A.length
    · subst hk; rw [← h] at h2; simp [h, h1, h2]; rw [← h]; simp [h1, h2]
    · have : k ≠ B.length := by omega
      simp [hk, this]

/-- no truncation, and the symmetric difference is nonempty, under the hypothesis -/
theorem horizon_ok (A B : List α) (h : A.length = B.length) (hlt : autocorr B < autocorr A) :
    (symmDiff (borders A) (borders B)).Nonempty ∧
    (symmDiff (borders A) (borders B)).sup id < A.length ∧ A.length < firstHorizon A B := by
  have hne : (symmDiff (borders A) (borders B)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    have : borders A = borders B := symmDiff_eq_bot.1 h0
    unfold autocorr at hlt; rw [this] at hlt; exact lt_irrefl _ hlt
  have hlt' : (symmDiff (borders A) (borders B)).sup id < A.length := by
    obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_eq_sup _ hne id
    rw [hk', id]
    rw [horizon_same A B h, Finset.mem_symmDiff] at hk
    simp only [cor, mem_filter, mem_Icc] at hk
    omega
  exact ⟨hne, hlt', by unfold firstHorizon; omega⟩

/-- for at least two letters the order is decided by the largest differing border -/
theorem order_colex (A B : List α) (hq : 2 ≤ Fintype.card α) :
    autocorr B < autocorr A ↔ toColex (borders B) < toColex (borders A) :=
  Finset.geomSum_lt_geomSum_iff_toColex_lt_toColex hq

theorem compl (X Y : List α) (n : ℕ) : winsOrTies X Y n + wins Y X n = Fintype.card α ^ n := by
  have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n → α)))
    (fun s => occ Y (List.ofFn s) ≤ occ X (List.ofFn s))
  simp only [not_le] at this
  simpa [winsOrTies, wins] using this

theorem last_two_equiv (A B : List α) (n : ℕ) :
    2 * wins B A n < Fintype.card α ^ n ↔ Fintype.card α ^ n < 2 * winsOrTies A B n := by
  have := compl A B n; omega

/-- zero or one letter: vacuous hence true -/
theorem small (h : Fintype.card α ≤ 1) : FiniteHorizon α := by
  intro A B hl hlt
  exfalso
  have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 h
  have : A = B := List.ext_getElem hl fun i _ _ => Subsingleton.elim _ _
  subst this; exact lt_irrefl _ hlt

theorem fair_small (h : Fintype.card α ≤ 1) : Fair α := by
  intro A B hl _ n
  have : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 h
  have : A = B := List.ext_getElem hl fun i _ _ => Subsingleton.elim _ _
  subst this; rfl

/-! renaming the letters -/
theorem occ_map (e : α ≃ β) (w s : List α) : occ (w.map e) (s.map e) = occ w s := by
  rw [occ_eq_pos, occ_eq_pos]
  simp only [List.length_map, ← List.map_drop, ← List.map_take,
    (List.map_injective_iff.2 e.injective).eq_iff]

theorem wins_map (e : α ≃ β) (X Y : List α) (n : ℕ) : wins (X.map e) (Y.map e) n = wins X Y n := by
  symm
  apply Finset.card_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) e)
  intro s
  have : List.ofFn (Equiv.arrowCongr (Equiv.refl (Fin n)) e s) = (List.ofFn s).map e := by
    simp [List.map_ofFn, Function.comp_def, Equiv.arrowCongr]
  simp only [mem_filter, mem_univ, true_and, this, occ_map]

theorem borders_map (e : α ≃ β) (w : List α) : borders (w.map e) = borders w := by
  simp only [borders, List.length_map, ← List.map_drop, ← List.map_take,
    (List.map_injective_iff.2 e.injective).eq_iff]

theorem FiniteHorizon_congr (e : α ≃ β) (h : FiniteHorizon α) : FiniteHorizon β := by
  intro A B hl hlt
  have hA : (A.map e.symm).map e = A := by simp
  have hB : (B.map e.symm).map e = B := by simp
  have hc := Fintype.card_congr e
  have hT : ∀ X Y n, winsOrTies (α := β) X Y n = Fintype.card β ^ n - wins Y X n := fun X Y n => by
    have := compl X Y n; omega
  have hT' : ∀ X Y n, winsOrTies (α := α) X Y n = Fintype.card α ^ n - wins Y X n := fun X Y n => by
    have := compl X Y n; omega
  have := h (A.map e.symm) (B.map e.symm) (by simpa using hl)
    (by simpa only [autocorr, borders_map, hc] using hlt)
  simpa only [hT, hT', firstHorizon, borders_map, wins_map, hc, List.length_map] using this

/-- the two targets together give the theorem for every finite alphabet in every universe -/
theorem all_of_targets (h3 : TargetLarge) (h2 : TargetCoin) : FiniteHorizon α := by
  rcases Nat.lt_or_ge (Fintype.card α) 2 with h | h
  · exact small (by omega)
  · have e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
    apply FiniteHorizon_congr e
    rcases h.eq_or_lt with h | h
    · rw [← h]; exact h2
    · exact h3 _ (by rw [Fintype.card_fin]; exact h)

/-- link with probability: uniform law on strings -/
theorem prob (X Y : List α) (n : ℕ) :
    letI : MeasurableSpace (Fin n → α) := ⊤
    ProbabilityTheory.uniformOn Set.univ {s : Fin n → α | occ Y (List.ofFn s) < occ X (List.ofFn s)}
      = (wins X Y n : ENNReal) / (Fintype.card α : ENNReal) ^ n := by
  letI : MeasurableSpace (Fin n → α) := ⊤
  rw [ProbabilityTheory.uniformOn_univ, MeasureTheory.Measure.count_apply MeasurableSpace.measurableSet_top]
  congr 1
  · have : {s : Fin n → α | occ Y (List.ofFn s) < occ X (List.ofFn s)} =
        ↑(univ.filter fun s : Fin n → α => occ Y (List.ofFn s) < occ X (List.ofFn s)) := by
      ext s; simp
    rw [wins, this, Set.encard_coe_eq_coe_finsetCard]; rfl
  · simp

/-- full Theorem 1 of the source: the joint law is symmetric -/
def FairJoint (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ A B : List α, A.length = B.length → autocorr A = autocorr B → ∀ n i j : ℕ,
    (univ.filter fun s : Fin n → α => occ A (List.ofFn s) = i ∧ occ B (List.ofFn s) = j).card =
    (univ.filter fun s : Fin n → α => occ A (List.ofFn s) = j ∧ occ B (List.ofFn s) = i).card

theorem wins_eq_sum (A B : List α) (n : ℕ) : wins A B n =
    ∑ p ∈ ((range (n+2)) ×ˢ (range (n+2))).filter (fun p => p.2 < p.1),
    (univ.filter fun s : Fin n → α => occ A (List.ofFn s) = p.1 ∧ occ B (List.ofFn s) = p.2).card := by
  have hb : ∀ (w : List α) (s : Fin n → α), occ w (List.ofFn s) < n + 2 := fun w s => by
    have : occ w (List.ofFn s) ≤ _ := List.countP_le_length
    simp at this; omega
  rw [wins, Finset.card_eq_sum_card_fiberwise (f := fun s => (occ A (List.ofFn s), occ B (List.ofFn s)))
    (t := ((range (n+2)) ×ˢ (range (n+2))).filter (fun p => p.2 < p.1))]
  · apply Finset.sum_congr rfl
    rintro ⟨i, j⟩ hp
    simp only [mem_filter] at hp
    congr 1; ext s
    simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq]
    constructor
    · exact fun h => h.2
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, h2]; exact hp.2, h1, h2⟩
  · intro s hs
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hs
    simp [hb, hs]

theorem fair_of_joint (h : FairJoint α) : Fair α := by
  intro A B hl hc n
  rw [wins_eq_sum, wins_eq_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  rw [h A B hl hc n i j]
  congr 1; ext s; simp [and_comm]


/-! literal form of the source conjecture, for functions `Fin l → Bool` and rational probabilities -/
section Source
/-- `N_A(X_n)` -/
def N {l n : ℕ} (A : Fin l → Bool) (s : Fin n → Bool) : ℕ :=
  (univ.filter fun i : Fin (n + 1) => ∃ h : i.1 + l ≤ n, ∀ j : Fin l, s ⟨i.1 + j.1, by omega⟩ = A j).card
/-- `Cor(A) = {1 ≤ k ≤ l - 1 : (a_{l-k+1},…,a_l) = (a_1,…,a_k)}` -/
def Cor {l : ℕ} (A : Fin l → Bool) : Finset ℕ :=
  (Icc 1 (l - 1)).filter fun k => ∀ i j : Fin l, i.1 < k → j.1 = l - k + i.1 → A j = A i
/-- uniform probability on strings of `n` tosses -/
def Pr (n : ℕ) (E : (Fin n → Bool) → Prop) [DecidablePred E] : ℚ := (univ.filter E).card / 2 ^ n

def SourceConjecture : Prop :=
  ∀ (l : ℕ) (A B : Fin l → Bool), ∑ k ∈ Cor B, 2 ^ k < ∑ k ∈ Cor A, 2 ^ k →
    ∀ m, IsGreatest (↑(symmDiff (Cor A) (Cor B)) : Set ℕ) m → ∀ n, 2 * l - m ≤ n →
      Pr n (fun s => N B s < N A s) < Pr n (fun s => N A s < N B s) ∧
      Pr n (fun s => N A s < N B s) < 1 / 2 ∧
      1 / 2 < Pr n (fun s => N B s < N A s) + Pr n (fun s => N A s = N B s)

theorem Cor_eq {l : ℕ} (A : Fin l → Bool) : Cor A = cor (List.ofFn A) := by
  ext k
  simp only [Cor, cor, mem_filter, mem_Icc, List.length_ofFn]
  refine and_congr_right fun ⟨h1, h2⟩ => ?_
  constructor
  · intro h
    apply List.ext_getElem
    · simp; omega
    · intro m h3 h4
      simp only [List.length_take, List.length_ofFn] at h3
      simpa using (h ⟨m, by omega⟩ ⟨l - k + m, by omega⟩ (by simp; omega) rfl).symm
  · rintro h ⟨i, hi⟩ ⟨j, hj⟩ hik hij
    simp only at hik hij
    subst hij
    have := List.getElem_of_eq h (i := i) (by simp; omega)
    simpa using this.symm

theorem source_of_target (h2 : TargetCoin) : SourceConjecture := by
  intro l A B hlt m hm n hn
  have hF : FiniteHorizon Bool := FiniteHorizon_congr (finTwoEquiv) h2
  have hl : (List.ofFn A).length = (List.ofFn B).length := by simp
  have hlt' : autocorr (List.ofFn B) < autocorr (List.ofFn A) := by
    rw [hyp_same _ _ hl]; simpa [Cor_eq] using hlt
  have hsup : (symmDiff (borders (List.ofFn A)) (borders (List.ofFn B))).sup id = m := by
    rw [horizon_same _ _ hl, ← Cor_eq, ← Cor_eq]
    apply le_antisymm
    · exact Finset.sup_le fun k hk => hm.2 hk
    · exact Finset.le_sup (f := id) hm.1
  obtain ⟨-, h1, -, h3, -⟩ := hF _ _ hl hlt'
  have hw : ∀ (X Y : Fin l → Bool), wins (List.ofFn X) (List.ofFn Y) n
      = (univ.filter fun s : Fin n → Bool => N Y s < N X s).card := fun X Y => by
    simp only [wins, ← occF_eq]; rfl
  have h1' := h1 n (by simpa [firstHorizon, hsup] using hn)
  have h3' := h3 n
  rw [hw, hw] at h1'
  rw [hw, Fintype.card_bool] at h3'
  have htot : (univ.filter fun s : Fin n → Bool => N B s < N A s).card
      + (univ.filter fun s : Fin n → Bool => N A s = N B s).card
      + (univ.filter fun s : Fin n → Bool => N A s < N B s).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
    · rw [Finset.filter_union_right, Finset.filter_union_right, Finset.filter_true_of_mem]
      · simp
      · intro s _; omega
    · rw [← Finset.filter_or]; exact Finset.disjoint_filter.2 fun s _ h => by omega
    · exact Finset.disjoint_filter.2 fun s _ h => by omega
  have hp : (0 : ℚ) < 2 ^ n := by positivity
  have q1 : ((univ.filter fun s : Fin n → Bool => N B s < N A s).card : ℚ)
      < (univ.filter fun s : Fin n → Bool => N A s < N B s).card := by exact_mod_cast h1'
  have q3 : 2 * ((univ.filter fun s : Fin n → Bool => N A s < N B s).card : ℚ) < 2 ^ n := by
    exact_mod_cast h3'
  have q4 : ((univ.filter fun s : Fin n → Bool => N B s < N A s).card : ℚ)
      + (univ.filter fun s : Fin n → Bool => N A s = N B s).card
      + (univ.filter fun s : Fin n → Bool => N A s < N B s).card = 2 ^ n := by exact_mod_cast htot
  refine ⟨?_, ?_, ?_⟩
  · unfold Pr; gcongr
  · unfold Pr; rw [div_lt_iff₀ hp]; linarith
  · unfold Pr; rw [← add_div, lt_div_iff₀ hp]; linarith
end Source


universe u
def FiniteHorizonAll : Prop := ∀ (α : Type u) [Fintype α] [DecidableEq α], FiniteHorizon α
def FairJointAll : Prop := ∀ (α : Type u) [Fintype α] [DecidableEq α], FairJoint α
theorem all_iff : FiniteHorizonAll.{u} ↔ TargetLarge ∧ TargetCoin := by
  constructor
  · intro h
    have key : ∀ (β : Type) [Fintype β] [DecidableEq β], FiniteHorizon β := fun β _ _ =>
      FiniteHorizon_congr (Equiv.ulift.{u}) (h (ULift.{u} β))
    exact ⟨fun β _ _ _ => key β, key _⟩
  · rintro ⟨h3, h2⟩ α _ _; exact all_of_targets h3 h2
theorem fair_all (h : TargetFair) (α : Type u) [Fintype α] [DecidableEq α] : Fair α := by
  intro A B hl hc n
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have := h (Fin (Fintype.card α)) (A.map e) (B.map e) (by simpa using hl)
    (by simpa [autocorr, borders_map] using hc) n
  simpa [wins_map] using this
#print axioms all_iff
#print axioms fair_all
#print axioms all_of_targets
#print axioms occF_eq
#print axioms horizon_ok
#print axioms prob
#print axioms source_of_target
#print axioms fair_of_joint
#print axioms order_colex
#print axioms occ_eq_source
#print axioms hyp_same
end LittCheck
