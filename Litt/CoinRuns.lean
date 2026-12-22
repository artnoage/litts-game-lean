module

public import Litt.CoinOverlap

@[expose] public section

/-!
# Overlaps when Alice's word is constant

The cross overlaps are final intervals of shifts. The shorter interval consists
of borders of B. A terminal run of length m excludes every period up to m.
-/

open PowerSeries
namespace Litt.Coin.Const
open PE

variable {A B : Word} {x : Fin 2}

theorem ordered_const (h : Ordered A B) (hc : HasConstant A B) :
    2 ≤ A.length ∧ (∃ x, Cst x A) ∧ ¬ ∃ x, Cst x B := by
  obtain ⟨m, hm, hm', -, hb, -⟩ := top_border (by simp) h.1 h.2
  have hn : ¬ ∃ x, Cst x B := by
    rintro ⟨x, hx⟩
    apply hb
    have hl := h.1
    rw [borders, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨by omega, ?_⟩
    have e := const_to_replicate.mp hx
    conv_lhs => rw [e]
    conv_rhs => arg 2; rw [e]
    rw [List.take_replicate, List.drop_replicate]
    congr 1; omega
  refine ⟨by omega, ?_, hn⟩
  rcases hc with ⟨x, hx⟩ | ⟨x, hx⟩
  · exact ⟨x, const_to_replicate.mpr hx⟩
  · exact (hn ⟨x, const_to_replicate.mpr hx⟩).elim

theorem suffix (hl : A.length = B.length) (ha : Cst x A) {j : ℕ} (hj : Ov B A j)
    (k : ℕ) (hjk : j ≤ k) (hk : k < B.length) : B[k]? = some x := by
  rw [← Nat.sub_add_cancel hjk, hj _ (by omega), ha _ (by omega)]

theorem suffix_mono (hl : A.length = B.length) (ha : Cst x A) {j k : ℕ}
    (hj : Ov B A j) (hjk : j ≤ k) : Ov B A k := by
  intro i hi
  rw [suffix hl ha hj _ (by omega) hi, ha _ (by omega)]

theorem prefix_mono (ha : Cst x A) {j k : ℕ} (hj : Ov A B j) (hjk : j ≤ k) : Ov A B k := by
  intro i hi
  rw [ha _ hi, ← hj i (by omega), ha _ (by omega)]

theorem no_period (hl : A.length = B.length) (ha : Cst x A) (hb : ¬ ∃ x, Cst x B)
    {t j : ℕ} (ht : Ov B A t) (hj : 1 ≤ j) (he : j + t ≤ B.length) : ¬ Ov B B j := by
  intro h
  apply hb
  refine ⟨x, fun i hi => ?_⟩
  generalize heq : B.length - i = d
  induction d using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    by_cases hti : t ≤ i
    · exact suffix hl ha ht i hti hi
    · rw [← h i (by omega)]
      exact ih (B.length - (i + j)) (by omega) _ (by omega) rfl

theorem both (hl : A.length = B.length) (ha : Cst x A) {i : ℕ}
    (hu : Ov A B i) (hv : Ov B A i) : Ov B B i := by
  intro j hj
  rw [hv _ hj, ha _ (by omega), ← hu _ (by omega), ha _ (by omega)]

theorem nested (hl : A.length = B.length) (ha : Cst x A) :
    NN (o B B - o B A) ∨ NN (o B B - o A B) := by
  classical
  by_cases e : ∀ i, 1 ≤ i → i < B.length → Ov B A i → Ov A B i
  · left
    intro i
    rw [map_sub, coeff_o (V := B) (W := B) rfl, coeff_o hl.symm, hl]
    split_ifs with h k k
    · simp
    · simp
    · exact (h ⟨k.1, k.2.1, both hl ha (e _ k.1 k.2.1 k.2.2) k.2.2⟩).elim
    · simp
  · push Not at e
    obtain ⟨j, -, -, hv, hu⟩ := e
    right
    intro i
    rw [map_sub, coeff_o (V := B) (W := B) rfl, coeff_o hl]
    split_ifs with h k k
    · simp
    · simp
    · have hji : j ≤ i := le_of_not_ge fun h => hu (prefix_mono ha k.2.2 h)
      exact (h ⟨k.1, k.2.1, both hl ha k.2.2 (suffix_mono hl ha hv hji)⟩).elim
    · simp

theorem terminal {V W : Word} (hl : V.length = W.length) (h1 : 1 ≤ W.length)
    {t : ℕ} (ht : 1 ≤ t) (ht' : t ≤ W.length) (hp : ∀ j, 1 ≤ j → (Ov V W j ↔ t ≤ j)) :
    s * o V W = z ^ t - z ^ W.length := by
  classical
  have hc : ∀ j, coeff j (o V W) =
      if t ≤ j ∧ j < W.length then (2 : ℝ)⁻¹ ^ j else 0 := by
    intro j
    rw [coeff_o hl]
    by_cases hj : 1 ≤ j
    · simp [hj, hp j hj, and_comm]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  ext i
  rw [s, sub_mul, one_mul, map_sub, map_sub, coeff_z_pow, coeff_z_pow]
  cases i with
  | zero =>
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    simp
  | succ i =>
    rw [coeff_z_succ, hc, hc]
    have e (k : ℕ) : (if i + 1 = k then (2 : ℝ)⁻¹ ^ k else 0) =
        if i + 1 = k then (2 : ℝ)⁻¹ ^ (i + 1) else 0 := by split <;> simp_all
    rw [e t, e W.length]
    split_ifs <;> first | omega | ring

theorem all_shifts (ha : Cst x A) (hl : 1 ≤ A.length) :
    s * o A A = z - z ^ A.length := by
  have e : ∀ j, 1 ≤ j → (Ov A A j ↔ 1 ≤ j) :=
    fun j hj => ⟨fun _ => hj, fun _ i hi => by rw [ha _ hi, ha _ (by omega)]⟩
  simpa using terminal rfl hl le_rfl hl e

theorem end_run (hl : A.length = B.length) (ha : Cst x A) (h1 : 1 ≤ A.length) :
    ∃ t, 1 ≤ t ∧ t ≤ A.length ∧ Ov B A t ∧
      (∀ j, 1 ≤ j → (Ov B A j ↔ t ≤ j)) ∧ s * o B A = z ^ t - z ^ A.length := by
  classical
  have e : ∃ t, 1 ≤ t ∧ Ov B A t := ⟨A.length, h1, fun i hi => by omega⟩
  let t := Nat.find e
  have h := Nat.find_spec e
  have ht : t ≤ A.length := Nat.find_min' e ⟨h1, fun i hi => by omega⟩
  have hp : ∀ j, 1 ≤ j → (Ov B A j ↔ t ≤ j) :=
    fun j hj => ⟨fun he => Nat.find_min' e ⟨hj, he⟩, suffix_mono hl ha h.2⟩
  exact ⟨t, h.1, ht, h.2, hp, terminal hl.symm h1 h.1 ht hp⟩

theorem dominates {V W : Word} (hl : V.length = W.length) (hw : W.length = A.length)
    (ha : Cst x A) : NN (o A A - o V W) := by
  classical
  intro j
  rw [map_sub, coeff_o (V := A) (W := A) rfl, coeff_o hl, hw]
  have aa : Ov A A j := fun i hi => by rw [ha _ hi, ha _ (by omega)]
  simp only [aa, and_true]
  split_ifs <;> first | tauto | simp

theorem gap (hl : A.length = B.length) (h2 : 2 ≤ A.length)
    (ha : Cst x A) (hb : ¬ ∃ x, Cst x B) : NN (o A A - z - o B B) := by
  classical
  intro j
  have aa : Ov A A j := fun i hi => by rw [ha _ hi, ha _ (by omega)]
  by_cases hj : j = 1
  · have hn : ¬ Ov B B 1 := fun h => hb (cst_of_one (by omega) h)
    subst j
    rw [map_sub, map_sub, coeff_o (V := A) (W := A) rfl,
      coeff_o (V := B) (W := B) rfl, ite_eq_left ⟨le_rfl, h2, aa⟩,
      ite_eq_right (by tauto)]
    simpa using (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ 1 - coeff 1 z by
      have := coeff_z_pow 1 1
      simp at this
      simp [this])
  · have h := dominates (V := B) rfl hl.symm ha j
    have e := coeff_z_pow j 1
    simp [hj] at e
    simpa only [map_sub, e, sub_zero] using h

/-- Multiplication by z^t shifts the missing periods past the start of the final run. -/
theorem end_bound (hl : A.length = B.length) (ha : Cst x A) (hb : ¬ ∃ x, Cst x B)
    {t : ℕ} (ht : 1 ≤ t) (ho : Ov B A t)
    (hp : ∀ j, 1 ≤ j → (Ov B A j ↔ t ≤ j)) :
    NN (z ^ t * (o A A - o B B) - z * o B A) := by
  classical
  intro i
  rw [map_sub]
  have h := (nn_pow z_nn t).mul (dominates (V := B) rfl hl.symm ha) i
  cases i with
  | zero => simp
  | succ i =>
    rw [coeff_z_succ, coeff_o hl.symm]
    split_ifs with he
    · have hti := (hp i he.1).mp he.2.2
      let j := i + 1 - t
      have hj : 1 ≤ j := by unfold j; omega
      have hi : i + 1 = j + t := by unfold j; omega
      have hj' : j < A.length := by omega
      have hn := no_period hl ha hb ho hj (by omega)
      have aa : Ov A A j := fun k hk => by rw [ha _ hk, ha _ (by omega)]
      rw [hi, coeff_zpow_mul, map_sub, coeff_o (V := A) (W := A) rfl,
        coeff_o (V := B) (W := B) rfl, ite_eq_left ⟨hj, hj', aa⟩,
        ite_eq_right (by tauto), sub_zero, ← pow_add, Nat.add_comm t, ← hi, pow_succ',
        sub_self]
    · simpa using h

theorem end_quot (hl : A.length = B.length) (ha : Cst x A) (hb : ¬ ∃ x, Cst x B)
    (h1 : 1 ≤ A.length) :
    NN ((Lser * o B A + z ^ A.length) * (1 - o A A + o B B)⁻¹) := by
  obtain ⟨t, ht, -, ho, hp, he⟩ := end_run hl ha h1
  let J := 1 - o A A + o B B
  have nj : NN J⁻¹ := by
    rw [show J = 1 - (o A A - o B B) by unfold J; ring]
    exact (dominates (V := B) rfl hl.symm ha).geom (by simp)
  have ej := inv_right (show constantCoeff J = 1 by simp [J])
  have e : Lser * o B A + z ^ A.length =
      z ^ t * J + (z ^ t * (o A A - o B B) - z * o B A) := by
    rw [l_eq]
    unfold s at he
    unfold J
    linear_combination he
  change NN ((_ + _) * J⁻¹)
  rw [e, add_mul, mul_assoc (z ^ t) J, ej, mul_one]
  exact (nn_pow z_nn t).add ((end_bound hl ha hb ht ho hp).mul nj)

/-- If B has no proper border, one of its two ends must be Alice's letter. -/
theorem one_end (hl : A.length = B.length) (ha : Cst x A) (h2 : 2 ≤ A.length)
    (hb : ∀ j, 1 ≤ j → j < B.length → ¬ Ov B B j) :
    NN (o A B + o B A - z ^ (A.length - 1)) := by
  let j := A.length - 1
  have hj : 1 ≤ j := by unfold j; omega
  have he : j < B.length := by unfold j; omega
  have hne : B[j]? ≠ B[0]? := by
    intro e
    apply hb j hj he
    intro i hi
    have : i = 0 := by unfold j at hi; omega
    subst i; simpa using e
  have en : B[j]? = some x ∨ B[0]? = some x := by
    rw [List.getElem?_eq_getElem he, List.getElem?_eq_getElem (by omega)] at hne ⊢
    simp only [Option.some.injEq] at hne ⊢
    generalize B[j] = y, B[0] = w at hne ⊢
    fin_cases x <;> fin_cases y <;> fin_cases w <;> simp_all
  rcases en with e | e
  · have hb' : Ov B A j := by
      intro i hi
      have : i = 0 := by unfold j at hi; omega
      subst i; rw [zero_add, e, ha _ (by omega)]
    rw [add_sub_assoc]
    exact (o_nn A B).add (take_term hl.symm hj (by omega) hb')
  · have ha' : Ov A B j := by
      intro i hi
      have : i = 0 := by unfold j at hi; omega
      subst i; rw [ha _ hi, e]
    rw [add_comm, add_sub_assoc]
    exact (o_nn B A).add (take_term hl hj he ha')

/-- Either z b covers the common word weight or b vanishes and one cross
overlap contains the last shift. -/
theorem border_cases (hl : A.length = B.length) (ha : Cst x A) (h2 : 2 ≤ A.length) :
    Cover (z * o B B - z ^ A.length) ∨
      (o B B = 0 ∧ NN (o A B + o B A - z ^ (A.length - 1))) := by
  classical
  by_cases e : ∃ j, 1 ≤ j ∧ j < B.length ∧ Ov B B j
  · obtain ⟨j, hj, hj', ho⟩ := e
    left
    rw [show z * o B B - z ^ A.length =
        z * (o B B - z ^ j) + (z ^ (j + 1) - z ^ A.length) by rw [pow_succ]; ring]
    exact (cover_nn (z_nn.mul (take_term rfl hj hj' ho))).add (cover_pow (by omega))
  · push Not at e
    refine .inr ⟨?_, one_end hl ha h2 e⟩
    ext j
    rw [coeff_o (V := B) (W := B) rfl, ite_eq_right (fun h => e j h.1 h.2.1 h.2.2), map_zero]

end Litt.Coin.Const
