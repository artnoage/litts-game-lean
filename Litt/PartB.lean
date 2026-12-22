module

public import Litt.Algebra

@[expose] public section

/-!
# First subsequent hits in Litt's game

At each history we can either stop at a displayed target or read another letter. We compare
the series of all hits to those stopped at the first hit. The one-letter extension operator
raises degree by one, so the renewal equation follows by induction on the horizon.
-/

open PowerSeries Finset

namespace Litt
namespace FirstHit

variable {α : Type} [Fintype α]

/-- Read one independent letter and then use the series at the extended history. -/
noncomputable def step (p : α → ℝ) (f : List α → PowerSeries ℝ) (s : List α) :
    PowerSeries ℝ :=
  X * ∑ x, C (p x) * f (s ++ [x])

theorem step_coeff (p : α → ℝ) (f : List α → PowerSeries ℝ) (s : List α) (n : ℕ) :
    coeff (n + 1) (step p f s) = ∑ x, p x * coeff n (f (s ++ [x])) := by
  simp only [step, coeff_succ_X_mul, map_sum, coeff_C_mul]

theorem step_linear (p : α → ℝ) (f g : List α → PowerSeries ℝ)
    (r t : PowerSeries ℝ) (s : List α) :
    step p (fun w ↦ f w * r + g w * t) s = step p f s * r + step p g s * t := by
  simp only [step, mul_add, Finset.sum_add_distrib, mul_assoc, Finset.sum_mul]

variable [DecidableEq α]

/-- Probability of the target at a specified lag, whether or not a hit occurred earlier.
The history must supply the prefix that the future letters do not cover. -/
noncomputable def allHits (p : α → ℝ) (W s : List α) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦
    if W.take (W.length - n) <:+ s then wordProb p (W.drop (W.length - n)) else 0

theorem allHits_step (p : α → ℝ) (hp : IsLaw p) (W s : List α) :
    allHits p W s = (if W <:+ s then 1 else 0) + step p (allHits p W) s := by
  ext n
  cases n with
  | zero =>
    by_cases h : W <:+ s <;> simp [step, allHits, h, show wordProb p [] = 1 by rfl]
  | succ n =>
    rw [map_add, step_coeff, show coeff (n + 1) (if W <:+ s then (1 : PowerSeries ℝ)
        else 0) = 0 by split <;> simp, zero_add]
    simp only [allHits, coeff_mk]
    by_cases hn : W.length ≤ n
    · have h' : W.length ≤ n + 1 := by omega
      simp only [Nat.sub_eq_zero_of_le hn, Nat.sub_eq_zero_of_le h', List.take_zero,
        List.nil_suffix, ite_true, List.drop_zero, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    · let j := W.length - (n + 1)
      have hj : j < W.length := by dsimp [j]; omega
      have hlen : W.length - n = j + 1 := by dsimp [j]; omega
      rw [hlen]
      change (if W.take j <:+ s then wordProb p (W.drop j) else 0) = _
      rw [List.drop_eq_getElem_cons hj, List.take_succ_eq_append_getElem hj]
      rw [Finset.sum_eq_single (W[j])]
      · simp only [List.suffix_append_self_iff, wordProb, List.map_cons, List.prod_cons,
          mul_ite, mul_zero]
      · intro x _ hx
        have h : ¬ (W.take j ++ [W[j]] <:+ s ++ [x]) := by
          intro hs
          have he := (List.suffix_append_inj_of_length_eq (by simp) |>.mp hs).2
          exact hx (List.cons.inj he).1.symm
        rw [ite_eq_right h, mul_zero]
      · simp

omit [Fintype α] in
/-- After a hit only the most recent target matters for further hits of the same length. -/
theorem allHits_suffix (p : α → ℝ) {W T s : List α} (h : T <:+ s)
    (hl : T.length = W.length) : allHits p W s = allHits p W T := by
  ext n
  have he : W.take (W.length - n) <:+ s ↔ W.take (W.length - n) <:+ T :=
    ⟨fun hs ↦ List.suffix_of_suffix_length_le hs h (by simp [hl]), fun ht ↦ ht.trans h⟩
  simp only [allHits, coeff_mk, he]

/-- Once a whole target fits in the future, its probability is independent of the history. -/
noncomputable def longLags (p : α → ℝ) (W : List α) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ if W.length ≤ n then wordProb p W else 0

omit [Fintype α] [DecidableEq α] in
theorem longLags_mul (p : α → ℝ) (W : List α) :
    Lser * longLags p W = Sser p W := by
  ext n
  rw [Lser, sub_mul, one_mul, map_sub, Sser, coeff_C_mul_X_pow]
  cases n with
  | zero =>
    simp only [longLags, coeff_zero_X_mul, coeff_mk, sub_zero, Nat.le_zero, eq_comm]
  | succ n =>
    rw [coeff_succ_X_mul]
    simp only [longLags, coeff_mk]
    split_ifs <;> first | omega | simp

omit [Fintype α] in
theorem allHits_mul (p : α → ℝ) {W T : List α} (hl : T.length = W.length)
    (hw : 0 < W.length) :
    Lser * allHits p W T =
      Lser * ((if W = T then 1 else 0) + ov p T W) + Sser p W := by
  rw [← longLags_mul, ← mul_add]
  congr 1
  ext n
  by_cases hn : n = 0
  · subst n
    have he : W <:+ T ↔ W = T :=
      ⟨fun h ↦ h.eq_of_length hl.symm, fun h ↦ by rw [h]⟩
    simp only [allHits, longLags, ov, coeff_mk, map_add, Nat.sub_zero, List.take_length,
      List.drop_length, he, show wordProb p [] = 1 by rfl, Nat.not_le.mpr hw,
      show ¬ 1 ≤ (0 : ℕ) by decide, false_and, ite_false, add_zero]
    split <;> simp
  · have hδ : coeff n (if W = T then (1 : PowerSeries ℝ) else 0) = 0 := by
      split <;> simp [hn]
    simp only [allHits, longLags, ov, map_add, hδ, zero_add, coeff_mk]
    by_cases h : n < W.length
    · have he : W.take (W.length - n) <:+ T ↔ T.drop n = W.take (W.length - n) := by
        rw [List.suffix_iff_eq_drop, List.length_take,
          show T.length - min (W.length - n) W.length = n by omega, eq_comm]
      simp only [he, show 1 ≤ n by omega, h, true_and, Nat.not_le.mpr h, ite_false, add_zero]
    · simp [h, Nat.le_of_not_gt h, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt h)]

/-- First-hit mass at lag n, including lag zero. The parameter W is the desired hit. -/
noncomputable def stoppedMass (p : α → ℝ) (A B W : List α) : ℕ → List α → ℝ
  | 0, s => if W <:+ s then 1 else 0
  | n + 1, s =>
    if A <:+ s ∨ B <:+ s then 0
    else ∑ x, p x * stoppedMass p A B W n (s ++ [x])

/-- Series of first hits, allowing an immediate stop at the current history. -/
noncomputable def stopped (p : α → ℝ) (A B W s : List α) : PowerSeries ℝ :=
  PowerSeries.mk fun n ↦ stoppedMass p A B W n s

theorem stopped_nn (p : α → ℝ) (hp : IsLaw p) (A B W s : List α) :
    NN (stopped p A B W s) := by
  intro n
  simp only [stopped, coeff_mk]
  induction n generalizing s with
  | zero => rw [stoppedMass]; split <;> simp
  | succ n ih =>
    rw [stoppedMass]
    split
    · exact le_rfl
    · exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.pos x).le (ih _)

theorem stopped_hit (p : α → ℝ) {A B s : List α} (W : List α)
    (h : A <:+ s ∨ B <:+ s) :
    stopped p A B W s = if W <:+ s then 1 else 0 := by
  ext n
  cases n <;> split <;> simp_all [stopped, stoppedMass]

theorem stopped_miss (p : α → ℝ) {A B W s : List α} (h : ¬ (A <:+ s ∨ B <:+ s))
    (hw : ¬ W <:+ s) : stopped p A B W s = step p (stopped p A B W) s := by
  ext n
  cases n with
  | zero => simp [stopped, stoppedMass, hw, step]
  | succ n =>
    rw [step_coeff]
    simp only [stopped, coeff_mk, stoppedMass, h, ite_false]

omit [Fintype α] [DecidableEq α] in
theorem exclusive {A B s : List α} (hne : A ≠ B) (hl : A.length = B.length)
    (ha : A <:+ s) (hb : B <:+ s) : False :=
  hne ((List.suffix_of_suffix_length_le ha hb hl.le).eq_of_length hl)

/-- Split unrestricted hits at the first displayed word. After an immediate hit the
target suffix replaces the entire past. Otherwise the next letter reduces the horizon. -/
theorem split_hits (p : α → ℝ) (hp : IsLaw p) {A B W : List α}
    (hne : A ≠ B) (hl : A.length = B.length) (hw : W = A ∨ W = B) (s : List α) :
    allHits p W s =
      stopped p A B A s * allHits p W A + stopped p A B B s * allHits p W B := by
  ext n
  induction n using Nat.strong_induction_on generalizing s with
  | h n ih =>
    by_cases hh : A <:+ s ∨ B <:+ s
    · rw [stopped_hit p A hh, stopped_hit p B hh]
      rcases hh with ha | hb
      · have hb := exclusive hne hl ha
        have hlen : A.length = W.length := by rcases hw with rfl | rfl <;> simp_all
        rw [ite_eq_left ha, ite_eq_right hb, one_mul, zero_mul, add_zero, allHits_suffix p ha hlen]
      · have ha : ¬ A <:+ s := fun ha ↦ exclusive hne hl ha hb
        have hlen : B.length = W.length := by rcases hw with rfl | rfl <;> simp_all
        rw [ite_eq_left hb, ite_eq_right ha, one_mul, zero_mul, zero_add, allHits_suffix p hb hlen]
    · have ha : ¬ A <:+ s := fun h ↦ hh (Or.inl h)
      have hb : ¬ B <:+ s := fun h ↦ hh (Or.inr h)
      have hW : ¬ W <:+ s := by rcases hw with rfl | rfl <;> assumption
      rw [allHits_step p hp W s, ite_eq_right hW, zero_add, stopped_miss p hh ha,
        stopped_miss p hh hb, ← step_linear]
      cases n with
      | zero => simp only [step, coeff_zero_X_mul]
      | succ n =>
        rw [step_coeff, step_coeff]
        exact Finset.sum_congr rfl fun x _ ↦ congrArg (p x * ·) (ih n (by omega) _)

/-- Take one step before allowing the first hit, thus excluding time zero. -/
noncomputable def passage (p : α → ℝ) (A B W s : List α) : PowerSeries ℝ :=
  step p (stopped p A B W) s

theorem passage_nn (p : α → ℝ) (hp : IsLaw p) (A B W s : List α) :
    NN (passage p A B W s) := by
  intro n
  cases n with
  | zero => simp [passage, step]
  | succ n =>
    rw [passage, step_coeff]
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp.pos x).le (stopped_nn p hp A B W _ n)

theorem passage_zero (p : α → ℝ) (A B W s : List α) :
    constantCoeff (passage p A B W s) = 0 := by
  simp [passage, step]

/-- Entry of the renewal equation for a strictly positive first return. -/
theorem renewal (p : α → ℝ) (hp : IsLaw p) {A B W : List α}
    (hne : A ≠ B) (hl : A.length = B.length) (hw : W = A ∨ W = B) (s : List α) :
    allHits p W s = (if W <:+ s then 1 else 0) +
      (passage p A B A s * allHits p W A + passage p A B B s * allHits p W B) := by
  rw [allHits_step p hp W s, passage, passage, ← step_linear]
  exact congrArg (fun f ↦ (if W <:+ s then 1 else 0) + step p f s)
    (funext (split_hits p hp hne hl hw))

/-- Multiplication by L converts each unrestricted series into an overlap term and
the common tail numerator. -/
theorem renewal_mul (p : α → ℝ) (hp : IsLaw p) {A B W T : List α}
    (hne : A ≠ B) (hl : A.length = B.length) (hw : W = A ∨ W = B)
    (ht : T.length = W.length) (hw0 : 0 < W.length) :
    Lser * ((if W = T then 1 else 0) + ov p T W) + Sser p W =
      Lser * (if W = T then 1 else 0) +
      passage p A B A T * (Lser * ((if W = A then 1 else 0) + ov p A W) + Sser p W) +
      passage p A B B T * (Lser * ((if W = B then 1 else 0) + ov p B W) + Sser p W) := by
  have ha : A.length = W.length := by rcases hw with rfl | rfl <;> simp [hl]
  have hb : B.length = W.length := hl.symm.trans ha
  have he : W <:+ T ↔ W = T :=
    ⟨fun h ↦ h.eq_of_length ht.symm, fun h ↦ by rw [h]⟩
  rw [← allHits_mul p ht hw0, ← allHits_mul p ha hw0, ← allHits_mul p hb hw0,
    renewal p hp hne hl hw T]
  simp only [he]
  ring

end FirstHit

open FirstHit in
/-- The nonnegative first-passage series satisfy all four numerator identities. -/
theorem partB : PartB := by
  intro α _ _ p hp A B hne hl hw a b u v S
  have ha : 0 < A.length := by
    by_contra! h
    have hA : A = [] := List.length_eq_zero_iff.mp (by omega)
    have hB : B = [] := List.length_eq_zero_iff.mp (by omega)
    exact hne (hA.trans hB.symm)
  have hb : 0 < B.length := hl ▸ ha
  have hS : Sser p B = Sser p A := by rw [Sser, Sser, hw, hl]
  refine ⟨passage p A B A A, passage p A B B B, passage p A B B A, passage p A B A B,
    passage_nn p hp _ _ _ _, passage_nn p hp _ _ _ _, passage_nn p hp _ _ _ _,
    passage_nn p hp _ _ _ _, passage_zero p _ _ _ _, passage_zero p _ _ _ _,
    passage_zero p _ _ _ _, passage_zero p _ _ _ _, partB_alg a b u v S _ _ _ _ ?_ ?_ ?_ ?_⟩
  · simpa [hne] using
      (renewal_mul p hp hne hl (Or.inl rfl) (T := A) rfl ha)
  · simpa [hne.symm, hS] using
      (renewal_mul p hp hne hl (Or.inr rfl) (T := A) hl hb)
  · simpa [hne] using
      (renewal_mul p hp hne hl (Or.inl rfl) (T := B) hl.symm ha)
  · simpa [hne.symm, hS] using
      (renewal_mul p hp hne hl (Or.inr rfl) (T := B) rfl hb)


end Litt
