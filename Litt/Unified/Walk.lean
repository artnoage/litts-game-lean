module

public import Litt.PartB
public import Litt.Strings

@[expose] public section

/-!
# Windows and closed walks

Append a letter and keep just the latest window. The transition matrix remembers
the order of the letters for exactly the length of the window. After that many
steps every row is the same. This gives the trace of *every* positive power,
including short walks that wrap around the cut more than once.
-/

open PowerSeries Finset
namespace Litt.Unified
open FirstHit

noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {l : ℕ}

abbrev Window (α : Type) (l : ℕ) := List.Vector α l

/-- Shift the window by one letter. -/
def slide (w : Window α l) (x : α) : Window α l :=
  ⟨(w.val ++ [x]).drop 1, by simp [w.property]⟩

/-- The probability of moving from one window to another in one step. -/
def transition (p : α → ℝ) (l : ℕ) : Matrix (Window α l) (Window α l) ℝ :=
  Matrix.of fun i j ↦ ∑ x, if slide i x = j then p x else 0

/-- All visits, including the initial window. -/
def visits (p : α → ℝ) (i j : Window α l) : PowerSeries ℝ :=
  allHits p j.val i.val

omit [Fintype α] [DecidableEq α] in
theorem window_suffix (i j : Window α l) : j.val <:+ i.val ↔ j = i := by
  constructor
  · intro h
    exact Subtype.ext (h.eq_of_length (j.property.trans i.property.symm))
  · rintro rfl
    exact List.suffix_refl _

theorem visits_coeff (p : α → ℝ) (hp : IsLaw p) (i j : Window α l) (n : ℕ) :
    coeff n (visits p i j) = (transition p l ^ n) i j := by
  induction n generalizing i with
  | zero =>
    simp only [visits, allHits, coeff_mk, Nat.sub_zero, List.take_length, List.drop_length,
      window_suffix, pow_zero, Matrix.one_apply]
    simp [wordProb, eq_comm]
  | succ n ih =>
    rw [visits, allHits_step p hp, map_add, step_coeff, pow_succ', Matrix.mul_apply]
    have h : coeff (n + 1) (if j.val <:+ i.val then (1 : PowerSeries ℝ) else 0) = 0 := by
      split <;> simp
    rw [h, zero_add]
    simp only [transition, Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm (s := (univ : Finset (Window α l)))]
    refine sum_congr rfl fun x _ ↦ ?_
    have hs : (slide i x).val <:+ i.val ++ [x] := List.drop_suffix 1 _
    rw [allHits_suffix p hs ((slide i x).property.trans j.property.symm)]
    change p x * coeff n (visits p (slide i x) j) = _
    rw [ih]
    simp [transition]

/-- Summing over the intermediate window counts each walk once per possible split. -/
theorem split_walk (p : α → ℝ) (hp : IsLaw p) (i j : Window α l) :
    ∑ k, visits p i k * visits p k j =
      visits p i j + X * PowerSeries.derivative (visits p i j) := by
  ext n
  rw [map_sum, map_add]
  conv_lhs => simp only [coeff_mul, visits_coeff p hp]
  rw [visits_coeff p hp]
  rw [Finset.sum_comm]
  have term : ∀ t ∈ antidiagonal n,
      ∑ k, (transition p l ^ t.1) i k * (transition p l ^ t.2) k j =
        (transition p l ^ n) i j := by
    intro t ht
    rw [← Matrix.mul_apply, ← pow_add, mem_antidiagonal.mp ht]
  rw [sum_congr rfl term, sum_const, nsmul_eq_mul, Nat.card_antidiagonal]
  cases n with
  | zero => simp
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, visits_coeff p hp]
    push_cast
    ring

/-- Once a whole window has passed there is no dependence on the start. -/
theorem transition_forget (p : α → ℝ) (hp : IsLaw p) {n : ℕ} (hn : l ≤ n)
    (i j : Window α l) : (transition p l ^ n) i j = wordProb p j.val := by
  rw [← visits_coeff p hp]
  simp [visits, allHits, j.property, Nat.sub_eq_zero_of_le hn]

/-- Replacing a matrix by its eventual projection preserves all positive traces. -/
theorem trace_stable {ι : Type} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℝ)
    (stable : ∀ k ≥ l, P ^ k = P ^ l) (n : ℕ) :
    (P ^ (n + 1)).trace = (P ^ l).trace := by
  let T := P ^ (n + 1) - P ^ l
  have zero : P ^ l * T = 0 := by
    unfold T
    rw [mul_sub, ← pow_add, ← pow_add, stable (l + (n + 1)) (by omega),
      stable (l + l) (by omega), sub_self]
  have e : ∀ k : ℕ, T ^ (k + 1) = P ^ ((n + 1) * k) * T := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' T (k + 1), ih, Nat.mul_succ, add_comm _ (n + 1), pow_add, mul_assoc]
      have h : P ^ l * (P ^ ((n + 1) * k) * T) = 0 := by
        rw [← mul_assoc, ← pow_add, stable _ (by omega), zero]
      exact (sub_mul _ _ _).trans (by rw [h, sub_zero])
  have ht : IsNilpotent T := by
    refine ⟨l + 1, ?_⟩
    rw [e, stable _ (by rw [Nat.add_mul, one_mul]; omega), zero]
  have h := (Matrix.isNilpotent_trace_of_isNilpotent ht).eq_zero
  unfold T at h
  rw [Matrix.trace_sub, sub_eq_zero] at h
  exact h

theorem trace_law (p : α → ℝ) (hp : IsLaw p) (l n : ℕ) :
    (transition p l ^ (n + 1)).trace = 1 := by
  have stable : ∀ k ≥ l, transition p l ^ k = transition p l ^ l := by
    intro k hk
    ext i j
    rw [transition_forget _ hp hk, transition_forget _ hp le_rfl]
  rw [trace_stable _ stable, Matrix.trace]
  simp only [Matrix.diag_apply, transition_forget _ hp le_rfl]
  have mass : ∑ w : Fin l → α, ∏ i, p (w i) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin l) x ↦ p x)]
    simp [hp.sum_eq_one]
  rw [← mass]
  refine Fintype.sum_equiv (Equiv.vectorEquivFin α l) _ _ fun w ↦ ?_
  rw [← wordProb_ofFn]
  have e : List.ofFn ((Equiv.vectorEquivFin α l) w) = w.val := by
    change List.ofFn w.get = w.toList
    rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rw [e]

theorem trace_unif (hq : 0 < Fintype.card α) (l n : ℕ) :
    (transition (unif α) l ^ (n + 1)).trace = 1 :=
  trace_law _ (unif_law hq) l n

end
end Litt.Unified
