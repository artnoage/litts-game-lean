module

public import Litt.Statement

@[expose] public section

/-!
# Litt's game for independent letters with an arbitrary law: target statements (step 2)

`p x` is the probability of the letter `x`. The two words have equal length and equal probability.
-/

namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Probability of the word `w`: the product of its letter probabilities. -/
def wordProb (p : α → ℝ) (w : List α) : ℝ := (w.map p).prod

/-- Probability that `X` occurs strictly more often than `Y` in `n` independent letters with law `p`. -/
noncomputable def winProb (p : α → ℝ) (X Y : List α) (n : ℕ) : ℝ :=
  ∑ s : Fin n → α with occ Y (List.ofFn s) < occ X (List.ofFn s), ∏ i, p (s i)

/-- Weight of the self-overlap of `w` at shift `j`: the probability of the last `j` letters of `w`
if `w` shifted by `j` agrees with `w` on the common part, and `0` otherwise. Used for `1 ≤ j < ℓ`. -/
noncomputable def selfOverlap (p : α → ℝ) (w : List α) (j : ℕ) : ℝ :=
  if w.drop j = w.take (w.length - j) then wordProb p (w.drop (w.length - j)) else 0

/-- A letter law with positive probabilities. -/
structure IsLaw (p : α → ℝ) : Prop where
  pos : ∀ x, 0 < p x
  sum_eq_one : ∑ x, p x = 1

/-- Part (1), fairness: equal weighted self-overlaps give equal win probabilities, for every law. -/
def LawFair : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      (∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j) →
      ∀ n, winProb p A B n = winProb p B A n

/-- Part (1), first difference: the lead is zero before horizon `ℓ + s` and is known exactly there,
where `s` is the first shift at which the weighted self-overlaps differ. -/
def LawFirstDifference : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      ∀ s, 1 ≤ s → s < A.length → (∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j) →
        selfOverlap p A s ≠ selfOverlap p B s →
        (∀ n < A.length + s, winProb p A B n = winProb p B A n) ∧
        winProb p B A (A.length + s) - winProb p A B (A.length + s)
          = wordProb p A * (selfOverlap p A s - selfOverlap p B s)

/-- Part (2): if no letter has probability above `1/3`, nobody's win probability reaches one half. -/
def LawHalf : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p → (∀ x, p x ≤ 1 / 3) →
    ∀ A B : List α, A ≠ B → A.length = B.length → wordProb p A = wordProb p B →
      ∀ n, winProb p A B n < 1 / 2

/-- A special case of part (3), which is `LawOrderingDominance` in full: suppose moreover that `A` has the larger weighted self-overlap at the first shift `s` where the two
differ. If the letters are uniform, or every weighted self-overlap of `A` is at least that of `B`,
then `B` is strictly ahead from horizon `ℓ + s` on. -/
def LawOrdering : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p → (∀ x, p x ≤ 1 / 3) →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      ((∀ x y, p x = p y) ∨
        ∀ j, 1 ≤ j → j < A.length → selfOverlap p B j ≤ selfOverlap p A j) →
      ∀ s, 1 ≤ s → s < A.length → (∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j) →
        selfOverlap p B s < selfOverlap p A s →
        ∀ n, A.length + s ≤ n → winProb p A B n < winProb p B A n

end Litt
