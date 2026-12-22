module

public import Litt.Laws

@[expose] public section

/-!
# A dominance condition for the ordering: target statement (step 6)

Part (3) of the general-law theorem asks that the letters be uniform or that no weighted self-overlap
of `B` exceeds that of `A`. Here the later deficits of `A` are allowed, as long as their sum is small
compared with the first advantage `c` of `A`.
-/

namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Sum over the shifts `s < j < ℓ` of the amounts by which the weighted self-overlap of `B`
exceeds that of `A`. -/
noncomputable def deficit (p : α → ℝ) (A B : List α) (s : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ioo s A.length, max 0 (selfOverlap p B j - selfOverlap p A j)

/-- No letter above `1/3`. Let `s` be the first shift where the weighted self-overlaps differ, with
advantage `c > 0` for `A`. If the deficit after `s` is at most `c / 6`, or at most `c / 2` when neither
word is constant, then `B` is strictly ahead from horizon `ℓ + s` on. -/
def LawOrderingDominance : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p → (∀ x, p x ≤ 1 / 3) →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      ∀ s, 1 ≤ s → s < A.length → (∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j) →
        selfOverlap p B s < selfOverlap p A s →
        (6 * deficit p A B s ≤ selfOverlap p A s - selfOverlap p B s ∨
          (2 * deficit p A B s ≤ selfOverlap p A s - selfOverlap p B s ∧
            (∀ x, A ≠ List.replicate A.length x) ∧ ∀ x, B ≠ List.replicate B.length x)) →
        ∀ n, A.length + s ≤ n → winProb p A B n < winProb p B A n

end Litt
