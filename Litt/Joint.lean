module

public import Litt.Laws

@[expose] public section

/-!
# Exchangeability of the two counts for an arbitrary letter law: target statement (step 4)

If two words of equal length and equal probability have the same weighted self-overlaps, then the pair
(number of occurrences of `A`, number of occurrences of `B`) has a symmetric law, at every string length.
For uniform letters on two symbols this is Theorem 1 of Basdevant, Hénard, Maurel-Segala and Singh.
-/

namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Probability that, in `n` independent letters with law `p`, the word `A` occurs exactly `i` times
and the word `B` exactly `j` times. -/
noncomputable def jointProb (p : α → ℝ) (A B : List α) (n i j : ℕ) : ℝ :=
  ∑ s : Fin n → α with occ A (List.ofFn s) = i ∧ occ B (List.ofFn s) = j, ∏ k, p (s k)

/-- Equal weighted self-overlaps make the two counts exchangeable, for every law. -/
def LawExchangeable : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      (∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j) →
      ∀ n i j, jointProb p A B n i j = jointProb p A B n j i

end Litt
