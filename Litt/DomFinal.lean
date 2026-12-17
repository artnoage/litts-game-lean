import Litt.PartA
import Litt.PartB
import Litt.PartD
import Litt.PartF
import Litt.DomAssembly

/-!
# The dominance form of the ordering, without hypotheses

* `law_ordering_dominance`: `LawOrderingDominance` of `Litt/Dominance.lean`.
* `law_ordering_of_dominance`: the former `LawOrdering`, derived from it alone.
-/

namespace Litt

theorem law_ordering_dominance : LawOrderingDominance := lawOrderingDominance partA partB partC partD partF
theorem law_ordering_of_dominance : LawOrdering := lawOrdering_of_dominance law_ordering_dominance

-- the statement, unfolded by hand, to guard against a changed definition
example (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) (s : ℕ) (hs1 : 1 ≤ s)
    (hs : s < A.length) (heq : ∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j)
    (hlt : selfOverlap p B s < selfOverlap p A s)
    (hyp : 6 * (∑ j ∈ Finset.Ioo s A.length, max 0 (selfOverlap p B j - selfOverlap p A j))
        ≤ selfOverlap p A s - selfOverlap p B s ∨
      (2 * (∑ j ∈ Finset.Ioo s A.length, max 0 (selfOverlap p B j - selfOverlap p A j))
          ≤ selfOverlap p A s - selfOverlap p B s ∧
        (∀ x, A ≠ List.replicate A.length x) ∧ ∀ x, B ≠ List.replicate B.length x))
    (n : ℕ) (hn : A.length + s ≤ n) : winProb p A B n < winProb p B A n :=
  law_ordering_dominance α p hp h3 A B hl hw s hs1 hs heq hlt hyp n hn

/-- A concrete instance that the former part (3) does not cover: four letters with law
`(1/3, 1/3, 1/6, 1/6)`, `A = 0202`, `B = 0230`. Here `a - b = z^2/18 - z^3/108`, so `s = 2`, `c = 1/18`,
and the deficit is `1/108 = c/6`. -/
example (n : ℕ) (hn : 6 ≤ n) :
    winProb (![1 / 3, 1 / 3, 1 / 6, 1 / 6] : Fin 4 → ℝ) [0, 2, 0, 2] [0, 2, 3, 0] n
      < winProb (![1 / 3, 1 / 3, 1 / 6, 1 / 6] : Fin 4 → ℝ) [0, 2, 3, 0] [0, 2, 0, 2] n := by
  have e : Finset.Ioo 2 4 = {3} := by decide
  refine law_ordering_dominance (Fin 4) _ ⟨fun x => ?_, ?_⟩ (fun x => ?_) [0, 2, 0, 2] [0, 2, 3, 0] rfl ?_ 2
    (by norm_num) (by simp) (fun j h1 h2 => ?_) ?_ (Or.inl ?_) n (by simpa using hn)
  · fin_cases x <;> simp
  · simp [Fin.sum_univ_four]; norm_num
  · fin_cases x <;> simp <;> norm_num
  · simp [wordProb]; norm_num
  · obtain rfl : j = 1 := by omega
    simp [selfOverlap]
  · simp [selfOverlap, wordProb]
  · simp [deficit, e, selfOverlap, wordProb]; norm_num

#print axioms law_ordering_dominance
#print axioms law_ordering_of_dominance

end Litt
