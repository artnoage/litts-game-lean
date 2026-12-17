import Litt.PartA
import Litt.PartB
import Litt.PartD
import Litt.PartE
import Litt.Assembly
import Litt.JointA

/-!
# Main theorems, without hypotheses

* `litt_large_alphabet`: the finite-horizon theorem for uniform letters on at least three symbols.
* `litt_fair`: equal autocorrelations give equal win counts, on every finite alphabet.
* `law_fair`, `law_first_difference`: every letter law, words of equal length and probability.
* `law_half`, `law_ordering`: letter probabilities at most `1/3`.
* `law_exchangeable`: equal weighted self-overlaps make the two counts exchangeable, for every letter law.

The theorem `TargetCoin` for the fair coin is proved in `Litt/CoinFinal.lean`.
-/

namespace Litt

theorem litt_large_alphabet : TargetLarge := targetLarge partA partB partC partD partE
theorem litt_fair : TargetFair := targetFair partA partB partC
theorem law_fair : LawFair := lawFair partA partB partC
theorem law_first_difference : LawFirstDifference := lawFirstDifference partA partB partC
theorem law_half : LawHalf := lawHalf partA partB partC partD partE
theorem law_ordering : LawOrdering := lawOrdering partA partB partC partD partE
theorem law_exchangeable : LawExchangeable := lawExchangeable

-- the statements, unfolded by hand, to guard against a changed definition
example (α : Type) [Fintype α] [DecidableEq α] (h : 3 ≤ Fintype.card α) (A B : List α)
    (hl : A.length = B.length) (hc : autocorr B < autocorr A) (n : ℕ) (hn : firstHorizon A B ≤ n) :
    wins A B n < wins B A n ∧ 2 * wins B A n < Fintype.card α ^ n :=
  ⟨(litt_large_alphabet α h A B hl hc).2.1 n hn, (litt_large_alphabet α h A B hl hc).2.2.2.1 n⟩

#print axioms litt_large_alphabet
#print axioms litt_fair
#print axioms law_fair
#print axioms law_first_difference
#print axioms law_half
#print axioms law_ordering
#print axioms law_exchangeable

end Litt
