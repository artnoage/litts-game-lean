import Litt.Unified.Comparison
import Litt.CoinLong

/-!
# Binary radius from the new one-point comparison

`regularChecks` feeds `Coin.Long.Checks` into `regularAt`, giving both
strict inequalities `G/C₀ > 0` and `R/C₀ > 0` at the test radius.  `binaryRadius`
then proves `Data.Regular` for every nonconstant binary pair of length at
least five, using `checks_long` for length at least eight and the existing
short-series estimates for lengths five to seven.
-/

open PowerSeries Finset

namespace Litt

namespace Unified

open Coin Coin.Long

/-- A `Checks` instance at radius `r` gives strict positivity of both
`G/C₀` and `R/C₀` in probability normalization. -/
theorem regularChecks {r : ℝ} {A B : Word} {i : ℕ}
    (hl : A.length = B.length) (hl' : 2 ≤ A.length)
    (e : First (mask A A) (mask B B) i)
    (r1 : 1 < 2 * r) (rd : 1 - 2 * r + 2 * r ^ A.length ≤ 0)
    (test : Checks r A B i) :
    let d := data A B
    Pos (d.G * d.C₀⁻¹) ∧ Pos (d.R * d.C₀⁻¹) := by
  have _ := e
  have hr : 0 < r := by linarith
  have hp : IsLaw (unif (Fin 2)) := unif_law (by simp)
  have he : 1 - 2 * r + 2 * wordProb (unif (Fin 2)) A * (2 * r) ^ A.length ≤ 0 := by
    rw [wordProb_unif, Fintype.card_fin, Nat.cast_ofNat, mul_assoc 2, ← mul_pow,
      show (2 : ℝ)⁻¹ * (2 * r) = r by ring]
    exact rd
  have hreg := regularAt (ov (unif (Fin 2)) A A) (ov (unif (Fin 2)) B B)
    (ov (unif (Fin 2)) A B) (ov (unif (Fin 2)) B A)
    (wordProb (unif (Fin 2)) A) (2 * r)
    (wt r (mask A A)) (wt r (mask B B)) (wt r (mask A B)) (wt r (mask B A))
    A.length
    (o_nn A A) (o_nn B B) (o_nn A B) (o_nn B A)
    (o_zero ..) (o_zero ..) (o_zero ..) (o_zero ..)
    (wordProb_pos hp A) hl' r1 he
    (psum_o rfl hr.le) (psum_o rfl hr.le) (psum_o hl hr.le) (psum_o hl.symm hr.le)
    test.one test.two
  simpa [data, Data.G, Data.R, Data.C₀, Sser, o] using hreg

/-- Stronger conclusion for all nonexceptional pairs: both `G/C₀` and `R/C₀`
are coefficientwise strictly positive. -/
theorem binaryRadiusPos {A B : Word} (ho : Ordered A B) (nc : ¬ HasConstant A B)
    (hn : 5 ≤ A.length)
    (hnot : ¬ Small.skip A.length
      (Litt.Coin.Short.shifts A A) (Litt.Coin.Short.shifts B B)
      (Litt.Coin.Short.shifts A B) (Litt.Coin.Short.shifts B A)) :
    let d := data A B
    Pos (d.G * d.C₀⁻¹) ∧ Pos (d.R * d.C₀⁻¹) := by
  rcases lt_or_ge A.length 8 with hlt | hge
  · obtain ⟨i, e⟩ := first_of_ordered ho
    have pick : ∃ p q : ℕ, 0 < q ∧ Small.valid p q A.length = true ∧
        1 < 2 * (p / (q : ℝ)) ∧
        1 - 2 * (p / (q : ℝ)) + 2 * (p / (q : ℝ)) ^ A.length ≤ 0 := by
      interval_cases A.length
      · exact ⟨16, 29, by decide, Small.five, by norm_num, by norm_num⟩
      · exact ⟨13, 25, by decide, Small.six, by norm_num, by norm_num⟩
      · exact ⟨64, 125, by decide, Small.seven, by norm_num, by norm_num⟩
    obtain ⟨p, q, hq, hv, r1, rd⟩ := pick
    rcases Small.scale ho nc (by omega) e hq hv with test | hs
    · exact regularChecks ho.1 (by omega) e r1 rd test
    · exact absurd hs hnot
  · obtain ⟨s, e⟩ := first_of_ordered ho
    obtain ⟨r, hr, h0, h1⟩ := radius_exists hge
    have test := checks_long hr h1 ho.1 hge nc e
    exact regularChecks ho.1 (by omega) e (by linarith [hr.lo]) h0 test

#print axioms binaryRadiusPos

/-- Weak form needed by the existing final assembly: `G/C₀` is strictly
positive and `R/C₀` is nonnegative. -/
theorem binaryRadius {A B : Word} (ho : Ordered A B) (nc : ¬ HasConstant A B)
    (hn : 5 ≤ A.length) :
    let d := data A B
    d.Regular := by
  rcases lt_or_ge A.length 8 with hlt | hge
  · exact (Coin.Long.Small.small ho nc hn (by omega)).2.2.2
  · obtain ⟨s, e⟩ := first_of_ordered ho
    obtain ⟨r, hr, h0, h1⟩ := radius_exists hge
    have test := checks_long hr h1 ho.1 hge nc e
    have strong := regularChecks ho.1 (by omega) e (by linarith [hr.lo]) h0 test
    exact ⟨strong.1, strong.2.nn⟩

#print axioms regularChecks
#print axioms binaryRadius

end Unified

end Litt
