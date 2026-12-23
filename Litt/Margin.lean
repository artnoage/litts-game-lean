module

public import Litt.Laws

@[expose] public section

/-!
# Winning by a margin: target statements (step 5)

`B` wins more often, `A` wins by more. If at every length up to `n` the word `B` is at least as likely to win as `A`, then at length `n`
the expected amount by which `A` leads beyond any level `m` is at least the same quantity for `B`.
Equivalently, the winning margin of `A` dominates that of `B` in the convex order.
-/

namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `E (N_X - N_Y - m)^+` in `n` independent letters with law `p`
(the subtractions are truncated at zero). -/
noncomputable def excessMean (p : α → ℝ) (X Y : List α) (n m : ℕ) : ℝ :=
  ∑ s : Fin n → α, ((occ X (List.ofFn s) - occ Y (List.ofFn s) - m : ℕ) : ℝ) * ∏ i, p (s i)

/-- `E f((N_X - N_Y)^+)`. -/
noncomputable def marginMean (p : α → ℝ) (f : ℕ → ℝ) (X Y : List α) (n : ℕ) : ℝ :=
  ∑ s : Fin n → α, f (occ X (List.ofFn s) - occ Y (List.ofFn s)) * ∏ i, p (s i)

/-- Every law: if at every length up to `n` the word `B` is at least as likely to win as `A`, then `A` has the larger expected excess
over every level `m` at length `n`. For `m = 0` both sides are equal, since the means agree. -/
def LawExcess : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      ∀ n, (∀ i ≤ n, winProb p A B i ≤ winProb p B A i) →
        ∀ m, excessMean p B A n m ≤ excessMean p A B n m

/-- The same in terms of convex functions: for `f` convex on the natural numbers with `f 0 = 0`,
`E f((N_A - N_B)^+) - E f((N_B - N_A)^+)` is at least `(f 2 - 2 f 1)` times the lead of `B`. -/
def LawConvex : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      ∀ n, (∀ i ≤ n, winProb p A B i ≤ winProb p B A i) →
        ∀ f : ℕ → ℝ, f 0 = 0 → (∀ j, 1 ≤ j → 2 * f j ≤ f (j + 1) + f (j - 1)) →
          marginMean p f B A n + (f 2 - 2 * f 1) * (winProb p B A n - winProb p A B n)
            ≤ marginMean p f A B n

/-- Uniform letters on at least three symbols, in counts: summed over all strings of length `n`,
the excess of the word with the larger autocorrelation over any level `m` is the larger one. -/
def MarginLarge : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], 3 ≤ Fintype.card α →
    ∀ A B : List α, A.length = B.length → autocorr B < autocorr A →
      ∀ n m : ℕ,
        ∑ s : Fin n → α, (occ B (List.ofFn s) - occ A (List.ofFn s) - m)
          ≤ ∑ s : Fin n → α, (occ A (List.ofFn s) - occ B (List.ofFn s) - m)

end Litt
