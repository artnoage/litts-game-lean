module

public import Mathlib

@[expose] public section

/-!
# Finite-horizon win probabilities in Litt's game

Alice and Bob choose words `A` and `B` of the same length `ℓ`. A string of `n` independent letters is drawn and each player scores
one point for every occurrence of their word, overlaps included. The player with strictly more points wins.

For uniform letters everything is stated with exact numbers of strings: a probability is a count divided by `q ^ n`, where `q` is
the size of the alphabet. The main theorem is `LittGame.finite_horizon` together with `LittGame.fair`. For `q = 2` it contains
Conjecture 2 of Basdevant, Hénard, Maurel-Segala and Singh, *On cases where Litt's game is fair*, C. R. Math. 363 (2025), 977-984
(Conjecture 1 in arXiv:2406.20049v2). `LittGame.fair` was known: for `q = 2` it follows from Theorem 1 of that paper, whose
argument extends to every finite alphabet by Remark 1.2 of Janson, Nica and Segert, *The generalized Alice HH vs Bob HT problem*,
arXiv:2503.19035.

The remaining theorems hold for independent letters with an arbitrary positive law `p`, for two words of equal length and equal
probability. The paper is arXiv:2612.29309v2; each theorem names its counterpart there.
-/

namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ## Uniform letters -/

/-- Number of occurrences of `w` in `s`, overlaps included: the number of suffixes of `s` that start with `w`. -/
def occ (w s : List α) : ℕ := s.tails.countP (fun t => w.isPrefixOf t)

/-- Number of strings of length `n` in which `X` occurs strictly more often than `Y`. -/
def wins (X Y : List α) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n → α => occ Y (List.ofFn s) < occ X (List.ofFn s)).card

/-- Number of strings of length `n` in which `X` occurs at least as often as `Y`. -/
def winsOrTies (X Y : List α) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun s : Fin n → α => occ Y (List.ofFn s) ≤ occ X (List.ofFn s)).card

/-- Lengths of the nonempty borders of `w`, the full length included. The published source uses proper borders
`k ≤ ℓ - 1`. For words of equal length this changes neither the order of the autocorrelations nor the
symmetric difference. -/
def borders (w : List α) : Finset ℕ :=
  (Finset.Icc 1 w.length).filter fun k => w.take k = w.drop (w.length - k)

/-- The autocorrelation number `[w|w] = ∑ q ^ k` over border lengths `k`, where `q` is the alphabet size. -/
def autocorr (w : List α) : ℕ := ∑ k ∈ borders w, Fintype.card α ^ k

/-- The first horizon at which the two win counts differ: `2ℓ - max (Cor A ∆ Cor B)`.
Meaningful only when the border sets differ; otherwise the value is `2ℓ`. -/
def firstHorizon (A B : List α) : ℕ := 2 * A.length - (symmDiff (borders A) (borders B)).sup id

/-! ## Letters with an arbitrary law -/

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

/-- Probability that, in `n` independent letters with law `p`, the word `A` occurs exactly `i` times
and the word `B` exactly `j` times. -/
noncomputable def jointProb (p : α → ℝ) (A B : List α) (n i j : ℕ) : ℝ :=
  ∑ s : Fin n → α with occ A (List.ofFn s) = i ∧ occ B (List.ofFn s) = j, ∏ k, p (s k)

/-- `E (N_X - N_Y - m)^+` in `n` independent letters with law `p`
(the subtractions are truncated at zero). -/
noncomputable def excessMean (p : α → ℝ) (X Y : List α) (n m : ℕ) : ℝ :=
  ∑ s : Fin n → α, ((occ X (List.ofFn s) - occ Y (List.ofFn s) - m : ℕ) : ℝ) * ∏ i, p (s i)

/-- `E f((N_X - N_Y)^+)`. -/
noncomputable def marginMean (p : α → ℝ) (f : ℕ → ℝ) (X Y : List α) (n : ℕ) : ℝ :=
  ∑ s : Fin n → α, f (occ X (List.ofFn s) - occ Y (List.ofFn s)) * ∏ i, p (s i)

end Litt

open Litt

/-! ## Theorems -/

/-- **Main theorem, unequal autocorrelations** (Theorem 1). On every finite alphabet, let `A` have the larger autocorrelation, and let
`n₀ = firstHorizon A B`. Up to length `n₀ - 1` both words win for equally many strings. From `n₀` on `B` wins for strictly more
strings, and at `n₀` for exactly one more. At every length `B` wins with probability below one half, and `A` wins or ties with
probability above one half. -/
theorem LittGame.finite_horizon (α : Type*) [Fintype α] [DecidableEq α]
    (A B : List α) (hl : A.length = B.length) (h : autocorr B < autocorr A) :
    (∀ n < firstHorizon A B, wins A B n = wins B A n) ∧
    (∀ n, firstHorizon A B ≤ n → wins A B n < wins B A n) ∧
    wins B A (firstHorizon A B) = wins A B (firstHorizon A B) + 1 ∧
    (∀ n, 2 * wins B A n < Fintype.card α ^ n) ∧
    (∀ n, Fintype.card α ^ n < 2 * winsOrTies A B n) := by
  sorry

/-- **Main theorem, equal autocorrelations** (Theorem 1). Both words win for equally many strings, at every length. -/
theorem LittGame.fair (α : Type*) [Fintype α] [DecidableEq α]
    (A B : List α) (hl : A.length = B.length) (h : autocorr A = autocorr B) (n : ℕ) :
    wins A B n = wins B A n := by
  sorry

/-- If the weighted self-overlaps of the two words agree, the pair of counts has a symmetric law (Proposition 3). -/
theorem LittGame.law_exchangeable (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (h : ∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j)
    (n i j : ℕ) :
    jointProb p A B n i j = jointProb p A B n j i := by
  sorry

/-- If the weighted self-overlaps of the two words agree, the two win probabilities agree at every length (Proposition 4, first part). -/
theorem LittGame.law_fair (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (h : ∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j)
    (n : ℕ) :
    winProb p A B n = winProb p B A n := by
  sorry

/-- Let `s` be the first shift at which the weighted self-overlaps differ. The win probabilities agree up to length `ℓ + s - 1`,
and at length `ℓ + s` their difference is given exactly (Proposition 4, second part). -/
theorem LittGame.law_first_difference (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (s : ℕ) (hs : 1 ≤ s) (hs' : s < A.length) (h : ∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j)
    (hne : selfOverlap p A s ≠ selfOverlap p B s) :
    (∀ n < A.length + s, winProb p A B n = winProb p B A n) ∧
    winProb p B A (A.length + s) - winProb p A B (A.length + s) = wordProb p A * (selfOverlap p A s - selfOverlap p B s) := by
  sorry

/-- If no letter has probability above `1/3`, neither word wins with probability one half or more. This is Theorem 25 under an
additional condition on the letters. The paper removes the condition by a proof that is not formalized. -/
theorem LittGame.law_half (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (h : ∀ x, p x ≤ 1 / 3) (A B : List α) (hne : A ≠ B) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) (n : ℕ) :
    winProb p A B n < 1 / 2 := by
  sorry

/-- The word that wins less often wins by more. Suppose that for every length `i ≤ n` the probability that `B` wins is at least the
probability that `A` wins. Then at length `n` the expected excess of the lead of `A` over any level `m` is at least that of `B`
(Theorem 28). The assumption concerns the probabilities `winProb`, not the scores in a single random string. -/
theorem LittGame.law_excess (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (n : ℕ) (h : ∀ i ≤ n, winProb p A B i ≤ winProb p B A i) (m : ℕ) :
    excessMean p B A n m ≤ excessMean p A B n m := by
  sorry

/-- The same comparison, under the same assumption on the win probabilities at all lengths `i ≤ n`, for a function `f` that is convex
on the natural numbers with `f 0 = 0`, with the additional term from the proof of Theorem 28. For `f k = k ^ 2` this term is twice the difference of the win probabilities. -/
theorem LittGame.law_convex (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (n : ℕ) (h : ∀ i ≤ n, winProb p A B i ≤ winProb p B A i)
    (f : ℕ → ℝ) (h0 : f 0 = 0) (hf : ∀ j, 1 ≤ j → 2 * f j ≤ f (j + 1) + f (j - 1)) :
    marginMean p f B A n + (f 2 - 2 * f 1) * (winProb p B A n - winProb p A B n) ≤ marginMean p f A B n := by
  sorry
