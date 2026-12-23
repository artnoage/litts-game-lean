module

public import Litt

@[expose] public section

/-! The theorems of `Challenge.lean`, deduced from the library `Litt`. -/

open Litt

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
    (∀ n, Fintype.card α ^ n < 2 * winsOrTies A B n) := (Litt.Unified.uniform α).1 A B hl h

/-- **Main theorem, equal autocorrelations** (Theorem 1). Both words win for equally many strings, at every length. -/
theorem LittGame.fair (α : Type*) [Fintype α] [DecidableEq α]
    (A B : List α) (hl : A.length = B.length) (h : autocorr A = autocorr B) (n : ℕ) :
    wins A B n = wins B A n := (Litt.Unified.uniform α).2 A B hl h n

/-- If the weighted self-overlaps of the two words agree, the pair of counts has a symmetric law (Proposition 3). -/
theorem LittGame.law_exchangeable (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (h : ∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j)
    (n i j : ℕ) :
    jointProb p A B n i j = jointProb p A B n j i := Litt.law_exchangeable α p hp A B hl hw h n i j

/-- If the weighted self-overlaps of the two words agree, the two win probabilities agree at every length (Proposition 4, first part). -/
theorem LittGame.law_fair (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (h : ∀ j, 1 ≤ j → j < A.length → selfOverlap p A j = selfOverlap p B j)
    (n : ℕ) :
    winProb p A B n = winProb p B A n := Litt.law_fair α p hp A B hl hw h n

/-- Let `s` be the first shift at which the weighted self-overlaps differ. The win probabilities agree up to length `ℓ + s - 1`,
and at length `ℓ + s` their difference is given exactly (Proposition 4, second part). -/
theorem LittGame.law_first_difference (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (s : ℕ) (hs : 1 ≤ s) (hs' : s < A.length) (h : ∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j)
    (hne : selfOverlap p A s ≠ selfOverlap p B s) :
    (∀ n < A.length + s, winProb p A B n = winProb p B A n) ∧
    winProb p B A (A.length + s) - winProb p A B (A.length + s) = wordProb p A * (selfOverlap p A s - selfOverlap p B s) := Litt.law_first_difference α p hp A B hl hw s hs hs' h hne

/-- If no letter has probability above `1/3`, neither word wins with probability one half or more. This is Theorem 25 under an
additional condition on the letters. The paper removes the condition by a proof that is not formalized. -/
theorem LittGame.law_half (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (h : ∀ x, p x ≤ 1 / 3) (A B : List α) (hne : A ≠ B) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B) (n : ℕ) :
    winProb p A B n < 1 / 2 := Litt.law_half α p hp h A B hne hl hw n

/-- The word that wins less often wins by more. Suppose that for every length `i ≤ n` the probability that `B` wins is at least the
probability that `A` wins. Then at length `n` the expected excess of the lead of `A` over any level `m` is at least that of `B`
(Theorem 28). The assumption concerns the probabilities `winProb`, not the scores in a single random string. -/
theorem LittGame.law_excess (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (n : ℕ) (h : ∀ i ≤ n, winProb p A B i ≤ winProb p B A i) (m : ℕ) :
    excessMean p B A n m ≤ excessMean p A B n m := Litt.law_excess α p hp A B hl hw n h m

/-- The same comparison, under the same assumption on the win probabilities at all lengths `i ≤ n`, for a function `f` that is convex
on the natural numbers with `f 0 = 0`, with the additional term from the proof of Theorem 28. For `f k = k ^ 2` this term is twice the difference of the win probabilities. -/
theorem LittGame.law_convex (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ) (hp : IsLaw p)
    (A B : List α) (hl : A.length = B.length) (hw : wordProb p A = wordProb p B)
    (n : ℕ) (h : ∀ i ≤ n, winProb p A B i ≤ winProb p B A i)
    (f : ℕ → ℝ) (h0 : f 0 = 0) (hf : ∀ j, 1 ≤ j → 2 * f j ≤ f (j + 1) + f (j - 1)) :
    marginMean p f B A n + (f 2 - 2 * f 1) * (winProb p B A n - winProb p A B n) ≤ marginMean p f A B n := Litt.law_convex α p hp A B hl hw n h f h0 hf
