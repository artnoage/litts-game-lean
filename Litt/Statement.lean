module

public import Mathlib

@[expose] public section

/-!
# Litt's game on a finite alphabet: definitions and target statements

Alice and Bob choose words `A` and `B` of the same length. A string of `n` letters is drawn uniformly
and each player scores one point per occurrence of their word, overlaps included.
Everything is stated with exact counts of strings, so no probability theory is needed:
a probability at horizon `n` is a count divided by `q ^ n`.
-/

namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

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

/-- The finite-horizon theorem for one alphabet `α`. For `card α = 2` this contains Conjecture 2 of
Basdevant, Hénard, Maurel-Segala and Singh (Conjecture 1 in arXiv:2406.20049v2). -/
def FiniteHorizon (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ A B : List α, A.length = B.length → autocorr B < autocorr A →
    (∀ n < firstHorizon A B, wins A B n = wins B A n) ∧
    (∀ n, firstHorizon A B ≤ n → wins A B n < wins B A n) ∧
    wins B A (firstHorizon A B) = wins A B (firstHorizon A B) + 1 ∧
    (∀ n, 2 * wins B A n < Fintype.card α ^ n) ∧
    (∀ n, Fintype.card α ^ n < 2 * winsOrTies A B n)

/-- Equal win counts for equal autocorrelations. For `card α = 2` this is the "in particular" part of
Theorem 1 of the same authors, which states that the joint law of the two counts is symmetric. -/
def Fair (α : Type*) [Fintype α] [DecidableEq α] : Prop :=
  ∀ A B : List α, A.length = B.length → autocorr A = autocorr B → ∀ n, wins A B n = wins B A n

/-- TARGET 1: alphabets with at least three letters. -/
def TargetLarge : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α], 3 ≤ Fintype.card α → FiniteHorizon α

/-- TARGET 2: fairness on every finite alphabet. -/
def TargetFair : Prop := ∀ (α : Type) [Fintype α] [DecidableEq α], Fair α

/-- TARGET 3: coins, the published conjecture. -/
def TargetCoin : Prop := FiniteHorizon (Fin 2)

end Litt
