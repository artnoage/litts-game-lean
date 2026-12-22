module

public import Litt.Laws

@[expose] public section

/-!
# The five intermediate statements of the proof

All series are over `ℝ`. `L = 1 - z`, `S = π z^ℓ`, `a, b, u, v` are the weighted overlap series.
Parts A and B are combinatorics of strings, part C is algebra of series, part D is the comparison
by weighted partial sums, part E estimates overlaps of words.
This file contains statements only; each part is proved in the file of the same name.
-/

open PowerSeries

namespace Litt

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Every coefficient is nonnegative. -/
def NN (f : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ coeff n f

/-- Every coefficient is positive. -/
def Pos (f : PowerSeries ℝ) : Prop := ∀ n, 0 < coeff n f

/-- Overlap series `o_{VW}`: the coefficient at shift `j`, `1 ≤ j < ℓ`, is the probability of the last `j`
letters of `W` if the suffix of `V` after `j` letters is a prefix of `W`, and `0` otherwise. -/
noncomputable def ov (p : α → ℝ) (V W : List α) : PowerSeries ℝ :=
  PowerSeries.mk fun j =>
    if 1 ≤ j ∧ j < W.length ∧ V.drop j = W.take (W.length - j)
    then wordProb p (W.drop (W.length - j)) else 0

/-- `S = π z^ℓ`. -/
noncomputable def Sser (p : α → ℝ) (W : List α) : PowerSeries ℝ :=
  C (wordProb p W) * (X : PowerSeries ℝ) ^ W.length

section algebra
variable (a b u v S : PowerSeries ℝ)
noncomputable def Lser : PowerSeries ℝ := 1 - X
noncomputable def Rser : PowerSeries ℝ := 1 + a + b - u - v
noncomputable def Eser : PowerSeries ℝ := 1 + a + b + a * b - u * v
noncomputable def Gser : PowerSeries ℝ := 1 + a + b + 2 * (a * b) - 2 * (u * v)
/-- `P` of the paper; with `a` and `b` exchanged it belongs to the other player. -/
noncomputable def Pser : PowerSeries ℝ := a + a * b - u * v
noncomputable def Dser : PowerSeries ℝ := Lser * Eser a b u v + S * (1 + Rser a b u v)
noncomputable def Cser : PowerSeries ℝ := Lser * Gser a b u v + 2 * S * Rser a b u v
/-- The product `D U`. -/
noncomputable def DU : PowerSeries ℝ := Lser * Pser a b u v + S * Rser a b u v
/-- The product `D V`. -/
noncomputable def DV : PowerSeries ℝ := Lser * Pser b a u v + S * Rser a b u v
end algebra

/-- Probability that `N_B - N_A = k` after `n` letters. -/
noncomputable def scoreProb (p : α → ℝ) (A B : List α) (n : ℕ) (k : ℤ) : ℝ :=
  ∑ s : Fin n → α with (occ B (List.ofFn s) : ℤ) - occ A (List.ofFn s) = k, ∏ i, p (s i)

/-- Generating function in the horizon of the probabilities of score `k`. -/
noncomputable def Psi (p : α → ℝ) (A B : List α) (k : ℤ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => scoreProb p A B n k

/-- PART A. The three-term recurrence in the score. It holds for every law. -/
def PartA : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), ∑ x, p x = 1 →
    ∀ A B : List α, A ≠ B → A.length = B.length → wordProb p A = wordProb p B →
      let a := ov p A A; let b := ov p B B; let u := ov p A B; let v := ov p B A; let S := Sser p A
      ∀ k : ℤ, Cser a b u v S * Psi p A B k - DU a b u v S * Psi p A B (k + 1)
          - DV a b u v S * Psi p A B (k - 1)
        = if k = 0 then Gser a b u v else if k = -1 then - Pser a b u v
          else if k = 1 then - Pser b a u v else 0

/-- PART B. First-passage series between displayed words: nonnegative, without constant term. -/
def PartB : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p →
    ∀ A B : List α, A ≠ B → A.length = B.length → wordProb p A = wordProb p B →
      let a := ov p A A; let b := ov p B B; let u := ov p A B; let v := ov p B A; let S := Sser p A
      ∃ U V F F' : PowerSeries ℝ, NN U ∧ NN V ∧ NN F ∧ NN F' ∧
        constantCoeff U = 0 ∧ constantCoeff V = 0 ∧ constantCoeff F = 0 ∧ constantCoeff F' = 0 ∧
        Dser a b u v S * U = DU a b u v S ∧ Dser a b u v S * V = DV a b u v S ∧
        Dser a b u v S * F = Lser * u + S ∧ Dser a b u v S * F' = Lser * v + S

/-- Sum over positive indices of a family with `coeff n (Ψ k) = 0` for `k > n`. -/
noncomputable def posPart (Ψ : ℤ → PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ k ∈ Finset.Icc 1 n, coeff n (Ψ k)

/-- PART C. From the recurrence to the lead and the margin. Pure algebra of power series. -/
def PartC : Prop :=
  ∀ a b u v S U V F F' : PowerSeries ℝ,
    constantCoeff a = 0 → constantCoeff b = 0 → constantCoeff u = 0 → constantCoeff v = 0 →
    constantCoeff S = 0 → NN U → NN V → NN F → NN F' →
    constantCoeff U = 0 → constantCoeff V = 0 → constantCoeff F = 0 → constantCoeff F' = 0 →
    Dser a b u v S * U = DU a b u v S → Dser a b u v S * V = DV a b u v S →
    Dser a b u v S * F = Lser * u + S → Dser a b u v S * F' = Lser * v + S →
    ∀ Ψ : ℤ → PowerSeries ℝ, (∀ (k : ℤ) (n : ℕ), (n : ℤ) < |k| → coeff n (Ψ k) = 0) →
      (∀ k : ℤ, Cser a b u v S * Ψ k - DU a b u v S * Ψ (k + 1) - DV a b u v S * Ψ (k - 1)
        = if k = 0 then Gser a b u v else if k = -1 then - Pser a b u v
          else if k = 1 then - Pser b a u v else 0) →
      ∃ H K y : PowerSeries ℝ, NN H ∧ NN K ∧ NN y ∧ constantCoeff H = 1 ∧ constantCoeff K = 1 ∧
        Dser a b u v S ^ 2 * (posPart Ψ - posPart fun k => Ψ (-k))
          = S * (a - b) * Rser a b u v * K * H ∧
        Cser a b u v S * Dser a b u v S * (1 - 2 * Lser * posPart Ψ)
          = Lser * (Gser a b u v * Dser a b u v S
              + 2 * S * Rser a b u v * (1 - a + b) * K * y)

/-- Partial sums at `ρ`. -/
noncomputable def psum (ρ : ℝ) (f : PowerSeries ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), coeff j f * ρ ^ j

/-- PART D. Comparison by partial sums at one point. `pa, pb, pu, pv` bound the overlap series at `ρ`. -/
def PartD : Prop :=
  ∀ (a b u v : PowerSeries ℝ) (π ρ pa pb pu pv : ℝ) (l : ℕ), NN a → NN b → NN u → NN v →
    constantCoeff a = 0 → constantCoeff b = 0 → constantCoeff u = 0 → constantCoeff v = 0 →
    0 < π → 2 ≤ l → 1 < ρ → 1 - ρ + 2 * π * ρ ^ l ≤ 0 →
    (∀ n, psum ρ a n ≤ pa) → (∀ n, psum ρ b n ≤ pb) → (∀ n, psum ρ u n ≤ pu) → (∀ n, psum ρ v n ≤ pv) →
    pu + pv + 2 * pa * pb ≤ 1 → pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1 →
    let S := C π * (X : PowerSeries ℝ) ^ l
    Pos (Rser a b u v * (Dser a b u v S)⁻¹) ∧
    Pos (Gser a b u v * (Cser a b u v S)⁻¹) ∧
    NN (Rser a b u v * (Cser a b u v S)⁻¹) ∧
    ∀ f : PowerSeries ℝ, (∀ n, 0 ≤ psum ρ (f * (Eser a b u v)⁻¹) n) → NN (f * (Dser a b u v S)⁻¹)

/-- PART E. Overlap estimates for a law with letter probabilities at most `1/3`. -/
def PartE : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p → (∀ x, p x ≤ 1 / 3) →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B → ov p A A ≠ ov p B B →
      let a := ov p A A; let b := ov p B B; let u := ov p A B; let v := ov p B A
      2 ≤ A.length ∧ ∃ ρ pa pb pu pv : ℝ, 1 < ρ ∧ 1 - ρ + 2 * wordProb p A * ρ ^ A.length ≤ 0 ∧
        (∀ n, psum ρ a n ≤ pa) ∧ (∀ n, psum ρ b n ≤ pb) ∧ (∀ n, psum ρ u n ≤ pu) ∧ (∀ n, psum ρ v n ≤ pv) ∧
        pu + pv + 2 * pa * pb ≤ 1 ∧ pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1 ∧
        (∀ n, 0 ≤ psum ρ (Eser a b u v)⁻¹ n) ∧
        (∀ n, 0 ≤ psum ρ ((1 - a + b) * (Eser a b u v)⁻¹) n) ∧
        (∀ n, 0 ≤ psum ρ ((1 + a - b) * (Eser a b u v)⁻¹) n) ∧
        ((∀ x y, p x = p y) → ∀ s (g : PowerSeries ℝ), 0 < coeff s (a - b) →
          a - b = C (coeff s (a - b)) * X ^ s * g → ∀ n, 0 ≤ psum ρ (g * (Eser a b u v)⁻¹) n)

end Litt
