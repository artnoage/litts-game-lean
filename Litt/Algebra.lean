import Litt.Core
open PowerSeries Finset
namespace Litt
/-- Part A, elimination: three linear relations give the recurrence. `f k`: total series at score `k`;
`x k`, `y k`: strings ending in `A`, in `B`, with final score `k`. -/
theorem partA_elim (a b u v S : PowerSeries ℝ) (f x y : ℤ → PowerSeries ℝ)
    (e1 : ∀ k, Lser * f k = (if k = 0 then 1 else 0) - (x (k-1) - x k) - (y (k+1) - y k))
    (e2 : ∀ k, S * f k = x k + (x (k-1) - x k) * (1 + a) + (y (k+1) - y k) * v)
    (e3 : ∀ k, S * f k = y k + (x (k-1) - x k) * u + (y (k+1) - y k) * (1 + b)) (k : ℤ) :
    Cser a b u v S * f k - DU a b u v S * f (k + 1) - DV a b u v S * f (k - 1)
      = if k = 0 then Gser a b u v else if k = -1 then - Pser a b u v
          else if k = 1 then - Pser b a u v else 0 := by
  have q : ∀ i j m : ℤ, i = j → x i = x j ∧ y i = y j := fun i j _ h => by rw [h]; exact ⟨rfl, rfl⟩
  have a0 := e1 k; have a1 := e1 (k+1); have a2 := e1 (k-1)
  have b0 := e2 k; have b1 := e2 (k+1); have b2 := e2 (k-1)
  have c0 := e3 k; have c1 := e3 (k+1); have c2 := e3 (k-1)
  rw [show k + 1 - 1 = k by ring] at a1 b1 c1
  rw [show k - 1 + 1 = k by ring] at a2 b2 c2
  have r1 : (if k = 0 then Gser a b u v else if k = -1 then - Pser a b u v
          else if k = 1 then - Pser b a u v else 0) = Gser a b u v * (if k = 0 then 1 else 0)
          - Pser a b u v * (if k + 1 = 0 then 1 else 0) - Pser b a u v * (if k - 1 = 0 then 1 else 0) := by
    split_ifs <;> first | omega | simp
  rw [r1]
  unfold Cser DU DV Gser Pser Rser
  unfold Lser at *
  -- multipliers: the first column of the adjugate
  linear_combination (1+a+b+2*(a*b)-2*(u*v)) * a0 - (a+a*b-u*v) * a1 - (b+b*a-u*v) * a2
    + (-1 + 2*(1+b) - 2*u) * b0 + (-(1+b) + u) * b1 + (-b + u) * b2
    + (-1 + 2*(1+a) - 2*v) * c0 + (1 - (1+a) + v) * c1 + (-(1+a) + v) * c2

section
variable {α : Type} [Fintype α] [DecidableEq α]
/-- Strings of length `n` that end in `W` and have final score `k`. -/
noncomputable def endPsi (p : α → ℝ) (A B W : List α) (k : ℤ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => ∑ s : Fin n → α with
    (W <:+ List.ofFn s ∧ (occ B (List.ofFn s) : ℤ) - occ A (List.ofFn s) = k), ∏ i, p (s i)
end

/-- A1: append one letter. -/
def PartA1 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), ∑ x, p x = 1 →
    ∀ A B : List α, A ≠ B → A.length = B.length → ∀ k : ℤ,
      let x := endPsi p A B A; let y := endPsi p A B B
      Lser * Psi p A B k = (if k = 0 then 1 else 0) - (x (k-1) - x k) - (y (k+1) - y k)

/-- A2: append a whole word `W ∈ {A, B}`. -/
def PartA2 : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ),
    ∀ A B W : List α, A ≠ B → A.length = B.length → W = A ∨ W = B → ∀ k : ℤ,
      let x := endPsi p A B A; let y := endPsi p A B B
      Sser p W * Psi p A B k = endPsi p A B W k
        + (x (k-1) - x k) * ((if A = W then 1 else 0) + ov p A W)
        + (y (k+1) - y k) * ((if B = W then 1 else 0) + ov p B W)

theorem partA_of (h1 : PartA1) (h2 : PartA2) : PartA := by
  intro α _ _ p hp A B hne hl hw a b u v S k
  have hS : Sser p B = Sser p A := by rw [Sser, Sser, hw, hl]
  refine partA_elim a b u v S (Psi p A B) (endPsi p A B A) (endPsi p A B B)
    (h1 α p hp A B hne hl) (fun k => ?_) (fun k => ?_) k
  · have := h2 α p A B A hne hl (Or.inl rfl) k
    simpa [hne.symm] using this
  · have := h2 α p A B B hne hl (Or.inr rfl) k
    rw [hS] at this; simpa [hne, add_assoc] using this

/-- Part B, algebra: the first-passage equations, multiplied by `L`, give the four quotients. -/
theorem partB_alg (a b u v S U V F F' : PowerSeries ℝ)
    (h1 : Lser * (1 + a) + S = Lser + U * (Lser * (1 + a) + S) + F * (Lser * v + S))
    (h2 : Lser * u + S = U * (Lser * u + S) + F * (Lser * (1 + b) + S))
    (h3 : Lser * v + S = F' * (Lser * (1 + a) + S) + V * (Lser * v + S))
    (h4 : Lser * (1 + b) + S = Lser + F' * (Lser * u + S) + V * (Lser * (1 + b) + S)) :
    Dser a b u v S * U = DU a b u v S ∧ Dser a b u v S * V = DV a b u v S ∧
    Dser a b u v S * F = Lser * u + S ∧ Dser a b u v S * F' = Lser * v + S := by
  have Lne : (Lser : PowerSeries ℝ) ≠ 0 := by
    intro h; have := congrArg constantCoeff h; simp [Lser] at this
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply mul_left_cancel₀ Lne <;>
    simp only [Dser, DU, DV, Eser, Pser, Rser]
  · linear_combination (Lser * v + S) * h2 - (Lser * (1 + b) + S) * h1
  · linear_combination (Lser * u + S) * h3 - (Lser * (1 + a) + S) * h4
  · linear_combination (Lser * u + S) * h1 - (Lser * (1 + a) + S) * h2
  · linear_combination (Lser * v + S) * h4 - (Lser * (1 + b) + S) * h3
#print axioms partA_of
#print axioms partB_alg
end Litt
