module

public import Litt.PartA
public import Litt.PartC
public import Litt.Joint

@[expose] public section

/-! The algebraic half of the joint exchangeability theorem.
Indices `(i, j) : ℤ × ℤ` are the two counts. -/

open Finset PowerSeries
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Litt

/-- The coefficient of `x y` in the denominator: `D (U V - Z)` of the paper. -/
noncomputable def Tser (a b u v S : PowerSeries ℝ) : PowerSeries ℝ :=
  Lser * (a * b - u * v) + S * (Rser a b u v - 1)

/-- Elimination: three linear relations give the four-term recurrence in the two counts.
`f i j`: all strings with counts `(i, j)`; `x i j`, `y i j`: those ending in `A`, in `B`. `δ` is arbitrary. -/
theorem joint_elim (a b u v S : PowerSeries ℝ) (f x y δ : ℤ → ℤ → PowerSeries ℝ)
    (e1 : ∀ i j, Lser * f i j = δ i j - (x (i + 1) j - x i j) - (y i (j + 1) - y i j))
    (e2 : ∀ i j, S * f i j = x i j + (x (i + 1) j - x i j) * (1 + a) + (y i (j + 1) - y i j) * v)
    (e3 : ∀ i j, S * f i j = y i j + (x (i + 1) j - x i j) * u + (y i (j + 1) - y i j) * (1 + b))
    (i j : ℤ) :
    Dser a b u v S * f i j - DU a b u v S * f (i - 1) j - DV a b u v S * f i (j - 1)
        + Tser a b u v S * f (i - 1) (j - 1)
      = Eser a b u v * δ i j - Pser a b u v * δ (i - 1) j - Pser b a u v * δ i (j - 1)
        + (a * b - u * v) * δ (i - 1) (j - 1) := by
  have a00 := e1 i j; have a10 := e1 (i - 1) j; have a01 := e1 i (j - 1); have a11 := e1 (i - 1) (j - 1)
  have b00 := e2 i j; have b10 := e2 (i - 1) j; have b01 := e2 i (j - 1); have b11 := e2 (i - 1) (j - 1)
  have c00 := e3 i j; have c10 := e3 (i - 1) j; have c01 := e3 i (j - 1); have c11 := e3 (i - 1) (j - 1)
  rw [show i - 1 + 1 = i by ring] at a10 a11 b10 b11 c10 c11
  rw [show j - 1 + 1 = j by ring] at a01 a11 b01 b11 c01 c11
  unfold Dser DU DV Tser Eser Pser Rser
  unfold Lser at *
  linear_combination (1 + a + b + a * b - u * v) * a00 - (a + a * b - u * v) * a10
    - (b + b * a - u * v) * a01 + (a * b - u * v) * a11
    + (1 + b - u) * (b00 - b10) + (u - b) * (b01 - b11)
    + (1 + a - v) * (c00 - c01) + (v - a) * (c10 - c11)

/-- Uniqueness for the four-term recurrence. -/
theorem rec_unique2 {D c1 c2 c3 : PowerSeries ℝ} (hD : constantCoeff D = 1) (h1 : constantCoeff c1 = 0)
    (h2 : constantCoeff c2 = 0) (h3 : constantCoeff c3 = 0) (h : ℤ → ℤ → PowerSeries ℝ)
    (hr : ∀ i j, D * h i j - c1 * h (i - 1) j - c2 * h i (j - 1) + c3 * h (i - 1) (j - 1) = 0)
    (i j : ℤ) : h i j = 0 := by
  refine eq_zero_of_dvd fun n => ?_
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    have e : h i j = h (i - 1) j * c1 + h i (j - 1) * c2 + h (i - 1) (j - 1) * (-c3) + h i j * (1 - D) := by
      linear_combination hr i j
    rw [e, pow_succ]
    exact dvd_add (dvd_add (dvd_add (mul_dvd_mul (ih _ _) (dvd_of_const h1))
      (mul_dvd_mul (ih _ _) (dvd_of_const h2))) (mul_dvd_mul (ih _ _) (dvd_of_const (by simp [h3]))))
      (mul_dvd_mul (ih _ _) (dvd_of_const (by simp [hD])))

/-- Equal self-overlap series: the three relations force `f i j = f j i`. The cross overlaps `u, v` are free. -/
theorem joint_symm (a u v S : PowerSeries ℝ) (ha : constantCoeff a = 0) (hu : constantCoeff u = 0)
    (hS : constantCoeff S = 0) (f x y : ℤ → ℤ → PowerSeries ℝ)
    (e1 : ∀ i j, Lser * f i j = (if i = 0 ∧ j = 0 then 1 else 0) - (x (i + 1) j - x i j) - (y i (j + 1) - y i j))
    (e2 : ∀ i j, S * f i j = x i j + (x (i + 1) j - x i j) * (1 + a) + (y i (j + 1) - y i j) * v)
    (e3 : ∀ i j, S * f i j = y i j + (x (i + 1) j - x i j) * u + (y i (j + 1) - y i j) * (1 + a))
    (i j : ℤ) : f i j = f j i := by
  have key := joint_elim a a u v S f x y (fun i j => if i = 0 ∧ j = 0 then 1 else 0) e1 e2 e3
  have hsym : ∀ i j : ℤ, (if i = 0 ∧ j = 0 then (1 : PowerSeries ℝ) else 0) = if j = 0 ∧ i = 0 then 1 else 0 :=
    fun i j => if_congr and_comm rfl rfl
  have hDV : DV a a u v S = DU a a u v S := rfl
  have h0 := rec_unique2 (D := Dser a a u v S) (c1 := DU a a u v S) (c2 := DU a a u v S)
    (c3 := Tser a a u v S) (D_const ha ha hu hS)
    (by simp [DU, Pser, Rser, Lser, ha, hu, hS]) (by simp [DU, Pser, Rser, Lser, ha, hu, hS])
    (by simp [Tser, Rser, Lser, ha, hu, hS]) (fun i j => f i j - f j i) (fun i j => by
      have k1 := key i j
      have k2 := key j i
      simp only [hsym j i, hsym (j - 1) i, hsym j (i - 1), hsym (j - 1) (i - 1), hDV] at k1 k2
      linear_combination k1 - k2) i j
  exact sub_eq_zero.1 h0


end Litt
