module

public import Litt.Unified.Walk

@[expose] public section

/-!
# Avoiding both words on a closed walk

Split all visits at the first displayed word. Subtracting these continuations leaves
exactly the walks that avoid both words, including their starting window. Counting
the removed closed walks with a marked position gives a logarithmic derivative.
-/

open PowerSeries Finset
namespace Litt.Unified
open FirstHit
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {l : ℕ}

/-- Visits to the last word from a history, with both targets forbidden. -/
def avoiding (p : α → ℝ) (A B W s : List α) : PowerSeries ℝ :=
  allHits p W s - (stopped p A B A s * allHits p W A + stopped p A B B s * allHits p W B)

variable {A B W s : List α} {p : α → ℝ}

theorem avoiding_hit (hne : A ≠ B) (hl : A.length = B.length) (hw : W.length = A.length)
    (h : A <:+ s ∨ B <:+ s) : avoiding p A B W s = 0 := by
  rw [avoiding, stopped_hit p A h, stopped_hit p B h]
  rcases h with ha | hb
  · have hb := exclusive hne hl ha
    rw [ite_eq_left ha, ite_eq_right hb, allHits_suffix p ha hw.symm]
    ring
  · have ha : ¬ A <:+ s := fun ha ↦ exclusive hne hl ha hb
    rw [ite_eq_right ha, ite_eq_left hb, allHits_suffix p hb (hl.symm.trans hw.symm)]
    ring

theorem avoiding_miss (hp : IsLaw p) (h : ¬ (A <:+ s ∨ B <:+ s)) :
    avoiding p A B W s = (if W <:+ s then 1 else 0) + step p (avoiding p A B W) s := by
  rw [avoiding, allHits_step p hp W s, stopped_miss p h (fun e ↦ h (.inl e)),
    stopped_miss p h (fun e ↦ h (.inr e)), ← step_linear, add_sub_assoc]
  simp only [step, avoiding, mul_sub, sum_sub_distrib]

theorem avoiding_nn (hp : IsLaw p) (hne : A ≠ B) (hl : A.length = B.length)
    (hw : W.length = A.length) (s : List α) : NN (avoiding p A B W s) := by
  intro n
  induction n generalizing s with
  | _ =>
    by_cases h : A <:+ s ∨ B <:+ s
    · rw [avoiding_hit hne hl hw h, map_zero]
    rw [avoiding_miss hp h, map_add]
    refine add_nonneg (by split <;> simp) ?_
    first
    | solve | simp [step, coeff_zero_X_mul]
    | rw [step_coeff]
      apply sum_nonneg
      intro x _
      exact mul_nonneg (hp.pos _).le (by solve_by_elim)

/-- The weight of closed, indexed walks of length n avoiding both targets. -/
def circle (p : α → ℝ) (A B : Window α l) (n : ℕ) : ℝ :=
  ∑ i : Window α l, coeff n (avoiding p A.val B.val i.val i.val)

variable (p) (A₀ B₀ : Window α l)

/-- Closed walks removed because the first forbidden window was x, with restart at y. -/
def removed (x y : Window α l) : PowerSeries ℝ :=
  ∑ i : Window α l, stopped p A₀.val B₀.val x.val i.val * visits p y i

/-- Split the second part of a marked walk at its first hit of either target. -/
theorem removed_pair (hp : IsLaw p) (hne : A₀ ≠ B₀) (y x : Window α l)
    (hx : x = A₀ ∨ x = B₀) :
    visits p A₀ x * removed p A₀ B₀ A₀ y + visits p B₀ x * removed p A₀ B₀ B₀ y =
      visits p y x + X * PowerSeries.derivative (visits p y x) := by
  rw [← split_walk p hp, removed, removed, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := split_hits p hp (A := A₀.val) (B := B₀.val) (W := x.val)
    (fun e ↦ hne (Subtype.ext e)) (A₀.property.trans B₀.property.symm)
    (hx.imp (congrArg Subtype.val) (congrArg Subtype.val)) i.val
  unfold visits
  rw [h]
  ring

def detVisits : PowerSeries ℝ :=
  visits p A₀ A₀ * visits p B₀ B₀ - visits p A₀ B₀ * visits p B₀ A₀

private theorem two_by_two (a b u v x y s t : PowerSeries ℝ)
    (ha : a * x + v * s = a + X * PowerSeries.derivative a)
    (hb : u * t + b * y = b + X * PowerSeries.derivative b)
    (hu : u * x + b * s = u + X * PowerSeries.derivative u)
    (hv : a * t + v * y = v + X * PowerSeries.derivative v) :
    (a * b - u * v) * (x + y - 2) = X * PowerSeries.derivative (a * b - u * v) := by
  rw [map_sub, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul]
  linear_combination b * ha + a * hb - v * hu - u * hv

theorem removed_trace (hp : IsLaw p) (hne : A₀ ≠ B₀) :
    detVisits p A₀ B₀ * (removed p A₀ B₀ A₀ A₀ + removed p A₀ B₀ B₀ B₀ - 2) =
      X * PowerSeries.derivative (detVisits p A₀ B₀) := by
  exact two_by_two _ _ _ _ _ _ _ _
    (removed_pair p A₀ B₀ hp hne A₀ A₀ (.inl rfl))
    (removed_pair p A₀ B₀ hp hne B₀ B₀ (.inr rfl))
    (removed_pair p A₀ B₀ hp hne A₀ B₀ (.inr rfl))
    (removed_pair p A₀ B₀ hp hne B₀ A₀ (.inl rfl))

end
end Litt.Unified
