import Litt.Unified.Kernel

/-!
# Positivity of the common factors

We use the same discounted return series for both comparisons. The two
extra factors in the lead have constant term one, so multiplication by
them preserves strict positivity. In particular R/D need not be positive
when the one-radius test has already made R/C₀ positive.
-/

open PowerSeries
namespace Litt.Unified
open Coin
noncomputable section

/-- After establishing the circle estimate, the remaining word-specific inputs
are the self-overlap comparison, a strict source for R/T, and a margin identity. -/
def Tests (d : Data) : Prop :=
  d.SelfNN ∧ (Pos (d.R * d.C₀⁻¹) ∨ Pos (d.R * d.D⁻¹)) ∧
    (d.Regular ∨ d.ViaDU ∨ d.Shifted)

private theorem compare_num {J D W Y N K : Series} (d1 : constantCoeff D = 1)
    (y1 : constantCoeff Y = 1) (k : K * Y = D) (e : W = Y + D * N)
    (hj : NN ((J - W) * D⁻¹)) (hn : NN N) (hk : NN K) :
    NN (J * Y⁻¹ - 1) := by
  have hd := inv_right d1
  have hy := inv_right y1
  have k' : K = D * Y⁻¹ := (eq_quot y1 (by rw [mul_comm, k] : Y * K = D)).symm
  have he : J * Y⁻¹ - 1 = ((J - W) * D⁻¹ + N) * K := by
    rw [k', e]
    linear_combination -((J - (Y + D * N)) * Y⁻¹) * hd + hy
  rw [he]
  exact (hj.add hn).mul hk

namespace Kernel
variable {d : Data} {U V Z H K W M : Series} (k : Kernel d U V Z H K W M)
include k

private theorem delta : d.D * (1 - (Z + U * V)) = d.Q V := by
  rw [Data.Q, ← k.eU, ← k.eC]
  ring

theorem q_one : constantCoeff (d.Q (V * H)) = 1 := by simp [Data.Q, k.c1, k.v0]

theorem t_one : constantCoeff (d.Q V) = 1 := by simp [Data.Q, k.c1, k.v0]

theorem v_eq : d.V = V := eq_quot k.d1 k.eV

/-- The factor D/T sums arbitrarily many returns of either kind. -/
theorem geometric : NN (1 - (Z + U * V))⁻¹ :=
  NN.geom (k.nZ.add (k.nU.mul k.nV)) (by simp [k.z0, k.u0])

/-- The same numerator comparison works for both T and Q. -/
theorem both_J (hj : NN ((d.J - (Lser * (1 + d.a + d.b) + 2 * d.S)) * d.D⁻¹)) :
    NN (d.J * (d.Q V)⁻¹ - 1) ∧ NN (d.J * (d.Q (V * H))⁻¹ - 1) := by
  have h2 : NN (2 : Series) := by simpa using nn_nat 2
  have t : (1 - (Z + U * V))⁻¹ * d.Q V = d.D := by
    rw [← k.delta, mul_left_comm, mul_comm _ (1 - _), inv_right (by simp [k.z0, k.u0]),
      mul_one]
  constructor
  · apply compare_num k.d1 k.t_one t _ hj (h2.mul k.nZ) k.geometric
    rw [k.eT, ← k.delta]
    ring
  · apply compare_num k.d1 k.q_one k.eK _ hj
      (h2.mul (k.nZ.add ((k.nU.mul k.nV).mul k.nH1))) k.nK
    rw [k.eT, Data.Q, ← k.eU, ← k.eC]
    ring

/-- Strict positivity at either denominator propagates to R/T. -/
theorem strict_T (hr : Pos (d.R * d.C₀⁻¹) ∨ Pos (d.R * d.D⁻¹)) :
    Pos (d.R * (d.Q V)⁻¹) := by
  let G := (1 - (Z + U * V))⁻¹
  have eg : (1 - (Z + U * V)) * G = 1 := inv_right (by simp [k.z0, k.u0])
  have t : d.Q V * G = d.D := by rw [← k.delta, mul_assoc, eg, mul_one]
  rcases hr with hc | hd
  · have e : d.Q V * (1 + 2 * (U * V) * G) = d.C₀ := by
      rw [mul_add, mul_one, mul_left_comm (d.Q V), t, ← k.delta, ← k.eC]
      ring
    have r : d.R * (d.Q V)⁻¹ = (1 + 2 * (U * V) * G) * (d.R * d.C₀⁻¹) := by
      symm
      rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [k.t_one])]
      rw [show ∀ x y z u : Series, x * (y * z) * u = y * (u * x * z) from
        fun _ _ _ _ ↦ by ring, e, inv_right k.c1, mul_one]
    rw [r]
    have h2 : NN (2 : Series) := by simpa using nn_nat 2
    exact Pos.mul_nn (NN.one.add ((h2.mul (k.nU.mul k.nV)).mul k.geometric))
      (by simp [k.u0]) hc
  · have r : d.R * (d.Q V)⁻¹ = G * (d.R * d.D⁻¹) := by
      symm
      rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [k.t_one])]
      rw [show ∀ x y z u : Series, x * (y * z) * u = y * (u * x * z) from
        fun _ _ _ _ ↦ by ring, t, inv_right k.d1, mul_one]
    rw [r]
    exact Pos.mul_nn k.geometric (by simp [G, k.u0, k.z0]) hd

/-- In the lead, K converts the strict factor R/T to R K / D. -/
theorem strict_lead (hr : Pos (d.R * d.C₀⁻¹) ∨ Pos (d.R * d.D⁻¹)) :
    Pos (d.R * d.D⁻¹ * K * H) := by
  let F := 1 + 2 * (U * V) * (H - 1) * K
  have hf : NN F := NN.one.add ((((show NN (2 : Series) by simpa using nn_nat 2).mul
    (k.nU.mul k.nV)).mul k.nH1).mul k.nK)
  have he : K * d.Q V = d.D * F := by
    have e := k.eK
    rw [Data.Q, ← k.eU] at e
    rw [Data.Q, ← k.eU]
    unfold F
    linear_combination e
  have e : d.R * d.D⁻¹ * K * H = H * F * (d.R * (d.Q V)⁻¹) := by
    have id : d.D⁻¹ * K = F * (d.Q V)⁻¹ := by
      rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp [k.t_one]), mul_assoc, he]
      rw [← mul_assoc, mul_comm d.D⁻¹, inv_right k.d1, one_mul]
    rw [mul_assoc d.R, id]
    ring
  rw [e]
  exact Pos.mul_nn (k.nH.mul hf) (by simp [k.h1, F, k.u0]) (k.strict_T hr)

/-- The margin and lead now have just one word-dependent comparison left. -/
theorem compare (test : Tests d) (hs : NN d.S)
    (hj : NN ((d.J - (Lser * (1 + d.a + d.b) + 2 * d.S)) * d.D⁻¹)) :
    Pos M ∧ ∃ P : Series, Pos P ∧ W = d.S * ((d.a - d.b) * d.D⁻¹) * P := by
  have jq : NN (d.J * (d.Q (V * H))⁻¹) := by
    have h := ((k.both_J hj).2).add NN.one
    rwa [sub_add_cancel] at h
  obtain ⟨_, hr, hm⟩ := test
  constructor
  · rcases hm with h | h | h
    · exact d.pos_regular k.c1 k.q_one k.margin hs (k.nV.mul k.nH) jq h
    · exact d.pos_via k.q_one k.margin jq h
    · exact d.pos_shifted k.q_one (by rw [k.v_eq]; exact k.t_one) k.margin hs
        (by rw [k.v_eq, show V * H - V = V * (H - 1) by ring]; exact k.nV.mul k.nH1) jq h
  · refine ⟨_, k.strict_lead hr, ?_⟩
    have e : W = d.D⁻¹ ^ 2 * (d.D ^ 2 * W) := by
      linear_combination (-(d.D * d.D⁻¹ + 1) * W) * inv_right k.d1
    rw [e, k.lead]
    ring

end Kernel

#print axioms Kernel.both_J
#print axioms Kernel.compare

end
end Litt.Unified
