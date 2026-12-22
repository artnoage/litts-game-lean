module

public import Litt.CoinOverlap

@[expose] public section

/-!
# Constant words without the graph determinant

Put T = z^(ℓ-1) and write DU = z E. We show (s-E)/s has nonnegative
coefficients, with s = 1-z. Geometric expansion gives strict positivity
of 1/E. From the first-hit series U we recover 1/D = (U/z)/E.
-/

open PowerSeries

namespace Litt.Coin.Const

/-- Assumptions obtained from the two endpoint runs and the borders of B. -/
structure Bounds (d : Data) (T : Series) : Prop where
  na : NN d.a
  nb : NN d.b
  nu : NN d.u
  nv : NN d.v
  nt : NN T
  a0 : constantCoeff d.a = 0
  b0 : constantCoeff d.b = 0
  u0 : constantCoeff d.u = 0
  v0 : constantCoeff d.v = 0
  t0 : constantCoeff T = 0
  weight : d.S = z * T
  geom : s * d.a = z - d.S
  gap : NN (d.a - z - d.b)
  au : NN (d.a - d.u)
  av : NN (d.a - d.v)
  nest : NN (d.b - d.v) ∨ NN (d.b - d.u)
  small : Cover (z ^ 2 - d.S)
  ends : Cover (z * d.b - d.S) ∨ (d.b = 0 ∧ NN (d.u + d.v - T))

namespace Bounds
variable {d : Data} {T : Series} (e : Bounds d T)
include e

theorem r_nn : NN d.R := by
  rcases e.nest with h | h
  · rw [show d.R = 1 + (d.a - d.u) + (d.b - d.v) by unfold Data.R Rser; ring]
    exact (NN.one.add e.au).add h
  · rw [show d.R = 1 + (d.a - d.v) + (d.b - d.u) by unfold Data.R Rser; ring]
    exact (NN.one.add e.av).add h

theorem cross : NN (d.a * d.b - d.u * d.v) := by
  rcases e.nest with h | h
  · rw [show d.a * d.b - d.u * d.v = (d.a - d.u) * d.b + d.u * (d.b - d.v) by ring]
    exact (e.au.mul e.nb).add (e.nu.mul h)
  · rw [show d.a * d.b - d.u * d.v = (d.a - d.v) * d.b + d.v * (d.b - d.u) by ring]
    exact (e.av.mul e.nb).add (e.nv.mul h)

theorem a_sub : NN (d.a - T) := by
  apply strip_nn
  have eg := e.geom
  rw [s, e.weight] at eg
  rw [show z * (d.a - T) = d.a - z - d.b + d.b by linear_combination -eg]
  exact e.gap.add e.nb

theorem cross_cover (hc : Cover (z * d.b - d.S)) :
    Cover (z * (d.a * d.b - d.u * d.v) - d.S * (d.a - d.u - d.v)) := by
  rcases e.nest with h | h
  · rw [show z * (d.a * d.b - d.u * d.v) - d.S * (d.a - d.u - d.v) =
        (z * d.b - d.S) * (d.a - d.u) + z * d.u * (d.b - d.v) + z * T * d.v by
        rw [e.weight]; ring]
    exact ((hc.mul_nn e.au).add (cover_nn ((z_nn.mul e.nu).mul h))).add
      (cover_nn ((z_nn.mul e.nt).mul e.nv))
  · rw [show z * (d.a * d.b - d.u * d.v) - d.S * (d.a - d.u - d.v) =
        (z * d.b - d.S) * (d.a - d.v) + z * d.v * (d.b - d.u) + z * T * d.u by
        rw [e.weight]; ring]
    exact ((hc.mul_nn e.av).add (cover_nn ((z_nn.mul e.nv).mul h))).add
      (cover_nn ((z_nn.mul e.nt).mul e.nu))

/-- The factor left after removing the initial z from DU has a positive inverse.
For unbordered B the last shift of at least one cross overlap pays for T. -/
theorem du_cover : Cover (z * s - d.dU) := by
  have ea := e.geom
  have cs : Cover (s * (d.u * d.v)) :=
    cover (A := 0) (B := d.u * d.v) (by ring) nn_zero (e.nu.mul e.nv)
  rw [show z * s - d.dU = z * (d.a - z - d.b) +
      (z * (d.a * d.b - d.u * d.v) - d.S * (d.a - d.u - d.v)) + s * (d.u * d.v) by
    unfold Data.dU DU Pser Rser
    rw [l_eq]
    unfold s at *
    linear_combination -(1 + d.b) * ea]
  apply Cover.add _ cs
  rcases e.ends with hc | ⟨hb, he⟩
  · exact (cover_nn (z_nn.mul e.gap)).add (e.cross_cover hc)
  · rw [show z * (d.a - z - d.b) +
        (z * (d.a * d.b - d.u * d.v) - d.S * (d.a - d.u - d.v)) =
        (z ^ 2 - d.S) * (d.a - T) + z * T * (d.u + d.v - T) +
          z * (d.a * d.b - d.u * d.v) by
      rw [hb, e.weight]
      rw [s, e.weight] at ea
      linear_combination z * ea]
    exact ((e.small.mul_nn e.a_sub).add (cover_nn ((z_nn.mul e.nt).mul he))).add
      (cover_nn (z_nn.mul e.cross))

theorem p_factor : ∃ p, d.P = z * p ∧ NN p ∧ constantCoeff p = 1 := by
  obtain ⟨a, ha⟩ := strip e.a0
  obtain ⟨u, hu⟩ := strip e.u0
  have ea : s * a = 1 - T := by
    apply mul_left_cancel₀ z_ne
    have := e.geom
    rw [ha, e.weight] at this
    linear_combination this
  have a1 := congrArg constantCoeff ea
  simp [e.t0] at a1
  let p := a + a * d.b - u * d.v
  have ep : d.P = z * p := by
    simp only [p, Data.P, Pser, ha, hu]; ring
  refine ⟨p, ep, strip_nn ?_, by simp [p, a1, e.b0, e.v0]⟩
  rw [← ep, show d.P = d.a + (d.a * d.b - d.u * d.v) by unfold Data.P Pser; ring]
  exact e.na.add e.cross

theorem factors : d.ViaDU ∧ ∃ E, d.dU = z * E ∧ constantCoeff E = 1 ∧ Pos E⁻¹ := by
  obtain ⟨p, ep, np, p0⟩ := e.p_factor
  let E := Lser * p + T * d.R
  have e0 : constantCoeff E = 1 := by simp [E, Lser, p0, e.t0]
  have en : E ≠ 0 := by intro h; simp [h] at e0
  have ei := inv_right e0
  have eu : d.dU = z * E := by
    change Lser * d.P + d.S * d.R = _
    rw [ep, e.weight]; unfold E; ring
  have he : Pos E⁻¹ := by
    apply pos_of_cover e0
    apply cover_z_sub
    rw [mul_sub, ← eu]
    exact e.du_cover
  refine ⟨⟨by rw [eu]; exact mul_ne_zero z_ne en, _, _, Pos.mul_nn np (by simp [p0]) he,
    (e.nt.mul e.r_nn).mul he.nn, ?_, ?_⟩, E, eu, e0, he⟩
  · rw [eu, ep]
    linear_combination z * p * ei
  · rw [eu, e.weight]
    linear_combination z * T * d.R * ei

theorem comparison {U : Series} (hn : NN U) (hu : d.D * U = d.dU) (h0 : constantCoeff U = 0) :
    d.SelfNN ∧ Pos (d.R * d.D⁻¹) ∧ d.ViaDU := by
  obtain ⟨hv, E, eu, e0, he⟩ := e.factors
  obtain ⟨W, hw⟩ := strip h0
  have d0 : constantCoeff d.D = 1 :=
    D_const (v := d.v) e.a0 e.b0 e.u0 (by rw [e.weight]; simp)
  have dw : d.D * W = E := by
    rw [hw, eu, mul_left_comm] at hu
    exact mul_left_cancel₀ z_ne hu
  have w0 := congrArg constantCoeff dw
  simp [d0, e0] at w0
  have nW : NN W := strip_nn (hw ▸ hn)
  have pd : Pos d.D⁻¹ := by
    have eq := eq_quot d0 (show d.D * (W * E⁻¹) = 1 by rw [← mul_assoc, dw, inv_right e0])
    rw [one_mul] at eq
    rw [eq]
    exact Pos.mul_nn nW (by simp [w0]) he
  have ab : NN (d.a - d.b) := by
    rw [show d.a - d.b = d.a - z - d.b + z by ring]
    exact e.gap.add z_nn
  exact ⟨ab.mul pd.nn, Pos.mul_nn e.r_nn (by simp [Data.R, Rser, e.a0, e.b0, e.u0, e.v0]) pd, hv⟩

end Bounds
end Litt.Coin.Const
