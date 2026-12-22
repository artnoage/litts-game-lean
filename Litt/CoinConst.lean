module

public import Litt.CoinDU
public import Litt.CoinRuns
public import Litt.PartB

@[expose] public section

/-!
# The constant-target comparison in Litt's game

We eliminate the quadratic root in the quotient J/Q using first-hit series.
The remaining estimate is the terminal-run inequality in CoinRuns.
-/

open PowerSeries

namespace Litt.Coin.Const

theorem ratio {Q J : Series} (q0 : constantCoeff Q = 1) (j0 : constantCoeff J = 1)
    (hn : NN ((J - Q) * J⁻¹)) : NN (J * Q⁻¹) := by
  rw [sub_mul, inv_right j0] at hn
  have hk := hn.geom (by simp [q0, j0])
  rw [sub_sub_cancel] at hk
  have e := inv_right (show constantCoeff (Q * J⁻¹) = 1 by simp [q0, j0])
  rw [eq_quot q0 (show Q * (Q * J⁻¹)⁻¹ = J by
    linear_combination J * e - Q * (Q * J⁻¹)⁻¹ * inv_right j0)]
  exact hk

variable {d : Data} {T U V F F' y : Series}

theorem first_id (d0 : constantCoeff d.D = 1) (eu : d.D * U = d.dU)
    (ev : d.D * V = d.dV) (ef : d.D * F = Lser * d.u + d.S)
    (ef' : d.D * F' = Lser * d.v + d.S) :
    d.D * (1 + U * V - F * F') = d.C₀ := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (inv_right d0))
  rw [show d.D * (d.D * (1 + U * V - F * F')) =
    d.D ^ 2 + (d.D * U) * (d.D * V) - (d.D * F) * (d.D * F') by ring,
    eu, ev, ef, ef']
  simp only [Data.D, Data.dU, Data.dV, Data.C₀, Dser, DU, DV, Cser, Eser, Pser, Gser, Rser]
  ring

theorem root_id (d0 : constantCoeff d.D = 1) (eu : d.D * U = d.dU)
    (ev : d.D * V = d.dV) (ec : d.D * (1 + U * V - F * F') = d.C₀)
    (hy : d.IsRoot y) :
    (1 - U * y) * (F * F' + U * (y - V)) = F * F' := by
  have e := hy.2.2.2.2
  rw [← ec, ← ev, ← eu] at e
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (inv_right d0))
  linear_combination U * e

theorem q_id (eg : s * d.a = z - d.S) (eu : d.D * U = d.dU)
    (ec : d.D * (1 + U * V - F * F') = d.C₀) (y : Series) :
    d.J - d.Q y = 2 * z * d.b + 2 * d.D * (F * F' + U * (y - V)) := by
  have e : d.J - (2 * d.D - d.C₀) = 2 * z * d.b := by
    simp only [Data.J, Data.D, Data.C₀, Dser, Cser, Gser, Eser, Rser, l_eq]
    unfold s at eg
    linear_combination -2 * eg
  rw [Data.Q]
  linear_combination e + 2 * ec - 2 * y * eu

theorem j_quot (e : Bounds d T) (hend : NN ((Lser * d.v + d.S) * d.J⁻¹))
    (nu : NN U) (nf : NN F) (u0 : constantCoeff U = 0)
    (eu : d.D * U = d.dU) (ev : d.D * V = d.dV)
    (ef : d.D * F = Lser * d.u + d.S) (ef' : d.D * F' = Lser * d.v + d.S)
    (hy : d.IsRoot y) : NN (d.J * (d.Q y)⁻¹) := by
  have s0 : constantCoeff d.S = 0 := by simp [e.weight]
  have d0 : constantCoeff d.D = 1 := D_const (v := d.v) e.a0 e.b0 e.u0 s0
  have c0 : constantCoeff d.C₀ = 1 := C_const (v := d.v) e.a0 e.b0 e.u0 s0
  have j0 : constantCoeff d.J = 1 := by simp [Data.J, e.a0, e.b0]
  have q0 : constantCoeff (d.Q y) = 1 := by simp [Data.Q, c0, hy.1]
  have nj : NN d.J⁻¹ := by
    rw [show d.J = 1 - (d.a - d.b) by unfold Data.J; ring]
    have h : NN (d.a - d.b) := by
      rw [show d.a - d.b = d.a - z - d.b + z by ring]
      exact e.gap.add z_nn
    exact h.geom (by simp [e.a0, e.b0])
  have ec := first_id d0 eu ev ef ef'
  have nr := (nu.mul hy.2.1).geom (by simp [u0])
  have ir := inv_right (show constantCoeff (1 - U * y) = 1 by simp [u0])
  have er := root_id d0 eu ev ec hy
  have t : d.D * (F * F' + U * (y - V)) =
      (Lser * d.v + d.S) * F * (1 - U * y)⁻¹ := by
    rw [← ef']
    linear_combination d.D * (1 - U * y)⁻¹ * er - d.D * (F * F' + U * (y - V)) * ir
  have n2 : NN 2 := by rw [← one_add_one_eq_two]; exact NN.one.add NN.one
  apply ratio q0 j0
  rw [q_id e.geom eu ec, mul_assoc 2 d.D, t, add_mul, mul_assoc 2 ((_ + _) * F * _),
    mul_right_comm ((_ + _) * F), mul_right_comm (_ + _) F]
  exact (((n2.mul z_nn).mul e.nb).mul nj).add (n2.mul ((hend.mul nf).mul nr))

theorem word_bounds {A B : Word} {x : Fin 2} (hl : A.length = B.length)
    (h2 : 2 ≤ A.length) (ha : PE.Cst x A) (hb : ¬ ∃ x, PE.Cst x B) :
    Bounds (data A B) (z ^ (A.length - 1)) := by
  refine ⟨o_nn A A, o_nn B B, o_nn A B, o_nn B A, nn_pow z_nn _,
    o_zero .., o_zero .., o_zero .., o_zero .., ?_, ?_, ?_, gap hl h2 ha hb,
    dominates hl hl.symm ha, dominates hl.symm rfl ha, nested hl ha, ?_, ?_⟩
  · simp [show A.length - 1 ≠ 0 by omega]
  · change Sser (unif (Fin 2)) A = _
    rw [sser_z, ← pow_succ', Nat.sub_add_cancel (by omega)]
  · change s * o A A = z - Sser (unif (Fin 2)) A
    rw [sser_z]; exact all_shifts ha (by omega)
  · change Cover (z ^ 2 - Sser (unif (Fin 2)) A)
    rw [sser_z]; exact cover_pow h2
  · simp only [data, sser_z]
    exact border_cases hl ha h2

end Litt.Coin.Const

namespace Litt
open Coin

theorem coinConst : CoinConst := by
  intro A B ho hc
  obtain ⟨h2, ⟨x, ha⟩, hb⟩ := Coin.Const.ordered_const ho hc
  have e := Coin.Const.word_bounds ho.1 h2 ha hb
  have hne : A ≠ B := by rintro rfl; exact lt_irrefl _ ho.2
  have hp : IsLaw (unif (Fin 2)) := unif_law (by simp)
  have hw : wordProb (unif (Fin 2)) A = wordProb (unif (Fin 2)) B := by
    rw [wordProb_unif, wordProb_unif, ho.1]
  obtain ⟨U, V, F, F', nU, -, nF, -, u0, -, -, -, eu, ev, ef, ef'⟩ :=
    partB (Fin 2) (unif (Fin 2)) hp A B hne ho.1 hw
  obtain ⟨hself, hr, hv⟩ := e.comparison nU eu u0
  refine ⟨hself, hr, hv, fun y hy => ?_⟩
  apply Coin.Const.j_quot e _ nU nF u0 eu ev ef ef' hy
  simp only [data, Data.J, sser_z]
  exact Coin.Const.end_quot ho.1 ha hb (by omega)


end Litt
