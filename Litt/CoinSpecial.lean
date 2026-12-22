module

public import Litt.CoinSteps

@[expose] public section

/-!
# The exceptional pairs of length four

For 0010/1000 we subtract 1/(1-z) from R/D, R/C and G/C.
For 0101/0011 we retain one next hit in the comparison.
-/

open PowerSeries

namespace Litt.Coin.Short

/-- Subtract 1/(1-z) and compare the remaining numerator with the same series. -/
theorem subtract_h {F D A : Series} (e : D = s * (s - A)) (ha : NN A)
    (a0 : constantCoeff A = 0) (hc : Cover (F - (s - A))) : Pos (F * D⁻¹) := by
  have d0 : constantCoeff D = 1 := by simp [e, a0]
  have pos := step_pos d0 (cover (A := 0) (B := A) (by rw [e]; ring) nn_zero ha)
  have he : (s - A) * D⁻¹ = h := eq_quot d0 (by rw [e, mul_comm s, mul_assoc, sh, mul_one])
  have t := h_pos.add_nn (hc.nn pos.nn)
  rwa [sub_mul, he, add_sub_cancel] at t

theorem regular_pair {d : Data} (ed : d.D = s * (s - (z ^ 2 + z ^ 4)))
    (ec : d.C₀ = s * (s - (z ^ 2 + 2 * z ^ 4)))
    (er : d.R = 1 - 2 * z ^ 2) (eg : d.G = 1 + z ^ 3 - 2 * z ^ 4 - 2 * z ^ 5) :
    Pos (d.R * d.D⁻¹) ∧ d.Regular := by
  have n2 := nn_pow z_nn 2
  have n4 := nn_pow z_nn 4
  have n24 := n2.add (two_nn.mul n4)
  refine ⟨subtract_h ed (n2.add n4) (by simp) ?_, subtract_h ec n24 (by simp) ?_,
    (subtract_h ec n24 (by simp) ?_).nn⟩
  · exact cover (A := z ^ 4) (B := z) (by rw [er, s]; ring) n4 z_nn
  · exact cover (A := z) (B := z ^ 2 + 2 * z ^ 3 + 2 * z ^ 4)
      (by rw [eg, s]; ring) z_nn ((n2.add (two_nn.mul (nn_pow z_nn 3))).add (two_nn.mul n4))
  · exact cover (A := 2 * z ^ 4) (B := z) (by rw [er, s]; ring) (two_nn.mul n4) z_nn

/-- Peel off a term with nonnegative coefficients at each power of the denominator. -/
theorem peel {r H : Series} (e : r * H = 1) (hn : NN H) {A F : Series} {n : ℕ}
    (ha : NN A) (hf : NN (F * H ^ n)) : NN ((A + r * F) * H ^ (n + 1)) := by
  rw [add_mul, pow_succ', ← mul_assoc (r * F), mul_comm r F, mul_assoc F, e, mul_one]
  exact (ha.mul (hn.mul (nn_pow hn n))).add hf

set_option maxHeartbeats 1500000 in
/-- A certificate for the bracket in the last comparison. The displayed identity is
obtained by taking thirteen coefficients at each successive division by r.
The remaining terms are nonnegative multiples of powers of 1/r. -/
theorem bracket {r H : Series} (er : r = s - z ^ 3) (eh : r * H = 1) (hn : NN H) :
    NN ((r ^ 4 - 7 * z ^ 6 * r ^ 2 + 10 * z ^ 8) * H ^ 6) := by
  have e : r ^ 4 - 7 * z ^ 6 * r ^ 2 + 10 * z ^ 8 =
      z ^ 13 * (40 + 20 * z + 30 * z ^ 2) + r *
      (z ^ 13 * (140 + 60 * z + 110 * z ^ 2) + r *
      (z ^ 13 * (267 + 102 * z + 228 * z ^ 2) + r *
      (z ^ 13 * (363 + 114 * z + 340 * z ^ 2) + r *
      (z ^ 13 * (391 + 84 * z + 402 * z ^ 2) + r *
      (z ^ 13 * (595 + 138 * z + 562 * z ^ 2) + r *
      (1 + 2 * z + 3 * z ^ 2 + 6 * z ^ 3 + 11 * z ^ 4 + 18 * z ^ 5 + 23 * z ^ 6 +
        22 * z ^ 7 + 21 * z ^ 8 + 22 * z ^ 9 + 33 * z ^ 10 + 138 * z ^ 11 +
        562 * z ^ 12)))))) := by rw [er, s]; ring
  rw [e]
  refine peel eh hn ?_ (peel eh hn ?_ (peel eh hn ?_ (peel eh hn ?_ (peel eh hn ?_
    (peel eh hn ?_ ?_)))))
  all_goals
    repeat' first | exact NN.one | exact z_nn | apply nn_pow | apply NN.add | apply NN.mul |
      exact nn_nat _

theorem six_pos {W : Series} (hp : Pos (6 * W)) : Pos W := by
  intro n
  have e : (6 : Series) = C 6 := (map_ofNat C 6).symm
  have := hp n
  rw [e, coeff_C_mul] at this
  linarith

theorem split_pos {D I K : Series} (hi : D * I = 1) (hp : Pos I) (hn : NN K)
    (hk : (1 - (z ^ 6 * I + 2 * z ^ 8 * I ^ 2)) * K = 1)
    (hb : NN ((D ^ 2 - 7 * z ^ 6 * D + 10 * z ^ 8) * I ^ 3)) :
    Pos ((1 - 2 * z ^ 6 * I) * (I * K)) := by
  apply six_pos
  have e : 6 * ((1 - 2 * z ^ 6 * I) * (I * K)) =
      5 * I + ((D ^ 2 - 7 * z ^ 6 * D + 10 * z ^ 8) * I ^ 3) * K := by
    linear_combination 5 * I * hk - (I * (1 + D * I) - 7 * z ^ 6 * I ^ 2) * K * hi
  rw [e]
  apply Pos.add_nn _ (hb.mul hn)
  have e5 : (5 : Series) = C 5 := (map_ofNat C 5).symm
  exact Pos.mul_nn (by simpa using nn_nat 5) (by rw [e5]; norm_num) hp

theorem shifted_den {D I Q : Series} (e : D * Q = D ^ 2 - z ^ 6 * D - 2 * z ^ 8)
    (hi : D * I = 1) : Q = D * (1 - (z ^ 6 * I + 2 * z ^ 8 * I ^ 2)) := by
  apply mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hi)
  linear_combination e + (z ^ 6 * D + 2 * z ^ 8 * (1 + D * I)) * hi

theorem shifted_pair {d : Data} (ed : d.D = (s - z ^ 3) ^ 2)
    (er : d.R = 1 + z ^ 2) (eg : d.G = d.R) (ep : d.P = z ^ 2)
    (ev : d.dV = z ^ 4 * d.G)
    (eq : d.D * d.C₀ - 2 * d.dU * d.dV = d.D ^ 2 - z ^ 6 * d.D - 2 * z ^ 8) :
    Pos (s * d.D⁻¹) ∧ d.Shifted := by
  let r := s - z ^ 3
  let H := r⁻¹
  have rh : r * H = 1 := inv_right (by simp [r])
  have ns : NN (s * H) := single_nn (nn_pow z_nn 3) (by simp)
  have ps : Pos H := by
    have t := Pos.mul_nn ns (by simp [H, r]) h_pos
    rwa [mul_comm s, mul_assoc, sh, mul_one] at t
  have e0 : constantCoeff d.D = 1 := by simp [ed]
  have hi := inv_right e0
  have hi' : d.D⁻¹ = H ^ 2 := by
    have t := eq_quot e0 (show d.D * H ^ 2 = 1 by
      rw [ed, ← mul_pow, show (s - z ^ 3) * H = 1 from rh, one_pow])
    simpa using t
  have pi : Pos d.D⁻¹ := by
    rw [hi', sq]
    exact Pos.mul_nn ps.nn (by simp [H, r]) ps
  constructor
  · rw [hi', sq, ← mul_assoc]
    exact Pos.mul_nn ns (by simp [H, r]) ps
  have dv : d.D * d.V = d.dV := by
    rw [Data.V, mul_left_comm, hi, mul_one]
  have hq : d.D * d.Q d.V = d.D ^ 2 - z ^ 6 * d.D - 2 * z ^ 8 := by
    rw [Data.Q]
    linear_combination eq - 2 * d.dU * dv
  let T := z ^ 6 * d.D⁻¹ + 2 * z ^ 8 * (d.D⁻¹) ^ 2
  have qt : d.Q d.V = d.D * (1 - T) := shifted_den hq hi
  have t0 : constantCoeff T = 0 := by simp [T]
  have nt : NN T :=
    ((nn_pow z_nn 6).mul pi.nn).add ((two_nn.mul (nn_pow z_nn 8)).mul (nn_pow pi.nn 2))
  have hk := inv_right (show constantCoeff (1 - T) = 1 by simp [t0])
  have qi : (d.Q d.V)⁻¹ = d.D⁻¹ * (1 - T)⁻¹ := by
    have e := eq_quot (show constantCoeff (d.Q d.V) = 1 by simp [qt, t0, e0])
      (show d.Q d.V * (d.D⁻¹ * (1 - T)⁻¹) = 1 by
        rw [qt, mul_mul_mul_comm, hi, hk, one_mul])
    simpa using e
  have nR : NN d.R := by rw [er]; exact NN.one.add (nn_pow z_nn 2)
  have nb : NN ((d.D ^ 2 - 7 * z ^ 6 * d.D + 10 * z ^ 8) * (d.D⁻¹) ^ 3) := by
    rw [hi', ed, ← pow_mul, ← pow_mul]
    exact bracket rfl rh ps.nn
  have f : d.G - 2 * d.P * d.V = d.R * (1 - 2 * z ^ 6 * d.D⁻¹) := by
    rw [Data.V, ev, ep, eg]; ring
  unfold Data.Shifted
  rw [f, qi, mul_assoc d.R]
  exact ⟨Pos.mul_nn nR (by simp [er]) (split_pos hi pi (nt.geom t0) hk nb),
    nR.mul (pi.nn.mul (nt.geom t0))⟩

end Litt.Coin.Short
