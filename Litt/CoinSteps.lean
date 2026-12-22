module

public import Litt.CoinRows

@[expose] public section

/-!
# Common comparisons for the short words

For each of the three possible differences a-b we cover both a-b and J.
Ten rows use the margin formula with DU. In five of them, after cancelling
the leading monomial, P and R coincide.
-/

open PowerSeries

namespace Litt.Coin.Short

theorem two_nn : NN 2 := by rw [← one_add_one_eq_two]; exact NN.one.add NN.one

theorem cv_one : Cover 1 := by unfold Cover; simpa using h_pos.nn
theorem cv_s : Cover s := by unfold Cover; rw [sh]; exact NN.one

theorem cv_two : Cover (1 - z ^ 2) :=
  cover (A := 0) (B := 1 + z) (by unfold s; ring) nn_zero (NN.one.add z_nn)

theorem cv_shift : Cover (1 - z + z ^ 2) :=
  cover (A := z ^ 2) (B := 1) (by unfold s; ring) (nn_pow z_nn 2) NN.one

theorem cv_alt : Cover (1 + z ^ 2 - 2 * z ^ 3) :=
  cover (A := 0) (B := 1 + z + 2 * z ^ 2) (by unfold s; ring) nn_zero
    ((NN.one.add z_nn).add (two_nn.mul (nn_pow z_nn 2)))

theorem cv_p : Cover (1 - z ^ 4) :=
  cover (A := 0) (B := 1 + z + z ^ 2 + z ^ 3) (by unfold s; ring) nn_zero
    (((NN.one.add z_nn).add (nn_pow z_nn 2)).add (nn_pow z_nn 3))

theorem cv_nn {F : Series} (e : NN F) : Cover F := e.mul h_pos.nn

def Gap (F : Series) : Prop := Cover F ∧ Cover (1 - F)

theorem gap_two : Gap (z ^ 2) := ⟨cv_nn (nn_pow z_nn 2), cv_two⟩

theorem gap_three : Gap (z ^ 3) :=
  ⟨cv_nn (nn_pow z_nn 3), cover (A := 0) (B := 1 + z + z ^ 2)
    (by unfold s; ring) nn_zero ((NN.one.add z_nn).add (nn_pow z_nn 2))⟩

theorem gap_diff : Gap (z ^ 2 - z ^ 3) :=
  ⟨cover (A := 0) (B := z ^ 2) (by unfold s; ring) nn_zero (nn_pow z_nn 2),
    cover (A := z ^ 3) (B := 1 + z) (by unfold s; ring) (nn_pow z_nn 3) (NN.one.add z_nn)⟩

theorem row {d : Data} (hg : Gap (d.a - d.b)) (hd : Pos (s * d.D⁻¹))
    (hr : Pos (d.R * d.D⁻¹)) (hm : d.ViaDU ∨ d.Regular ∨ d.Shifted) : Holds d := by
  have e : d.J = 1 - (d.a - d.b) := by unfold Data.J; ring
  exact ⟨hg.1.nn hd.nn, hr, e.symm ▸ hg.2.nn hd.nn, hm⟩

theorem row_via {d : Data} (hg : Gap (d.a - d.b)) (hd : Pos (s * d.D⁻¹))
    (hr : Cover d.R) (e : constantCoeff d.R = 1) (hv : d.ViaDU) : Holds d :=
  row hg hd (hr.pos e hd) (.inl hv)

/-- Remove the common leading monomial T. -/
theorem via {d : Data} {T p δ w : Series} (hn : T ≠ 0) (ep : d.P = T * p) (eS : d.S = T * w)
    (ed : d.dU = T * δ) (e : constantCoeff δ = 1) (hw : NN w)
    (hp : Pos (p * δ⁻¹)) (hr : NN (d.R * δ⁻¹)) : d.ViaDU := by
  have dn : δ ≠ 0 := by intro h; simp [h] at e
  refine ⟨by rw [ed]; exact mul_ne_zero hn dn, _, _, hp, hw.mul hr, ?_, ?_⟩
  · rw [ed, ep]
    linear_combination (T * p) * inv_right e
  · rw [ed, eS]
    linear_combination (T * w * d.R) * inv_right e

theorem via_same {d : Data} {T : Series} (hn : T ≠ 0) (ep : d.P = T * d.R)
    (eS : d.S = T * z) (e : constantCoeff d.R = 1) : d.ViaDU := by
  have rn : d.R ≠ 0 := by intro hc; simp [hc] at e
  have sn : s ≠ 0 := by intro hc; have := s_one; simp [hc] at this
  have ed : d.dU = T * d.R * s := by
    change Lser * d.P + d.S * d.R = _
    rw [ep, eS, l_eq, s]
    ring
  refine ⟨by rw [ed]; exact mul_ne_zero (mul_ne_zero hn rn) sn, _, _, h_pos,
    z_nn.mul h_pos.nn, ?_, ?_⟩
  · rw [ed, ep, mul_assoc _ s h, sh, mul_one]
  · rw [ed, eS]
    linear_combination (T * d.R * z) * sh

theorem via_double {d : Data} {p δ : Series} (ep : d.P = z ^ 2 * p) (eS : d.S = z ^ 4)
    (ed : d.dU = z ^ 2 * δ) (e : constantCoeff δ = 1)
    (hp : Cover p) (p0 : constantCoeff p = 1) (hr : Cover d.R)
    (hd : Cover (s ^ 2 - δ)) : d.ViaDU := by
  have pos := step_pos e hd
  exact via (pow_ne_zero 2 z_ne) ep (w := z ^ 2) (by rw [eS]; ring) ed e
    (nn_pow z_nn 2) (hp.pos p0 pos) (hr.nn pos.nn)

theorem via_single {d : Data} (ep : d.P = z ^ 3) (eS : d.S = z ^ 4)
    (ed : d.dU = z ^ 3 * (s - z ^ 3)) (hr : Cover d.R) : d.ViaDU := by
  have hd := single_nn (nn_pow z_nn 3) (by simp)
  have he : constantCoeff (s - z ^ 3) = 1 := by simp
  have pos : Pos (1 * (s - z ^ 3)⁻¹) := by
    rw [one_mul, ← one_mul (s - z ^ 3)⁻¹, ← sh, mul_comm s, mul_assoc, mul_comm h]
    exact Pos.mul_nn hd (by simp [he]) h_pos
  exact via (pow_ne_zero 3 z_ne) (p := 1) (by rw [ep, mul_one]) (w := z) (by rw [eS]; ring)
    ed he z_nn pos (hr.nn hd)

end Litt.Coin.Short
