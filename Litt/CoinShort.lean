module

public import Litt.CoinSpecial

@[expose] public section

/-!
# The short-word comparison

Each row gives the gap, the numerator R and two nonnegative polynomials A, B
with (1-z)²-D = A + (1-z) B. The two exceptional pairs use separate comparisons.
-/

open PowerSeries

namespace Litt.Coin.Short

theorem common {d : Data} {f r A B : Series} (hf : Gap f) (hr : Cover r)
    (ha : NN A) (hb : NN B) (ef : d.a - d.b = f) (er : d.R = r)
    (ed : s ^ 2 - d.D = A + s * B) (d0 : constantCoeff d.D = 1)
    (r0 : constantCoeff d.R = 1) (hv : Cover d.R → d.ViaDU) : Holds d := by
  have cr : Cover d.R := er.symm ▸ hr
  exact row_via (ef.symm ▸ hf) (step_pos d0 (cover ed ha hb)) cr r0 (hv cr)

private theorem row01 : Holds ⟨z ^ 2, 0, z, z ^ 2, z ^ 3⟩ := by
  refine common gap_two cv_s nn_zero (nn_pow z_nn 3) ?_ ?_ ?_ ?_ ?_
    (fun _ => via_same (pow_ne_zero 2 z_ne) ?_ ?_ ?_)
  all_goals simp [Data.D, Data.R, Data.P, Dser, Rser, Eser, Pser, l_eq, s]
  all_goals ring

private theorem row02 : Holds ⟨z ^ 2, 0, 0, z ^ 2, z ^ 3⟩ := by
  refine common gap_two cv_one nn_zero nn_zero ?_ ?_ ?_ ?_ ?_
    (fun _ => via_same (pow_ne_zero 2 z_ne) ?_ ?_ ?_)
  all_goals simp [Data.D, Data.R, Data.P, Dser, Rser, Eser, Pser, l_eq, s]
  all_goals ring

private theorem row03 : Holds ⟨z ^ 3, 0, z, z ^ 3, z ^ 4⟩ := by
  refine common gap_three cv_s nn_zero ((nn_pow z_nn 2).add (nn_pow z_nn 4)) ?_ ?_ ?_ ?_ ?_
    (fun _ => via_same (pow_ne_zero 3 z_ne) ?_ ?_ ?_)
  all_goals simp [Data.D, Data.R, Data.P, Dser, Rser, Eser, Pser, l_eq, s]
  all_goals ring

private theorem row04 : Holds ⟨z ^ 3, 0, 0, z ^ 3, z ^ 4⟩ := by
  refine common gap_three cv_one nn_zero (nn_pow z_nn 2) ?_ ?_ ?_ ?_ ?_
    (fun _ => via_same (pow_ne_zero 3 z_ne) ?_ ?_ ?_)
  all_goals simp [Data.D, Data.R, Data.P, Dser, Rser, Eser, Pser, l_eq, s]
  all_goals ring

private theorem row05 : Holds ⟨z ^ 3, 0, z ^ 2, z ^ 2 + z ^ 3, z ^ 4⟩ := by
  let d : Data := ⟨z ^ 3, 0, z ^ 2, z ^ 2 + z ^ 3, z ^ 4⟩
  have t := regular_pair (d := d) (by simp [d, Data.D, Dser, Eser, Rser, l_eq, s]; ring)
    (by simp [d, Data.C₀, Cser, Gser, Rser, l_eq, s]; ring)
    (by simp [d, Data.R, Rser]; ring) (by simp [d, Data.G, Gser]; ring)
  refine row (by simpa using gap_three) (step_pos ?_ (cover ?_ nn_zero
    ((nn_pow z_nn 2).add (nn_pow z_nn 4)))) t.1 (.inr (.inl t.2))
  all_goals simp [Data.D, Dser, Rser, Eser, l_eq, s]
  all_goals ring

private theorem row06 : Holds ⟨z ^ 3, 0, 0, z ^ 2 + z ^ 3, z ^ 4⟩ := by
  refine common gap_three cv_two (nn_pow z_nn 6) (nn_pow z_nn 2) ?_ ?_ ?_ ?_ ?_
    (fun h => via_single ?_ rfl ?_ h)
  all_goals simp [Data.D, Data.R, Data.P, Data.dU, Dser, Rser, Eser, Pser, DU, l_eq, s]
  all_goals ring

private theorem row07 : Holds ⟨z ^ 3, 0, z ^ 2, z ^ 3, z ^ 4⟩ := by
  refine common gap_three cv_two nn_zero ((nn_pow z_nn 2).add (nn_pow z_nn 5)) ?_ ?_ ?_ ?_ ?_
    (fun _ => via_same (pow_ne_zero 3 z_ne) ?_ ?_ ?_)
  all_goals simp [Data.D, Data.R, Data.P, Dser, Rser, Eser, Pser, l_eq, s]
  all_goals ring

private theorem row08 : Holds ⟨z ^ 2, 0, 0, z ^ 2, z ^ 4⟩ := by
  refine common gap_two cv_one nn_zero (two_nn.mul (nn_pow z_nn 3)) ?_ ?_ ?_ ?_ ?_
    (fun h => via_double (δ := s ^ 2) ?_ rfl ?_ (by simp) cv_one (by simp) h
      (cover (by ring) nn_zero nn_zero))
  all_goals simp [Data.D, Data.R, Data.P, Data.dU, Dser, Rser, Eser, Pser, DU, l_eq, s]
  all_goals ring

private theorem row09 : Holds ⟨z ^ 2, 0, 0, 0, z ^ 4⟩ := by
  let d : Data := ⟨z ^ 2, 0, 0, 0, z ^ 4⟩
  have t := shifted_pair (d := d) (by simp [d, Data.D, Dser, Eser, Rser, l_eq, s]; ring)
    (by simp [d, Data.R, Rser]) (by simp [d, Data.G, Gser, Data.R, Rser])
    (by simp [d, Data.P, Pser]) (by simp [d, Data.dV, DV, Data.G, Pser, Rser, Gser])
    (by simp [d, Data.D, Data.C₀, Data.dU, Data.dV, Dser, Cser, Eser, DU, DV,
      Rser, Pser, Gser, l_eq]; ring)
  have hr : Cover d.R := by
    simp only [d, Data.R, Rser, add_zero, sub_zero]
    exact cv_nn (NN.one.add (nn_pow z_nn 2))
  exact row (by simpa using gap_two) t.1 (hr.pos (by simp [d, Data.R, Rser]) t.1)
    (.inr (.inr t.2))

private theorem row10 : Holds ⟨z ^ 2, 0, z ^ 3, z ^ 3, z ^ 4⟩ := by
  refine common gap_two cv_alt nn_zero (two_nn.mul (nn_pow z_nn 3)) ?_ ?_ ?_ ?_ ?_
    (fun h => via_double (δ := s ^ 2) ?_ rfl ?_ (by simp) cv_p (by simp) h
      (cover (by ring) nn_zero nn_zero))
  all_goals simp [Data.D, Data.R, Data.P, Data.dU, Dser, Rser, Eser, Pser, DU, l_eq, s]
  all_goals ring

private theorem row11 : Holds ⟨z ^ 2, z ^ 3, 0, z + z ^ 3, z ^ 4⟩ := by
  refine common gap_diff cv_shift ((nn_pow z_nn 3).add (nn_pow z_nn 6)) nn_zero ?_ ?_ ?_ ?_ ?_
    (fun h => via_double (δ := s ^ 2 - z ^ 4) ?_ rfl ?_ (by simp)
      (cv_nn (NN.one.add (nn_pow z_nn 3))) (by simp) h (cover (by ring) (nn_pow z_nn 4) nn_zero))
  all_goals simp [Data.D, Data.R, Data.P, Data.dU, Dser, Rser, Eser, Pser, DU, l_eq, s]
  all_goals ring

private theorem row12 : Holds ⟨z ^ 2, z ^ 3, z ^ 2, z ^ 3, z ^ 4⟩ := by
  refine common gap_diff cv_one (nn_pow z_nn 3) nn_zero ?_ ?_ ?_ ?_ ?_
    (fun h => via_double (δ := s ^ 2) ?_ rfl ?_ (by simp) cv_one (by simp) h
      (cover (by ring) nn_zero nn_zero))
  all_goals simp [Data.D, Data.R, Data.P, Data.dU, Dser, Rser, Eser, Pser, DU, l_eq, s]
  all_goals ring

theorem all_rows : ∀ t ∈ rows, Holds (fromRow t) := by
  intro t ht
  simp only [rows, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [fromRow, poly, pow_one, add_zero]
  · exact row01
  · exact row02
  · exact row03
  · exact row04
  · exact row05
  · exact row06
  · exact row07
  · exact row08
  · exact row09
  · exact row10
  · exact row11
  · exact row12

end Litt.Coin.Short

namespace Litt

theorem coinShort : CoinShort := Coin.Short.of_rows Coin.Short.all_rows


end Litt
