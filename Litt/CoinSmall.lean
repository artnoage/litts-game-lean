module

public import Litt.CoinScale
public import Litt.CoinSteps

@[expose] public section

/-!
# Six overlap patterns at lengths five and six

A certificate for F writes F = A + (1-z)B with nonnegative A and B.
In the first row R has no such certificate. There we first
subtract 1/(1-z) from R/D and R/C₀.
-/

open PowerSeries
namespace Litt.Coin.Long.Small
open Short

theorem extra {R D : Series} (e : constantCoeff D = 1) (p : Pos (s * D⁻¹))
    (hr : Cover (R * s - D)) : Pos (R * D⁻¹) := by
  have dn : NN D⁻¹ := by simpa using cv_one.nn p.nn
  have h' : NN ((R * s - D) * h * D⁻¹) := NN.mul hr dn
  rw [show R * D⁻¹ = h + (R * s - D) * h * D⁻¹ by
    linear_combination -R * D⁻¹ * sh + h * inv_right e]
  exact h_pos.add_nn h'

theorem all_cases {d : Data} (ed : constantCoeff d.D = 1) (ec : constantCoeff d.C₀ = 1)
    (eg : constantCoeff d.G = 1) (ef : Cover (d.a - d.b)) (ej : Cover d.J)
    (hd : Cover (s ^ 2 - d.D)) (hc : Cover (s ^ 2 - d.C₀)) (hg : Cover d.G)
    (hr : (Cover d.R ∧ constantCoeff d.R = 1) ∨
      (Cover (d.R * s - d.D) ∧ Cover (d.R * s - d.C₀))) : Good d := by
  have pd := step_pos ed hd
  have pc := step_pos ec hc
  refine ⟨ef.nn pd.nn, ej.nn pd.nn, ?_, hg.pos eg pc, ?_⟩
  · rcases hr with ⟨h,r⟩ | ⟨h,_⟩
    · exact h.pos r pd
    · exact extra ed pd h
  · rcases hr with ⟨h,_⟩ | ⟨_,h⟩
    · exact h.nn pc.nn
    · exact (extra ec pc h).nn

private theorem first : Good ⟨z ^ 3 + z ^ 4, z ^ 3, z + z ^ 4, z ^ 2, z ^ 5⟩ := by
  refine all_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inr ⟨?_, ?_⟩)
  all_goals simp only [Data.D, Data.C₀, Data.R, Data.G, Data.J, Dser, Cser, Eser, Rser, Gser, l_eq]
  · simp
  · simp
  · simp
  · convert cv_nn (nn_pow z_nn 4) using 1
    ring
  · convert cv_p using 1
    ring
  · refine cover (A := z ^ 4 + z ^ 6) (B := z ^ 2) ?_ ?_ ?_
    · unfold s; ring
    · exact (nn_pow z_nn 4).add (nn_pow z_nn 6)
    · exact nn_pow z_nn 2
  · refine cover (A := 2 * z ^ 6) (B := z ^ 2 + z ^ 3) ?_ ?_ ?_
    · unfold s; ring
    · exact two_nn.mul (nn_pow z_nn 6)
    · exact (nn_pow z_nn 2).add (nn_pow z_nn 3)
  · convert cv_nn ((NN.one.add (nn_pow z_nn 4)).add (two_nn.mul (nn_pow z_nn 7))) using 1
    ring
  · refine cover (A := z ^ 4 + z ^ 6) (B := 2 * z ^ 3) ?_ ?_ ?_
    · unfold s; ring
    · exact (nn_pow z_nn 4).add (nn_pow z_nn 6)
    · exact two_nn.mul (nn_pow z_nn 3)
  · refine cover (A := 2 * z ^ 6) (B := z ^ 3 + 2 * z ^ 3) ?_ ?_ ?_
    · unfold s; ring
    · exact two_nn.mul (nn_pow z_nn 6)
    · exact (nn_pow z_nn 3).add (two_nn.mul (nn_pow z_nn 3))

local macro "poly_nn" : tactic =>
  `(tactic| with_reducible
    repeat' first
    | apply NN.add
    | apply NN.mul
    | exact nn_pow z_nn _
    | exact z_nn
    | exact NN.one
    | exact nn_zero
    | exact two_nn)

private theorem case2 : Good ⟨z ^ 2 + z ^ 4, z ^ 3 + z ^ 4, z ^ 4, z ^ 4, z ^ 5⟩ := by
  refine all_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_⟩)
  all_goals simp only [Data.D, Data.C₀, Data.R, Data.G, Data.J, Dser, Cser, Eser, Rser, Gser, l_eq]
  all_goals try (simp; done)
  · refine cover (A := 0) (B := z ^ 2) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3) (B := 1 + z) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + z ^ 5 + z ^ 6 + z ^ 8) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + 2 * z ^ 6 + 2 * z ^ 8) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2 + z ^ 3 + 2 * (z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7)) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2 + z ^ 3) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn

private theorem case3 : Good ⟨z ^ 2 + z ^ 4, z ^ 3 + z ^ 4, 0, 0, z ^ 5⟩ := by
  refine all_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_⟩)
  all_goals simp only [Data.D, Data.C₀, Data.R, Data.G, Data.J, Dser, Cser, Eser, Rser, Gser, l_eq]
  all_goals try (simp; done)
  · refine cover (A := 0) (B := z ^ 2) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3) (B := 1 + z) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + z ^ 5 + z ^ 6) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + 2 * z ^ 6) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2 + z ^ 3 + 2 * (z ^ 4 + z ^ 5 + z ^ 6 + z ^ 7 + z ^ 8)) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2 + z ^ 3 + 2 * z ^ 4) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn

private theorem case4 : Good ⟨z ^ 2 + z ^ 4, z ^ 3, z ^ 2 + z ^ 4, z ^ 3, z ^ 5⟩ := by
  refine all_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_⟩)
  all_goals simp only [Data.D, Data.C₀, Data.R, Data.G, Data.J, Dser, Cser, Eser, Rser, Gser, l_eq]
  all_goals try (simp; done)
  · refine cover (A := z ^ 4) (B := z ^ 2) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 0) (B := 1 + z + z ^ 3) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + z ^ 4) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + z ^ 4) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2 + z ^ 3 + z ^ 4) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn

private theorem case5 : Good ⟨z ^ 2 + z ^ 4, z ^ 3, z ^ 3, z ^ 4, z ^ 5⟩ := by
  refine all_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_⟩)
  all_goals simp only [Data.D, Data.C₀, Data.R, Data.G, Data.J, Dser, Cser, Eser, Rser, Gser, l_eq]
  all_goals try (simp; done)
  · refine cover (A := z ^ 4) (B := z ^ 2) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 0) (B := 1 + z + z ^ 3) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + z ^ 6) (B := z ^ 4 + z ^ 6) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 2 * z ^ 6) (B := z ^ 3 + 2 * z ^ 4 + 2 * z ^ 6) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2 + z ^ 3 + z ^ 4 + 2 * z ^ 5) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn

private theorem case6 : Good ⟨z ^ 2 + z ^ 4, z ^ 3 + z ^ 5, z ^ 3 + z ^ 5, z ^ 4, z ^ 6⟩ := by
  refine all_cases ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (.inl ⟨?_, ?_⟩)
  all_goals simp only [Data.D, Data.C₀, Data.R, Data.G, Data.J, Dser, Cser, Eser, Rser, Gser, l_eq]
  all_goals try (simp; done)
  · refine cover (A := 0) (B := z ^ 2 + z ^ 4) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 5) (B := 1 + z + z ^ 3) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + z ^ 4 + z ^ 6 + z ^ 8) (B := z ^ 6) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := z ^ 3 + 2 * z ^ 6 + 2 * z ^ 8) (B := z ^ 4 + 2 * z ^ 6) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2 + z ^ 3 + z ^ 4 + z ^ 5 + 2 * (z ^ 5 + z ^ 7)) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn
  · refine cover (A := 1 + z ^ 2) (B := 0) ?_ ?_ ?_
    · unfold s; ring
    all_goals poly_nn

theorem special : ∀ t ∈ exceptional, Good (fromRow t) := by
  intro t ht
  simp only [exceptional, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [fromRow, poly, pow_one, add_zero]
  · exact first
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6

theorem small {A B : Word} (ho : Ordered A B) (hc : ¬ HasConstant A B)
    (hm : 5 ≤ A.length) (hn : A.length ≤ 7) : Good (data A B) :=
  finite_good special ho hc hm hn

end Litt.Coin.Long.Small
