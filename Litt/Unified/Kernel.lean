module

public import Litt.CoinKernel
public import Litt.CoinSeries
public import Litt.Unified.Numerator
public import Litt.Unified.Subalphabet

@[expose] public section

/-!
# The two denominators in the uniform comparison

The five series stored in `Coin.Data` make sense over any alphabet. We keep the
same probability normalization, so the variable in the counting proof is X/q.
The extra term in Q compared with T accounts for the walks which return to
the initial score before stopping.
-/

open PowerSeries
namespace Litt.Unified
open Coin
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α]

/-- Overlap data for a uniform alphabet of any size. -/
def game (A B : List α) : Data :=
  let p := unif α
  ⟨ov p A A, ov p B B, ov p A B, ov p B A, Sser p A⟩

/-- Keeping the same witnesses for both identities is essential when passing
from D to T in the lead and from the score equation to Q in the margin. -/
structure Kernel (d : Data) (U V Z H K W M : Series) : Prop where
  nU : NN U
  nV : NN V
  nZ : NN Z
  nH : NN H
  nH1 : NN (H - 1)
  nK : NN K
  u0 : constantCoeff U = 0
  v0 : constantCoeff V = 0
  z0 : constantCoeff Z = 0
  h1 : constantCoeff H = 1
  k1 : constantCoeff K = 1
  d1 : constantCoeff d.D = 1
  c1 : constantCoeff d.C₀ = 1
  eU : d.D * U = d.dU
  eV : d.D * V = d.dV
  eC : d.D * (1 + U * V - Z) = d.C₀
  eT : Lser * (1 + d.a + d.b) + 2 * d.S = d.D * (1 + Z - U * V)
  eK : K * d.Q (V * H) = d.D
  lead : d.D ^ 2 * W = d.S * (d.a - d.b) * d.R * K * H
  margin : d.Q (V * H) * M = d.G - 2 * d.P * (V * H)

private theorem renewal_algebra {d : Data} {U V f g : Series}
    (hD : constantCoeff d.D = 1) (hu : d.D * U = d.dU) (hv : d.D * V = d.dV)
    (hf : d.D * f = Lser * d.u + d.S) (hg : d.D * g = Lser * d.v + d.S) :
    d.D * (1 + U * V - f * g) = d.C₀ ∧
    Lser * (1 + d.a + d.b) + 2 * d.S = d.D * (1 + f * g - U * V) := by
  have hn : d.D ≠ 0 := fun h ↦ by simp [h] at hD
  have e : d.D * (U * V - f * g) = d.C₀ - d.D := by
    apply mul_left_cancel₀ hn
    rw [show d.D * (d.D * (U * V - f * g)) =
      (d.D * U) * (d.D * V) - (d.D * f) * (d.D * g) by ring, hu, hv, hf, hg]
    simp only [Data.D, Data.dU, Data.dV, Data.C₀, Dser, DU, DV, Cser,
      Eser, Pser, Gser, Rser]
    ring
  have l : Lser * (1 + d.a + d.b) + 2 * d.S = 2 * d.D - d.C₀ := by
    simp only [Data.D, Data.C₀, Dser, Eser, Cser, Gser, Rser]
    ring
  constructor
  · linear_combination e
  · rw [l]
    linear_combination e

private theorem score_margin (d : Data) (K y W : Series)
    (hD : constantCoeff d.D = 1) (hC : constantCoeff d.C₀ = 1)
    (hk : K * d.Q y = d.D)
    (hm : d.C₀ * d.D * (1 - 2 * Lser * W) =
      Lser * (d.G * d.D + 2 * d.S * d.R * d.J * K * y)) :
    d.Q y * (PowerSeries.mk 1 - 2 * W) = d.G - 2 * d.P * y := by
  have hL : (PowerSeries.mk 1 : Series) * Lser = 1 := mk_one_mul_one_sub_eq_one ℝ
  have hcd : d.C₀ * d.D ≠ 0 := fun h ↦ by
    have := congrArg constantCoeff h
    simp [hD, hC] at this
  have id : d.G * d.dU - d.P * d.C₀ = d.S * d.R * d.J := by
    change d.G * (Lser * d.P + d.S * d.R) -
      d.P * (Lser * d.G + 2 * d.S * d.R) = _
    rw [d.G_eq]
    ring
  let M : Series := PowerSeries.mk 1 - 2 * W
  have step : d.C₀ * d.D * M = d.G * d.D + 2 * d.S * d.R * d.J * K * y := by
    unfold M
    linear_combination (PowerSeries.mk 1) * hm +
      (d.G * d.D + 2 * d.S * d.R * d.J * K * y + 2 * d.C₀ * d.D * W) * hL
  apply mul_left_cancel₀ hcd
  change d.C₀ * d.D * (d.Q y * M) = _
  unfold Data.Q at hk ⊢
  linear_combination (d.C₀ - 2 * d.dU * y) * step + (2 * d.S * d.R * d.J * y) * hk -
    (2 * d.D * y) * id

/-- Extract the common score and renewal series from the game. -/
theorem kernel_exists (hq : 0 < Fintype.card α) {A B : List α}
    (hne : A ≠ B) (hl : A.length = B.length) :
    let p := unif α
    ∃ U V Z H K, Kernel (game A B) U V Z H K
      (PowerSeries.mk (winProb p B A) - PowerSeries.mk (winProb p A B))
      (PowerSeries.mk 1 - 2 * PowerSeries.mk (winProb p B A)) := by
  intro p
  let d := game A B
  have hp := unif_law hq
  have hw : wordProb p A = wordProb p B := by rw [wordProb_unif, wordProb_unif, hl]
  obtain ⟨na, nb⟩ := ne_nil hne hl
  obtain ⟨U, V, f, g, nU, nV, nf, ng, u0, v0, f0, g0, eu, ev, ef, eg⟩ :=
    partB α p hp A B hne hl hw
  obtain ⟨H, K, nH, nH1, nK, h1, k1, hk, _, hlead, hm⟩ :=
    partC_strong _ _ _ _ _ U V f g (ov_zero p A A) (ov_zero p B B) (ov_zero p A B)
      (ov_zero p B A) (Sser_zero p A na) nU nV nf ng u0 v0 f0 g0 eu ev ef eg
      (Psi p A B) (Psi_support p A B na nb) (partA α p hp.sum_eq_one A B hne hl hw)
  simp only [Psi_neg, posPart_Psi p A B nb, posPart_Psi p B A na] at hlead hm
  have d1 : constantCoeff d.D = 1 := denom_one p na
  have c1 : constantCoeff d.C₀ = 1 :=
    C_const (ov_zero p A A) (ov_zero p B B) (ov_zero p A B) (Sser_zero p A na)
  obtain ⟨ec, et⟩ := renewal_algebra (d := d) d1 eu ev ef eg
  exact ⟨U, V, f * g, H, K, nU, nV, nf.mul ng, nH, nH1, nK, u0, v0, by simp [f0],
    h1, k1, d1, c1, eu, ev, ec, et, hk, hlead, score_margin d K (V * H) _ d1 c1 hk hm⟩


end
end Litt.Unified
