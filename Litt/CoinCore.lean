module

public import Litt.Assembly

@[expose] public section

/-!
# Binary words in Litt's game, the statements about explicit series

Use the probability normalization of `Core` throughout. Substituting `X / 2` for the variable
of the binary sections multiplies each coefficient of degree `n` by `2⁻ⁿ` and preserves signs.
Alice has the larger autocorrelation. Only Bob's margin is needed for `TargetCoin`.

`CoinKernel` exposes the positive-score root used inside Part C. The five case statements
concern only overlap series and that root. `CoinAssembly` states the final implication.
-/

open PowerSeries

namespace Litt
namespace Coin

abbrev Word := List (Fin 2)
abbrev Series := PowerSeries ℝ

def Ordered (A B : Word) : Prop := A.length = B.length ∧ autocorr B < autocorr A

def HasConstant (A B : Word) : Prop :=
  (∃ x, A = List.replicate A.length x) ∨ (∃ x, B = List.replicate B.length x)

/-- The four overlaps and the common word weight, in the order used in Part C. -/
structure Data where
  a : Series
  b : Series
  u : Series
  v : Series
  S : Series

noncomputable def data (A B : Word) : Data :=
  let p := unif (Fin 2)
  ⟨ov p A A, ov p B B, ov p A B, ov p B A, Sser p A⟩

namespace Data
variable (d : Data)

noncomputable def D : Series := Dser d.a d.b d.u d.v d.S
noncomputable def C₀ : Series := Cser d.a d.b d.u d.v d.S
noncomputable def R : Series := Rser d.a d.b d.u d.v
noncomputable def G : Series := Gser d.a d.b d.u d.v
noncomputable def P : Series := Pser d.a d.b d.u d.v
noncomputable def J : Series := 1 - d.a + d.b
noncomputable def dU : Series := DU d.a d.b d.u d.v d.S
noncomputable def dV : Series := DV d.a d.b d.u d.v d.S
noncomputable def V : Series := d.dV * d.D⁻¹
noncomputable def Q (y : Series) : Series := d.C₀ - 2 * d.dU * y

/-- Part C takes `y = V H` and `K = D / Q`. Its public statement forgets these relations.
The quadratic identifies the root with zero constant term. -/
def IsRoot (y : Series) : Prop :=
  constantCoeff y = 0 ∧ NN y ∧ NN (y - d.V) ∧ NN (d.D * (d.Q y)⁻¹) ∧
    d.C₀ * y = d.dV + d.dU * y ^ 2

/-- Keeping the initial monomial avoids division by a power of `X`. The lemma `lead`
already extracts the first shift and its positive coefficient. -/
def SelfNN : Prop := NN ((d.a - d.b) * d.D⁻¹)

/-- The two margin factors in the usual comparison. -/
def Regular : Prop := Pos (d.G * d.C₀⁻¹) ∧ NN (d.R * d.C₀⁻¹)

/-- Alternative margin identity, used for constant words and for words of length at most four. The series `DU` has constant term
zero, so specify both quotients by multiplication and require a nonzero multiplier. -/
def ViaDU : Prop :=
  d.dU ≠ 0 ∧ ∃ f g : Series, Pos f ∧ NN g ∧ d.dU * f = d.P ∧ d.dU * g = d.S * d.R

/-- The pair 0101/0011 uses the same comparison with one next hit retained.
The remaining term uses the nonnegative series `y - V`. -/
def Shifted : Prop :=
  Pos ((d.G - 2 * d.P * d.V) * (d.Q d.V)⁻¹) ∧ NN (d.R * (d.Q d.V)⁻¹)

end Data
end Coin

open Coin

/-- The additional output needed from the calculation in Part C. The series in parentheses
is the margin with coefficient `1 - 2 * winProb p B A n` at each horizon `n`. -/
def CoinKernel : Prop :=
  ∀ A B : Word, Ordered A B →
    let d := data A B
    ∃ y : Series, d.IsRoot y ∧
      d.Q y * (PowerSeries.mk 1 - 2 * PowerSeries.mk (winProb (unif (Fin 2)) B A)) =
        d.G - 2 * d.P * y

/-- One word constant. Here the comparison is directly with `Q`. -/
def CoinConst : Prop :=
  ∀ A B : Word, Ordered A B → HasConstant A B →
    let d := data A B
    d.SelfNN ∧ Pos (d.R * d.D⁻¹) ∧ d.ViaDU ∧
      ∀ y : Series, d.IsRoot y → NN (d.J * (d.Q y)⁻¹)

/-- Both words nonconstant, the factor `J`. Multiplication by `D / Q` gives the required bound on `J / Q`. -/
def CoinJ : Prop :=
  ∀ A B : Word, Ordered A B → ¬HasConstant A B → 5 ≤ A.length →
    let d := data A B
    NN (d.J * d.D⁻¹)

/-- Both words nonconstant. The self-overlap difference, with its initial zeros left in place. -/
def CoinSelf : Prop :=
  ∀ A B : Word, Ordered A B → ¬HasConstant A B → 5 ≤ A.length → (data A B).SelfNN

/-- Both words nonconstant, length at least five, including the exceptional configuration of length five. -/
def CoinLong : Prop :=
  ∀ A B : Word, Ordered A B → ¬HasConstant A B → 5 ≤ A.length →
    let d := data A B
    Pos (d.R * d.D⁻¹) ∧ d.Regular

/-- Both words nonconstant, length at most four. The alternatives include the two exceptional pairs of length four.
Lengths below three are covered by the same statement. -/
def CoinShort : Prop :=
  ∀ A B : Word, Ordered A B → ¬HasConstant A B → A.length < 5 →
    let d := data A B
    d.SelfNN ∧ Pos (d.R * d.D⁻¹) ∧ NN (d.J * d.D⁻¹) ∧ (d.ViaDU ∨ d.Regular ∨ d.Shifted)

/-- Combine the binary estimates with `lead`, `lawFirstDifference` and the uniform bridge.
For the margin `M`, the kernel gives `DU M = P + S R J / Q`. For `t = 0` or `V` it gives
`Q(t) M = G - 2 P t + 2 S R (J / Q) (y - t)`. Here the unadorned `Q` means `Q(y)`. -/
def CoinAssembly : Prop :=
  PartA → PartB → PartC → CoinKernel → CoinConst → CoinJ → CoinSelf → CoinLong →
    CoinShort → TargetCoin

end Litt
