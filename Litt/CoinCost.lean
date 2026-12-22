module

public import Litt.CoinMass

@[expose] public section

/-!
# The two additional partial-sum criteria for binary overlaps

The leading monomial m has weight x. We retain it in a-b so the negative
part N has weight g = x times the normalized deficit of the paper.
-/

open PowerSeries Finset
namespace Litt.Coin.Long

/-- The two comparison tests of Part D and two sufficient tests for J and a-b. -/
structure Tests (a b u v x g : ℝ) : Prop where
  one : u + v + 2 * a * b ≤ 1
  two : a + b + 2 * a * b + 2 * u * v / (u + v) ≤ 1
  j : a + b + a * b + u * v + a ≤ 1
  lead : x * (a + b + a * b + u * v) + (1 - x) * g ≤ x

/-- Keep the common initial powers in the improved estimate. The two
subtractions A-m and A-N have nonnegative coefficients. -/
theorem improved {A M c m N P : Series} {a b x g : ℝ}
    (na : NN A) (nb : NN M) (nm : NN m) (nn : NN N) (np : NN P)
    (am : NN (A - m)) (an : NN (A - N))
    (a0 : constantCoeff A = 0) (b0 : constantCoeff M = 0)
    (m0 : constantCoeff m = 0) (n0 : constantCoeff N = 0)
    (ba : ∀ n, rs A n ≤ a) (bb : ∀ n, rs M n ≤ b)
    (bm : ∀ n, rs m n ≤ x) (bn : ∀ n, rs N n ≤ g)
    (ban : ∀ n, rs (A - N) n ≤ a - g)
    (pre : ∀ n, rs N n = 0 ∨ rs m n = x)
    (eb : b < 1) (ab : a + b ≤ 1) (cost : x * (a + b) + (1 - x) * g ≤ x)
    (ec : (1 + A - M) * c = 1) (n : ℕ) :
    0 ≤ rs ((m - N + P) * c) n := by
  let θ := 1 / (1 - b)
  have hθ : 0 ≤ θ := by unfold θ; exact div_nonneg zero_le_one (by linarith)
  have eθ : θ * (1 - b) = 1 := one_div_mul_cancel (by linarith : 1 - b ≠ 0)
  have key := mul_le_mul_of_nonneg_right ab hθ
  have q := PE.quot (θ := θ) (lo := 1) (hi := 1) na nb a0 b0 ba bb
    (fun n => (rs_one n).ge) (fun n => (rs_one n).le) hθ (by linarith) (by linarith) ec
  have qc : ∀ n, 0 ≤ rs c n := fun n => (q n).1
  rcases pre n with e | e
  · have u := rs_mul_le nn n0 (n := n) fun i _ => (q i).2
    rw [add_mul, sub_mul, rs_add, rs_sub]
    rw [e, zero_mul] at u
    linarith [PE.rs_mul_nn nm qc n, PE.rs_mul_nn np qc n]
  let R := m * (A - N) + N * M
  have rn := (nm.mul an).add (nn.mul nb)
  have r0 : constantCoeff R = 0 := by simp [R, m0, n0]
  have rb : rs R n ≤ x * (a - g) + g * b := by
    unfold R; rw [rs_add]
    exact add_le_add (PE.rs_prod nm m0 an bm ban n) (PE.rs_prod nn n0 nb bn bb n)
  have ru := (rs_mul_le rn r0 (n := n) fun i _ => (q i).2).trans
    (mul_le_mul_of_nonneg_right rb hθ)
  have t := PE.rs_mul_nn ((np.add (nn.mul am)).add (nm.mul nb)) qc n
  have idn : (m - N + P) * c = m - N + (P + N * (A - m) + m * M) * c - R * c := by
    unfold R
    linear_combination (m - N) * ec
  rw [idn, rs_sub, rs_add, rs_sub, e]
  have hcost : 0 ≤ x - g - (x * (a - g) + g * b) * θ := by
    have hc := mul_le_mul_of_nonneg_right cost hθ
    linear_combination hc + (x - g) * eθ
  change rs (R * c) n ≤ _ at ru
  linarith [bn n]

theorem ordered_diff {a b : Finset ℕ} {i : ℕ} (e : First a b i) (r : ℝ) :
    series r a - series r b = series r {i} - series r (b \ a) +
      series r ((a \ b) \ {i}) := by
  have t : {i} ⊆ a \ b := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨e.yes, e.no⟩)
  rw [← series_sub t]
  have k : series r a - series r b = series r (a \ b) - series r (b \ a) := by
    ext j
    simp only [map_sub, series, coeff_mk, mem_sdiff]
    split_ifs <;> first | tauto | ring
  rw [k]; ring

/-- Turn the two scalar estimates into partial-sum bounds. -/
theorem sums {r : ℝ} (hr : 0 < r) {a b u v : Finset ℕ} {i : ℕ}
    (e : First a b i) (ea : 0 ∉ a) (eb : 0 ∉ b) (eu : 0 ∉ u)
    (test : Tests (wt r a) (wt r b) (wt r u) (wt r v) (r ^ i) (wt r (b \ a)))
    {c : Series}
    (ec : (1 + series r a + series r b + series r a * series r b -
        series r u * series r v) * c = 1) (n : ℕ) :
    0 ≤ rs ((1 - series r a + series r b) * c) n ∧
    0 ≤ rs ((series r a - series r b) * c) n := by
  have nn := series_nn hr.le
  have ub := rs_le hr.le
  have a0 := series_zero r ea
  have b0 := series_zero r eb
  have u0 := series_zero r eu
  have p := lt_of_lt_of_le (pow_pos hr i) (wt_term hr.le e.yes)
  have bp := wt_nonneg hr.le b
  have huv : wt r u * wt r v < 1 := by linarith [test.j, mul_nonneg p.le bp]
  constructor
  · exact PE.crit (nn a) (nn b) (nn u) (nn v) a0 b0 u0 (ub a) (ub b) (ub u) (ub v)
      ec huv (nn a) (nn b) a0 (ub a) test.j n
  let A := series r a + series r b + series r a * series r b
  have nA : NN A := ((nn a).add (nn b)).add ((nn a).mul (nn b))
  have nM := (nn u).mul (nn v)
  have m0 : 0 ∉ ({i} : Finset ℕ) := by rw [mem_singleton]; exact Nat.ne_of_lt e.pos
  have ns : b \ a ⊆ b := sdiff_subset
  have as' : {i} ⊆ a := singleton_subset_iff.mpr e.yes
  have ab := PE.rs_prod (nn a) a0 (nn b) (ub a) (ub b)
  rw [ordered_diff e r]
  apply improved (a := wt r a + wt r b + wt r a * wt r b) nA nM (nn _) (nn _) (nn _)
    _ _ (by simp [A, a0, b0]) (by simp [u0]) (series_zero r m0)
    (series_zero r fun h => eb (ns h)) _ (PE.rs_prod (nn u) u0 (nn v) (ub u) (ub v))
    (ub {i}) (ub (b \ a)) _ _ huv _ _ _
  · rw [show A - series r {i} = series r a - series r {i} + series r b +
        series r a * series r b by unfold A; ring, series_sub as']
    exact ((nn _).add (nn _)).add ((nn _).mul (nn _))
  · rw [show A - series r (b \ a) = series r a + (series r b - series r (b \ a)) +
        series r a * series r b by unfold A; ring, series_sub ns]
    exact ((nn _).add (nn _)).add ((nn _).mul (nn _))
  · intro j
    unfold A
    rw [rs_add, rs_add]
    exact add_le_add (add_le_add (ub a j) (ub b j)) (ab j)
  · intro j
    rw [show A - series r (b \ a) = series r a + (series r b - series r (b \ a)) +
        series r a * series r b by unfold A; ring, series_sub ns, rs_add, rs_add]
    have := ub (b \ (b \ a)) j
    rw [wt_subset ns] at this
    linarith [ub a j, ab j]
  · intro j
    rcases lt_or_ge j i with hj | hj
    · left
      apply rs_before hj
      intro k hk
      rw [mem_sdiff] at hk
      exact le_of_not_gt fun h => hk.2 ((e.early k h).mpr hk.1)
    · right; rw [wt_single, rs_term r hj]
  · linarith [test.j]
  · rw [wt_single]; exact test.lead
  · unfold A
    linear_combination ec

def Good (d : Data) : Prop :=
  d.SelfNN ∧ NN (d.J * d.D⁻¹) ∧ Pos (d.R * d.D⁻¹) ∧ d.Regular

def Checks (r : ℝ) (A B : Word) (i : ℕ) : Prop :=
  Tests (wt r (mask A A)) (wt r (mask B B)) (wt r (mask A B)) (wt r (mask B A))
    (r ^ i) (wt r (mask B B \ mask A A))

theorem transfer {r : ℝ} {A B : Word} {i : ℕ} (hl : A.length = B.length)
    (hl' : 2 ≤ A.length) (e : First (mask A A) (mask B B) i)
    (r1 : 1 < 2 * r) (rd : 1 - 2 * r + 2 * r ^ A.length ≤ 0)
    (test : Checks r A B i) : Good (data A B) := by
  have hr : 0 < r := by linarith
  have hp : IsLaw (unif (Fin 2)) := unif_law (by simp)
  have he : 1 - 2 * r + 2 * wordProb (unif (Fin 2)) A * (2 * r) ^ A.length ≤ 0 := by
    rw [wordProb_unif, Fintype.card_fin, Nat.cast_ofNat, mul_assoc 2, ← mul_pow,
      show (2 : ℝ)⁻¹ * (2 * r) = r by ring]
    exact rd
  obtain ⟨hR, hG, hC, hD⟩ := partD _ _ _ _ _ _ _ _ _ _ _
    (o_nn A A) (o_nn B B) (o_nn A B) (o_nn B A)
    (o_zero ..) (o_zero ..) (o_zero ..) (o_zero ..) (wordProb_pos hp A) hl' r1 he
    (psum_o rfl hr.le) (psum_o rfl hr.le) (psum_o hl hr.le) (psum_o hl.symm hr.le)
    test.one test.two
  let E := Eser (o A A) (o B B) (o A B) (o B A)
  let c := rescale (2 * r) E⁻¹
  have ec : (1 + series r (mask A A) + series r (mask B B) +
      series r (mask A A) * series r (mask B B) -
      series r (mask A B) * series r (mask B A)) * c = 1 := by
    have t : E * E⁻¹ = 1 := inv_right (by simp [E, Eser])
    have eq := congrArg (rescale (2 * r)) t
    rw [map_mul, map_one] at eq
    change rescale (2 * r) E * c = 1 at eq
    unfold E Eser at eq
    simp only [map_add, map_sub, map_mul, map_one, rescale_o rfl, rescale_o hl, rescale_o hl.symm] at eq
    exact eq
  have t := sums hr e (zero_mask A A) (zero_mask B B) (zero_mask A B) test ec
  refine ⟨hD (o A A - o B B) (fun n => ?_), hD (1 - o A A + o B B) (fun n => ?_),
    hR, hG, hC⟩
  · rw [psum_eq, map_mul, map_sub, rescale_o rfl, rescale_o rfl]
    exact (t n).2
  · rw [psum_eq, map_mul, map_add, map_sub, map_one, rescale_o rfl, rescale_o rfl]
    exact (t n).1

end Litt.Coin.Long
