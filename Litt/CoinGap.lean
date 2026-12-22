module

public import Litt.CoinAlt

@[expose] public section

/-!
# The cost of the missing periods

Use k = ℓ-s. The total weight of shifts in (s,ℓ) is r^s times the
geometric sum over [1,k). Write the unused part as r^s times δ.
-/

open PowerSeries Finset
namespace Litt.Coin.Long
open PE

variable {A B : Word} {n i j p s t : ℕ}

variable {r : ℝ} {S T : Finset ℕ} {k : ℕ}

theorem first_gap (hl : A.length = B.length) (e : First (mask A A) (mask B B) s) :
    mask B B \ mask A A ⊆ Ico (s+1) A.length := by
  intro i hi
  obtain ⟨hb, ha⟩ := mem_sdiff.mp hi
  have t := ((mem_mask rfl _).mp hb).2.1
  refine mem_Ico.mpr ⟨?_, by omega⟩
  rcases lt_trichotomy i s with h | h | h
  · exact False.elim (ha ((e.early _ h).mpr hb))
  · exact False.elim (e.no (h ▸ hb))
  · omega

theorem height (hr : Radius r) (hk : 1 ≤ k) (rd : 2*r - 1 ≤ 3*r^(s+k))
    (hs : 3 ≤ s) :
    wt r (Ico (s+1) (s+k)) ≤ r^s * (1 - 2*(1-3*r^s)*r^k) := by
  have h : wt r (Ico (s+1) (s+k)) * (r-1) = r^(s+k) - r^(s+1) :=
    geom_sum_Ico_mul r (by omega)
  rw [pow_add, pow_succ] at h
  rw [pow_add] at rd
  have hθ : r^s ≤ 0.13 := (hr.bound hs).trans (by norm_num)
  have hp := hr.pos
  have a : 0 ≤ (2*r-1) * (1-3*r^s) * r^k :=
    mul_nonneg (mul_nonneg (by linarith [hr.lo]) (by linarith)) (pow_nonneg hp.le _)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr.lt)
  have f := mul_le_mul_of_nonneg_left rd (pow_nonneg hp.le s)
  have g := mul_nonneg (pow_nonneg hp.le s) a
  linarith only [f,g,h]

theorem uv_of_le (hr : Radius r) {x : ℝ} (hx : 0 ≤ x)
    (e : ∀ i ∈ S, ∀ j ∈ T, r^(i+j) ≤ x) : wt r S * wt r T ≤ 4.1*x := by
  rcases S.eq_empty_or_nonempty with h | h
  · simp only [h, wt, sum_empty, zero_mul]; positivity
  rcases T.eq_empty_or_nonempty with g | g
  · simp only [g, wt, sum_empty, mul_zero]; positivity
  refine (uv_num hr (S := S) (T := T) (n := S.min' h + T.min' g) ?_).trans
    (mul_le_mul_of_nonneg_left (e _ (min'_mem _ h) _ (min'_mem _ g)) (by norm_num))
  exact fun i hi j hj => Nat.add_le_add (min'_le _ _ hi) (min'_le _ _ hj)

theorem before_first (hr : Radius r)
    (hmin : ∀ i ∈ mask A A, p ≤ i) (hp : p+1 ∉ mask A A) :
    wt r (mask A A) ≤ 1.519 * r^p := by
  have ht : ∀ j ∈ mask A A, j ∈ ({p} : Finset ℕ) ∨ p+2 ≤ j := by
    intro j hj
    have := hmin _ hj
    have h : j ≠ p+1 := fun e => hp (e ▸ hj)
    rw [mem_singleton]; omega
  have h := wt_bound hr.pos.le hr.lt _ _ ht
  rw [wt_single, pow_add] at h
  have t : r^p * r^2 / (1-r) ≤ r^p * 0.506^2 / 0.494 := by
    have h1 := hr.pos
    have h2 := hr.hi
    have h3 : 0.494 ≤ 1-r := by linarith
    gcongr
  have t' := (le_div_iff₀ (by norm_num : (0 : ℝ) < 0.494)).mp t
  linarith only [h, t', pow_nonneg hr.pos.le p]

theorem early_cost {a b c x y z g : ℝ} (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hg : 0 ≤ g)
    (a1 : a ≤ 1.519*y) (b1 : b ≤ 1.519*y) (c1 : c ≤ 4.1*y)
    (ya : y ≤ 0.066) (yz : y ≤ 0.506^2*z) (xs : x ≤ 0.017)
    (gap : g ≤ x * (1 - 2*(1-3*x)*z)) :
    x*(a+b+a*b+c)+(1-x)*g ≤ x := by
  have ab := mul_le_mul a1 b1 hb (by positivity)
  have ys := mul_le_mul_of_nonneg_right ya hy
  have t : a+b+a*b+c ≤ 1.87*z := by linarith only [a1, b1, c1, ab, ys, yz, hz]
  have z1 := mul_le_mul_of_nonneg_right xs (mul_nonneg hx hz)
  linarith only [mul_le_mul_of_nonneg_left t hx, z1, mul_nonneg hx hg, mul_nonneg hx hz, gap]

theorem early (hr : Radius r) (hl : A.length = B.length)
    (e : First (mask A A) (mask B B) s) (hpa : p ∈ mask A A)
    (hm : ∀ i ∈ mask A A, p ≤ i) (hps : p < s) (hk : 2 ≤ k) (hlen : A.length = s+k)
    (hgap : (mask B B \ mask A A).Nonempty)
    (gap : wt r (mask B B \ mask A A) ≤ r^s * (1-2*(1-3*r^s)*r^k)) :
    r^s * (wt r (mask A A) + wt r (mask B B) + wt r (mask A A) * wt r (mask B B) +
      wt r (mask A B) * wt r (mask B A)) +
      (1-r^s) * wt r (mask B B \ mask A A) ≤ r^s := by
  have hpb := (e.early _ hps).mp hpa
  have hmb : ∀ i ∈ mask B B, p ≤ i := by
    intro i hi
    by_cases h : i < s
    · exact hm i ((e.early _ h).mpr hi)
    · omega
  have no : p+1 ∉ mask A A := by
    intro h
    obtain ⟨i,hi⟩ := hgap
    have hh := mem_Ico.mp (first_gap hl e hi)
    apply (mem_sdiff.mp hi).2
    exact (mem_mask rfl i).mpr ⟨by omega, hh.2,
      above_adjacent (((mem_mask rfl _).mp hpa).2.2)
        (((mem_mask rfl _).mp h).2.2) (by omega)⟩
  have hsa : p+1 < s := by
    have h : p+1 ≠ s := fun hs => no (hs.symm ▸ e.yes)
    omega
  have hpk : k+2 ≤ p := by
    by_contra! h
    have hd := min_dvd hpa hm (((mem_mask rfl _).mp e.yes).2.2) (by omega)
    have hpos := e.pos
    exact e.no ((mem_mask rfl s).mpr ⟨hpos, by omega,
      per_mul (((mem_mask rfl _).mp hpb).2.2) hd⟩)
  have far : ∀ i ∈ mask A B, ∀ j ∈ mask B A, p ≤ i+j := by
    intro i hi j hj
    by_cases h : i+j < A.length
    · exact hm _ (common hl hi hj h).1
    · omega
  have pos := hr.pos
  refine early_cost (wt_nonneg pos.le _) (pow_nonneg pos.le _) (pow_nonneg pos.le _)
    (pow_nonneg pos.le _) (wt_nonneg pos.le _) (before_first hr hm no)
    (before_first hr hmb (fun h => no ((e.early _ hsa).mpr h))) (uv_num hr far)
    ?_ ?_ ?_ gap
  · exact (hr.bound (show 4 ≤ p by omega)).trans (by norm_num)
  · refine (hr.pow hpk).trans ?_
    rw [pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_right (hr.bound (le_refl 2)) (pow_nonneg pos.le k)
  · exact (hr.bound (show 6 ≤ s by omega)).trans (by norm_num)

end Litt.Coin.Long
