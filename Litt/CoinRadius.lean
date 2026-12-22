module

public import Litt.CoinPeriod

@[expose] public section

/-!
# A radius for the long words and geometric bounds on overlap sums
-/

open PowerSeries Finset
namespace Litt.Coin.Long
open PE

variable {A B : Word} {n i j p s t : ℕ}

structure Radius (r : ℝ) : Prop where
  lo : 1 / 2 < r
  hi : r ≤ 0.506

variable {r : ℝ} {S T : Finset ℕ}

theorem Radius.pos (h : Radius r) : 0 < r := by linarith [h.lo]
theorem Radius.lt (h : Radius r) : r < 1 := by linarith [h.hi]

theorem Radius.pow (h : Radius r) {i j : ℕ} (e : i ≤ j) : r ^ j ≤ r ^ i :=
  pow_le_pow_of_le_one h.pos.le h.lt.le e

theorem Radius.bound (h : Radius r) {i j : ℕ} (e : i ≤ j) : r ^ j ≤ (0.506 : ℝ) ^ i :=
  (h.pow e).trans (pow_le_pow_left₀ h.pos.le h.hi i)

private theorem half_bound (hn : 8 ≤ n) : n * (1 / 2 : ℝ) ^ n ≤ 1 / 32 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ, Nat.cast_succ]
    have h : (8 : ℝ) ≤ n := by exact_mod_cast hn
    have hc := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ n by linarith)
      (show 0 ≤ (1 / 2 : ℝ) ^ n by positivity)
    linarith only [ih, hc]

/-- At this slightly smaller radius the upper estimate on 2r-1 is immediate. -/
theorem radius_exists (hn : 8 ≤ n) :
    ∃ r : ℝ, Radius r ∧ 1 - 2*r + 2*r^n ≤ 0 ∧ 2*r-1 ≤ 3*r^n := by
  let w := (1/2 : ℝ)^n
  have hw : 0 < w := by unfold w; positivity
  have hw' : w ≤ 1/256 := by
    exact (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hn).trans
      (by norm_num)
  let r := (1 + 3*w)/2
  have hr : Radius r := by unfold r; constructor <;> linarith
  refine ⟨r, hr, ?_, ?_⟩
  · have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(3*w) by linarith) n
    have hn' : n * w ≤ 1/32 := half_bound hn
    have low : (2/3 : ℝ) ≤ (1 + -(3*w)) ^ n := by linarith only [hb, hn']
    have prod : (1 + 3*w)^n * (1 + -(3*w))^n ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
    have h := mul_le_mul_of_nonneg_left low (show 0 ≤ (1 + 3*w)^n by positivity)
    have h' := mul_le_mul_of_nonneg_right (show (1+3*w)^n ≤ 3/2 by linarith only [h, prod]) hw.le
    have e : r^n = (1+3*w)^n * w := by
      rw [show r = (1+3*w)*(1/2) by unfold r; ring, mul_pow]
    rw [e]; unfold r; linarith only [h']
  · have e : w ≤ r^n := pow_le_pow_left₀ (by norm_num) hr.lo.le _
    linarith only [e, show 2*r-1 = 3*w by unfold r; ring]

theorem geo (hr : Radius r) (e : ∀ i ∈ S, n ≤ i) :
    wt r S ≤ r ^ n / (1 - r) := by
  simpa [wt] using wt_bound hr.pos.le hr.lt (S := S) ∅ n (fun i hi => Or.inr (e i hi))

theorem wt_split (r : ℝ) (S : Finset ℕ) (n : ℕ) :
    wt r S = wt r (S.filter fun i => i < n) + wt r (S.filter fun i => n ≤ i) := by
  unfold wt
  simpa only [not_lt] using (sum_filter_add_sum_filter_not S (fun i => i < n)
    (fun i => r^i)).symm


def Spaced (S : Finset ℕ) := ∀ j ∈ S, j+1 ∉ S

theorem spaced_geo (hr : Radius r) (e : ∀ i ∈ S, n ≤ i) (hs : Spaced S) :
    wt r S * (1-r^2) ≤ r^n := by
  let T := S.image (fun i => i + 1)
  have he : wt r T = wt r S * r := by
    unfold wt T
    rw [sum_image (by intro a _ b _ hab; exact Nat.add_right_cancel hab), sum_mul]
    exact sum_congr rfl fun j _ => pow_succ r j
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun j hj hj' => ?_
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj'
    exact hs i hi hj
  have hm : ∀ i ∈ S ∪ T, n ≤ i := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact e i h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact (e _ hj).trans (Nat.le_succ j)
  have h := (le_div_iff₀ (sub_pos.mpr hr.lt)).mp (geo hr hm)
  rw [show wt r (S ∪ T) = wt r S + wt r T from sum_union hd, he] at h
  linarith only [h]

theorem uv_est (hr : Radius r) (e : ∀ i ∈ S, ∀ j ∈ T, n ≤ i+j) :
    wt r S * wt r T ≤ r^n / (1-r)^2 := by
  have h1 := hr.lt
  have h2 := hr.pos
  rcases S.eq_empty_or_nonempty with h | h
  · rw [h]; simp only [wt, sum_empty, zero_mul]; positivity
  rcases T.eq_empty_or_nonempty with g | g
  · rw [g]; simp only [wt, sum_empty, mul_zero]; positivity
  have t := mul_le_mul (geo hr (S := S) (n := S.min' h) (fun i hi => min'_le S i hi))
    (geo hr (S := T) (n := T.min' g) (fun j hj => min'_le T j hj)) (wt_nonneg h2.le _) (by positivity)
  refine t.trans ?_
  rw [div_mul_div_comm, ← pow_add, ← sq]
  exact div_le_div_of_nonneg_right (hr.pow (e _ (min'_mem _ h) _ (min'_mem _ g)))
    (sq_nonneg _)

end Litt.Coin.Long
