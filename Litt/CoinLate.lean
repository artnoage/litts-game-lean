module

public import Litt.CoinGap

@[expose] public section

/-!
# When the first difference is the first period

The parameter d is the weight of the unused shifts in (s,ℓ). Using d
directly, without dividing by the weight x of the first period, keeps
the comparisons polynomial.
-/

open PowerSeries Finset
namespace Litt.Coin.Long
open PE

variable {A B : Word} {n i j p s t : ℕ}

variable {r : ℝ} {k : ℕ}

private theorem budget {a b c g d x y z : ℝ}
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ae : a ≤ x+d) (be : b ≤ y) (ge : g+d = y)
    (gap : y ≤ x * (1-2*(1-3*x)*z)) (xz : 0 ≤ (1-3*x)*z)
    (cost : x*(x+x^2+c) ≤ (1-2*x-x^2)*d + 2*(1-3*x)*x*z) :
    x*(a+b+a*b+c)+(1-x)*g ≤ x := by
  have bx : b ≤ x := by linarith only [be, gap, mul_nonneg hx xz]
  have ab := mul_le_mul ae bx hb (add_nonneg hx hd)
  have f := mul_le_mul_of_nonneg_left ae hx
  have g' := mul_le_mul_of_nonneg_left be hx
  have t := mul_le_mul_of_nonneg_left ab hx
  linarith only [cost, gap, f, g', t, ge, congrArg (x * ·) ge]

private theorem far_cost {c d x z : ℝ} (hr : Radius r) (hs : 3 ≤ s)
    (e : x = r^s) (hz : 0 ≤ z) (hc : c ≤ 4.1*r^7) (hd : x*r^2 ≤ d) :
    x*(x+x^2+c) ≤ (1-2*x-x^2)*d + 2*(1-3*x)*x*z := by
  subst x
  have pos := hr.pos
  have xp := pow_nonneg pos.le s
  have xs : r^s ≤ 0.13 := (hr.bound hs).trans (by norm_num)
  have x2 := mul_self_le_mul_self xp xs
  have fac : 0.72 ≤ 1 - 2*r^s - (r^s)^2 := by linarith only [xs,x2]
  have t : r^s+(r^s)^2+c ≤ 0.72*r^2 := by
    have r3 : r^3 ≤ r^2*0.506 := by
      rw [show (3 : ℕ) = 2+1 by rfl, pow_succ]
      exact mul_le_mul_of_nonneg_left hr.hi (sq_nonneg _)
    have r6 := mul_le_mul_of_nonneg_left (hr.bound (le_refl 4)) (sq_nonneg r)
    have r7 := mul_le_mul_of_nonneg_left (hr.bound (le_refl 5)) (sq_nonneg r)
    have e2 := mul_self_le_mul_self xp (hr.pow hs)
    linarith only [hr.pow hs, e2, r3, r6, r7, hc, sq_nonneg r]
  have u := mul_le_mul fac hd (mul_nonneg xp (sq_nonneg r)) (by linarith)
  have v := mul_nonneg (mul_nonneg (show 0 ≤ 1-3*r^s by linarith) xp) hz
  linarith only [mul_le_mul_of_nonneg_left t xp, u, v]

private theorem near_cost {c d x z : ℝ} (hx : 0 ≤ x) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (xs : x ≤ 0.066) (hc : c ≤ 4.1*(d+x*z)) (hl : x ≤ z ∨ (x/2 ≤ z ∧ x^2 ≤ d)) :
    x*(x+x^2+c) ≤ (1-2*x-x^2)*d + 2*(1-3*x)*x*z := by
  have x2 := mul_self_le_mul_self hx xs
  have c1 : 0.59 ≤ 1-6.1*x-x^2 := by linarith only [xs, x2]
  have c2 : 1.33 ≤ 2-10.1*x := by linarith only [xs]
  have c3 := mul_le_mul_of_nonneg_right xs (sq_nonneg x)
  have d1 := mul_le_mul_of_nonneg_right c1 hd
  have d2 := mul_le_mul_of_nonneg_right c2 (mul_nonneg hx hz)
  have d3 := mul_le_mul_of_nonneg_left hc hx
  rcases hl with h | ⟨h,h'⟩
  · linarith only [mul_le_mul_of_nonneg_left h hx, sq_nonneg x, hd, c3, d1, d2, d3]
  · linarith only [mul_le_mul_of_nonneg_left h hx, sq_nonneg x, h', c3, d1, d2, d3]

theorem late (hr : Radius r) (hl : A.length = B.length)
    (e : First (mask A A) (mask B B) s) (hm : ∀ i ∈ mask A A, s ≤ i)
    (nb : 1 ∉ mask B B) (hn : 8 ≤ A.length) (hs : 3 ≤ s) (hlen : A.length = s+k)
    (gap : wt r (Ico (s+1) A.length) ≤ r^s * (1-2*(1-3*r^s)*r^k)) :
    r^s * (wt r (mask A A) + wt r (mask B B) + wt r (mask A A) * wt r (mask B B) +
      wt r (mask A B) * wt r (mask B A)) +
      (1-r^s) * wt r (mask B B \ mask A A) ≤ r^s := by
  let Y := Ico (s+1) A.length
  let G := mask B B \ mask A A
  let D := Y \ G
  have pos := hr.pos
  have xp := pow_nonneg pos.le s
  have zp := pow_nonneg pos.le k
  have dp := wt_nonneg pos.le D
  have sub : G ⊆ Y := first_gap hl e
  have be : mask B B ⊆ Y := by
    intro i hi
    have il := ((mem_mask rfl _).mp hi).2.1
    refine mem_Ico.mpr ⟨?_, by omega⟩
    rcases lt_trichotomy i s with h | h | h
    · have := hm _ ((e.early _ h).mpr hi); omega
    · exact False.elim (e.no (h ▸ hi))
    · omega
  have unused {i : ℕ} (hi : i ∈ mask A A) (si : s < i) : i ∈ D := by
    have il := ((mem_mask rfl _).mp hi).2.1
    exact mem_sdiff.mpr ⟨mem_Ico.mpr ⟨si, il⟩, fun h => (mem_sdiff.mp h).2 hi⟩
  have ae : wt r (mask A A) ≤ r^s + wt r D := by
    have h : mask A A ⊆ insert s D := by
      intro i hi
      rcases (hm _ hi).eq_or_lt with he | he
      · exact mem_insert.mpr (.inl he.symm)
      · exact mem_insert.mpr (.inr (unused hi he))
    have no : s ∉ D := by
      intro h
      have := (mem_Ico.mp (mem_sdiff.mp h).1).1
      omega
    refine (wt_mono pos.le h).trans ?_
    simp only [wt, sum_insert no, le_refl]
  have x3 : r^s ≤ 0.13 := (hr.bound hs).trans (by norm_num)
  refine budget xp (wt_nonneg pos.le _) dp ae (wt_mono pos.le be) ?_ gap
    (mul_nonneg (by linarith) zp) ?_
  · unfold D G Y
    rw [wt_subset (first_gap hl e)]; ring
  by_cases hk : s+2 ≤ k
  · have far : ∀ i ∈ mask A B, ∀ j ∈ mask B A, 7 ≤ i+j := by
      intro i hi j hj
      have := cross_far hl e hi hj
      omega
    refine far_cost hr hs rfl zp (uv_num hr far) ?_
    have miss : s+1 ∈ D ∨ s+2 ∈ D := by
      by_contra! h
      have f : ∀ i ∈ Y, i ∉ D → Ov B B i := by
        intro i hi hu
        have hg : i ∈ G := by
          by_contra t
          exact hu (mem_sdiff.mpr ⟨hi,t⟩)
        exact ((mem_mask rfl _).mp (mem_sdiff.mp hg).1).2.2
      exact no_adjacent (p := s+1) nb (by omega) (by omega)
        (f _ (mem_Ico.mpr ⟨by omega, by omega⟩) h.1)
        (f _ (mem_Ico.mpr ⟨by omega, by omega⟩) h.2)
    rw [← pow_add]
    rcases miss with h | h
    · exact (hr.pow (show s+1 ≤ s+2 by omega)).trans (wt_term pos.le h)
    · exact wt_term pos.le h
  · have x4 : r^s ≤ 0.066 := (hr.bound (show 4 ≤ s by omega)).trans (by norm_num)
    refine near_cost xp dp zp x4 (uv_of_le hr (add_nonneg dp (mul_nonneg xp zp)) ?_) ?_
    · intro i hi j hj
      by_cases h : i+j < A.length
      · obtain ⟨a,b⟩ := common hl hi hj h
        have h' := (mem_Ico.mp (be b)).1
        exact (wt_term pos.le (unused a h')).trans (le_add_of_nonneg_right (mul_nonneg xp zp))
      · rw [← pow_add]
        exact (hr.pow (by omega : s+k ≤ i+j)).trans (le_add_of_nonneg_left dp)
    · by_cases h : k ≤ s
      · exact .inl (hr.pow h)
      have hk' : k = s+1 := by omega
      refine .inr ⟨?_, ?_⟩
      · rw [hk', pow_succ]
        linarith only [mul_le_mul_of_nonneg_left hr.lo.le xp]
      · have per := ((mem_mask rfl _).mp e.yes).2.2
        have h2 : s+s ∈ mask A A :=
          (mem_mask rfl _).mpr ⟨by omega, by omega, join rfl per per⟩
        rw [sq, ← pow_add]
        exact wt_term pos.le (unused h2 (by omega))

end Litt.Coin.Long
