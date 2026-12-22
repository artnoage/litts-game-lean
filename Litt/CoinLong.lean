module

public import Litt.CoinLate
public import Litt.CoinSmall

@[expose] public section

/-!
# All nonconstant pairs of binary words of length at least five
-/

open PowerSeries Finset
namespace Litt.Coin.Long
open PE

variable {A B : Word} {n i j p s t : ℕ}

private theorem no_gap {a b u v x : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x)
    (a1 : a ≤ 0.164) (b1 : b ≤ 0.164) (uv : u+v ≤ 0.94) :
    x*(a+b+a*b+u*v)+(1-x)*0 ≤ x := by
  have ab := mul_le_mul a1 b1 hb (by norm_num)
  have f := mul_self_le_mul_self (add_nonneg hu hv) uv
  have h : a+b+a*b+u*v ≤ 1 := by nlinarith only [ab, f, sq_nonneg (u-v), a1, b1]
  simpa using mul_le_mul_of_nonneg_left h hx

theorem checks_long {r : ℝ} (hr : Radius r) (rd : 2*r-1 ≤ 3*r^A.length)
    (hl : A.length = B.length) (hn : 8 ≤ A.length) (nc : ¬ HasConstant A B)
    (e : First (mask A A) (mask B B) s) : Checks r A B s := by
  obtain ⟨na,nb⟩ := Small.no_one nc
  by_cases h : s = 2
  · subst s; exact alternating hr hl hn na nb e
  have hs : 3 ≤ s := by
    have := e.pos
    have h' : s ≠ 1 := fun z => na (z ▸ e.yes)
    omega
  have sl := ((mem_mask rfl _).mp e.yes).2.1
  have ha : SparseStart (mask A A) := by
    refine ⟨na, fun h2 => ?_⟩
    have h2' := (e.early 2 (by omega)).mp h2
    have m := min_dvd h2 (fun i hi =>
      (shift_two (A := A) rfl na i hi).resolve_left (notMem_empty _))
      (((mem_mask rfl _).mp e.yes).2.2) (by omega)
    exact e.no ((mem_mask rfl _).mpr ⟨e.pos, by omega,
      per_mul (((mem_mask rfl _).mp h2').2.2) m⟩)
  have hb : SparseStart (mask B B) :=
    ⟨nb, fun h => ha.2 ((e.early 2 (by omega)).mpr h)⟩
  have a1 := self_est hr hn ha
  have b1 := self_est hr (by omega) hb
  have uv := cross_est hr hl hn ha hb e
  have pp := hr.pos.le
  refine basic (wt_nonneg pp _) (wt_nonneg pp _) (wt_nonneg pp _) a1 b1 uv ?_
  rcases (mask B B \ mask A A).eq_empty_or_nonempty with h0 | hg
  · rw [h0, show wt r ∅ = 0 by simp [wt]]
    exact no_gap (wt_nonneg pp _) (wt_nonneg pp _) (wt_nonneg pp _)
      (pow_nonneg pp _) a1 b1 uv
  let k := A.length - s
  have he : A.length = s+k := by unfold k; omega
  have hk : 2 ≤ k := by
    obtain ⟨i,hi⟩ := hg
    have := mem_Ico.mp (first_gap hl e hi)
    omega
  have gap : wt r (Ico (s+1) A.length) ≤ r^s * (1-2*(1-3*r^s)*r^k) := by
    rw [he]
    rw [he] at rd
    exact height hr (by omega) rd hs
  have ne : (mask A A).Nonempty := ⟨s,e.yes⟩
  let p := (mask A A).min' ne
  have hm : ∀ i ∈ mask A A, p ≤ i := fun i hi => min'_le _ _ hi
  rcases (hm s e.yes).eq_or_lt with heq | hp
  · exact late hr hl e (fun i hi => heq ▸ hm i hi) nb hn hs he gap
  · exact early hr hl e (min'_mem _ ne) hm hp hk he hg
      ((wt_mono pp (first_gap hl e)).trans gap)

theorem all_lengths (ho : Ordered A B) (nc : ¬ HasConstant A B) (hn : 5 ≤ A.length) :
    Good (data A B) := by
  rcases lt_or_ge A.length 8 with h | h
  · exact Small.small ho nc hn (by omega)
  obtain ⟨s,e⟩ := first_of_ordered ho
  obtain ⟨r, hr, h0, h1⟩ := radius_exists h
  exact transfer ho.1 (by omega) e (by linarith [hr.lo]) h0
    (checks_long hr h1 ho.1 h nc e)

end Litt.Coin.Long

namespace Litt

theorem coinSelf : CoinSelf := fun _ _ ho nc hn => (Coin.Long.all_lengths ho nc hn).1

theorem coinJ : CoinJ := fun _ _ ho nc hn => (Coin.Long.all_lengths ho nc hn).2.1

theorem coinLong : CoinLong := fun _ _ ho nc hn => (Coin.Long.all_lengths ho nc hn).2.2

end Litt
