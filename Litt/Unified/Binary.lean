module

public import Litt.CoinConst
public import Litt.CoinShort
public import Litt.Unified.BinaryRadius
public import Litt.Unified.Large

@[expose] public section

/-!
# The binary comparison

Write I for the shifts of B that A lacks. The first unmatched shift of A
must pay for I. At radius r in counting notation the necessary comparison is
wt r I ≤ r^s. We first prove the general circle criterion, and apply it at
r = 1 whenever I has at most one element.
-/

open PowerSeries Finset
namespace Litt.Unified
open Coin Coin.Long

variable {A B : Word} {s : ℕ}

/-- After the first unmatched shift, discard all other positive contributions. -/
theorem binaryPartial {r : ℝ} (hr : 0 < r) (hl : A.length = B.length)
    (e : First (mask A A) (mask B B) s) (h : wt r (mask B B \ mask A A) ≤ r ^ s)
    (n : ℕ) : 0 ≤ psum (2 * r) (o A A - o B B) n := by
  rw [psum_eq, map_sub, rescale_o rfl, rescale_o rfl, ordered_diff e,
    rs_add, rs_sub]
  refine add_nonneg (sub_nonneg.mpr ?_) (rs_nn (series_nn hr.le _) _)
  rcases le_or_gt s n with hn | hn
  · rw [rs_term _ hn]
    exact (rs_le hr.le _ _).trans h
  · rw [rs_before hn (fun i hi ↦ Nat.le_trans (Nat.le_succ _) (mem_Ico.mp (first_gap hl e hi)).1)]
    exact rs_nn (series_nn hr.le _) _

/-- Circle growth at rate 1/r in counting notation gives the required lead. -/
theorem binaryGrowth {r : ℝ} (hr : 0 < r) (ho : Ordered A B)
    (e : First (mask A A) (mask B B) s) (h : wt r (mask B B \ mask A A) ≤ r ^ s)
    (hc : ∀ n : ℕ, ((2 * r)⁻¹) ^ (n + 1) ≤
      circle (unif (Fin 2)) (l := A.length) ⟨A, rfl⟩ ⟨B, ho.1.symm⟩ (n + 1)) :
    (data A B).SelfNN := by
  have hn : A ≠ B := by rintro rfl; exact lt_irrefl _ ho.2
  have ha := List.length_pos_iff.mpr (ne_nil hn ho.1).1
  have cut := cut_of_circle (α := Fin 2) (by simp) _ _ ha
    (fun h ↦ hn (congrArg Subtype.val h)) (by positivity) hc
  apply leadRate (by positivity) cut
  rw [inv_inv]
  exact binaryPartial hr ho.1 e h

theorem singleNegative (ho : Ordered A B) (h : (mask B B \ mask A A).card ≤ 1) :
    (data A B).SelfNN := by
  obtain ⟨s, e⟩ := first_of_ordered ho
  have cut := singleCut (by simp) ho.1 ho.2
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at cut
  apply leadRate (by norm_num) cut
  rw [show (1 / 2 : ℝ)⁻¹ = 2 * 1 by norm_num]
  exact binaryPartial (by norm_num) ho.1 e (by simpa [wt] using h)

/-- The original coefficient estimates also cover the binary cases with
several negative terms. Only their self-overlap conclusion is needed here. -/
theorem binary_self (ho : Ordered A B) (nc : ¬ HasConstant A B) :
    (data A B).SelfNN := by
  by_cases h : (mask B B \ mask A A).card ≤ 1
  · exact singleNegative ho h
  rcases lt_or_ge A.length 5 with hl | hl
  · exact (coinShort A B ho nc hl).1
  · exact (all_lengths ho nc hl).1

theorem binary_tests (ho : Ordered A B) : Litt.Unified.Tests (game A B) := by
  change Litt.Unified.Tests (data A B)
  by_cases hc : HasConstant A B
  · obtain ⟨_, hr, via, _⟩ := coinConst A B ho hc
    obtain ⟨_, ⟨x, ha⟩, _⟩ := Coin.Const.ordered_const ho hc
    have eq := const_to_replicate.mp ha
    exact ⟨constant_self (by simp) ho.1 ho.2 eq, .inr hr, .inr (.inl via)⟩
  refine ⟨binary_self ho hc, ?_⟩
  rcases lt_or_ge A.length 5 with hl | hl
  · obtain ⟨_, hr, _, h⟩ := coinShort A B ho hc hl
    exact ⟨.inr hr, h.elim (fun i ↦ .inr (.inl i))
      (fun j ↦ j.elim Or.inl (fun k ↦ .inr (.inr k)))⟩
  · by_cases skip : Small.skip A.length (Short.shifts A A) (Short.shifts B B)
        (Short.shifts A B) (Short.shifts B A)
    · exact ⟨.inr (all_lengths ho hc hl).2.2.1, .inl (binaryRadius ho hc hl)⟩
    · obtain ⟨g, t⟩ := binaryRadiusPos ho hc hl skip
      exact ⟨.inl t, .inl ⟨g, t.nn⟩⟩

theorem coin : TargetCoin :=
  of_tests (by simp) fun _ _ hl ho ↦ binary_tests ⟨hl, ho⟩


end Litt.Unified
