module

public import Litt.CoinCross

@[expose] public section

/-!
# An alternating word against a nonalternating word
-/

open PowerSeries Finset
namespace Litt.Coin.Long
open PE

variable {A B : Word} {n i j p s t : ℕ}

variable {r : ℝ} {S T : Finset ℕ}

theorem alt_next (hl : A.length = B.length) (ha : 2 ∈ mask A A) (nc : 1 ∉ mask A A) :
    Spaced (mask A B) := by
  intro i hi hj
  obtain ⟨_, _, h⟩ := (mem_mask hl _).mp hi
  obtain ⟨_, b, h'⟩ := (mem_mask hl _).mp hj
  have t := (h' 0 (by omega)).trans (h 0 (by omega)).symm
  simp only [zero_add] at t
  exact alt_ne ha nc (by omega) t

theorem alt_prev (hl : A.length = B.length) (ha : 2 ∈ mask A A) (nc : 1 ∉ mask A A) :
    Spaced (mask B A) := by
  intro i hi hj
  obtain ⟨_, _, h⟩ := (mem_mask hl.symm _).mp hi
  obtain ⟨_, b, h'⟩ := (mem_mask hl.symm _).mp hj
  have t := h 1 (by omega)
  rw [show 1+i = 0+(i+1) by omega, h' 0 (by omega)] at t
  exact alt_ne ha nc (i := 0) (by omega) t.symm

theorem alt_self (hr : Radius r) (ha : 2 ∈ mask A A) (nc : 1 ∉ mask A A) :
    wt r (mask A A) ≤ 0.345 := by
  have h := spaced_geo hr (fun i hi => (shift_two (A := A) rfl nc i hi).resolve_left
    (notMem_empty _)) (alt_next rfl ha nc)
  have he := mul_le_mul_of_nonneg_left (hr.bound (le_refl 2))
    (wt_nonneg hr.pos.le (mask A A))
  linarith only [h, he, hr.bound (le_refl 2)]

theorem spaced_bound (hr : Radius r) (hs : Spaced S) (e : ∀ i ∈ S, n ≤ i) :
    wt r S ≤ 0.506 ^ n / (1 - 0.506 ^ 2) := by
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 0.506 ^ 2)).mpr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left (hr.bound (le_refl 2)) 1)
    (wt_nonneg hr.pos.le _)).trans ((spaced_geo hr e hs).trans (hr.bound (le_refl n)))

theorem alt_cross (hr : Radius r) (u : Spaced S) (v : Spaced T) (hu : 0 ∉ S) (hv : 0 ∉ T)
    (e : ∀ i ∈ S, ∀ j ∈ T, 8 ≤ i+j) : wt r S + wt r T ≤ 0.70 := by
  have s1 : ∀ i ∈ S, 1 ≤ i := fun i hi => Nat.one_le_iff_ne_zero.mpr (fun z => hu (z ▸ hi))
  have t1 : ∀ i ∈ T, 1 ≤ i := fun i hi => Nat.one_le_iff_ne_zero.mpr (fun z => hv (z ▸ hi))
  by_cases a : 1 ∈ S
  · have t7 : ∀ j ∈ T, 7 ≤ j := fun j hj => by have := e 1 a j hj; omega
    exact (add_le_add (spaced_bound hr u s1) (spaced_bound hr v t7)).trans (by norm_num)
  by_cases b : 1 ∈ T
  · have s7 : ∀ i ∈ S, 7 ≤ i := fun i hi => by have := e i hi 1 b; omega
    exact (add_le_add (spaced_bound hr u s7) (spaced_bound hr v t1)).trans (by norm_num)
  have s2 : ∀ i ∈ S, 2 ≤ i := by
    intro i hi
    have := s1 i hi
    have h : i ≠ 1 := fun z => a (z ▸ hi)
    omega
  have t2 : ∀ i ∈ T, 2 ≤ i := by
    intro i hi
    have := t1 i hi
    have h : i ≠ 1 := fun z => b (z ▸ hi)
    omega
  exact (add_le_add (spaced_bound hr u s2) (spaced_bound hr v t2)).trans (by norm_num)

theorem alt_deficit (hr : Radius r) (hl : A.length = B.length) (hn : 8 ≤ A.length)
    (ha : 2 ∈ mask A A) (hb : SparseStart (mask B B)) :
    wt r (mask B B \ mask A A) ≤ 0.551 * r^2 := by
  let S := mask B B \ mask A A
  have odd (i : ℕ) (hi : i ∈ S) : ¬2 ∣ i := by
    obtain ⟨hb', ha'⟩ := mem_sdiff.mp hi
    obtain ⟨ip, il, _⟩ := (mem_mask rfl _).mp hb'
    exact fun h => ha' ((mem_mask rfl _).mpr ⟨ip, hl.symm ▸ il,
      per_mul (((mem_mask rfl _).mp ha).2.2) h⟩)
  have he (i : ℕ) (hi : i ∈ S) (hi' : i < 7) : i = 3 ∨ i = 5 := by
    have := odd i hi
    have := hb.min (mem_sdiff.mp hi).1
    omega
  have small : wt r (S.filter fun i => i < 7) ≤ r^3 := by
    by_cases h3 : 3 ∈ mask B B
    · rw [← wt_single r 3]
      apply wt_mono hr.pos.le
      intro i hi
      obtain ⟨h, h'⟩ := mem_filter.mp hi
      have t := he i h h'
      exact mem_singleton.mpr (no_three_five (by omega) hb h3 (mem_sdiff.mp h).1 (by omega))
    · refine le_trans (b := wt r {5}) (wt_mono hr.pos.le ?_)
        (by rw [wt_single]; exact hr.pow (by decide))
      intro i hi
      obtain ⟨h,h'⟩ := mem_filter.mp hi
      exact mem_singleton.mpr ((he i h h').resolve_left
        (fun e => h3 (e ▸ (mem_sdiff.mp h).1)))
  let T := S.filter fun i => 7 ≤ i
  have space : Spaced T := by
    intro i hi hi'
    have h := odd i (mem_filter.mp hi).1
    have h' := odd (i+1) (mem_filter.mp hi').1
    omega
  have t := spaced_geo hr (S := T) (n := 7) (fun i hi => (mem_filter.mp hi).2) space
  have p := mul_le_mul_of_nonneg_left (hr.bound (le_refl 2)) (wt_nonneg hr.pos.le T)
  have h7 : r^7 ≤ r^2 * 0.506^5 := by
    rw [show (7 : ℕ) = 2+5 by rfl, pow_add]
    exact mul_le_mul_of_nonneg_left (hr.bound (le_refl 5)) (sq_nonneg _)
  have h3 := mul_le_mul_of_nonneg_right hr.hi (sq_nonneg r)
  rw [wt_split r S 7]
  change wt r (S.filter fun i => i < 7) + wt r T ≤ _
  linarith only [small, t, p, h7, h3, sq_nonneg r]

theorem uv_num (hr : Radius r) (e : ∀ i ∈ S, ∀ j ∈ T, n ≤ i+j) :
    wt r S * wt r T ≤ 4.1 * r^n := by
  refine (uv_est hr e).trans ?_
  have h : 0.494 ≤ 1 - r := by linarith [hr.hi]
  have pos := hr.pos
  calc
    _ ≤ r^n / 0.494^2 := by gcongr
    _ ≤ _ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg pos.le n)

theorem alt_test {a b u v x g : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hat : a ≤ 0.345) (hbt : b ≤ 0.164) (huv : u+v ≤ 0.70) (hp : u*v ≤ 0.018)
    (hx : 0.25 ≤ x) (hx' : x ≤ 1) (hg : g ≤ 0.551*x) : Tests a b u v x g := by
  have ab := mul_le_mul hat hbt hb (by norm_num)
  have ht : a+b+a*b+u*v ≤ 0.584 := by linarith only [hat, hbt, hp, ab]
  constructor
  · linarith only [huv, ab]
  · linarith only [huv, ab, hat, hbt, harmonic hu hv]
  · linarith only [ht, hat]
  · have xp : 0 ≤ x := by linarith
    have hg' := mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr hx')
    have t := mul_le_mul_of_nonneg_left ht xp
    have y := mul_le_mul_of_nonneg_right hx xp
    linarith only [hg', t, y, xp]

theorem alternating (hr : Radius r) (hl : A.length = B.length) (hn : 8 ≤ A.length)
    (na : 1 ∉ mask A A) (nb : 1 ∉ mask B B) (e : First (mask A A) (mask B B) 2) :
    Checks r A B 2 := by
  have far : ∀ i ∈ mask A B, ∀ j ∈ mask B A, 8 ≤ i+j := by
    intro i hi j hj
    have := cross_far hl e hi hj
    omega
  have hb : SparseStart (mask B B) := ⟨nb,e.no⟩
  refine alt_test (wt_nonneg hr.pos.le _) (wt_nonneg hr.pos.le _) (wt_nonneg hr.pos.le _)
    (alt_self hr e.yes na) (self_est hr (by omega) hb)
    (alt_cross hr (alt_next hl e.yes na) (alt_prev hl e.yes na)
      (zero_mask _ _) (zero_mask _ _) far) ?_ ?_ ?_ (alt_deficit hr hl hn e.yes hb)
  · exact (uv_num hr far).trans ((mul_le_mul_of_nonneg_left (hr.bound (le_refl 8))
      (by norm_num : (0 : ℝ) ≤ 4.1)).trans (by norm_num))
  · nlinarith only [hr.lo]
  · exact (hr.bound (le_refl 2)).trans (by norm_num)

end Litt.Coin.Long
