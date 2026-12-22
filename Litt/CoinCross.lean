module

public import Litt.CoinRadius

@[expose] public section

/-!
# Overlap bounds when neither word alternates
-/

open PowerSeries Finset
namespace Litt.Coin.Long
open PE

variable {A B : Word} {n i j p s t : ℕ}

variable {r : ℝ} {S T : Finset ℕ}

def SparseStart (S : Finset ℕ) := 1 ∉ S ∧ 2 ∉ S

theorem SparseStart.min (h : SparseStart (mask A A)) (hi : i ∈ mask A A) : 3 ≤ i := by
  have hp := ((mem_mask rfl _).mp hi).1
  have hn : i ≠ 1 := fun e => h.1 (e ▸ hi)
  have hn' : i ≠ 2 := fun e => h.2 (e ▸ hi)
  omega

theorem no_three_five (hn : 8 ≤ A.length) (h : SparseStart (mask A A)) (h3 : 3 ∈ mask A A)
    (hi : i ∈ mask A A) (hi' : i ≤ 5) : i = 3 := by
  have := h.min hi
  have hd := min_dvd h3 (fun _ hj => h.min hj) (((mem_mask rfl _).mp hi).2.2) (by omega)
  omega

theorem geo_bound (hr : Radius r) (T : Finset ℕ) (n : ℕ)
    (e : ∀ i ∈ S, i ∈ T ∨ n ≤ i) :
    wt r S ≤ wt 0.506 T + 0.506 ^ n / 0.494 := by
  have h := hr.pos
  have a : 0.494 ≤ 1 - r := by linarith [hr.hi]
  refine (wt_bound h.le hr.lt T n e).trans ?_
  unfold wt
  have b := hr.hi
  gcongr

theorem self_est (hr : Radius r) (hn : 8 ≤ A.length) (h : SparseStart (mask A A)) :
    wt r (mask A A) ≤ 0.164 := by
  by_cases h3 : 3 ∈ mask A A
  · have t : ∀ i ∈ mask A A, i ∈ ({3} : Finset ℕ) ∨ 6 ≤ i := by
      intro i hi
      by_cases h5 : i ≤ 5
      · exact Or.inl (mem_singleton.mpr (no_three_five hn h h3 hi h5))
      · exact Or.inr (by omega)
    exact (geo_bound hr _ _ t).trans (by norm_num [wt])
  · have t : ∀ i ∈ mask A A, i ∈ (∅ : Finset ℕ) ∨ 4 ≤ i := by
      intro i hi
      have := h.min hi
      have h' : i ≠ 3 := fun e => h3 (e ▸ hi)
      exact Or.inr (by omega)
    exact (geo_bound hr _ _ t).trans (by norm_num [wt])

/-- Two forward shifts in a short cycle force a period of the second word. -/
theorem forbid (hl : A.length = B.length) (hn : 8 ≤ A.length)
    (hb : SparseStart (mask B B)) (hi : i ∈ mask A B) (hj : j ∈ mask B A)
    (ht : i + j ≤ 4) (hm : n ∈ mask A B) (hm' : n ≤ 5) (hle : i ≤ n)
    (hd : (n-i) % (i+j) = 1 ∨ (n-i) % (i+j) = 2) : False := by
  have h := (common hl hi hj (by omega)).2
  obtain ⟨hp, _, he⟩ := (mem_mask rfl _).mp h
  have hi' := ((mem_mask hl _).mp hi).2.2
  have hm'' := ((mem_mask hl _).mp hm).2.2
  have e : ∀ m, m+1 < i+j → seq B (i+j) (m+(n-i)) = seq B (i+j) m := by
    intro m h
    rw [← in_seq hp he (by omega : m+(n-i) < B.length),
      ← in_seq hp he (by omega : m < B.length), ← hi' _ (by omega),
      show m+(n-i)+i = m+n by omega, hm'' m (by omega)]
  have t := hb.min ((mem_mask rfl _).mpr ⟨by omega, by omega,
    remainder hp he (close_period hp e)⟩)
  omega

theorem no_first_both (hl : A.length = B.length) (hn : 8 ≤ A.length)
    (ha : SparseStart (mask A A)) (hu : 1 ∈ mask A B) : 1 ∉ mask B A :=
  fun hv => ha.2 (common hl hu hv (by omega)).1

theorem with_first (hr : Radius r) (hl : A.length = B.length) (hn : 8 ≤ A.length)
    (ha : SparseStart (mask A A)) (hb : SparseStart (mask B B))
    (hs : s ∈ mask A A ∨ s ∈ mask B B) (hu : 1 ∈ mask A B) :
    wt r (mask A B) + wt r (mask B A) ≤ 0.94 := by
  have v1 := no_first_both hl hn ha hu
  have u2 : 2 ∉ mask A B := fun h =>
    no_double hl (((mem_mask hl _).mp hu).2.2) (((mem_mask hl _).mp h).2.2) ha.1 hb.1 hs
  have umin {i : ℕ} (h : i ∈ mask A B) : i = 1 ∨ 3 ≤ i := by
    have := ((mem_mask hl _).mp h).1
    have h' : i ≠ 2 := fun e => u2 (e ▸ h)
    omega
  have vmin {i : ℕ} (h : i ∈ mask B A) : 2 ≤ i := by
    have := ((mem_mask hl.symm _).mp h).1
    have h' : i ≠ 1 := fun e => v1 (e ▸ h)
    omega
  by_cases v2 : 2 ∈ mask B A
  · have u : ∀ i ∈ mask A B, i ∈ ({1,4} : Finset ℕ) ∨ 6 ≤ i := by
      intro i hi
      have := umin hi
      simp only [mem_insert, mem_singleton]
      by_contra! h
      exact forbid hl hn hb hu v2 (by decide) hi (by omega) (by omega) (by omega)
    have v : ∀ i ∈ mask B A, i ∈ ({2,5} : Finset ℕ) ∨ 6 ≤ i := by
      intro i hi
      have := vmin hi
      simp only [mem_insert, mem_singleton]
      by_contra! h
      exact forbid hl.symm (by omega) ha v2 hu (by decide) hi (by omega) this (by omega)
    exact (add_le_add (geo_bound hr _ _ u) (geo_bound hr _ _ v)).trans (by norm_num [wt])
  have vmin' {i : ℕ} (h : i ∈ mask B A) : 3 ≤ i := by
    have := vmin h
    have h' : i ≠ 2 := fun e => v2 (e ▸ h)
    omega
  by_cases v3 : 3 ∈ mask B A
  · have u : ∀ i ∈ mask A B, i ∈ ({1} : Finset ℕ) ∨ 4 ≤ i := by
      intro i hi
      have := umin hi
      rw [mem_singleton]
      by_contra! h
      exact forbid hl hn hb hu v3 (by decide) hi (by omega) (by omega) (by omega)
    have v : ∀ i ∈ mask B A, i ∈ (∅ : Finset ℕ) ∨ 3 ≤ i :=
      fun _ hi => Or.inr (vmin' hi)
    exact (add_le_add (geo_bound hr _ _ u) (geo_bound hr _ _ v)).trans (by norm_num [wt])
  · have u : ∀ i ∈ mask A B, i ∈ ({1} : Finset ℕ) ∨ 3 ≤ i :=
      fun _ hi => (umin hi).imp_left mem_singleton.mpr
    have v : ∀ i ∈ mask B A, i ∈ (∅ : Finset ℕ) ∨ 4 ≤ i := by
      intro i hi
      have := vmin' hi
      have h' : i ≠ 3 := fun e => v3 (e ▸ hi)
      exact Or.inr (by omega)
    exact (add_le_add (geo_bound hr _ _ u) (geo_bound hr _ _ v)).trans (by norm_num [wt])

theorem late_shift (hl : A.length = B.length) (h1 : 1 ∉ mask A B)
    (h2 : 2 ∉ mask A B) : ∀ i ∈ mask A B, i ∈ (∅ : Finset ℕ) ∨ 3 ≤ i := by
  intro i hi
  have := ((mem_mask hl _).mp hi).1
  have e : i ≠ 1 := fun e => h1 (e ▸ hi)
  have f : i ≠ 2 := fun e => h2 (e ▸ hi)
  exact Or.inr (by omega)

theorem shift_two (hl : A.length = B.length) (h1 : 1 ∉ mask A B) :
    ∀ i ∈ mask A B, i ∈ (∅ : Finset ℕ) ∨ 2 ≤ i := by
  intro i hi
  have := ((mem_mask hl _).mp hi).1
  have e : i ≠ 1 := fun e => h1 (e ▸ hi)
  exact Or.inr (by omega)

theorem cross_est (hr : Radius r) (hl : A.length = B.length) (hn : 8 ≤ A.length)
    (ha : SparseStart (mask A A)) (hb : SparseStart (mask B B))
    (e : First (mask A A) (mask B B) s) :
    wt r (mask A B) + wt r (mask B A) ≤ 0.94 := by
  by_cases u1 : 1 ∈ mask A B
  · exact with_first hr hl hn ha hb (Or.inl e.yes) u1
  by_cases v1 : 1 ∈ mask B A
  · rw [add_comm]
    exact with_first hr hl.symm (by omega) hb ha (Or.inr e.yes) v1
  have u := shift_two hl u1
  have v := shift_two hl.symm v1
  by_cases u2 : 2 ∈ mask A B
  · by_cases v2 : 2 ∈ mask B A
    · have h : ∀ i ∈ mask A B, i ∈ ({2} : Finset ℕ) ∨ 4 ≤ i := by
        intro i hi
        have := (u i hi).resolve_left (notMem_empty _)
        rw [mem_singleton]
        by_contra! h
        exact forbid hl hn hb u2 v2 (by decide) hi (by omega) this (by omega)
      exact (add_le_add (geo_bound hr _ _ h) (geo_bound hr _ _ v)).trans (by norm_num [wt])
    · exact (add_le_add (geo_bound hr _ _ u)
        (geo_bound hr _ _ (late_shift hl.symm v1 v2))).trans (by norm_num [wt])
  · exact (add_le_add (geo_bound hr _ _ (late_shift hl u1 u2))
      (geo_bound hr _ _ v)).trans (by norm_num [wt])

theorem harmonic {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    2*u*v/(u+v) ≤ (u+v)/2 := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [← h, div_zero, zero_div]
  · rw [div_le_iff₀ h]
    nlinarith only [sq_nonneg (u-v)]

theorem basic {a b u v x g : ℝ} (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a1 : a ≤ 0.164) (b1 : b ≤ 0.164) (uv : u + v ≤ 0.94)
    (lead : x * (a + b + a * b + u * v) + (1 - x) * g ≤ x) : Tests a b u v x g := by
  have h := mul_le_mul a1 b1 hb (by norm_num)
  have t := harmonic hu hv
  have j := mul_self_le_mul_self (add_nonneg hu hv) uv
  refine ⟨?_, ?_, ?_, lead⟩
  · linarith only [h, uv]
  · linarith only [h, t, uv, a1, b1]
  · nlinarith only [j, sq_nonneg (u-v), h, a1, b1]

end Litt.Coin.Long
