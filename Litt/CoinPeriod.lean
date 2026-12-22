module

public import Litt.CoinScale

@[expose] public section

/-!
# Periodic extensions of the binary words

If two blocks of one period agree at every position but one, the last
position agrees too, since the total counts in a period are invariant.
-/

open PowerSeries Finset
namespace Litt.Coin.Long
open PE

variable {A B : Word} {n i j p s t : ℕ}

def seq (A : Word) (p i : ℕ) := A[i % p]?

theorem in_seq (hp : 0 < p) (e : Ov A A p) {k : ℕ} (hk : k < A.length) :
    A[k]? = seq A p k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < p
    · simp [seq, Nat.mod_eq_of_lt h]
    · have h' := e (k - p) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at h'
      rw [h', ih (k-p) (by omega) (by omega)]
      simp only [seq, Nat.mod_eq_sub_mod (show p ≤ k by omega)]

private theorem shift_sum (f : ℕ → ℕ) (h : ∀ i, f (i + p) = f i) (n : ℕ) :
    ∑ i ∈ range p, f (i + n) = ∑ i ∈ range p, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := (sum_range_succ' (fun i => f (i + n)) p).symm.trans
      (sum_range_succ (fun i => f (i + n)) p)
    simp only [Nat.zero_add, show p + n = n + p by omega, h, ih] at e
    simpa only [show ∀ i, i + 1 + n = i + (n + 1) from fun i => by omega]
      using Nat.add_right_cancel e

theorem close_period (hp : 0 < p)
    (h : ∀ i, i + 1 < p → seq A p (i + n) = seq A p i) (j : ℕ) :
    seq A p (j + n) = seq A p j := by
  let f (i : ℕ) := if seq A p i = seq A p (p-1) then 1 else 0
  have sm := shift_sum (p := p) f (fun i => by simp [f, seq]) n
  have pre : ∑ i ∈ range (p-1), f (i + n) = ∑ i ∈ range (p-1), f i := by
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    simp [f, h i (by omega)]
  have he : f (p-1+n) = f (p-1) := by
    have e := sum_range_succ (fun i => f (i + n)) (p-1)
    have e' := sum_range_succ f (p-1)
    rw [Nat.sub_add_cancel hp, pre] at e
    rw [Nat.sub_add_cancel hp] at e'
    exact Nat.add_left_cancel (e.symm.trans (sm.trans e'))
  have last : seq A p (p - 1 + n) = seq A p (p - 1) := by simpa [f] using he
  have b := Nat.mod_lt j hp
  have r : seq A p (j % p + n) = seq A p (j % p) := by
    rcases lt_or_ge (j % p + 1) p with b' | b'
    · exact h _ b'
    · rw [show j % p = p - 1 by omega]; exact last
  simpa only [seq, Nat.mod_add_mod, Nat.mod_mod] using r

theorem per_mul (h : Ov A A p) (e : p ∣ n) : Ov A A n := by
  obtain ⟨k, rfl⟩ := e
  intro i hi
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← add_assoc] at hi ⊢
    rw [h _ hi, ih (by omega)]

theorem subper (hp : 0 < p) (h : Ov A A p) (hn : Ov A A n)
    (wide : p + n ≤ A.length + 1) (j : ℕ) :
    seq A p (j + n) = seq A p j := by
  apply close_period hp
  intro k hk
  rw [← in_seq hp h (by omega : k + n < A.length),
    ← in_seq hp h (by omega : k < A.length)]
  exact hn k (by omega)

theorem remainder (hp : 0 < p) (h : Ov A A p)
    (e : ∀ i, seq A p (i + n) = seq A p i) : Ov A A (n % p) := by
  intro i hi
  rw [in_seq hp h hi, in_seq hp h (by omega : i < A.length)]
  simpa only [seq, Nat.add_mod_mod] using e i

theorem min_dvd (hm : p ∈ mask A A) (least : ∀ j ∈ mask A A, p ≤ j)
    (hn : Ov A A n) (wide : p + n ≤ A.length + 1) : p ∣ n := by
  obtain ⟨hp, hl, h⟩ := (mem_mask rfl p).mp hm
  have b := Nat.mod_lt n hp
  apply Nat.dvd_of_mod_eq_zero
  by_contra ht
  have hc := least (n % p) ((mem_mask rfl _).mpr ⟨by omega, by omega,
    remainder hp h (subper hp h hn wide)⟩)
  omega

theorem join (hl : A.length = B.length) (u : Ov A B i) (v : Ov B A j) :
    Ov A A (i+j) := by
  intro m hm
  rw [show m + (i+j) = m+j+i by omega, u _ (by omega), v _ (by omega)]

theorem shift_seq (hl : A.length = B.length) (u : Ov A B i) (v : Ov B A j)
    (ht : 0 < i + j) (ht' : i+j ≤ A.length) {m : ℕ} (hm : m < B.length) :
    B[m]? = seq A (i+j) (m+i) := by
  by_cases h : m+i < A.length
  · rw [← u m h, in_seq ht (join hl u v) h]
  · have hh := v (m-j) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at hh
    rw [hh, in_seq ht (join hl u v) (by omega : m-j < A.length)]
    simp only [seq, show m + i = m - j + (i+j) by omega, Nat.add_mod_right]

theorem cross_far (hl : A.length = B.length) (e : First (mask A A) (mask B B) s)
    (hi : i ∈ mask A B) (hj : j ∈ mask B A) :
    A.length + 2 ≤ s + (i + j) := by
  obtain ⟨hs, sl, ha⟩ := (mem_mask rfl _).mp e.yes
  obtain ⟨ip, _, u⟩ := (mem_mask hl _).mp hi
  obtain ⟨jp, _, v⟩ := (mem_mask hl.symm _).mp hj
  by_contra! h
  have eq := subper (p := i+j) (by omega) (join hl u v) ha (by omega)
  apply e.no
  refine (mem_mask rfl _).mpr ⟨hs, by omega, ?_⟩
  intro m hm
  rw [shift_seq hl u v (by omega) (by omega) hm,
    shift_seq hl u v (by omega) (by omega) (by omega : m < B.length),
    show m + s + i = m + i + s by omega, eq]

theorem common (hl : A.length = B.length) (hi : i ∈ mask A B) (hj : j ∈ mask B A)
    (h : i + j < A.length) : i + j ∈ mask A A ∧ i + j ∈ mask B B := by
  obtain ⟨ip, _, u⟩ := (mem_mask hl _).mp hi
  obtain ⟨jp, _, v⟩ := (mem_mask hl.symm _).mp hj
  refine ⟨(mem_mask rfl _).mpr ⟨by omega, h, join hl u v⟩,
    (mem_mask rfl _).mpr ⟨by omega, by omega, ?_⟩⟩
  rw [add_comm]; exact join hl.symm v u

theorem from_adjacent (h : Ov A A p) (h' : Ov A A (p+1)) {m : ℕ}
    (hm : m+p < A.length) : A[m]? = A[0]? := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← h _ hm, show m+1+p = m+(p+1) by omega, h' m (by omega), ih (by omega)]

theorem above_adjacent (h : Ov A A p) (h' : Ov A A (p+1)) (hn : p ≤ n) : Ov A A n := by
  intro m hm
  have t := h (m+n-p) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at t
  rw [t, from_adjacent h h' (by omega : m+n-p+p < A.length),
    from_adjacent h h' (by omega : m+p < A.length)]

theorem no_adjacent (nc : 1 ∉ mask A A) (hl : p + p ≤ A.length) (hp : 0 < p)
    (h : Ov A A p) (h' : Ov A A (p+1)) : False := by
  have e (i : ℕ) (hi : i < A.length) : A[i]? = A[0]? := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases he : i < p
      · exact from_adjacent h h' (by omega)
      · have t := h (i-p) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at t
        exact t.trans (ih _ (by omega) (by omega))
  apply nc
  refine (mem_mask rfl _).mpr ⟨le_rfl, by omega, ?_⟩
  intro i hi
  exact (e _ hi).trans (e i (by omega)).symm

theorem alt_ne (hp : 2 ∈ mask A A) (nc : 1 ∉ mask A A) (h : i+1 < A.length) :
    A[i+1]? ≠ A[i]? := by
  have per := ((mem_mask rfl _).mp hp).2.2
  intro eq
  have eq0 : A[1]? = A[0]? := by
    induction i with
    | zero => exact eq
    | succ i ih =>
      rw [show i+1+1 = i+2 by omega, per i (by omega)] at eq
      exact ih (by omega) eq.symm
  have hh : ∀ i, i+1 < 2 → seq A 2 (i+1) = seq A 2 i := by
    intro m hm
    rw [show m = 0 by omega]
    exact eq0
  exact nc ((mem_mask rfl _).mpr ⟨le_rfl, by omega,
    remainder (n := 1) (by decide : 0 < 2) per (close_period (by decide) hh)⟩)

theorem no_double (hl : A.length = B.length) (h : Ov A B 1) (h' : Ov A B 2)
    (na : 1 ∉ mask A A) (nb : 1 ∉ mask B B) (hs : s ∈ mask A A ∨ s ∈ mask B B) :
    False := by
  have eb (m : ℕ) (hm : m+1 < B.length) : B[m]? = B[0]? := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← h _ (by omega), show m+1+1 = m+2 by omega, h' m (by omega), ih (by omega)]
  have ea (m : ℕ) (hm : m+1 < A.length) : A[m+1]? = B[0]? :=
    (h m hm).trans (eb m (by omega))
  rcases hs with hs | hs
  · obtain ⟨sp, sl, o⟩ := (mem_mask rfl _).mp hs
    have e (m : ℕ) (hm : m < A.length) : A[m]? = B[0]? := by
      cases m with
      | zero =>
        rw [← o 0 (by omega), show 0+s = s-1+1 by omega, ea _ (by omega)]
      | succ m => exact ea m hm
    apply na
    exact (mem_mask rfl _).mpr ⟨le_rfl, by omega,
      fun i hi => (e _ hi).trans (e i (by omega)).symm⟩
  · obtain ⟨sp, sl, o⟩ := (mem_mask rfl _).mp hs
    have e (m : ℕ) (hm : m < B.length) : B[m]? = B[0]? := by
      by_cases h0 : m+1 < B.length
      · exact eb m h0
      · have t := o (m-s) (by omega)
        rw [Nat.sub_add_cancel (by omega)] at t
        exact t.trans (eb _ (by omega))
    apply nb
    exact (mem_mask rfl _).mpr ⟨le_rfl, by omega,
      fun i hi => (e _ hi).trans (e i (by omega)).symm⟩

end Litt.Coin.Long
