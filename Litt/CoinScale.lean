module

public import Litt.CoinCheck

@[expose] public section

/-!
# Lifting the finite checks to inequalities at a real radius
-/

open PowerSeries Finset
namespace Litt.Coin.Long.Small
open Short

theorem unscale {d a b u v x g : ℝ} (hd : 0 < d) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h1 : d * (u + v) + 2 * a * b ≤ d ^ 2)
    (h2 : d * (a + b) + 2 * a * b ≤ d ^ 2)
    (h3 : (d * (a + b) + 2 * a * b) * (u + v) + 2 * d * u * v ≤ d ^ 2 * (u + v))
    (h4 : d * (2 * a + b) + a * b + u * v ≤ d ^ 2)
    (h5 : x * (d * (a + b) + a * b + u * v) + d ^ 2 * g ≤ d ^ 2 * x + d * x * g) :
    Tests (a / d) (b / d) (u / d) (v / d) (x / d) (g / d) := by
  constructor
  · field_simp
    linarith only [h1]
  · rcases (add_nonneg hu hv).eq_or_lt with h | h
    · have h0 : u / d + v / d = 0 := by rw [← add_div, ← h, zero_div]
      rw [h0, div_zero, add_zero]
      field_simp
      linarith only [h2]
    · rw [show u / d + v / d = (u + v) / d by ring]
      field_simp
      linarith only [h3]
  · field_simp
    linarith only [h4]
  · field_simp
    linarith only [h5]

theorem unscale_nat {d a b u v x g : ℕ} (hd : 0 < d) (ht : arith d a b u v x g) :
    Tests ((a : ℝ) / d) (b / d) (u / d) (v / d) (x / d) (g / d) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := ht
  exact unscale (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast h1) (by exact_mod_cast h2) (by exact_mod_cast h3)
    (by exact_mod_cast h4) (by exact_mod_cast h5)

variable {p q n : ℕ}

theorem num_eq (hq : 0 < q) {j : ℕ} (hj : j ≤ 7) :
    ((num p q j : ℕ) : ℝ) / (q ^ 7 : ℕ) = ((p : ℝ) / q) ^ j := by
  unfold num
  push_cast
  rw [div_pow]
  field_simp
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj]

theorem total_eq (hq : 0 < q) {l : List ℕ} (nd : l.Nodup) (bound : ∀ i ∈ l, i ≤ 7) :
    ((total p q l : ℕ) : ℝ) / (q ^ 7 : ℕ) = wt (p / (q : ℝ)) l.toFinset := by
  rw [total, ← List.sum_toFinset _ nd, Nat.cast_sum, Finset.sum_div]
  exact sum_congr rfl fun j hj => num_eq hq (bound j (List.mem_toFinset.mp hj))

variable {A B : Word} {i : ℕ}

theorem no_one (hc : ¬ HasConstant A B) : 1 ∉ mask A A ∧ 1 ∉ mask B B := by
  have t {V : Word} (h : 1 ∈ mask V V) : ∃ x, V = List.replicate V.length x := by
    obtain ⟨_, hl, he⟩ := (mem_mask rfl 1).mp h
    obtain ⟨x, hx⟩ := PE.cst_of_one (by omega) he
    exact ⟨x, const_to_replicate.mp hx⟩
  exact ⟨fun h => hc (.inl (t h)), fun h => hc (.inr (t h))⟩

theorem shifts_bound {V W : Word} (hl : W.length ≤ 7) :
    ∀ j ∈ shifts V W, j ≤ 7 := by
  intro j hj
  exact le_trans (List.mem_range.mp (List.mem_filter.mp hj).1).le hl

theorem shifts_nd (V W : Word) : (shifts V W).Nodup := List.nodup_range.filter _

theorem scale (ho : Ordered A B) (hc : ¬ HasConstant A B) (hn : A.length ≤ 7)
    (e : First (mask A A) (mask B B) i) (hq : 0 < q)
    (v : valid p q A.length = true) :
    Checks (p / (q : ℝ)) A B i ∨
    skip A.length (shifts A A) (shifts B B) (shifts A B) (shifts B A) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp v A (in_words A)) B
    (by rw [ho.1]; exact in_words B)
  obtain ⟨ha, hb⟩ := no_one hc
  simp only [mask, List.mem_toFinset] at ha hb
  have hi := e.yes
  have hi' := e.no
  simp only [mask, List.mem_toFinset] at hi hi'
  let g := (shifts B B).filter (fun j => decide (j ∉ shifts A A))
  have g_eq : g.toFinset = mask B B \ mask A A := by ext; simp [g, mask]
  have early : g.all (fun j => decide (i < j)) = true := by
    refine List.all_eq_true.mpr fun j hj => decide_eq_true ?_
    have hj' : j ∈ g.toFinset := List.mem_toFinset.mpr hj
    rw [g_eq, mem_sdiff] at hj'
    rcases lt_trichotomy j i with lt | eq | gt
    · exact False.elim (hj'.2 ((e.early j lt).mpr hj'.1))
    · exact False.elim (e.no (eq ▸ hj'.1))
    · exact gt
  simp only [test, Bool.or_eq_true, decide_eq_true_eq, ha, hb, or_self, false_or] at h
  have h' := List.all_eq_true.mp h i hi
  unfold g at early
  simp only [Bool.or_eq_true, decide_eq_true_eq, hi', false_or, early, Bool.not_true,
    Bool.false_eq_true] at h'
  rcases h' with ht | hskip
  · have hn' : B.length ≤ 7 := ho.1 ▸ hn
    have r := unscale_nat (by positivity) ht
    rw [total_eq hq (shifts_nd A A) (shifts_bound hn),
      total_eq hq (shifts_nd B B) (shifts_bound hn'),
      total_eq hq (shifts_nd A B) (shifts_bound hn'),
      total_eq hq (shifts_nd B A) (shifts_bound hn),
      num_eq hq (shifts_bound hn i hi),
      total_eq hq (l := g) ((shifts_nd B B).filter _)
        (fun j hj => shifts_bound hn' j (List.mem_filter.mp hj).1), g_eq] at r
    exact .inl r
  · exact .inr hskip

theorem good_flip {a b u v S : Series} (e : Good ⟨a, b, u, v, S⟩) :
    Good ⟨a, b, v, u, S⟩ := by
  have er : Rser a b v u = Rser a b u v := by unfold Rser; ring
  simp only [Good, Data.SelfNN, Data.D, Data.R, Data.J, Data.Regular, Data.G, Data.C₀,
    Dser, Cser, Eser, Gser, er, mul_comm v u]
  exact e

theorem finite_good (special : ∀ t ∈ exceptional, Good (fromRow t))
    (ho : Ordered A B) (hc : ¬ HasConstant A B) (hm : 5 ≤ A.length) (hn : A.length ≤ 7) :
    Good (data A B) := by
  obtain ⟨i, e⟩ := first_of_ordered ho
  have pick : ∃ p q : ℕ, 0 < q ∧ valid p q A.length = true ∧
      1 < 2 * (p / (q : ℝ)) ∧ 1 - 2 * (p / (q : ℝ)) + 2 * (p / (q : ℝ)) ^ A.length ≤ 0 := by
    interval_cases A.length
    · exact ⟨16, 29, by decide, five, by norm_num, by norm_num⟩
    · exact ⟨13, 25, by decide, six, by norm_num, by norm_num⟩
    · exact ⟨64, 125, by decide, seven, by norm_num, by norm_num⟩
  obtain ⟨p,q,hq,hv,r1,rd⟩ := pick
  rcases scale ho hc hn e hq hv with t | hs
  · exact transfer ho.1 (by omega) e r1 rd t
  simp only [data, ov_poly, sser_z]
  rcases hs with hs | hs
  · have t := special _ hs
    simp only [fromRow] at t
    exact t
  · have t := special _ hs
    simp only [fromRow] at t
    exact good_flip t

end Litt.Coin.Long.Small
