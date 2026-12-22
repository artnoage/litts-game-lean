module

public import Litt.PartD

@[expose] public section

/-!
# Part E: overlap estimates for a law with letter probabilities at most `1/3`

`ρ = 3κ` with `κ = 1/2, 37/100, 343/1000` for length `2`, `3`, `≥ 4`. A term of shift `j` is at most
`κ ^ j` at `ρ`. First the series estimates, then the facts about words, then the three lengths.
-/
open PowerSeries Finset
set_option linter.deprecated false
set_option linter.unusedSectionVars false
namespace Litt
namespace PE

/-! ### series -/

/-- A quotient `(1 + A - M) q = K` whose partial sums stay in `[0, θ]`. -/
theorem quot {A M K q : PowerSeries ℝ} {α β lo hi θ : ℝ} (nA : NN A) (nM : NN M)
    (A0 : constantCoeff A = 0) (M0 : constantCoeff M = 0) (hA : ∀ n, rs A n ≤ α) (hM : ∀ n, rs M n ≤ β)
    (hlo : ∀ n, lo ≤ rs K n) (hhi : ∀ n, rs K n ≤ hi) (θ0 : 0 ≤ θ) (h1 : hi + β * θ ≤ θ) (h2 : α * θ ≤ lo)
    (h : (1 + A - M) * q = K) (n : ℕ) : 0 ≤ rs q n ∧ rs q n ≤ θ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have e : rs q n = rs K n - rs (A * q) n + rs (M * q) n := by
      have h' : q = K - A * q + M * q := by linear_combination h
      conv_lhs => rw [h']
      rw [rs_add, rs_sub]
    have a1 := rs_mul_le nA A0 (n := n) fun m hm => (ih m hm).2
    have a2 := le_rs_mul nA A0 (n := n) fun m hm => (ih m hm).1
    have m1 := rs_mul_le nM M0 (n := n) fun m hm => (ih m hm).2
    have m2 := le_rs_mul nM M0 (n := n) fun m hm => (ih m hm).1
    have a3 := mul_le_mul_of_nonneg_right (hA n) θ0
    have m3 := mul_le_mul_of_nonneg_right (hM n) θ0
    constructor <;> rw [e] <;> linarith [hlo n, hhi n]

theorem rs_mul_nn {f g : PowerSeries ℝ} (hf : NN f) (hg : ∀ n, 0 ≤ rs g n) (n : ℕ) : 0 ≤ rs (f * g) n := by
  rw [rs_mul]; exact sum_nonneg fun i _ => mul_nonneg (hf _) (hg _)

section abstr
variable {a b u v c : PowerSeries ℝ} {pa pb pu pv : ℝ}

theorem rs_prod (na : NN a) (a0 : constantCoeff a = 0) (nb : NN b)
    (ha : ∀ n, rs a n ≤ pa) (hb : ∀ n, rs b n ≤ pb) (n : ℕ) : rs (a * b) n ≤ pa * pb :=
  (rs_mul_le na a0 fun m _ => hb m).trans (mul_le_mul_of_nonneg_right (ha n) ((rs_nn nb 0).trans (hb 0)))

/-- The criterion: `T + g ≤ 1` and `uv < 1` make the partial sums of `(1 - P + N) / E` nonnegative. -/
theorem crit (na : NN a) (nb : NN b) (nu : NN u) (nv : NN v) (a0 : constantCoeff a = 0)
    (b0 : constantCoeff b = 0) (u0 : constantCoeff u = 0)
    (ha : ∀ n, rs a n ≤ pa) (hb : ∀ n, rs b n ≤ pb) (hu : ∀ n, rs u n ≤ pu) (hv : ∀ n, rs v n ≤ pv)
    (hc : (1 + a + b + a * b - u * v) * c = 1) (huv : pu * pv < 1)
    {P N : PowerSeries ℝ} {g : ℝ} (nP : NN P) (nN : NN N) (P0 : constantCoeff P = 0) (hP : ∀ n, rs P n ≤ g)
    (hT : pa + pb + pa * pb + pu * pv + g ≤ 1) (n : ℕ) : 0 ≤ rs ((1 - P + N) * c) n := by
  have nA : NN (a + b + a * b) := (na.add' nb).add' (na.mul' nb)
  have nM := nu.mul' nv
  have A0 : constantCoeff (a + b + a * b) = 0 := by simp [a0, b0]
  have M0 : constantCoeff (u * v) = 0 := by simp [u0]
  have hA : ∀ n, rs (a + b + a * b) n ≤ pa + pb + pa * pb := fun n => by
    rw [rs_add, rs_add]; linarith [ha n, hb n, rs_prod na a0 nb ha hb n]
  have hM := rs_prod nu u0 nv hu hv
  have g0 : 0 ≤ g := (rs_nn nP 0).trans (hP 0)
  have h1 : 0 < 1 - pu * pv := by linarith
  set θ := 1 / (1 - pu * pv) with hθ
  have θ0 : 0 ≤ θ := by positivity
  have hθ1 : θ * (1 - pu * pv) = 1 := by rw [hθ]; field_simp
  have key := mul_le_mul_of_nonneg_left hT θ0
  have gθ := mul_nonneg g0 θ0
  have hc' : (1 + (a + b + a * b) - u * v) * c = 1 := by linear_combination hc
  have q := quot (θ := θ) (lo := 1) (hi := 1) nA nM A0 M0 hA hM (fun n => (rs_one n).ge) (fun n => (rs_one n).le) θ0
    (by linarith) (by linarith) hc'
  have e : (1 - P + N) * c = 1 - (a + b + a * b) * c + u * v * c - P * c + N * c := by linear_combination hc'
  rw [e, rs_add, rs_sub, rs_add, rs_sub, rs_one]
  have x1 := rs_mul_le nA A0 (n := n) fun m _ => (q m).2
  have x2 := rs_mul_nn nM (fun n => (q n).1) n
  have x3 := rs_mul_le nP P0 (n := n) fun m _ => (q m).2
  have x4 := rs_mul_nn nN (fun n => (q n).1) n
  have x5 := mul_le_mul_of_nonneg_right (hA n) θ0
  have x6 := mul_le_mul_of_nonneg_right (hP n) θ0
  linarith

/-- `(1 - a + b) / E` for `a = ζ + ... + ζ ^ (l - 1)`, `ζ = t z`: multiply by `1 - ζ`. -/
theorem constA (nb : NN b) (nu : NN u) (nv : NN v) (b0 : constantCoeff b = 0) (u0 : constantCoeff u = 0)
    (hb : ∀ n, rs b n ≤ pb) (hu : ∀ n, rs u n ≤ pu) (hv : ∀ n, rs v n ≤ pv)
    (hc : (1 + a + b + a * b - u * v) * c = 1) {t κ θ : ℝ} {l : ℕ} (hl : 2 ≤ l) (t0 : 0 ≤ t) (ht : t ≤ κ)
    (κ1 : κ ≤ 1) (hζ : a * (1 - C t * X) = C t * X - (C t * X) ^ l) (θ0 : 0 ≤ θ)
    (h1 : 1 + pb + (pu * pv + κ ^ l * (1 + pb)) * θ ≤ θ) (h2 : (pb + κ * (pu * pv)) * θ ≤ 1 - 2 * κ)
    (n : ℕ) : 0 ≤ rs ((1 - a + b) * c) n := by
  set ζ : PowerSeries ℝ := C t * X with hz
  have κ0 : 0 ≤ κ := t0.trans ht
  have hz' : ζ ^ l = C (t ^ l) * X ^ l := by rw [hz, mul_pow, map_pow]
  have nζ : NN ζ := fun n => by rw [hz, coeff_C_mul, coeff_X]; split_ifs <;> simp [t0]
  have nζl : NN (ζ ^ l) := fun n => by
    rw [hz', coeff_C_mul, coeff_X_pow]; split_ifs <;> simp [pow_nonneg t0 l]
  have ζ0 : constantCoeff ζ = 0 := by simp [hz]
  have ζl0 : constantCoeff (ζ ^ l) = 0 := by simp [ζ0, show l ≠ 0 by omega]
  have rζ : ∀ n, rs ζ n = if 1 ≤ n then t else 0 := fun n => by
    rw [hz, rs_smul, rs]; simp only [coeff_X, sum_ite_eq', mem_range]; split_ifs <;> simp <;> omega
  have rζl : ∀ n, rs (ζ ^ l) n = if l ≤ n then t ^ l else 0 := fun n => by
    rw [hz', rs_smul, rs]; simp only [coeff_X_pow, sum_ite_eq', mem_range]; split_ifs <;> simp <;> omega
  have hζκ : ∀ n, rs ζ n ≤ κ := fun n => by rw [rζ]; split_ifs <;> linarith
  have tl : t ^ l ≤ κ ^ l := pow_le_pow_left₀ t0 ht l
  have tl1 : t ^ l ≤ t := by
    calc t ^ l ≤ t ^ 1 := pow_le_pow_of_le_one t0 (ht.trans κ1) (by omega)
      _ = t := pow_one t
  have hζl : ∀ n, rs (ζ ^ l) n ≤ κ ^ l := fun n => by
    rw [rζl]; split_ifs
    · exact tl
    · positivity
  have hζl2 : ∀ n, rs (ζ ^ l) n ≤ 2 * rs ζ n := fun n => by
    rw [rζl, rζ]; split_ifs <;> first | omega | linarith
  have nuv := nu.mul' nv
  have huv := rs_prod nu u0 nv hu hv
  have n1b : NN (1 + b) := NN.one.add' nb
  have h1b : ∀ n, rs (1 + b) n ≤ 1 + pb := fun n => by rw [rs_add, rs_one]; linarith [hb n]
  have hζuv := rs_prod nζ ζ0 nuv hζκ huv
  have hζb := rs_prod nζl ζl0 n1b hζl h1b
  have ζb : ∀ n, rs (ζ * b) n ≤ rs b n := fun n => by
    refine (rs_mul_le nζ ζ0 (n := n) fun m hm => rs_mono nb hm.le).trans ?_
    have := mul_le_mul_of_nonneg_right ((hζκ n).trans κ1) (rs_nn nb n); linarith
  have r2 : ∀ n, rs (2 * ζ) n = 2 * rs ζ n := fun n => by rw [two_mul, rs_add]; ring
  refine (quot (A := b + ζ * (u * v)) (M := u * v + ζ ^ l * (1 + b)) (K := 1 - 2 * ζ + ζ ^ l + (b - ζ * b))
    (θ := θ) (lo := 1 - 2 * κ) (hi := 1 + pb) (α := pb + κ * (pu * pv)) (β := pu * pv + κ ^ l * (1 + pb))
    (nb.add' (nζ.mul' nuv)) (nuv.add' (nζl.mul' n1b)) (by simp [b0, ζ0]) (by simp [u0, ζ0, show l ≠ 0 by omega])
    (fun n => ?_) (fun n => ?_) (fun n => ?_) (fun n => ?_) θ0 h1 h2 ?_ n).1
  · rw [rs_add]; linarith [hb n, hζuv n]
  · rw [rs_add]; linarith [huv n, hζb n]
  · rw [rs_add, rs_add, rs_sub, rs_sub, rs_one, r2]; linarith [ζb n, rs_nn nζl n, hζκ n]
  · rw [rs_add, rs_add, rs_sub, rs_sub, rs_one, r2]
    linarith [hb n, hζl2 n, rs_nn (nζ.mul' nb) n]
  · linear_combination (1 - ζ) * (1 - a + b) * hc + (-(1 + b) * (1 - a + b) * c - 1) * hζ
end abstr

/-- Partial sums from coefficient bounds: finitely many shifts and a geometric tail. -/
theorem rs_bound {f : PowerSeries ℝ} {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ < 1) (S : Finset ℕ) (m : ℕ)
    (h : ∀ j, coeff j f ≤ 0 ∨ (coeff j f ≤ κ ^ j ∧ (j ∈ S ∨ m ≤ j))) (n : ℕ) :
    rs f n ≤ ∑ j ∈ S, κ ^ j + κ ^ m / (1 - κ) := by
  have h1 : ∀ j, coeff j f ≤ (if j ∈ S then κ ^ j else 0) + (if m ≤ j then κ ^ j else 0) := fun j => by
    have := pow_nonneg κ0 j
    rcases h j with h | ⟨h, h' | h'⟩
    · split_ifs <;> linarith
    · rw [if_pos h']; split_ifs <;> linarith
    · rw [if_pos h']; split_ifs <;> linarith
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [sum_add_distrib, ← sum_filter, ← sum_filter]
  refine add_le_add ?_ ?_
  · exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.1 hj).2) fun j _ _ => pow_nonneg κ0 j
  · refine le_trans (le_of_eq (sum_congr ?_ fun _ _ => rfl)) (geom_sum_Ico_le_of_lt_one (m := m) (n := n + 1) κ0 κ1)
    ext j; simp [and_comm]

theorem rs_bound' {f : PowerSeries ℝ} {κ : ℝ} (κ0 : 0 ≤ κ) (S : Finset ℕ)
    (h : ∀ j, coeff j f ≤ 0 ∨ (coeff j f ≤ κ ^ j ∧ j ∈ S)) (n : ℕ) : rs f n ≤ ∑ j ∈ S, κ ^ j := by
  have h1 : ∀ j, coeff j f ≤ (if j ∈ S then κ ^ j else 0) := fun j => by
    rcases h j with h | ⟨h, h'⟩
    · have := pow_nonneg κ0 j
      split_ifs <;> linarith
    · rwa [if_pos h']
  refine (sum_le_sum fun j _ => h1 j).trans ?_
  rw [← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (fun j hj => (mem_filter.1 hj).2) fun j _ _ => pow_nonneg κ0 j

/-! ### words -/
section words
variable {α : Type} [Fintype α] [DecidableEq α]

/-- `V` after `j` letters agrees with the beginning of `W`. -/
def Ov (V W : List α) (j : ℕ) : Prop := ∀ i, i + j < V.length → V[i + j]? = W[i]?

/-- All letters of `W` are equal to `x`. -/
def Cst (x : α) (W : List α) : Prop := ∀ i, i < W.length → W[i]? = some x

theorem ov_iff {V W : List α} (hl : V.length = W.length) (j : ℕ) :
    V.drop j = W.take (W.length - j) ↔ Ov V W j := by
  constructor
  · intro h i hi
    have := congrArg (fun L => L[i]?) h
    simp only [List.getElem?_drop, List.getElem?_take] at this
    rw [if_pos (by omega), Nat.add_comm] at this; exact this
  · intro h
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_drop, List.getElem?_take]
    split_ifs with hi
    · rw [Nat.add_comm]; exact h i (by omega)
    · exact List.getElem?_eq_none (by omega)

theorem coeff_ov' (p : α → ℝ) {V W : List α} (hl : V.length = W.length) (j : ℕ) [Decidable (Ov V W j)] :
    coeff j (ov p V W) = if 1 ≤ j ∧ j < W.length ∧ Ov V W j then wordProb p (W.drop (W.length - j)) else 0 := by
  rw [ov, coeff_mk]; simp only [ov_iff hl]

theorem wp_pos {p : α → ℝ} (hp : IsLaw p) (w : List α) : 0 < wordProb p w := by
  unfold wordProb
  apply List.prod_pos
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
  exact hp.pos y

theorem wp_le {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) (w : List α) :
    wordProb p w ≤ (1 / 3) ^ w.length := by
  induction w with
  | nil => simp [wordProb]
  | cons x w ih =>
    have e : wordProb p (x :: w) = p x * wordProb p w := by simp [wordProb]
    rw [e, List.length_cons, pow_succ, mul_comm]
    exact mul_le_mul ih (h3 x) (hp.pos x).le (by positivity)

theorem wp_const {p : α → ℝ} {q : ℝ} (w : List α) (h : ∀ x ∈ w, p x = q) : wordProb p w = q ^ w.length := by
  rw [wordProb, List.prod_eq_pow_card _ q (by simpa using h), List.length_map]

theorem ovnn {p : α → ℝ} (hp : IsLaw p) (V W : List α) : NN (ov p V W) := fun n => by
  rw [ov, coeff_mk]; split_ifs
  · exact (wp_pos hp _).le
  · exact le_rfl

theorem ov0 (p : α → ℝ) (V W : List α) : constantCoeff (ov p V W) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, ov, coeff_mk]; simp

/-- size of a term at `ρ = 3κ` -/
theorem coeff_le {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {κ : ℝ} (κ0 : 0 ≤ κ) {V W : List α}
    (hl : V.length = W.length) (j : ℕ) :
    coeff j (rescale (3 * κ) (ov p V W)) ≤ 0 ∨
      (coeff j (rescale (3 * κ) (ov p V W)) ≤ κ ^ j ∧ 1 ≤ j ∧ j < W.length ∧ Ov V W j) := by
  classical
  rw [coeff_rescale, coeff_ov' p hl]
  split_ifs with h
  · right
    refine ⟨?_, h⟩
    have h1 := wp_le hp h3 (W.drop (W.length - j))
    rw [List.length_drop, show W.length - (W.length - j) = j by omega] at h1
    calc _ ≤ (3 * κ) ^ j * (1 / 3) ^ j := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = κ ^ j := by rw [← mul_pow]; congr 1; ring
  · left; simp

theorem bd {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {κ : ℝ} (κ0 : 0 ≤ κ) (κ1 : κ < 1) {V W : List α}
    (hl : V.length = W.length) (S : Finset ℕ) (m : ℕ)
    (h : ∀ j, 1 ≤ j → j < W.length → Ov V W j → j ∈ S ∨ m ≤ j) (n : ℕ) :
    rs (rescale (3 * κ) (ov p V W)) n ≤ ∑ j ∈ S, κ ^ j + κ ^ m / (1 - κ) :=
  rs_bound κ0 κ1 S m (fun j => (coeff_le hp h3 κ0 hl j).imp id fun h' => ⟨h'.1, h j h'.2.1 h'.2.2.1 h'.2.2.2⟩) n

theorem bd' {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {κ : ℝ} (κ0 : 0 ≤ κ) {V W : List α}
    (hl : V.length = W.length) (S : Finset ℕ)
    (h : ∀ j, 1 ≤ j → j < W.length → Ov V W j → j ∈ S) (n : ℕ) :
    rs (rescale (3 * κ) (ov p V W)) n ≤ ∑ j ∈ S, κ ^ j :=
  rs_bound' κ0 S (fun j => (coeff_le hp h3 κ0 hl j).imp id fun h' => ⟨h'.1, h j h'.2.1 h'.2.2.1 h'.2.2.2⟩) n

theorem cst_of {W : List α} (hl : 0 < W.length) (h : ∀ i, i < W.length → W[i]? = W[0]?) : ∃ x, Cst x W :=
  ⟨W[0], fun i hi => by rw [h i hi, List.getElem?_eq_getElem hl]⟩

/-- self-overlap of shift one: constant -/
theorem cst_of_one {W : List α} (hl : 0 < W.length) (h : Ov W W 1) : ∃ x, Cst x W := by
  refine cst_of hl fun i => ?_
  induction i with
  | zero => intro _; rfl
  | succ i ih => intro hi; rw [h i hi, ih (by omega)]

/-- self-overlaps of shifts two and three: constant -/
theorem cst_of_two_three {W : List α} (hl : 4 ≤ W.length) (h2 : Ov W W 2) (h3 : Ov W W 3) : ∃ x, Cst x W := by
  refine cst_of (by omega) fun i => ?_
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi
    have e2 := h2 0 (by omega)
    have e3 := h3 0 (by omega)
    have e1 := h2 1 (by omega)
    simp only [Nat.zero_add, Nat.reduceAdd] at e1 e2 e3
    rcases i with _ | _ | i
    · rfl
    · rw [Nat.zero_add, ← e1, e3]
    · rw [h2 i hi, ih i (by omega) (by omega)]

/-- `A = x ^ l` and overlaps of shifts `j`, `k` in `u`, `v` with `j + k ≤ l` make `B` constant. -/
theorem cst_of_uv {A B : List α} {x : α} (hl : A.length = B.length) (hA : Cst x A) {j k : ℕ}
    (hj : Ov A B j) (hk : Ov B A k) (hjk : j + k ≤ B.length) : Cst x B := by
  intro i hi
  by_cases h : i + j < A.length
  · rw [← hj i h]; exact hA _ h
  · have := hk (i - k) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    rw [this]; exact hA _ (by omega)

theorem getElem?_alt {A B : List α} (h : Ov A B 1) (h' : Ov B A 1) (hl : A.length = B.length) (i : ℕ) :
    i < A.length → (Even i → A[i]? = A[0]? ∧ B[i]? = B[0]?) ∧ (¬ Even i → A[i]? = B[0]? ∧ B[i]? = A[0]?) := by
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    have ih := ih (by omega)
    rw [h i hi, h' i (by omega), Nat.even_add_one, not_not]
    exact ⟨fun e => (ih.2 e).symm, fun e => (ih.1 e).symm⟩

/-- Two words that overlap each other at shift one have equal weighted self-overlaps. -/
theorem alt_eq {A B : List α} (p : α → ℝ) (h : Ov A B 1) (h' : Ov B A 1) (hl : A.length = B.length) :
    ov p A A = ov p B B := by
  classical
  by_cases h0 : A[0]? = B[0]?
  · have : A = B := by
      apply List.ext_getElem?
      intro i
      by_cases hi : i < A.length
      · have := getElem?_alt h h' hl i hi
        by_cases e : Even i
        · rw [(this.1 e).1, (this.1 e).2, h0]
        · rw [(this.2 e).1, (this.2 e).2, h0]
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rw [this]
  · -- the last `2 k` letters have the same weight
    have wt : ∀ k, 2 * k ≤ A.length →
        wordProb p (A.drop (A.length - 2 * k)) = wordProb p (B.drop (A.length - 2 * k)) := by
      intro k
      induction k with
      | zero => intro _; rw [Nat.mul_zero, Nat.sub_zero, List.drop_length, hl, List.drop_length]
      | succ k ih =>
        intro hk
        have ih := ih (by omega)
        obtain ⟨m, hm⟩ : ∃ m, A.length = 2 * (k + 1) + m := ⟨A.length - 2 * (k + 1), by omega⟩
        rw [show A.length - 2 * (k + 1) = m by omega]
        rw [show A.length - 2 * k = m + 1 + 1 by omega] at ih
        have e1 := h m (by omega)
        have e2 := h' m (by omega)
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega), Option.some_inj] at e1 e2
        rw [List.drop_eq_getElem_cons (show m < A.length by omega), List.drop_eq_getElem_cons (show m + 1 < A.length by omega),
          List.drop_eq_getElem_cons (show m < B.length by omega), List.drop_eq_getElem_cons (show m + 1 < B.length by omega)]
        simp only [wordProb, List.map_cons, List.prod_cons] at ih ⊢
        rw [ih, e1, e2]; ring
    ext j
    rw [coeff_ov' p rfl, coeff_ov' p rfl, ← hl]
    by_cases hj : 1 ≤ j ∧ j < A.length
    swap
    · rw [if_neg (fun x => hj ⟨x.1, x.2.1⟩), if_neg (fun x => hj ⟨x.1, x.2.1⟩)]
    by_cases e : Even j
    · have oA : Ov A A j := fun i hi => by
        have x1 := getElem?_alt h h' hl i (by omega)
        have x2 := getElem?_alt h h' hl (i + j) hi
        by_cases ei : Even i
        · rw [(x1.1 ei).1, (x2.1 (ei.add e)).1]
        · rw [(x1.2 ei).1, (x2.2 (by rw [Nat.even_add]; tauto)).1]
      have oB : Ov B B j := fun i hi => by
        have x1 := getElem?_alt h h' hl i (by omega)
        have x2 := getElem?_alt h h' hl (i + j) (by omega)
        by_cases ei : Even i
        · rw [(x1.1 ei).2, (x2.1 (ei.add e)).2]
        · rw [(x1.2 ei).2, (x2.2 (by rw [Nat.even_add]; tauto)).2]
      rw [if_pos ⟨hj.1, hj.2, oA⟩, if_pos ⟨hj.1, hj.2, oB⟩]
      obtain ⟨k, rfl⟩ := e
      have := wt k (by omega)
      rwa [show 2 * k = k + k by ring] at this
    · have x := (getElem?_alt h h' hl j hj.2).2 e
      rw [if_neg, if_neg]
      · rintro ⟨-, -, o⟩
        have := o 0 (by omega)
        rw [Nat.zero_add, x.2] at this; exact h0 this
      · rintro ⟨-, -, o⟩
        have := o 0 (by omega)
        rw [Nat.zero_add, x.1] at this; exact h0 this.symm

/-- The overlap series of a constant word. -/
theorem cst_ov {A : List α} {x : α} (p : α → ℝ) (hA : Cst x A) (j : ℕ) :
    coeff j (ov p A A) = if 1 ≤ j ∧ j < A.length then p x ^ j else 0 := by
  classical
  have mem : ∀ y ∈ A, y = x := fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := hA i hi
    rwa [List.getElem?_eq_getElem hi, Option.some_inj] at this
  rw [coeff_ov' p rfl]
  by_cases h : 1 ≤ j ∧ j < A.length
  · rw [if_pos h, if_pos ⟨h.1, h.2, fun i hi => by rw [hA _ hi, hA _ (by omega)]⟩,
      wp_const (q := p x) _ fun y hy => by rw [mem y (List.mem_of_mem_drop hy)], List.length_drop]
    congr 1; omega
  · rw [if_neg h, if_neg fun h' => h ⟨h'.1, h'.2.1⟩]

theorem cst_wp {A : List α} {x : α} (p : α → ℝ) (hA : Cst x A) : wordProb p A = p x ^ A.length :=
  wp_const _ fun y hy => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := hA i hi
    rw [List.getElem?_eq_getElem hi, Option.some_inj] at this; rw [this]

/-- Two constant words of equal probability have the same overlaps. -/
theorem cst_cst {A B : List α} {x y : α} {p : α → ℝ} (hp : IsLaw p) (hl : A.length = B.length)
    (hw : wordProb p A = wordProb p B) (hA : Cst x A) (hB : Cst y B) : ov p A A = ov p B B := by
  ext j
  rw [cst_ov p hA, cst_ov p hB, ← hl]
  split_ifs with h
  · rw [cst_wp p hA, cst_wp p hB, ← hl] at hw
    rw [(pow_left_inj₀ (hp.pos x).le (hp.pos y).le (by omega)).1 hw]
  · rfl

/-- `(1 - ζ) a = ζ - ζ ^ l` at `ρ` -/
theorem cst_geom {A : List α} {x : α} (p : α → ℝ) (hA : Cst x A) (hl : 1 ≤ A.length) (ρ : ℝ) :
    rescale ρ (ov p A A) * (1 - C (ρ * p x) * X) = C (ρ * p x) * X - (C (ρ * p x) * X) ^ A.length := by
  have c : ∀ j, coeff j (rescale ρ (ov p A A)) = if 1 ≤ j ∧ j < A.length then (ρ * p x) ^ j else 0 := fun j => by
    rw [coeff_rescale, cst_ov p hA, mul_pow]; split_ifs <;> simp
  ext j
  rw [mul_sub, mul_one, mul_left_comm, map_sub, map_sub, coeff_C_mul, coeff_C_mul, mul_pow, ← map_pow, coeff_C_mul,
    coeff_X, coeff_X_pow, c]
  rcases j with _ | j
  · simp [show ¬ (0 = A.length) by omega]
  · rw [coeff_succ_mul_X, c]
    rcases lt_trichotomy (j + 1) A.length with h | h | h
    · rcases j with _ | j
      · simp [h, h.ne]
      · simp [h, h.ne, show j + 1 < A.length by omega]; ring
    · rcases j with _ | j
      · simp [← h]
      · simp [← h]; ring
    · simp [h.ne', show ¬ j + 1 < A.length by omega, show ¬ j < A.length by omega, show j ≠ 0 by omega]

/-! ### assembly -/

/-- Everything in `PartE` at `ρ` except the first inequality and the last clause. -/
def Main (p : α → ℝ) (A B : List α) (ρ : ℝ) : Prop :=
  ∃ pa pb pu pv : ℝ,
    (∀ n, rs (rescale ρ (ov p A A)) n ≤ pa) ∧ (∀ n, rs (rescale ρ (ov p B B)) n ≤ pb) ∧
    (∀ n, rs (rescale ρ (ov p A B)) n ≤ pu) ∧ (∀ n, rs (rescale ρ (ov p B A)) n ≤ pv) ∧
    pu + pv + 2 * pa * pb ≤ 1 ∧ pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1 ∧
    (∀ n, 0 ≤ rs (rescale ρ (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹) n) ∧
    (∀ n, 0 ≤ rs (rescale ρ ((1 - ov p A A + ov p B B) * (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹)) n) ∧
    (∀ n, 0 ≤ rs (rescale ρ ((1 + ov p A A - ov p B B) * (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹)) n)

theorem Eser_symm (a b u v : PowerSeries ℝ) : Eser b a v u = Eser a b u v := by simp only [Eser]; ring

theorem Main.symm {p : α → ℝ} {A B : List α} {ρ : ℝ} (h : Main p B A ρ) : Main p A B ρ := by
  obtain ⟨pb, pa, pv, pu, hb, ha, hv, hu, h1, h2, h3, h4, h5⟩ := h
  rw [Eser_symm] at h3 h4 h5
  refine ⟨pa, pb, pu, pv, ha, hb, hu, hv, by linarith, ?_, h3, fun n => ?_, fun n => ?_⟩
  · rw [add_comm pu pv, mul_right_comm 2 pu pv]; linarith
  · have := h5 n; rwa [show 1 + ov p B B - ov p A A = 1 - ov p A A + ov p B B by ring] at this
  · have := h4 n; rwa [show 1 - ov p B B + ov p A A = 1 + ov p A A - ov p B B by ring] at this

theorem res_nn {p : α → ℝ} (hp : IsLaw p) {ρ : ℝ} (ρ0 : 0 ≤ ρ) (V W : List α) : NN (rescale ρ (ov p V W)) :=
  fun n => by rw [coeff_rescale]; exact mul_nonneg (by positivity) (ovnn hp V W n)

theorem res_0 (p : α → ℝ) (ρ : ℝ) (V W : List α) : constantCoeff (rescale ρ (ov p V W)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, ov0, mul_zero]

theorem res_E (p : α → ℝ) (ρ : ℝ) (A B : List α) :
    (1 + rescale ρ (ov p A A) + rescale ρ (ov p B B) + rescale ρ (ov p A A) * rescale ρ (ov p B B)
      - rescale ρ (ov p A B) * rescale ρ (ov p B A))
      * rescale ρ (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹ = 1 := by
  have e := PowerSeries.mul_inv_cancel (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))
    (by simp [Eser, ov0])
  have := congrArg (rescale ρ) e
  rw [map_mul, map_one] at this
  refine Eq.trans ?_ this; congr 1
  simp only [Eser, map_sub, map_add, map_mul, map_one]

/-- no constant word: the criterion three times -/
theorem packN {p : α → ℝ} (hp : IsLaw p) {A B : List α} {ρ pa pb pu pv : ℝ} (ρ0 : 0 ≤ ρ)
    (ha : ∀ n, rs (rescale ρ (ov p A A)) n ≤ pa) (hb : ∀ n, rs (rescale ρ (ov p B B)) n ≤ pb)
    (hu : ∀ n, rs (rescale ρ (ov p A B)) n ≤ pu) (hv : ∀ n, rs (rescale ρ (ov p B A)) n ≤ pv)
    (h1 : pu + pv + 2 * pa * pb ≤ 1) (h2 : pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1)
    (huv : pu * pv < 1) (ta : pa + pb + pa * pb + pu * pv + pa ≤ 1) (tb : pa + pb + pa * pb + pu * pv + pb ≤ 1) :
    Main p A B ρ := by
  have na := res_nn hp ρ0 A A; have nb := res_nn hp ρ0 B B
  have nu := res_nn hp ρ0 A B; have nv := res_nn hp ρ0 B A
  have a0 := res_0 p ρ A A; have b0 := res_0 p ρ B B; have u0 := res_0 p ρ A B
  have hc := res_E p ρ A B
  have pa0 := (rs_nn na 0).trans (ha 0)
  have n0 : NN (0 : PowerSeries ℝ) := fun n => by simp
  refine ⟨pa, pb, pu, pv, ha, hb, hu, hv, h1, h2, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · have := crit na nb nu nv a0 b0 u0 ha hb hu hv hc huv n0 n0 (map_zero _) (g := 0) (fun n => by simp [rs])
      (by linarith) n
    simpa using this
  · have := crit na nb nu nv a0 b0 u0 ha hb hu hv hc huv na nb a0 ha ta n
    rwa [map_mul, map_add, map_sub, map_one]
  · have := crit na nb nu nv a0 b0 u0 ha hb hu hv hc huv nb na b0 hb tb n
    rwa [map_mul, map_sub, map_add, map_one, add_sub_right_comm]

/-- `A` constant -/
theorem packA {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α} {x : α} (hA : Cst x A)
    (hl : 2 ≤ A.length) {κ pa pb pu pv : ℝ} (θ : ℝ) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1)
    (ha : ∀ n, rs (rescale (3 * κ) (ov p A A)) n ≤ pa) (hb : ∀ n, rs (rescale (3 * κ) (ov p B B)) n ≤ pb)
    (hu : ∀ n, rs (rescale (3 * κ) (ov p A B)) n ≤ pu) (hv : ∀ n, rs (rescale (3 * κ) (ov p B A)) n ≤ pv)
    (h1 : pu + pv + 2 * pa * pb ≤ 1) (h2 : pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1)
    (huv : pu * pv < 1) (tb : pa + pb + pa * pb + pu * pv + pb ≤ 1) {κl : ℝ} (hκl : κ ^ A.length ≤ κl)
    (θ0 : 0 ≤ θ) (t1 : 1 + pb + (pu * pv + κl * (1 + pb)) * θ ≤ θ)
    (t2 : (pb + κ * (pu * pv)) * θ ≤ 1 - 2 * κ) : Main p A B (3 * κ) := by
  have ρ0 : 0 ≤ 3 * κ := by positivity
  have na := res_nn hp ρ0 A A; have nb := res_nn hp ρ0 B B
  have nu := res_nn hp ρ0 A B; have nv := res_nn hp ρ0 B A
  have a0 := res_0 p (3 * κ) A A; have b0 := res_0 p (3 * κ) B B; have u0 := res_0 p (3 * κ) A B
  have hc := res_E p (3 * κ) A B
  have pb0 := (rs_nn nb 0).trans (hb 0)
  have n0 : NN (0 : PowerSeries ℝ) := fun n => by simp
  refine ⟨pa, pb, pu, pv, ha, hb, hu, hv, h1, h2, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · have := crit na nb nu nv a0 b0 u0 ha hb hu hv hc huv n0 n0 (map_zero _) (g := 0) (fun n => by simp [rs])
      (by linarith) n
    simpa using this
  · rw [map_mul, map_add, map_sub, map_one]
    refine constA nb nu nv b0 u0 hb hu hv hc hl (t := 3 * κ * p x) (κ := κ) (mul_nonneg ρ0 (hp.pos x).le) ?_ κ1
      (cst_geom p hA (by omega) _) θ0 ?_ t2 n
    · nlinarith [h3 x]
    · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκl (by linarith : 0 ≤ 1 + pb)) θ0
      linarith
  · have := crit na nb nu nv a0 b0 u0 ha hb hu hv hc huv nb na b0 hb tb n
    rwa [map_mul, map_sub, map_add, map_one, add_sub_right_comm]

/-- `κ` as a function of the length -/
noncomputable def kap (l : ℕ) : ℝ := if l = 2 then 1 / 2 else if l = 3 then 37 / 100 else 343 / 1000

theorem coreN {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α} (hl : A.length = B.length)
    (hne : ov p A A ≠ ov p B B) (h2 : 2 ≤ A.length) (hA : ¬ ∃ x, Cst x A) (hB : ¬ ∃ x, Cst x B) :
    Main p A B (3 * kap A.length) := by
  have a1 : ¬ Ov A A 1 := fun h => hA (cst_of_one (by omega) h)
  have b1 : ¬ Ov B B 1 := fun h => hB (cst_of_one (by omega) h)
  have ge2 : ∀ {V W : List α}, ¬ Ov V W 1 → ∀ j, 1 ≤ j → Ov V W j → 2 ≤ j := fun h j h1 h' => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact absurd h' h
    · exact h1
  rcases Nat.eq_or_lt_of_le h2 with h2 | h2
  · refine absurd ?_ hne
    classical
    ext j
    rw [coeff_ov' p rfl, coeff_ov' p rfl, if_neg, if_neg]
    · rintro ⟨x, y, z⟩; have := ge2 b1 j x z; omega
    · rintro ⟨x, y, z⟩; have := ge2 a1 j x z; omega
  rcases Nat.eq_or_lt_of_le h2 with h2 | h2
  · have hk : kap A.length = 37 / 100 := by rw [← h2]; norm_num [kap]
    rw [hk]
    have B2 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → ¬ Ov V W 1 → _ := fun {V W} e e' h =>
      bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {2} fun j x y z => by
        have := ge2 h j x z; rw [mem_singleton]; omega
    have B1 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → _ := fun {V W} e e' =>
      bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {1, 2} fun j x y z => by
        rw [mem_insert, mem_singleton]; omega
    by_cases hu : Ov A B 1
    · have hv : ¬ Ov B A 1 := fun h => hne (alt_eq p hu h hl)
      refine packN hp (by norm_num) (B2 rfl (by omega) a1) (B2 rfl (by omega) b1) (B1 hl (by omega))
        (B2 hl.symm (by omega) hv) ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine packN hp (by norm_num) (B2 rfl (by omega) a1) (B2 rfl (by omega) b1) (B2 hl (by omega) hu)
        (B1 hl.symm (by omega)) ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · have hk : kap A.length = 343 / 1000 := by
      rw [kap, if_neg (by omega), if_neg (by omega)]
    rw [hk]
    have B2 : ∀ {V W : List α}, V.length = W.length → ¬ Ov V W 1 → _ := fun {V W} e h =>
      bd hp h3 (κ := 343 / 1000) (by norm_num) (by norm_num) (V := V) (W := W) e ∅ 2 fun j x y z => Or.inr (ge2 h j x z)
    have B1 : ∀ {V W : List α}, V.length = W.length → _ := fun {V W} e =>
      bd hp h3 (κ := 343 / 1000) (by norm_num) (by norm_num) (V := V) (W := W) e ∅ 1 fun j x y z => Or.inr x
    by_cases hu : Ov A B 1
    · have hv : ¬ Ov B A 1 := fun h => hne (alt_eq p hu h hl)
      refine packN hp (by norm_num) (B2 rfl a1) (B2 rfl b1) (B1 hl) (B2 hl.symm hv) ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · refine packN hp (by norm_num) (B2 rfl a1) (B2 rfl b1) (B2 hl hu) (B1 hl.symm) ?_ ?_ ?_ ?_ ?_ <;> norm_num

theorem coreA {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α} (hl : A.length = B.length)
    (h2 : 2 ≤ A.length) {x : α} (hA : Cst x A) (hB : ¬ ∃ x, Cst x B) : Main p A B (3 * kap A.length) := by
  have b1 : ¬ Ov B B 1 := fun h => hB (cst_of_one (by omega) h)
  have b2 : ∀ j, 1 ≤ j → Ov B B j → 2 ≤ j := fun j h1 h' => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact absurd h' b1
    · exact h1
  have uv : ∀ j k, Ov A B j → Ov B A k → A.length < j + k := fun j k hj hk => by
    by_contra h; exact hB ⟨x, cst_of_uv hl hA hj hk (by omega)⟩
  -- one of `u`, `v` is zero, or both have an overlap
  have tri : (∀ j, 1 ≤ j → j < A.length → ¬ Ov A B j) ∨ (∀ j, 1 ≤ j → j < A.length → ¬ Ov B A j) ∨
      ((∃ j, 1 ≤ j ∧ j < A.length ∧ Ov A B j) ∧ ∃ j, 1 ≤ j ∧ j < A.length ∧ Ov B A j) := by
    by_cases h : ∃ j, 1 ≤ j ∧ j < A.length ∧ Ov A B j
    · by_cases h' : ∃ j, 1 ≤ j ∧ j < A.length ∧ Ov B A j
      · exact Or.inr (Or.inr ⟨h, h'⟩)
      · exact Or.inr (Or.inl fun j x y z => h' ⟨j, x, y, z⟩)
    · exact Or.inl fun j x y z => h ⟨j, x, y, z⟩
  rcases Nat.eq_or_lt_of_le h2 with e2 | e2
  · have hk : kap A.length = 1 / 2 := by rw [← e2]; norm_num [kap]
    rw [hk]
    have B1 : ∀ {V W : List α}, V.length = W.length → W.length = 2 → _ := fun {V W} e e' =>
      bd' hp h3 (κ := 1 / 2) (by norm_num) (V := V) (W := W) e {1} fun j x y z => by rw [mem_singleton]; omega
    have B0 : ∀ {V W : List α}, V.length = W.length → W.length = 2 → (∀ j, 1 ≤ j → j < 2 → ¬ Ov V W j) → _ :=
      fun {V W} e e' h => bd' hp h3 (κ := 1 / 2) (by norm_num) (V := V) (W := W) e ∅ fun j x y z =>
        absurd z (h j x (by omega))
    have hb := B0 (V := B) (W := B) rfl (by omega) fun j x y z => by have := b2 j x z; omega
    have hκl : (1 / 2 : ℝ) ^ A.length ≤ 1 / 4 := by rw [← e2]; norm_num
    rw [← e2] at tri
    rcases tri with t | t | ⟨⟨j, j1, j2, hj⟩, k, k1, k2, hk⟩
    · refine packA hp h3 hA h2 (4 / 3) (by norm_num) (by norm_num) (B1 rfl (by omega)) hb (B0 hl (by omega) t)
        (B1 hl.symm (by omega)) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
    · refine packA hp h3 hA h2 (4 / 3) (by norm_num) (by norm_num) (B1 rfl (by omega)) hb (B1 hl (by omega))
        (B0 hl.symm (by omega) t) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
    · have := uv j k hj hk; omega
  rcases Nat.eq_or_lt_of_le e2 with e3 | e3
  · have hk : kap A.length = 37 / 100 := by rw [← e3]; norm_num [kap]
    rw [hk]
    have B1 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → _ := fun {V W} e e' =>
      bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {1, 2} fun j x y z => by
        rw [mem_insert, mem_singleton]; omega
    have B2 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → (∀ j, 1 ≤ j → j < 3 → Ov V W j → 2 ≤ j) → _ :=
      fun {V W} e e' h => bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {2} fun j x y z => by
        have := h j x (by omega) z; rw [mem_singleton]; omega
    have B0 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → (∀ j, 1 ≤ j → j < 3 → ¬ Ov V W j) → _ :=
      fun {V W} e e' h => bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e ∅ fun j x y z =>
        absurd z (h j x (by omega))
    have hb := B2 (V := B) (W := B) rfl (by omega) fun j x y z => b2 j x z
    have hκl : (37 / 100 : ℝ) ^ A.length ≤ 50653 / 1000000 := by rw [← e3]; norm_num
    rw [← e3] at tri uv
    rcases tri with t | t | ⟨⟨j, j1, j2, hj⟩, k, k1, k2, hk⟩
    · refine packA hp h3 hA h2 (5 / 4) (by norm_num) (by norm_num) (B1 rfl (by omega)) hb (B0 hl (by omega) t)
        (B1 hl.symm (by omega)) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
    · refine packA hp h3 hA h2 (5 / 4) (by norm_num) (by norm_num) (B1 rfl (by omega)) hb (B1 hl (by omega))
        (B0 hl.symm (by omega) t) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
    · refine packA hp h3 hA h2 (5 / 4) (by norm_num) (by norm_num) (B1 rfl (by omega)) hb
        (B2 hl (by omega) fun i _ _ z => by have := uv i k z hk; omega)
        (B2 hl.symm (by omega) fun i _ _ z => by have := uv j i hj z; omega) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
  · have hk : kap A.length = 343 / 1000 := by
      rw [kap, if_neg (by omega), if_neg (by omega)]
    rw [hk]
    have Bm : ∀ {V W : List α} (m : ℕ), V.length = W.length → (∀ j, 1 ≤ j → j < W.length → Ov V W j → m ≤ j) → _ :=
      fun {V W} m e h => bd hp h3 (κ := 343 / 1000) (by norm_num) (by norm_num) (V := V) (W := W) e ∅ m
        fun j x y z => Or.inr (h j x y z)
    have B0 : ∀ {V W : List α}, V.length = W.length → (∀ j, 1 ≤ j → j < W.length → ¬ Ov V W j) → _ :=
      fun {V W} e h => bd' hp h3 (κ := 343 / 1000) (by norm_num) (V := V) (W := W) e ∅ fun j x y z =>
        absurd z (h j x y)
    have ha := Bm (V := A) (W := A) 1 rfl fun j x y z => x
    have hb := Bm (V := B) (W := B) 2 rfl fun j x y z => b2 j x z
    have hκl : (343 / 1000 : ℝ) ^ A.length ≤ (343 / 1000) ^ 4 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) e3
    rcases tri with t | t | ⟨⟨j, j1, j2, hj⟩, k, k1, k2, hk⟩
    · refine packA hp h3 hA h2 (5 / 4) (by norm_num) (by norm_num) ha hb (B0 hl fun j x y => t j x (by omega))
        (Bm 1 hl.symm fun j x y z => x) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
    · refine packA hp h3 hA h2 (5 / 4) (by norm_num) (by norm_num) ha hb (Bm 1 hl fun j x y z => x)
        (B0 hl.symm t) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
    · have u2 : ∀ i, 1 ≤ i → i < B.length → Ov A B i → 2 ≤ i := fun i _ _ z => by have := uv i k z hk; omega
      have v2 : ∀ i, 1 ≤ i → i < A.length → Ov B A i → 2 ≤ i := fun i _ _ z => by have := uv j i hj z; omega
      by_cases o : Ov A B 2
      · refine packA hp h3 hA h2 (5 / 4) (by norm_num) (by norm_num) ha hb (Bm 2 hl u2)
          (Bm 3 hl.symm fun i _ _ z => by have := uv 2 i o z; omega) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_ <;> norm_num
      · refine packA hp h3 hA h2 (5 / 4) (by norm_num) (by norm_num) ha hb
          (Bm 3 hl fun i x y z => ?_) (Bm 2 hl.symm v2) ?_ ?_ ?_ ?_ hκl ?_ ?_ ?_
        · rcases Nat.eq_or_lt_of_le (u2 i x y z) with rfl | h
          · exact absurd z o
          · exact h
        all_goals norm_num

/-! ### uniform letters -/

theorem unif_coeff {p : α → ℝ} {q : ℝ} (hq : ∀ x, p x = q) {V W : List α} (hl : V.length = W.length) (j : ℕ)
    [Decidable (Ov V W j)] :
    coeff j (ov p V W) = if 1 ≤ j ∧ j < W.length ∧ Ov V W j then q ^ j else 0 := by
  rw [coeff_ov' p hl]
  split_ifs with h
  · rw [wp_const (q := q) _ fun y _ => hq y, List.length_drop]; congr 1; omega
  · rfl

theorem lastN {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α} (hl : A.length = B.length)
    (hne : ov p A A ≠ ov p B B) (h2 : 2 ≤ A.length) (hA : ¬ ∃ x, Cst x A) (hB : ¬ ∃ x, Cst x B)
    {q : ℝ} (hq : ∀ x, p x = q) {s : ℕ} {g : PowerSeries ℝ} (hs : 0 < coeff s (ov p A A - ov p B B))
    (hg : ov p A A - ov p B B = C (coeff s (ov p A A - ov p B B)) * X ^ s * g) (n : ℕ) :
    0 ≤ rs (rescale (3 * kap A.length) (g * (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹)) n := by
  classical
  obtain ⟨y⟩ : Nonempty α := ⟨A[0]⟩
  have q0 : 0 < q := hq y ▸ hp.pos y
  have q3 : q ≤ 1 / 3 := hq y ▸ h3 y
  have a1 : ¬ Ov A A 1 := fun h => hA (cst_of_one (by omega) h)
  have b1 : ¬ Ov B B 1 := fun h => hB (cst_of_one (by omega) h)
  have ge2 : ∀ {V W : List α}, ¬ Ov V W 1 → ∀ j, 1 ≤ j → Ov V W j → 2 ≤ j := fun h j h1 h' => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact absurd h' h
    · exact h1
  -- coefficients of `g`
  have low : ∀ j, -q ^ j ≤ coeff j (ov p A A - ov p B B) := fun j => by
    have := pow_pos q0 j
    rw [map_sub, unif_coeff hq rfl, unif_coeff hq rfl]; split_ifs <;> linarith
  have cs : coeff s (ov p A A - ov p B B) = q ^ s := by
    have := pow_pos q0 s
    rw [map_sub, unif_coeff hq rfl, unif_coeff hq rfl] at hs ⊢; split_ifs at hs ⊢ <;> linarith
  rw [cs] at hg
  have cg : ∀ j, coeff (s + j) (ov p A A - ov p B B) = q ^ s * coeff j g := fun j => by
    rw [hg, mul_assoc, coeff_C_mul, Nat.add_comm, coeff_X_pow_mul]
  have qs := pow_pos q0 s
  have g0 : coeff 0 g = 1 := by
    have := cg 0; rw [Nat.add_zero, cs] at this
    exact mul_left_cancel₀ qs.ne' (by rw [← this, mul_one])
  have gj : ∀ j, -q ^ j ≤ coeff j g := fun j => by
    have := low (s + j); rw [cg, pow_add] at this
    refine le_of_mul_le_mul_left ?_ qs; linarith
  set κ := kap A.length with hκ
  have κ0 : 0 < κ := by rw [hκ, kap]; split_ifs <;> norm_num
  have κ1 : κ < 1 := by rw [hκ, kap]; split_ifs <;> norm_num
  set G := rescale (3 * κ) g with hG
  have G0 : coeff 0 G = 1 := by rw [hG, coeff_rescale, g0]; simp
  have Gj : ∀ j, -κ ^ j ≤ coeff j G := fun j => by
    have x1 : q ^ j ≤ (1 / 3) ^ j := pow_le_pow_left₀ q0.le q3 j
    have x2 : (3 * κ) ^ j * (1 / 3) ^ j = κ ^ j := by rw [← mul_pow]; congr 1; ring
    have x3 : 0 < (3 * κ) ^ j := by positivity
    have x4 := mul_le_mul_of_nonneg_left x1 x3.le
    have x5 := mul_le_mul_of_nonneg_left (gj j) x3.le
    rw [hG, coeff_rescale]; linarith
  set P : PowerSeries ℝ := PowerSeries.mk fun j => if j = 0 then 0 else max (-coeff j G) 0 with hP
  set N : PowerSeries ℝ := PowerSeries.mk fun j => if j = 0 then 0 else max (coeff j G) 0 with hN
  have nP : NN P := fun j => by rw [hP, coeff_mk]; split_ifs <;> simp
  have nN : NN N := fun j => by rw [hN, coeff_mk]; split_ifs <;> simp
  have P0 : constantCoeff P = 0 := by rw [← coeff_zero_eq_constantCoeff_apply, hP, coeff_mk]; simp
  have e : G = 1 - P + N := by
    ext j
    rw [map_add, map_sub, hP, hN, coeff_mk, coeff_mk, coeff_one]
    split_ifs with h
    · rw [h, G0]; ring
    · rcases le_total 0 (coeff j G) with h | h
      · rw [max_eq_right (by linarith), max_eq_left h]; ring
      · rw [max_eq_left (by linarith), max_eq_right h]; ring
  have rP : ∀ n, rs P n ≤ ∑ j ∈ (∅ : Finset ℕ), κ ^ j + κ ^ 1 / (1 - κ) := rs_bound κ0.le κ1 ∅ 1 fun j => by
    rw [hP, coeff_mk]
    split_ifs with h
    · exact Or.inl le_rfl
    · exact Or.inr ⟨max_le (by linarith [Gj j]) (by positivity), Or.inr (by omega)⟩
  rw [map_mul, ← hG, e]
  have ρ0 : 0 ≤ 3 * κ := by positivity
  have na := res_nn hp ρ0 A A; have nb := res_nn hp ρ0 B B
  have nu := res_nn hp ρ0 A B; have nv := res_nn hp ρ0 B A
  have a0 := res_0 p (3 * κ) A A; have b0 := res_0 p (3 * κ) B B; have u0 := res_0 p (3 * κ) A B
  have hc := res_E p (3 * κ) A B
  clear_value κ P N
  rcases Nat.eq_or_lt_of_le h2 with h2 | h2
  · refine absurd ?_ hne
    ext j
    rw [coeff_ov' p rfl, coeff_ov' p rfl, if_neg, if_neg]
    · rintro ⟨x, y, z⟩; have := ge2 b1 j x z; omega
    · rintro ⟨x, y, z⟩; have := ge2 a1 j x z; omega
  rcases Nat.eq_or_lt_of_le h2 with h2 | h2
  · obtain rfl : κ = 37 / 100 := by rw [hκ, ← h2]; norm_num [kap]
    have B2 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → ¬ Ov V W 1 → _ := fun {V W} e e' h =>
      bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {2} fun j x y z => by
        have := ge2 h j x z; rw [mem_singleton]; omega
    have B1 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → _ := fun {V W} e e' =>
      bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {1, 2} fun j x y z => by
        rw [mem_insert, mem_singleton]; omega
    by_cases hu : Ov A B 1
    · have hv : ¬ Ov B A 1 := fun h => hne (alt_eq p hu h hl)
      refine crit na nb nu nv a0 b0 u0 (B2 rfl (by omega) a1) (B2 rfl (by omega) b1) (B1 hl (by omega))
        (B2 hl.symm (by omega) hv) hc ?_ nP nN P0 rP ?_ n <;> norm_num
    · refine crit na nb nu nv a0 b0 u0 (B2 rfl (by omega) a1) (B2 rfl (by omega) b1) (B2 hl (by omega) hu)
        (B1 hl.symm (by omega)) hc ?_ nP nN P0 rP ?_ n <;> norm_num
  · obtain rfl : κ = 343 / 1000 := by
      rw [hκ, kap, if_neg (by omega), if_neg (by omega)]
    have B2 : ∀ {V W : List α}, V.length = W.length → ¬ Ov V W 1 → _ := fun {V W} e h =>
      bd hp h3 (κ := 343 / 1000) (by norm_num) (by norm_num) (V := V) (W := W) e ∅ 2 fun j x y z => Or.inr (ge2 h j x z)
    have B1 : ∀ {V W : List α}, V.length = W.length → _ := fun {V W} e =>
      bd hp h3 (κ := 343 / 1000) (by norm_num) (by norm_num) (V := V) (W := W) e ∅ 1 fun j x y z => Or.inr x
    -- a nonconstant word does not have both shifts two and three
    have S : ∀ {W : List α}, 4 ≤ W.length → (¬ ∃ x, Cst x W) → ∀ n,
        rs (rescale (3 * (343 / 1000)) (ov p W W)) n
          ≤ ∑ j ∈ ({2} : Finset ℕ), (343 / 1000 : ℝ) ^ j + (343 / 1000) ^ 4 / (1 - 343 / 1000) := fun {W} h4 hW n => by
      have w1 : ¬ Ov W W 1 := fun h => hW (cst_of_one (by omega) h)
      by_cases w2 : Ov W W 2
      · refine bd hp h3 (by norm_num) (by norm_num) rfl {2} 4 (fun j x y z => ?_) n
        have := ge2 w1 j x z
        have : j ≠ 3 := by rintro rfl; exact hW (cst_of_two_three h4 w2 z)
        rw [mem_singleton]; omega
      · refine (bd hp h3 (by norm_num) (by norm_num) rfl ∅ 3 (fun j x y z => ?_) n).trans (by norm_num)
        have := ge2 w1 j x z
        have : j ≠ 2 := by rintro rfl; exact w2 z
        right; omega
    by_cases hu : Ov A B 1
    · have hv : ¬ Ov B A 1 := fun h => hne (alt_eq p hu h hl)
      refine crit na nb nu nv a0 b0 u0 (S h2 hA) (S (by omega) hB) (B1 hl) (B2 hl.symm hv) hc ?_ nP nN P0 rP ?_ n
        <;> norm_num
    · refine crit na nb nu nv a0 b0 u0 (S h2 hA) (S (by omega) hB) (B2 hl hu) (B1 hl.symm) hc ?_ nP nN P0 rP ?_ n
        <;> norm_num

/-- uniform letters, `A` constant: `g` has nonnegative coefficients -/
theorem lastA {p : α → ℝ} (hp : IsLaw p) {A B : List α} (hl : A.length = B.length) {x : α} (hA : Cst x A)
    {q : ℝ} (hq : ∀ x, p x = q) {s : ℕ} {g : PowerSeries ℝ} (hs : 0 < coeff s (ov p A A - ov p B B))
    (hg : ov p A A - ov p B B = C (coeff s (ov p A A - ov p B B)) * X ^ s * g) : NN g := fun j => by
  classical
  have q0 : 0 < q := hq x ▸ hp.pos x
  have h : 0 ≤ coeff (s + j) (ov p A A - ov p B B) := by
    have := pow_pos q0 (s + j)
    rw [map_sub, cst_ov p hA, unif_coeff hq rfl, hq, ← hl]
    split_ifs <;> first | linarith | (exfalso; tauto)
  rw [hg, mul_assoc, coeff_C_mul, Nat.add_comm, coeff_X_pow_mul] at h
  exact nonneg_of_mul_nonneg_right h hs

theorem first_ineq {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) (A : List α) (h2 : 2 ≤ A.length) :
    1 < 3 * kap A.length ∧ 1 - 3 * kap A.length + 2 * wordProb p A * (3 * kap A.length) ^ A.length ≤ 0 := by
  have κ0 : 0 < kap A.length := by rw [kap]; split_ifs <;> norm_num
  refine ⟨by rw [kap]; split_ifs <;> norm_num, ?_⟩
  have h : wordProb p A * (3 * kap A.length) ^ A.length ≤ kap A.length ^ A.length := by
    calc _ ≤ (1 / 3) ^ A.length * (3 * kap A.length) ^ A.length :=
          mul_le_mul_of_nonneg_right (wp_le hp h3 A) (by positivity)
      _ = _ := by rw [← mul_pow]; congr 1; ring
  have h' : 1 - 3 * kap A.length + 2 * kap A.length ^ A.length ≤ 0 := by
    rcases Nat.eq_or_lt_of_le h2 with e | e
    · rw [← e]; norm_num [kap]
    rcases Nat.eq_or_lt_of_le e with e' | e'
    · rw [← e']; norm_num [kap]
    · rw [kap, if_neg (by omega), if_neg (by omega)]
      have : (343 / 1000 : ℝ) ^ A.length ≤ (343 / 1000) ^ 4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) e'
      norm_num at this ⊢; linarith
  linarith

end words

end PE

open PE in
theorem partE : PartE := by
  intro α _ _ p hp h3 A B hl hw hne a b u v
  have h2 : 2 ≤ A.length := by
    by_contra h
    refine hne ?_
    classical
    ext j
    rw [coeff_ov' p rfl, coeff_ov' p rfl, if_neg (by omega), if_neg (by omega)]
  obtain ⟨r1, r2⟩ := first_ineq hp h3 A h2
  have main : Main p A B (3 * kap A.length) := by
    by_cases hA : ∃ x, Cst x A
    · obtain ⟨x, hA⟩ := hA
      exact coreA hp h3 hl h2 hA fun ⟨y, hB⟩ => hne (cst_cst hp hl hw hA hB)
    · by_cases hB : ∃ x, Cst x B
      · obtain ⟨x, hB⟩ := hB
        rw [hl]; exact (coreA hp h3 hl.symm (by omega) hB hA).symm
      · exact coreN hp h3 hl hne h2 hA hB
  obtain ⟨pa, pb, pu, pv, ha, hb, hu, hv, t1, t2, c1, c2, c3⟩ := main
  refine ⟨h2, 3 * kap A.length, pa, pb, pu, pv, r1, r2, ?_⟩
  simp only [psum_eq]
  refine ⟨ha, hb, hu, hv, t1, t2, c1, c2, c3, ?_⟩
  intro hun s g hs hg n
  obtain ⟨y⟩ : Nonempty α := ⟨A[0]⟩
  have hq : ∀ x, p x = p y := fun x => hun x y
  by_cases hA : ∃ x, Cst x A
  · obtain ⟨x, hA⟩ := hA
    have ng := lastA hp hl hA hq hs hg
    rw [map_mul]
    refine rs_mul_nn (fun n => ?_) c1 n
    have := r1
    rw [coeff_rescale]; exact mul_nonneg (by positivity) (ng n)
  · by_cases hB : ∃ x, Cst x B
    · -- then `a - b ≤ 0`
      exfalso
      classical
      obtain ⟨x, hB⟩ := hB
      have := pow_pos (hp.pos y) s
      simp only [a, b] at hs
      rw [map_sub, cst_ov p hB, unif_coeff hq rfl, hq x, hl] at hs
      split_ifs at hs <;> first | linarith | tauto
    · exact lastN hp h3 hl hne h2 hA hB hq hs hg n

end Litt
