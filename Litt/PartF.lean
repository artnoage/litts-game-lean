module

public import Litt.PartE
public import Litt.Assembly
public import Litt.Dominance

@[expose] public section

/-!
# Part F: the overlap estimates for the dominance condition

The radius is `ρ = min (1 + 3π) (3κ)` with `π` the word probability and `κ` as in part E. At `1 + 3π`
the polynomial `1 - z + 2π z^ℓ` is nonpositive for `ℓ ≥ 3`, and `(1 + 3π) ^ (ℓ - 2) ≤ 10/9`. Since
`ρ ≤ 3κ`, the bounds of part E for the overlap series remain valid at `ρ`. The criterion `PE.crit`
is then used with room `10/9 · ϑ`, `ϑ = 1/2` (no constant word) or `ϑ = 1/6` (`A` constant).
-/
open PowerSeries Finset
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Litt

/-- PART F. Overlap estimates under the dominance hypothesis, in the form needed by part D. -/
def PartF : Prop :=
  ∀ (α : Type) [Fintype α] [DecidableEq α] (p : α → ℝ), IsLaw p → (∀ x, p x ≤ 1 / 3) →
    ∀ A B : List α, A.length = B.length → wordProb p A = wordProb p B →
      ∀ s, 1 ≤ s → s < A.length → (∀ j, 1 ≤ j → j < s → selfOverlap p A j = selfOverlap p B j) →
        selfOverlap p B s < selfOverlap p A s →
        (6 * deficit p A B s ≤ selfOverlap p A s - selfOverlap p B s ∨
          (2 * deficit p A B s ≤ selfOverlap p A s - selfOverlap p B s ∧
            (∀ x, A ≠ List.replicate A.length x) ∧ ∀ x, B ≠ List.replicate B.length x)) →
        ∃ ρ pa pb pu pv : ℝ, 1 < ρ ∧ 1 - ρ + 2 * wordProb p A * ρ ^ A.length ≤ 0 ∧
          (∀ n, psum ρ (ov p A A) n ≤ pa) ∧ (∀ n, psum ρ (ov p B B) n ≤ pb) ∧
          (∀ n, psum ρ (ov p A B) n ≤ pu) ∧ (∀ n, psum ρ (ov p B A) n ≤ pv) ∧
          pu + pv + 2 * pa * pb ≤ 1 ∧ pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1 ∧
          ∀ g : PowerSeries ℝ,
            ov p A A - ov p B B = C (selfOverlap p A s - selfOverlap p B s) * X ^ s * g →
            ∀ n, 0 ≤ psum ρ (g * (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹) n

namespace PF
open PE

/-! ### the radius -/

/-- `(1 + x) ^ m ≤ 1 / (1 - m x)` -/
theorem binv (x : ℝ) (hx : 0 ≤ x) : ∀ m : ℕ, (m : ℝ) * x ≤ 1 → (1 + x) ^ m * (1 - m * x) ≤ 1 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro h
    push_cast at h ⊢
    have h' : (m : ℝ) * x ≤ 1 := by nlinarith
    have ih := ih h'
    have e : (1 + x) ^ (m + 1) * (1 - (m + 1) * x)
        = (1 + x) ^ m * (1 - m * x) - (1 + x) ^ m * ((m + 1) * x ^ 2) := by ring
    have : 0 ≤ (1 + x) ^ m * ((m + 1) * x ^ 2) := by positivity
    rw [e]; linarith

theorem third (k : ℕ) : ((k : ℝ) + 2) * (1 / 3) ^ (k + 2) ≤ 2 / 9 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have e : ((k : ℝ) + 1 + 2) * (1 / 3) ^ (k + 1 + 2)
        = 1 / 3 * (((k : ℝ) + 2) * (1 / 3) ^ (k + 2)) + 1 / 3 * (1 / 3) ^ (k + 2) := by ring
    have h9 : (1 / 3 : ℝ) ^ (k + 2) ≤ 1 / 9 := by
      calc (1 / 3 : ℝ) ^ (k + 2) ≤ (1 / 3) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = 1 / 9 := by norm_num
    rw [e]; linarith

/-- At `1 + 3π` the polynomial `1 - z + 2π z^l` is nonpositive, and `(1 + 3π) ^ (l - 2) ≤ 10/9`. -/
theorem radius {π : ℝ} {l : ℕ} (hl : 3 ≤ l) (π0 : 0 < π) (hπ : π ≤ (1 / 3) ^ l) :
    1 - (1 + 3 * π) + 2 * π * (1 + 3 * π) ^ l ≤ 0 ∧ ∀ j, j + 2 ≤ l → (1 + 3 * π) ^ j ≤ 10 / 9 := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 3 := ⟨l - 3, by omega⟩
  have x0 : 0 ≤ 3 * π := by positivity
  have hx1 : 3 * π ≤ (1 / 3) ^ (k + 2) := by
    have : (1 / 3 : ℝ) ^ (k + 3) = 1 / 3 * (1 / 3) ^ (k + 2) := by ring
    linarith
  have p0 : (0 : ℝ) < (1 / 3) ^ (k + 2) := by positivity
  have h9 : (1 / 3 : ℝ) ^ (k + 2) ≤ 1 / 9 := by
    calc (1 / 3 : ℝ) ^ (k + 2) ≤ (1 / 3) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 9 := by norm_num
  have t := third k
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  constructor
  · have h1 : ((k + 3 : ℕ) : ℝ) * (3 * π) ≤ 1 / 3 := by
      push_cast
      have := mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ (k : ℝ) + 3)
      nlinarith
    have b := binv (3 * π) x0 (k + 3) (by linarith)
    have hp : 0 ≤ (1 + 3 * π) ^ (k + 3) := by positivity
    have h2 : (1 + 3 * π) ^ (k + 3) * (2 / 3) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) hp) b
    have h3 : (1 + 3 * π) ^ (k + 3) ≤ 3 / 2 := by linarith
    have := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 * π)
    linarith
  · intro j hj
    have hmono : (1 + 3 * π) ^ j ≤ (1 + 3 * π) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    refine hmono.trans ?_
    rcases k with _ | k
    · norm_num at hx1 ⊢; linarith
    · have e : (1 / 3 : ℝ) ^ (k + 1 + 2) = 1 / 3 * (1 / 3) ^ (k + 2) := by ring
      rw [e] at hx1
      have t' := third k
      have k0' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : ((k + 1 + 1 : ℕ) : ℝ) * (3 * π) ≤ 2 / 27 := by
        push_cast
        have := mul_le_mul_of_nonneg_left hx1 (by linarith : (0 : ℝ) ≤ (k : ℝ) + 1 + 1)
        nlinarith
      have b := binv (3 * π) x0 (k + 1 + 1) (by linarith)
      have hp : 0 ≤ (1 + 3 * π) ^ (k + 1 + 1) := by positivity
      have h2 : (1 + 3 * π) ^ (k + 1 + 1) * (25 / 27) ≤ 1 :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith) hp) b
      linarith

/-! ### a smaller radius keeps the bounds -/

theorem rs_rescale_mono {f : PowerSeries ℝ} (hf : NN f) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') (n : ℕ) :
    rs (rescale ρ f) n ≤ rs (rescale ρ' f) n := by
  unfold rs
  refine sum_le_sum fun j _ => ?_
  rw [coeff_rescale, coeff_rescale]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h j) (hf j)

section words
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Bounds at `ρ` that pass the two tests of part D, and the criterion with room `gb`. -/
def Dom (p : α → ℝ) (A B : List α) (ρ gb : ℝ) : Prop :=
  ∃ pa pb pu pv : ℝ,
    (∀ n, rs (rescale ρ (ov p A A)) n ≤ pa) ∧ (∀ n, rs (rescale ρ (ov p B B)) n ≤ pb) ∧
    (∀ n, rs (rescale ρ (ov p A B)) n ≤ pu) ∧ (∀ n, rs (rescale ρ (ov p B A)) n ≤ pv) ∧
    pu + pv + 2 * pa * pb ≤ 1 ∧ pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1 ∧
    ∀ P N : PowerSeries ℝ, NN P → NN N → constantCoeff P = 0 → (∀ n, rs P n ≤ gb) →
      ∀ n, 0 ≤ rs ((1 - P + N) * rescale ρ (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹) n

/-- Bounds at a larger radius `ρ'` with `T + gb ≤ 1` give `Dom` at `ρ`. -/
theorem pack {p : α → ℝ} (hp : IsLaw p) {A B : List α} {ρ ρ' pa pb pu pv gb : ℝ} (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ ρ')
    (ha : ∀ n, rs (rescale ρ' (ov p A A)) n ≤ pa) (hb : ∀ n, rs (rescale ρ' (ov p B B)) n ≤ pb)
    (hu : ∀ n, rs (rescale ρ' (ov p A B)) n ≤ pu) (hv : ∀ n, rs (rescale ρ' (ov p B A)) n ≤ pv)
    (h1 : pu + pv + 2 * pa * pb ≤ 1) (h2 : pa + pb + 2 * pa * pb + 2 * pu * pv / (pu + pv) ≤ 1)
    (huv : pu * pv < 1) (hT : pa + pb + pa * pb + pu * pv + gb ≤ 1) : Dom p A B ρ gb := by
  have ha' := fun n => (rs_rescale_mono (ovnn hp A A) ρ0 hρ n).trans (ha n)
  have hb' := fun n => (rs_rescale_mono (ovnn hp B B) ρ0 hρ n).trans (hb n)
  have hu' := fun n => (rs_rescale_mono (ovnn hp A B) ρ0 hρ n).trans (hu n)
  have hv' := fun n => (rs_rescale_mono (ovnn hp B A) ρ0 hρ n).trans (hv n)
  refine ⟨pa, pb, pu, pv, ha', hb', hu', hv', h1, h2, fun P N nP nN P0 hP n => ?_⟩
  exact crit (res_nn hp ρ0 A A) (res_nn hp ρ0 B B) (res_nn hp ρ0 A B) (res_nn hp ρ0 B A) (res_0 p ρ A A)
    (res_0 p ρ B B) (res_0 p ρ A B) ha' hb' hu' hv' (res_E p ρ A B) huv nP nN P0 hP hT n

/-- no constant word, length at least three: room `10/9 · 1/2` -/
theorem domN {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α} (hl : A.length = B.length)
    (hne : ov p A A ≠ ov p B B) (h3l : 3 ≤ A.length) (hA : ¬ ∃ x, Cst x A) (hB : ¬ ∃ x, Cst x B)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 * kap A.length) : Dom p A B ρ (5 / 9) := by
  have a1 : ¬ Ov A A 1 := fun h => hA (cst_of_one (by omega) h)
  have b1 : ¬ Ov B B 1 := fun h => hB (cst_of_one (by omega) h)
  have ge2 : ∀ {V W : List α}, ¬ Ov V W 1 → ∀ j, 1 ≤ j → Ov V W j → 2 ≤ j := fun h j h1 h' => by
    rcases Nat.eq_or_lt_of_le h1 with rfl | h1
    · exact absurd h' h
    · exact h1
  rcases Nat.eq_or_lt_of_le h3l with h2 | h2
  · have hk : kap A.length = 37 / 100 := by rw [← h2]; norm_num [kap]
    rw [hk] at hρ
    have B2 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → ¬ Ov V W 1 → _ := fun {V W} e e' h =>
      bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {2} fun j x y z => by
        have := ge2 h j x z; rw [mem_singleton]; omega
    have B1 : ∀ {V W : List α}, V.length = W.length → W.length = 3 → _ := fun {V W} e e' =>
      bd' hp h3 (κ := 37 / 100) (by norm_num) (V := V) (W := W) e {1, 2} fun j x y z => by
        rw [mem_insert, mem_singleton]; omega
    by_cases hu : Ov A B 1
    · have hv : ¬ Ov B A 1 := fun h => hne (alt_eq p hu h hl)
      refine pack hp ρ0 hρ (B2 rfl (by omega) a1) (B2 rfl (by omega) b1) (B1 hl (by omega))
        (B2 hl.symm (by omega) hv) ?_ ?_ ?_ ?_ <;> norm_num
    · refine pack hp ρ0 hρ (B2 rfl (by omega) a1) (B2 rfl (by omega) b1) (B2 hl (by omega) hu)
        (B1 hl.symm (by omega)) ?_ ?_ ?_ ?_ <;> norm_num
  · have hk : kap A.length = 343 / 1000 := by
      rw [kap, if_neg (by omega), if_neg (by omega)]
    rw [hk] at hρ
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
      refine pack hp ρ0 hρ (S h2 hA) (S (by omega) hB) (B1 hl) (B2 hl.symm hv) ?_ ?_ ?_ ?_ <;> norm_num
    · refine pack hp ρ0 hρ (S h2 hA) (S (by omega) hB) (B2 hl hu) (B1 hl.symm) ?_ ?_ ?_ ?_ <;> norm_num

/-- `A` constant, length at least three: room `10/9 · 1/6` -/
theorem domA {p : α → ℝ} (hp : IsLaw p) (h3 : ∀ x, p x ≤ 1 / 3) {A B : List α} (hl : A.length = B.length)
    (h3l : 3 ≤ A.length) {x : α} (hA : Cst x A) (hB : ¬ ∃ x, Cst x B)
    {ρ : ℝ} (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ 3 * kap A.length) : Dom p A B ρ (5 / 27) := by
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
  rcases Nat.eq_or_lt_of_le h3l with e3 | e3
  · have hk : kap A.length = 37 / 100 := by rw [← e3]; norm_num [kap]
    rw [hk] at hρ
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
    rw [← e3] at tri uv
    rcases tri with t | t | ⟨⟨j, j1, j2, hj⟩, k, k1, k2, hk⟩
    · refine pack hp ρ0 hρ (B1 rfl (by omega)) hb (B0 hl (by omega) t)
        (B1 hl.symm (by omega)) ?_ ?_ ?_ ?_ <;> norm_num
    · refine pack hp ρ0 hρ (B1 rfl (by omega)) hb (B1 hl (by omega))
        (B0 hl.symm (by omega) t) ?_ ?_ ?_ ?_ <;> norm_num
    · refine pack hp ρ0 hρ (B1 rfl (by omega)) hb
        (B2 hl (by omega) fun i _ _ z => by have := uv i k z hk; omega)
        (B2 hl.symm (by omega) fun i _ _ z => by have := uv j i hj z; omega) ?_ ?_ ?_ ?_ <;> norm_num
  · have hk : kap A.length = 343 / 1000 := by
      rw [kap, if_neg (by omega), if_neg (by omega)]
    rw [hk] at hρ
    have Bm : ∀ {V W : List α} (m : ℕ), V.length = W.length → (∀ j, 1 ≤ j → j < W.length → Ov V W j → m ≤ j) → _ :=
      fun {V W} m e h => bd hp h3 (κ := 343 / 1000) (by norm_num) (by norm_num) (V := V) (W := W) e ∅ m
        fun j x y z => Or.inr (h j x y z)
    have B0 : ∀ {V W : List α}, V.length = W.length → (∀ j, 1 ≤ j → j < W.length → ¬ Ov V W j) → _ :=
      fun {V W} e h => bd' hp h3 (κ := 343 / 1000) (by norm_num) (V := V) (W := W) e ∅ fun j x y z =>
        absurd z (h j x y)
    have ha := Bm (V := A) (W := A) 1 rfl fun j x y z => x
    have hb := Bm (V := B) (W := B) 2 rfl fun j x y z => b2 j x z
    rcases tri with t | t | ⟨⟨j, j1, j2, hj⟩, k, k1, k2, hk⟩
    · refine pack hp ρ0 hρ ha hb (B0 hl fun j x y => t j x (by omega))
        (Bm 1 hl.symm fun j x y z => x) ?_ ?_ ?_ ?_ <;> norm_num
    · refine pack hp ρ0 hρ ha hb (Bm 1 hl fun j x y z => x)
        (B0 hl.symm t) ?_ ?_ ?_ ?_ <;> norm_num
    · have u2 : ∀ i, 1 ≤ i → i < B.length → Ov A B i → 2 ≤ i := fun i _ _ z => by have := uv i k z hk; omega
      have v2 : ∀ i, 1 ≤ i → i < A.length → Ov B A i → 2 ≤ i := fun i _ _ z => by have := uv j i hj z; omega
      by_cases o : Ov A B 2
      · refine pack hp ρ0 hρ ha hb (Bm 2 hl u2)
          (Bm 3 hl.symm fun i _ _ z => by have := uv 2 i o z; omega) ?_ ?_ ?_ ?_ <;> norm_num
      · refine pack hp ρ0 hρ ha hb
          (Bm 3 hl fun i x y z => ?_) (Bm 2 hl.symm v2) ?_ ?_ ?_ ?_
        · rcases Nat.eq_or_lt_of_le (u2 i x y z) with rfl | h
          · exact absurd z o
          · exact h
        all_goals norm_num

theorem cst_eq {W : List α} {x : α} (h : Cst x W) : W = List.replicate W.length x := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < W.length
  · rw [h i hi, List.getElem?_replicate, if_pos hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

/-- From the criterion to the partial sums of `g / E`: the positive part of `1 - g` at `ρ` is at most
`10/9 · deficit / c`. -/
theorem fin {p : α → ℝ} {A B : List α} (hl : A.length = B.length) {s : ℕ} (hs1 : 1 ≤ s) {c ρ θ : ℝ}
    (c0 : 0 < c) (ρ0 : 0 ≤ ρ) (ρpow : ∀ j, j + 2 ≤ A.length → ρ ^ j ≤ 10 / 9)
    (hθ : deficit p A B s ≤ θ * c)
    (hcrit : ∀ P N : PowerSeries ℝ, NN P → NN N → constantCoeff P = 0 → (∀ n, rs P n ≤ 10 / 9 * θ) →
      ∀ n, 0 ≤ rs ((1 - P + N) * rescale ρ (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹) n)
    {g : PowerSeries ℝ} (g0 : coeff 0 g = 1)
    (cg : ∀ j, c * coeff j g = coeff (s + j) (ov p A A - ov p B B)) (n : ℕ) :
    0 ≤ rs (rescale ρ (g * (Eser (ov p A A) (ov p B B) (ov p A B) (ov p B A))⁻¹)) n := by
  have cab : ∀ k, coeff k (ov p A A - ov p B B)
      = if 1 ≤ k ∧ k < A.length then selfOverlap p A k - selfOverlap p B k else 0 := by
    intro k; rw [map_sub, coeff_ov, coeff_ov, ← hl]; split_ifs <;> simp
  set G := rescale ρ g with hG
  have G0 : coeff 0 G = 1 := by rw [hG, coeff_rescale, g0]; simp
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
  have dn : ∀ k, 0 ≤ max 0 (selfOverlap p B k - selfOverlap p A k) := fun k => le_max_left _ _
  have Pj : ∀ j, coeff j P ≤ (fun k => if s < k ∧ k < A.length then
      10 / 9 / c * max 0 (selfOverlap p B k - selfOverlap p A k) else 0) (s + j) := by
    intro j
    show coeff j P ≤ if s < s + j ∧ s + j < A.length then
      10 / 9 / c * max 0 (selfOverlap p B (s + j) - selfOverlap p A (s + j)) else 0
    rw [hP, coeff_mk]
    by_cases hj : j = 0
    · rw [if_pos hj, if_neg (by omega)]
    · rw [if_neg hj]
      have h1 := cg j
      rw [cab] at h1
      by_cases hk : s + j < A.length
      · rw [if_pos ⟨by omega, hk⟩] at h1
        rw [if_pos ⟨by omega, hk⟩]
        have hρj : ρ ^ j ≤ 10 / 9 := ρpow j (by omega)
        have hρ0 : 0 ≤ ρ ^ j := pow_nonneg ρ0 j
        have hd : selfOverlap p B (s + j) - selfOverlap p A (s + j)
            ≤ max 0 (selfOverlap p B (s + j) - selfOverlap p A (s + j)) := le_max_right _ _
        have hnn : 0 ≤ 10 / 9 / c * max 0 (selfOverlap p B (s + j) - selfOverlap p A (s + j)) :=
          mul_nonneg (div_nonneg (by norm_num) c0.le) (dn _)
        refine max_le ?_ hnn
        rw [hG, coeff_rescale]
        have e1 : -(ρ ^ j * coeff j g) = ρ ^ j * (selfOverlap p B (s + j) - selfOverlap p A (s + j)) / c := by
          rw [eq_div_iff c0.ne']; linear_combination (-ρ ^ j) * h1
        have e2 : 10 / 9 / c * max 0 (selfOverlap p B (s + j) - selfOverlap p A (s + j))
            = 10 / 9 * max 0 (selfOverlap p B (s + j) - selfOverlap p A (s + j)) / c := by ring
        rw [e1, e2]
        refine div_le_div_of_nonneg_right ?_ c0.le
        calc ρ ^ j * (selfOverlap p B (s + j) - selfOverlap p A (s + j))
            ≤ ρ ^ j * max 0 (selfOverlap p B (s + j) - selfOverlap p A (s + j)) :=
              mul_le_mul_of_nonneg_left hd hρ0
          _ ≤ 10 / 9 * max 0 (selfOverlap p B (s + j) - selfOverlap p A (s + j)) :=
              mul_le_mul_of_nonneg_right hρj (dn _)
      · rw [if_neg (fun h => hk h.2)] at h1
        rw [if_neg (fun h => hk h.2)]
        have hg0 : coeff j g = 0 := (mul_eq_zero.1 h1).resolve_left c0.ne'
        rw [hG, coeff_rescale, hg0]; simp
  have rP : ∀ n, rs P n ≤ 10 / 9 * θ := by
    intro n
    calc rs P n ≤ ∑ j ∈ range (n + 1), (fun k => if s < k ∧ k < A.length then
            10 / 9 / c * max 0 (selfOverlap p B k - selfOverlap p A k) else 0) (s + j) :=
          sum_le_sum fun j _ => Pj j
      _ = ∑ k ∈ Ico s (s + (n + 1)), (fun k => if s < k ∧ k < A.length then
            10 / 9 / c * max 0 (selfOverlap p B k - selfOverlap p A k) else 0) k := by
          rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
      _ ≤ ∑ k ∈ Ioo s A.length, 10 / 9 / c * max 0 (selfOverlap p B k - selfOverlap p A k) := by
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_)
            fun k _ _ => mul_nonneg (div_nonneg (by norm_num) c0.le) (dn k)
          rw [mem_filter] at hk
          exact mem_Ioo.2 hk.2
      _ = 10 / 9 / c * deficit p A B s := by rw [deficit, mul_sum]
      _ ≤ 10 / 9 * θ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ c0]
          nlinarith
  rw [map_mul, ← hG, e]
  exact hcrit P N nP nN P0 rP n

end words
end PF

open PF PE in
theorem partF : PartF := by
  classical
  intro α _ _ p hp h3 A B hl hw s hs1 hs heq hlt hyp
  have hne : ov p A A ≠ ov p B B := fun h => hlt.ne' ((self_ne hl).2 h s hs1 hs)
  have c0 : 0 < selfOverlap p A s - selfOverlap p B s := sub_pos.2 hlt
  have d0 : 0 ≤ deficit p A B s := sum_nonneg fun _ _ => le_max_left _ _
  have cab : ∀ k, coeff k (ov p A A - ov p B B)
      = if 1 ≤ k ∧ k < A.length then selfOverlap p A k - selfOverlap p B k else 0 := by
    intro k; rw [map_sub, coeff_ov, coeff_ov, ← hl]; split_ifs <;> simp
  -- coefficients of `g`
  have key : ∀ g : PowerSeries ℝ,
      ov p A A - ov p B B = C (selfOverlap p A s - selfOverlap p B s) * X ^ s * g →
      coeff 0 g = 1 ∧ ∀ j, (selfOverlap p A s - selfOverlap p B s) * coeff j g
        = coeff (s + j) (ov p A A - ov p B B) := by
    intro g hg
    have cg : ∀ j, (selfOverlap p A s - selfOverlap p B s) * coeff j g
        = coeff (s + j) (ov p A A - ov p B B) := fun j => by
      conv_rhs => rw [hg, mul_assoc, coeff_C_mul, Nat.add_comm, coeff_X_pow_mul]
    refine ⟨?_, cg⟩
    have := cg 0
    rw [Nat.add_zero, cab, if_pos ⟨hs1, hs⟩] at this
    exact mul_left_cancel₀ c0.ne' (by rw [this, mul_one])
  have h2 : 2 ≤ A.length := by omega
  by_cases h3l : A.length < 3
  · -- length two: `g = 1`, and part E suffices
    obtain ⟨-, ρ, pa, pb, pu, pv, hρ, hρ2, ha, hb, hu, hv, t1, t2, e1, -, -, -⟩ := partE α p hp h3 A B hl hw hne
    refine ⟨ρ, pa, pb, pu, pv, hρ, hρ2, ha, hb, hu, hv, t1, t2, fun g hg n => ?_⟩
    obtain ⟨g0, cg⟩ := key g hg
    have ng : NN g := fun m => by
      have h1 := cg m
      rw [cab] at h1
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [g0]; norm_num
      · rw [if_neg (by omega)] at h1
        rw [(mul_eq_zero.1 h1).resolve_left c0.ne']
    simp only [psum_eq] at e1 ⊢
    rw [map_mul]
    refine rs_mul_nn (fun m => ?_) e1 n
    rw [coeff_rescale]; exact mul_nonneg (pow_nonneg (by linarith) m) (ng m)
  · have h3l : 3 ≤ A.length := by omega
    obtain ⟨r1, r2⟩ := first_ineq hp h3 A h2
    have π0 := wp_pos hp A
    obtain ⟨q1, q2⟩ := radius h3l π0 (wp_le hp h3 A)
    have ρ1 : 1 < min (1 + 3 * wordProb p A) (3 * kap A.length) := lt_min (by linarith) r1
    have ρ0 : 0 ≤ min (1 + 3 * wordProb p A) (3 * kap A.length) := by linarith
    have ρk : min (1 + 3 * wordProb p A) (3 * kap A.length) ≤ 3 * kap A.length := min_le_right _ _
    have ρπ : min (1 + 3 * wordProb p A) (3 * kap A.length) ≤ 1 + 3 * wordProb p A := min_le_left _ _
    have ρD : 1 - min (1 + 3 * wordProb p A) (3 * kap A.length)
        + 2 * wordProb p A * min (1 + 3 * wordProb p A) (3 * kap A.length) ^ A.length ≤ 0 := by
      rcases min_choice (1 + 3 * wordProb p A) (3 * kap A.length) with h | h
      · rw [h]; exact q1
      · rw [h]; exact r2
    have ρpow : ∀ j, j + 2 ≤ A.length → min (1 + 3 * wordProb p A) (3 * kap A.length) ^ j ≤ 10 / 9 :=
      fun j hj => (pow_le_pow_left₀ ρ0 ρπ j).trans (q2 j hj)
    generalize min (1 + 3 * wordProb p A) (3 * kap A.length) = ρ at ρ1 ρ0 ρk ρD ρpow
    -- the bounds
    have main : ∃ θ : ℝ, deficit p A B s ≤ θ * (selfOverlap p A s - selfOverlap p B s) ∧
        Dom p A B ρ (10 / 9 * θ) := by
      by_cases hA : ∃ x, Cst x A
      · obtain ⟨x, hA⟩ := hA
        have hB : ¬ ∃ y, Cst y B := fun ⟨y, hB⟩ => hne (cst_cst hp hl hw hA hB)
        refine ⟨1 / 6, ?_, ?_⟩
        · rcases hyp with h | ⟨-, h, -⟩
          · linarith
          · exact absurd (cst_eq hA) (h x)
        · have := domA hp h3 hl h3l hA hB ρ0 ρk
          norm_num; exact this
      · by_cases hB : ∃ y, Cst y B
        · exfalso
          obtain ⟨y, hB⟩ := hB
          have a1 : ¬ Ov A A 1 := fun h => hA (cst_of_one (by omega) h)
          have ea : selfOverlap p A 1 = 0 := by
            have := coeff_ov p A 1
            rw [if_pos ⟨le_rfl, by omega⟩] at this
            rw [← this, coeff_ov' p rfl, if_neg (fun h => a1 h.2.2)]
          have eb : selfOverlap p B 1 = p y := by
            have := coeff_ov p B 1
            rw [if_pos ⟨le_rfl, by omega⟩] at this
            rw [← this, cst_ov p hB, if_pos ⟨le_rfl, by omega⟩, pow_one]
          have py := hp.pos y
          rcases Nat.eq_or_lt_of_le hs1 with h | h
          · rw [← h, ea, eb] at hlt; linarith
          · have := heq 1 le_rfl h; rw [ea, eb] at this; linarith
        · refine ⟨1 / 2, ?_, ?_⟩
          · rcases hyp with h | ⟨h, -, -⟩ <;> linarith
          · have := domN hp h3 hl hne h3l hA hB ρ0 ρk
            norm_num; exact this
    obtain ⟨θ, hθ, pa, pb, pu, pv, ha, hb, hu, hv, t1, t2, hcrit⟩ := main
    refine ⟨ρ, pa, pb, pu, pv, ρ1, ρD, ?_⟩
    simp only [psum_eq]
    refine ⟨ha, hb, hu, hv, t1, t2, fun g hg n => ?_⟩
    obtain ⟨g0, cg⟩ := key g hg
    exact fin hl hs1 c0 ρ0 ρpow hθ hcrit g0 cg n

end Litt
