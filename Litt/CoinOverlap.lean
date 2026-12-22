module

public import Litt.CoinSeries
public import Litt.PartE

@[expose] public section

/-!
# Binary overlaps and factors of z

All comparisons use powers of z = X/2. Cancelling an initial z therefore
preserves the sign of each remaining coefficient.
-/

open PowerSeries

namespace Litt.Coin

noncomputable abbrev o (A B : Word) : Series := ov (unif (Fin 2)) A B

theorem o_nn (A B : Word) : NN (o A B) := ov_nn (unif_law (by simp)) A B

@[simp] theorem o_zero (A B : Word) : constantCoeff (o A B) = 0 := ov_zero _ _ _

theorem coeff_o {V W : Word} (hl : V.length = W.length) (j : ℕ)
    [Decidable (PE.Ov V W j)] :
    coeff j (o V W) =
      if 1 ≤ j ∧ j < W.length ∧ PE.Ov V W j then (2 : ℝ)⁻¹ ^ j else 0 := by
  rw [coeff_ov_z]
  simp only [PE.ov_iff hl]

theorem coeff_z_succ (f : Series) (n : ℕ) :
    coeff (n + 1) (z * f) = (2 : ℝ)⁻¹ * coeff n f := by
  rw [z, mul_assoc, coeff_C_mul, coeff_succ_X_mul]

theorem strip_nn {F : Series} (hn : NN (z * F)) : NN F := fun n => by
  have t := hn (n + 1)
  rw [coeff_z_succ] at t
  exact nonneg_of_mul_nonneg_right t (by norm_num)

theorem strip {F : Series} (e : constantCoeff F = 0) : ∃ T : Series, F = z * T := by
  obtain ⟨t, et⟩ := dvd_of_const e
  exact ⟨2 * t, by rw [et, ← mul_assoc, mul_comm z, two_z]⟩

theorem coeff_zpow_mul (F : Series) (k n : ℕ) :
    coeff (n + k) (z ^ k * F) = (2 : ℝ)⁻¹ ^ k * coeff n F := by
  rw [z, mul_pow, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul]

theorem coeff_zpow_before (F : Series) {k n : ℕ} (hn : n < k) :
    coeff n (z ^ k * F) = 0 := by
  rw [z, mul_pow, ← map_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega)]
  simp

theorem cover_nn {F : Series} (hf : NN F) : Cover F := hf.mul h_pos.nn

theorem Cover.add {A B : Series} (ha : Cover A) (hb : Cover B) : Cover (A + B) := by
  unfold Cover
  rw [add_mul]; exact NN.add ha hb

theorem Cover.mul_nn {A B : Series} (ha : Cover A) (hb : NN B) : Cover (A * B) := by
  unfold Cover
  rw [mul_right_comm]; exact NN.mul ha hb

theorem cover_pow {i j : ℕ} (hij : i ≤ j) : Cover (z ^ i - z ^ j) := by
  induction j, hij using Nat.le_induction with
  | base => rw [sub_self]; exact cover_nn nn_zero
  | succ j _ ih =>
    rw [show z ^ i - z ^ (j + 1) = z ^ i - z ^ j + s * z ^ j by rw [s, pow_succ]; ring]
    exact ih.add (cover (A := 0) (B := z ^ j) (by ring) nn_zero (nn_pow z_nn j))

theorem cover_z_sub {F : Series} (hF : Cover (z * F)) : Cover F := by
  unfold Cover at hF
  rw [mul_assoc] at hF
  exact strip_nn hF

theorem pos_of_cover {F : Series} (h0 : constantCoeff F = 1) (hc : Cover (s - F)) :
    Pos F⁻¹ := by
  have hn : NN (1 - F * h) := by
    unfold Cover at hc
    rwa [sub_mul, sh] at hc
  have e : constantCoeff (1 - F * h) = 0 := by simp [h0]
  have hi := inv_right (show constantCoeff (1 - (1 - F * h)) = 1 by simp [h0])
  rw [sub_sub_cancel] at hi
  have hk := hn.geom e
  rw [sub_sub_cancel] at hk
  have t := Pos.mul_nn hk (by simp [h0]) h_pos
  rwa [mul_comm, ← eq_quot h0 (by rw [← mul_assoc, hi] : F * (h * (F * h)⁻¹) = 1),
    one_mul] at t

theorem take_term {A B : Word} (hl : A.length = B.length) {j : ℕ}
    (hj : 1 ≤ j) (hj' : j < B.length) (ho : PE.Ov A B j) : NN (o A B - z ^ j) := by
  classical
  intro i
  rw [map_sub, coeff_z_pow]
  by_cases e : i = j
  · subst i
    rw [coeff_o hl, ite_eq_left ⟨hj, hj', ho⟩, ite_eq_left rfl, sub_self]
  · rw [ite_eq_right e, sub_zero]; exact o_nn A B i

theorem const_to_replicate {A : Word} {x : Fin 2} :
    PE.Cst x A ↔ A = List.replicate A.length x := by
  constructor
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < A.length
    · rw [h i hi, List.getElem?_replicate, ite_eq_left hi]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_replicate, ite_eq_right hi]
  · intro h i hi
    have e := congrArg (fun w => w[i]?) h
    simpa [List.getElem?_replicate, hi] using e

end Litt.Coin
