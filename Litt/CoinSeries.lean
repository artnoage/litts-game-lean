module

public import Litt.CoinAssembly
public import Litt.PartC

@[expose] public section

/-!
# Series used in the binary cases

Write z for X/2. For the short words we compare with h = 1/(1-z).
If F h has nonnegative coefficients and (1-z)/D is strictly positive,
then F/D has nonnegative coefficients, strictly positive if F(0) = 1.
-/

open PowerSeries

namespace Litt.Coin

noncomputable def z : Series := C (2 : ℝ)⁻¹ * X
noncomputable def s : Series := 1 - z
noncomputable def h : Series := s⁻¹

@[simp] theorem z_zero : constantCoeff z = 0 := by simp [z]
@[simp] theorem s_one : constantCoeff s = 1 := by simp [s]
@[simp] theorem h_one : constantCoeff h = 1 := by simp [h]

theorem z_ne : z ≠ 0 := by
  intro e
  have t := congrArg (coeff 1) e
  norm_num [z, coeff_C_mul] at t

theorem two_z : 2 * z = X := by
  have e : (2 : Series) = C 2 := by
    rw [← one_add_one_eq_two, ← one_add_one_eq_two, map_add, map_one]
  rw [z, e, ← mul_assoc, ← map_mul]
  norm_num

theorem l_eq : Lser = 1 - 2 * z := by rw [two_z, Lser]

theorem coeff_z_pow (i j : ℕ) :
    coeff i (z ^ j) = if i = j then (2 : ℝ)⁻¹ ^ j else 0 := by
  rw [z, mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow]
  split <;> simp

theorem sser_z (A : Word) : Sser (unif (Fin 2)) A = z ^ A.length := by
  rw [Sser, wordProb_unif, z, mul_pow, ← map_pow]
  simp

theorem coeff_ov_z (V W : Word) (j : ℕ) :
    coeff j (ov (unif (Fin 2)) V W) =
      if 1 ≤ j ∧ j < W.length ∧ V.drop j = W.take (W.length - j)
      then (2 : ℝ)⁻¹ ^ j else 0 := by
  rw [ov, coeff_mk]
  split_ifs with hj
  · rw [wordProb_unif, List.length_drop, Nat.sub_sub_self hj.2.1.le]
    simp
  · rfl

theorem inv_right {D : Series} (e : constantCoeff D = 1) : D * D⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (by simp [e])

theorem eq_quot {D F T : Series} (e : constantCoeff D = 1) (ht : D * T = F) :
    F * D⁻¹ = T := by rw [← ht, mul_comm D T, mul_assoc, inv_right e, mul_one]

theorem sh : s * h = 1 := inv_right s_one

theorem h_pos : Pos h := by
  have e : h = 1 + z * h := by
    have := sh
    unfold s at this
    linear_combination this
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [e, map_add, coeff_one, ite_eq_right (by omega), zero_add, z, mul_assoc,
      coeff_C_mul, coeff_succ_X_mul]
    exact mul_pos (by norm_num) ih

theorem z_nn : NN z := by
  rw [z]
  exact (NN.C (by norm_num)).mul (by simpa using NN.Xpow 1)

theorem nn_pow {f : Series} (hf : NN f) (n : ℕ) : NN (f ^ n) := by
  induction n with
  | zero => simpa using NN.one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

theorem nn_nat (n : ℕ) : NN (n : Series) := by
  simpa using NN.C (Nat.cast_nonneg (α := ℝ) n)

theorem nn_zero : NN 0 := by simp [NN]

/-- Comparison with the geometric series h. -/
def Cover (F : Series) : Prop := NN (F * h)

theorem cover {F A B : Series} (e : F = A + s * B) (ha : NN A) (hb : NN B) : Cover F := by
  unfold Cover
  rw [e, add_mul, mul_comm s B, mul_assoc B, sh, mul_one]
  exact (ha.mul h_pos.nn).add hb

theorem Cover.nn {F D : Series} (hf : Cover F) (hd : NN (s * D⁻¹)) :
    NN (F * D⁻¹) := by
  have t := NN.mul hf hd
  rwa [mul_assoc, ← mul_assoc h, mul_comm h s, sh, one_mul] at t

theorem Cover.pos {F D : Series} (hf : Cover F) (ef : constantCoeff F = 1)
    (hd : Pos (s * D⁻¹)) : Pos (F * D⁻¹) := by
  have t := Pos.mul_nn hf (by simp [ef]) hd
  rwa [mul_assoc, ← mul_assoc h, mul_comm h s, sh, one_mul] at t

/-- If (1-z)²-D is covered then (1-z)/D is strictly positive. -/
theorem step_pos {D : Series} (e : constantCoeff D = 1) (hD : Cover (s ^ 2 - D)) :
    Pos (s * D⁻¹) := by
  let B := (s ^ 2 - D) * h * h
  have b : NN B := NN.mul hD h_pos.nn
  have b0 : constantCoeff B = 0 := by simp [B, e]
  have k := inv_right (show constantCoeff (1 - B) = 1 by simp [b0])
  have t : D * h = s * (1 - B) := by
    dsimp [B]
    linear_combination (s ^ 2 * h - D * h + s) * sh
  rw [eq_quot e (show D * ((1 - B)⁻¹ * h) = s by
    rw [mul_comm _ h, ← mul_assoc, t, mul_assoc, k, mul_one])]
  exact Pos.mul_nn (b.geom b0) (by simp [b0]) h_pos

theorem single_nn {A : Series} (ha : NN A) (ha0 : constantCoeff A = 0) :
    NN (s * (s - A)⁻¹) := by
  have e : constantCoeff (s - A) = 1 := by simp [ha0]
  have t : (s - A) = s * (1 - A * h) := by linear_combination A * sh
  have b0 : constantCoeff (A * h) = 0 := by simp [ha0]
  have k := inv_right (show constantCoeff (1 - A * h) = 1 by simp [b0])
  rw [eq_quot e (show (s - A) * (1 - A * h)⁻¹ = s by rw [t, mul_assoc, k, mul_one])]
  exact (ha.mul h_pos.nn).geom b0

end Litt.Coin
