module

public import Litt.CoinSeries

@[expose] public section

/-!
# Reduction to the twelve overlap patterns of words of length three and four

The finite calculation only classifies the words. Each row still requires a proof
of the series inequalities in every degree.
-/

open PowerSeries

namespace Litt.Coin.Short

abbrev Row := ℕ × List ℕ × List ℕ × List ℕ × List ℕ

def rows : List Row :=
  [(3, [2], [], [1], [2]),
   (3, [2], [], [], [2]),
   (4, [3], [], [1], [3]),
   (4, [3], [], [], [3]),
   (4, [3], [], [2], [2, 3]),
   (4, [3], [], [], [2, 3]),
   (4, [3], [], [2], [3]),
   (4, [2], [], [], [2]),
   (4, [2], [], [], []),
   (4, [2], [], [3], [3]),
   (4, [2], [3], [], [1, 3]),
   (4, [2], [3], [2], [3])]

def shifts (V W : Word) : List ℕ :=
  (List.range W.length).filter fun j =>
    decide (1 ≤ j ∧ V.drop j = W.take (W.length - j))

def words : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (words n).flatMap fun w => [0 :: w, 1 :: w]

theorem in_words (w : Word) : w ∈ words w.length := by
  induction w with
  | nil => simp [words]
  | cons x w ih =>
    rw [List.length_cons, words, List.mem_flatMap]
    exact ⟨w, ih, by fin_cases x <;> simp⟩

local instance (A B : Word) : Decidable (HasConstant A B) := by
  unfold HasConstant
  infer_instance

def check (A B : Word) : Bool :=
  let n := A.length
  let a := shifts A A
  let b := shifts B B
  let u := shifts A B
  let v := shifts B A
  decide (HasConstant A B ∨ autocorr A ≤ autocorr B ∨
    (n, a, b, u, v) ∈ rows ∨ (n, a, b, v, u) ∈ rows)

set_option maxHeartbeats 2000000 in
theorem check_small (n : ℕ) (hn : n < 5) :
    (words n).all (fun A => (words n).all (check A)) = true := by
  interval_cases n <;> decide +kernel

theorem classified {A B : Word} (ho : Ordered A B) (hc : ¬ HasConstant A B)
    (hn : A.length < 5) :
    (A.length, shifts A A, shifts B B, shifts A B, shifts B A) ∈ rows ∨
    (A.length, shifts A A, shifts B B, shifts B A, shifts A B) ∈ rows := by
  have t := List.all_eq_true.mp (check_small _ hn) A (in_words A)
  have e := List.all_eq_true.mp t B (by rw [ho.1]; exact in_words B)
  simp only [check, decide_eq_true_eq] at e
  exact (e.resolve_left hc).resolve_left (not_le_of_gt ho.2)

noncomputable def poly : List ℕ → Series
  | [] => 0
  | i :: is => z ^ i + poly is

theorem coeff_poly (is : List ℕ) (hi : is.Nodup) (j : ℕ) :
    coeff j (poly is) = if j ∈ is then (2 : ℝ)⁻¹ ^ j else 0 := by
  induction is with
  | nil => simp [poly]
  | cons i is ih =>
    rw [List.nodup_cons] at hi
    rw [poly, map_add, coeff_z_pow, ih hi.2]
    by_cases h : j = i
    · subst j; simp [hi.1]
    · simp [h]

theorem ov_poly (V W : Word) : ov (unif (Fin 2)) V W = poly (shifts V W) := by
  ext j
  rw [coeff_ov_z, coeff_poly (shifts V W) (List.nodup_range.filter _) j]
  simp [shifts, and_left_comm]

noncomputable def fromRow (r : Row) : Data :=
  ⟨poly r.2.1, poly r.2.2.1, poly r.2.2.2.1, poly r.2.2.2.2, z ^ r.1⟩

def Holds (d : Data) : Prop :=
  d.SelfNN ∧ Pos (d.R * d.D⁻¹) ∧ NN (d.J * d.D⁻¹) ∧ (d.ViaDU ∨ d.Regular ∨ d.Shifted)

theorem flip {a b u v S : Series} (e : Holds ⟨a, b, u, v, S⟩) :
    Holds ⟨a, b, v, u, S⟩ := by
  have er : Rser a b v u = Rser a b u v := by unfold Rser; ring
  simp only [Holds, Data.SelfNN, Data.D, Data.R, Data.J, Data.ViaDU, Data.Regular, Data.Shifted,
    Data.G, Data.C₀, Data.P, Data.dU, Data.Q, Data.V, Data.dV, Dser, Cser, DU, DV,
    Eser, Gser, Pser, er, mul_comm v u]
  exact e

theorem of_rows (h : ∀ t ∈ rows, Holds (fromRow t)) : CoinShort := by
  intro A B ho hc hn
  change Holds (data A B)
  simp only [data, ov_poly, sser_z]
  rcases classified ho hc hn with e | e
  · have t := h _ e
    simp only [fromRow] at t
    exact t
  · have t := h _ e
    simp only [fromRow] at t
    exact flip t

end Litt.Coin.Short
