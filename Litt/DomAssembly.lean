import Litt.Assembly
import Litt.PartF

/-!
# The dominance form of the ordering, from parts A, B, C, D and F; and the old ordering from it

`lawOrderingDominance` is the assembly, word for word as `lawOrdering` with part F in place of part E.
`lawOrdering_of_dominance` recovers `LawOrdering` (uniform letters, or no negative coefficient) from
`LawOrderingDominance` alone, as a check that the new statement is the stronger one.
-/
open PowerSeries Finset
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace Litt

theorem lawOrderingDominance (hA : PartA) (hB : PartB) (hC : PartC) (hD : PartD) (hF : PartF) :
    LawOrderingDominance := by
  intro α _ _ p hp h3 A B hl hw s hs1 hs heq hlt hyp n hn
  have nA : A ≠ [] := by rintro rfl; simp at hs
  obtain ⟨g, H, K, hg, hgab, hH, hK, hH1, hK1, h⟩ := lead hA hB hC hp hl hw hs1 hs heq hlt.ne'
  obtain ⟨ρ, pa, pb, pu, pv, hρ, hρ2, ha, hb, hu, hv, t1, t2, e4⟩ := hF α p hp h3 A B hl hw s hs1 hs heq hlt hyp
  obtain ⟨d1, -, -, d4⟩ := hD _ _ _ _ (wordProb p A) ρ pa pb pu pv A.length (ov_nn hp A A) (ov_nn hp B B)
    (ov_nn hp A B) (ov_nn hp B A) (ov_zero ..) (ov_zero ..) (ov_zero ..) (ov_zero ..) (wordProb_pos hp A)
    (by omega) hρ hρ2 ha hb hu hv t1 t2
  have hc : 0 < selfOverlap p A s - selfOverlap p B s := sub_pos.2 hlt
  have hgD : NN (g * (Dser (ov p A A) (ov p B B) (ov p A B) (ov p B A) (Sser p A))⁻¹) := d4 g (e4 g hgab)
  have hDc := D_const (v := ov p B A) (ov_zero p A A) (ov_zero p B B) (ov_zero p A B) (Sser_zero p A nA)
  have key := Pos.mul_nn (hK.mul hH) (by simp [hK1, hH1]) (Pos.mul_nn hgD (by simp [hg, hDc]) d1)
  have := congrArg (coeff n) h
  rw [coeff_X_pow_mul', if_pos hn, coeff_C_mul] at this
  simp only [map_sub, coeff_mk] at this
  have h5 := mul_pos (mul_pos (wordProb_pos hp A) hc) (key (n - (A.length + s)))
  have h6 := this.trans_gt h5
  linarith

section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- For uniform letters a self-overlap weight at shift `j` is `0` or `q ^ j`. -/
theorem selfOverlap_unif_dich {p : α → ℝ} {q : ℝ} (hq : ∀ x, p x = q) (w : List α) {j : ℕ}
    (hj : j < w.length) : selfOverlap p w j = 0 ∨ selfOverlap p w j = q ^ j := by
  unfold selfOverlap
  split_ifs
  · right
    rw [PE.wp_const (q := q) _ fun y _ => hq y, List.length_drop]; congr 1; omega
  · left; rfl

/-- For uniform letters a constant word has weight `q ^ j` at every shift. -/
theorem selfOverlap_unif_const {p : α → ℝ} {q : ℝ} (hq : ∀ x, p x = q) {w : List α} {x : α}
    (hw : w = List.replicate w.length x) {j : ℕ} (hj : j < w.length) : selfOverlap p w j = q ^ j := by
  have cst : PE.Cst x w := fun i hi => by
    have : w[i]? = (List.replicate w.length x)[i]? := congrArg (fun L => L[i]?) hw
    rw [this, List.getElem?_replicate, if_pos hi]
  have o : PE.Ov w w j := fun i hi => by rw [cst _ hi, cst _ (by omega)]
  unfold selfOverlap
  rw [if_pos ((PE.ov_iff rfl j).2 o), PE.wp_const (q := q) _ fun y _ => hq y, List.length_drop]
  congr 1; omega

end

/-- The dominance form implies the former part (3): uniform letters, or no negative coefficient. -/
theorem lawOrdering_of_dominance (h : LawOrderingDominance) : LawOrdering := by
  intro α _ _ p hp h3 A B hl hw hor s hs1 hs heq hlt n hn
  refine h α p hp h3 A B hl hw s hs1 hs heq hlt ?_ n hn
  have c0 : 0 < selfOverlap p A s - selfOverlap p B s := sub_pos.2 hlt
  rcases hor with hu | hco
  · -- uniform letters
    obtain ⟨y⟩ : Nonempty α := ⟨A[0]⟩
    have hq : ∀ x, p x = p y := fun x => hu x y
    have q0 : 0 < p y := hp.pos y
    have q3 : p y ≤ 1 / 3 := h3 y
    have qs := pow_pos q0 s
    have hAB : selfOverlap p A s = p y ^ s ∧ selfOverlap p B s = 0 := by
      rcases selfOverlap_unif_dich hq A hs with h1 | h1 <;>
        rcases selfOverlap_unif_dich hq B (hl ▸ hs) with h2 | h2 <;> rw [h1, h2] at hlt
      · exact absurd hlt (lt_irrefl _)
      · exact absurd hlt (not_lt.2 qs.le)
      · exact ⟨h1, h2⟩
      · exact absurd hlt (lt_irrefl _)
    by_cases hAc : ∃ x, A = List.replicate A.length x
    · -- `A` constant: no deficit
      obtain ⟨x, hx⟩ := hAc
      left
      have : deficit p A B s = 0 := by
        unfold deficit
        refine sum_eq_zero fun j hj => ?_
        rw [mem_Ioo] at hj
        have qj := pow_pos q0 j
        rw [selfOverlap_unif_const hq hx hj.2]
        rcases selfOverlap_unif_dich hq B (hl ▸ hj.2) with h2 | h2 <;> rw [h2] <;>
          simp [qj.le]
      rw [this]; linarith
    · right
      refine ⟨?_, fun x hx => hAc ⟨x, hx⟩, fun x hx => ?_⟩
      · rw [hAB.1, hAB.2, sub_zero]
        have hd : deficit p A B s ≤ ∑ j ∈ Ioo s A.length, p y ^ j := by
          unfold deficit
          refine sum_le_sum fun j hj => ?_
          rw [mem_Ioo] at hj
          have qj := pow_pos q0 j
          rcases selfOverlap_unif_dich hq A hj.2 with h1 | h1 <;>
            rcases selfOverlap_unif_dich hq B (hl ▸ hj.2) with h2 | h2 <;> rw [h1, h2] <;>
            simp [qj.le]
        have hgeo : ∑ j ∈ Ioo s A.length, p y ^ j ≤ p y ^ (s + 1) / (1 - p y) := by
          have := geom_sum_Ico_le_of_lt_one (m := s + 1) (n := A.length) q0.le (by linarith : p y < 1)
          have e : Ico (s + 1) A.length = Ioo s A.length := by
            ext k; simp only [mem_Ico, mem_Ioo]; omega
          rwa [e] at this
        have hlast : p y ^ (s + 1) / (1 - p y) ≤ p y ^ s / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num), pow_succ]
          nlinarith
        linarith
      · have := selfOverlap_unif_const hq hx (hl ▸ hs)
        rw [hAB.2] at this
        exact qs.ne this
  · -- no negative coefficient: no deficit
    left
    have : deficit p A B s = 0 := by
      unfold deficit
      refine sum_eq_zero fun j hj => ?_
      rw [mem_Ioo] at hj
      exact max_eq_left (sub_nonpos.2 (hco j (by omega) hj.2))
    rw [this]; linarith

#print axioms lawOrderingDominance
#print axioms lawOrdering_of_dominance
end Litt
