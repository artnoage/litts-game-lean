module

public import Litt.Statement

@[expose] public section

/-! Sanity checks of the definitions in `Statement.lean` on small words. -/

open Litt

/-! Sanity tests of the definitions. -/

-- overlapping occurrences are counted
example : occ [1, 1] [1, 1, 1] = 2 := by decide
example : occ [0, 1] [0, 1, 0, 1, 1] = 2 := by decide
example : occ [0, 1] ([] : List ℕ) = 0 := by decide
-- 000 against 010 in four tosses: three winning strings for Alice, four for Bob (example in the paper)
example : wins (α := Fin 2) [0, 0, 0] [0, 1, 0] 4 = 3 := by decide
example : wins (α := Fin 2) [0, 1, 0] [0, 0, 0] 4 = 4 := by decide
example : borders (α := Fin 2) [0, 1, 0] = {1, 3} := by decide
example : autocorr (α := Fin 2) [0, 0, 0] = 14 := by decide
example : firstHorizon (α := Fin 2) [0, 0, 0] [0, 1, 0] = 4 := by decide
-- HH against HT: the advantage starts at the third toss
example : firstHorizon (α := Fin 2) [0, 0] [0, 1] = 3 := by decide
example : wins (α := Fin 2) [0, 1] [0, 0] 3 = wins (α := Fin 2) [0, 0] [0, 1] 3 + 1 := by decide
