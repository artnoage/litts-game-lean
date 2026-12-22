module

public import Litt.CoinCost

@[expose] public section

/-!
# Exact tests at lengths five through seven

Scale each overlap weight by q^7 for r = p/q. This leaves integer comparisons.
We check only masks with no period one and a strict first difference. Six
unordered cross-overlap patterns need direct series arguments.
-/

open PowerSeries Finset
namespace Litt.Coin.Long.Small
open Short

def exceptional : List Row :=
  [(5, [3, 4], [3], [1, 4], [2]),
   (5, [2, 4], [3, 4], [4], [4]),
   (5, [2, 4], [3, 4], [], []),
   (5, [2, 4], [3], [2, 4], [3]),
   (5, [2, 4], [3], [3], [4]),
   (6, [2, 4], [3, 5], [3, 5], [4])]

def num (p q j : ℕ) := p ^ j * q ^ (7 - j)

def total (p q : ℕ) (s : List ℕ) := (s.map (num p q)).sum

def arith (d a b u v x g : ℕ) : Prop :=
  d * (u + v) + 2 * a * b ≤ d ^ 2 ∧
  d * (a + b) + 2 * a * b ≤ d ^ 2 ∧
  (d * (a + b) + 2 * a * b) * (u + v) + 2 * d * u * v ≤ d ^ 2 * (u + v) ∧
  d * (2 * a + b) + a * b + u * v ≤ d ^ 2 ∧
  x * (d * (a + b) + a * b + u * v) + d ^ 2 * g ≤ d ^ 2 * x + d * x * g

instance (d a b u v x g : ℕ) : Decidable (arith d a b u v x g) := by
  unfold arith; infer_instance

def skip (n : ℕ) (a b u v : List ℕ) : Prop :=
  (n, a, b, u, v) ∈ exceptional ∨ (n, a, b, v, u) ∈ exceptional

instance (n : ℕ) (a b u v : List ℕ) : Decidable (skip n a b u v) := by
  unfold skip; infer_instance

def test (p q n : ℕ) (A B : Word) : Bool :=
  let a := shifts A A
  let b := shifts B B
  let u := shifts A B
  let v := shifts B A
  let g := b.filter (fun j => decide (j ∉ a))
  decide (1 ∈ a ∨ 1 ∈ b) || a.all (fun i =>
    decide (i ∈ b) || !(g.all (fun j => decide (i < j))) ||
    decide (arith (q ^ 7) (total p q a) (total p q b) (total p q u) (total p q v)
      (num p q i) (total p q g) ∨ skip n a b u v))

def valid (p q n : ℕ) : Bool :=
  (words n).all (fun A => (words n).all (test p q n A))

set_option maxHeartbeats 4000000 in
theorem five : valid 16 29 5 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem six : valid 13 25 6 = true := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem seven : valid 64 125 7 = true := by decide +kernel

end Litt.Coin.Long.Small
