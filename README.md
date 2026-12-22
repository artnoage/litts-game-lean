# Litt's game in Lean 4

Formal proofs for the paper [*Finite-horizon win probabilities in Litt's game*](https://arxiv.org/abs/2612.29309) by Vaios Laschos.

This branch, `palomar`, is the version prepared for the [Palomar registry](https://palomar-registry.org) of Lean proofs. It has the same
definitions and proofs as [`main`](https://github.com/artnoage/litts-game-lean/tree/main). The files use Lean's module system, and two files were added:

- [Challenge.lean](Challenge.lean) states the definitions and the eight theorems, with `sorry` in place of the proofs. To know what has been
  proved it is enough to read this file.
- [Solution.lean](Solution.lean) proves the same eight theorems from the library `Litt`.

[formalization.yaml](formalization.yaml) records the sources, the scope and the use of AI systems.

Two players choose words `A` and `B` of the same length and read the same random string. Each scores a
point for every occurrence of their word, overlaps included. The paper compares the probabilities that
each player has strictly more points after `n` letters.

## Building

The project uses Lean `v4.35.0` and Mathlib `v4.35.0` (pinned in `lean-toolchain` and
`lake-manifest.json`).

```
lake exe cache get    # download compiled Mathlib
lake build
```

All theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. Files in the module system cannot contain
`#print axioms`. To see the axioms, run a separate file with `lake env lean`:

```
import Solution
#print axioms LittGame.finite_horizon
```

The only uses of `sorry` are the eight in `Challenge.lean`.

## What to read

Inside the library the statements are also separated from the proofs. The statement files contain definitions and
propositions and no proofs.

| File | Content |
| --- | --- |
| `Litt/Statement.lean` | Uniform letters, stated with counts of strings: `occ`, `wins`, `autocorr`, `firstHorizon`, `FiniteHorizon`, `Fair` |
| `Litt/Laws.lean` | Arbitrary letter laws: `winProb`, `selfOverlap`, `IsLaw`, `LawFair`, `LawFirstDifference`, `LawHalf`, `LawOrdering` |
| `Litt/Joint.lean` | Joint law of the two counts: `jointProb`, `LawExchangeable` |
| `Litt/Dominance.lean` | The dominance condition: `deficit`, `LawOrderingDominance` |
| `Litt/Margin.lean` | Winning margins: `excessMean`, `marginMean`, `LawExcess`, `LawConvex`, `MarginLarge` |

## The proof of the paper, for uniform letters

The entry point is [Litt/Unified.lean](Litt/Unified.lean). The theorem
`Litt.Unified.uniform` proves `FiniteHorizon α ∧ Fair α` for every finite alphabet.
The repository contains two Lean derivations of Theorem 1: this one, which follows the
paper, and a case-by-case derivation described below. Both use the same definitions in [Litt/Statement.lean](Litt/Statement.lean).

To follow the argument, start with the conclusion in `Unified/Uniform.lean`.
The proof uses the first nonzero coefficient to locate the first strict comparison.
It then shows that the lead stays strict by finding one positive summand at every
later horizon. The remaining files establish the coefficient inequalities that
make this possible.

| Files under `Litt/Unified/` | Role |
| --- | --- |
| `Walk`, `Avoid`, `Circle` | Count closed walks that avoid both words. In probability normalization, the coefficient of degree n of −D′/D is their mass at length n+1. |
| `Rate`, `Subalphabet`, `TwoLetters` | Use a smaller alphabet to bound closed walks from below and turn the growth bound into a coefficient comparison. |
| `Numerator`, `Kernel`, `Factors` | Prove both J inequalities and strict positivity of R/T. Factor the lead and the margin using the same return series. |
| `OneRadius`, `Comparison`, `BinaryRadius` | Bound the partial sums of R/G at a single radius, then infer positivity of G/C₀ and R/C₀. |
| `Large`, `Binary` | Establish the required word-specific estimates and apply the common argument. |

The circle identity holds for any positive letter law when the two distinct
words have the same positive length and equal probability. Let $N_k$ be the
total probability of indexed closed walks of length $k$ that avoid both words.
`weightedCircle` identifies $N_k$ with the coefficient of degree $k-1$ in
$-D'/D$ for $k \ge 1$. Integrating gives the identity proved in `circleExp`,

$$
\frac{1}{D(z)} = \exp\left(\sum_{k \ge 1} \frac{N_k}{k} z^k\right).
$$

The further factorization into a product over primitive necklaces is in the paper.

The derivation that follows the paper shares intermediate results with the case-by-case one: the renewal and score identities,
and for three or more letters the numerical overlap bounds from Part E.
For fair coins it uses the circle criterion when the difference of the two
self-overlap polynomials has at most one negative term. For several such terms
it uses binary coefficient estimates of the case-by-case derivation, as well as its
constant-word and short-word estimates and the finite checks of exceptional
overlap classes. Neither derivation needs the final theorem of the other.

## Every letter law

The paper proves that both win probabilities stay below one half for every positive letter law and
every pair of equally probable words of the same length at least two. Its complete proof, with the
certificate scripts and their recorded outputs, is in [general-laws/](general-laws/README.md). That
proof is partly computer-assisted and is not formalized in Lean.

## Biased coin examples

The [proof of exactly five and six changes](lead-changes/exact-six-changes.md)
includes an [exact arithmetic check](lead-changes/tail-check.py) in standard
Python. These examples combine a finite calculation with an analytic bound for
all later horizons. They are separate from the Lean proofs.

## Main theorems of the case-by-case derivation

| Statement | Lean theorem | File |
| --- | --- | --- |
| Theorem 1 for the fair coin, unequal autocorrelations | `litt_coin : TargetCoin` | `Litt/CoinFinal.lean` |
| Theorem 1 for alphabets with at least three letters, unequal autocorrelations | `litt_large_alphabet : TargetLarge` | `Litt/Final.lean` |
| Theorem 1, equal autocorrelations, every alphabet | `litt_fair : TargetFair` | `Litt/Final.lean` |
| Exchangeability for equal weighted self-overlaps | `law_exchangeable : LawExchangeable` | `Litt/Final.lean` |
| Fair game and first difference, every letter law | `law_fair`, `law_first_difference` | `Litt/Final.lean` |
| Below one half when no letter has probability above `1/3` | `law_half : LawHalf` | `Litt/Final.lean` |
| Ordering under a dominance condition on the self-overlaps | `law_ordering_dominance : LawOrderingDominance` | `Litt/DomFinal.lean` |
| Ordering for uniform letters, or when no self-overlap of `B` is heavier than that of `A` | `law_ordering : LawOrdering` | `Litt/Final.lean` |
| Convex order of the winning margins | `law_excess`, `law_convex`, `margin_large` | `Litt/MarginProof.lean` |

## How the proof is organized

| File | Role |
| --- | --- |
| `Core.lean` | The five intermediate statements (parts A to E) from which the theorems are assembled |
| `Strings.lean`, `PartA.lean` | Weighted sums over strings; the score recurrence |
| `PartB.lean` | First subsequent hits and the renewal equation |
| `Algebra.lean`, `PartC.lean` | Algebra of the score series |
| `PartD.lean` | The comparison by weighted partial sums |
| `PartE.lean`, `PartF.lean` | Overlap estimates for letter probabilities at most `1/3` |
| `Assembly.lean`, `DomAssembly.lean` | Deduction of the theorems from the parts |
| `JointAlg.lean`, `JointA.lean`, `JointCor.lean` | The joint law of the two counts |
| `Bridge.lean` | Links between the statements here and the published formulation |
| `Coin*.lean` | The fair coin with unequal autocorrelations (see below) |

## The fair coin

For a fair coin and unequal autocorrelations the statement is `TargetCoin` in `Litt/Statement.lean`. It implies the
published conjecture. `Litt/CoinCore.lean` defines five statements about explicit power series, one for each case.
`Litt/CoinAssembly.lean` deduces `TargetCoin` from them, the parts A to C and `CoinKernel`. The statements are proved
case by case, and `Litt/CoinFinal.lean` puts everything together.

| Words | File |
| --- | --- |
| one word constant | `Litt/CoinConst.lean` |
| both nonconstant, length at most four | `Litt/CoinShort.lean` |
| both nonconstant, length five to seven | `Litt/CoinSmall.lean` |
| both nonconstant, length at least eight | `Litt/CoinLong.lean` |

## Checking

The compiled `Solution` was replayed with `leanchecker`. The files of the case-by-case derivation on `main` were also exported and
checked with the independent kernel `nanoda`.

The proofs were developed with substantial assistance from AI systems.

## License

Copyright 2026 Vaios Laschos. Released under the Apache License 2.0, see [LICENSE](LICENSE).
