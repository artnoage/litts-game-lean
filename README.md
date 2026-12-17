# Litt's game in Lean 4

Formal proofs for the paper *Finite-horizon win probabilities in Litt's game* by Vaios Laschos.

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

The build prints the axioms behind each main theorem. All of them depend only on `propext`,
`Classical.choice` and `Quot.sound`.

## What to read

The statements are separated from the proofs. To know what has been proved it is enough to read the
statement files, which contain definitions and propositions and no proofs.

| File | Content |
| --- | --- |
| `Litt/Statement.lean` | Uniform letters, stated with counts of strings: `occ`, `wins`, `autocorr`, `firstHorizon`, `FiniteHorizon`, `Fair` |
| `Litt/Laws.lean` | Arbitrary letter laws: `winProb`, `selfOverlap`, `IsLaw`, `LawFair`, `LawFirstDifference`, `LawHalf`, `LawOrdering` |
| `Litt/Joint.lean` | Joint law of the two counts: `jointProb`, `LawExchangeable` |
| `Litt/Dominance.lean` | The dominance condition: `deficit`, `LawOrderingDominance` |
| `Litt/Margin.lean` | Winning margins: `excessMean`, `marginMean`, `LawExcess`, `LawConvex`, `MarginLarge` |

## Main theorems

| Paper | Lean theorem | File |
| --- | --- | --- |
| Theorem 1 for the fair coin, unequal autocorrelations | `litt_coin : TargetCoin` | `Litt/CoinFinal.lean` |
| Theorem 1 for alphabets with at least three letters, unequal autocorrelations | `litt_large_alphabet : TargetLarge` | `Litt/Final.lean` |
| Theorem 1, equal autocorrelations, every alphabet | `litt_fair : TargetFair` | `Litt/Final.lean` |
| Exchangeability for equal weighted self-overlaps | `law_exchangeable : LawExchangeable` | `Litt/Final.lean` |
| General letter laws, part (1) | `law_fair`, `law_first_difference` | `Litt/Final.lean` |
| General letter laws, part (2) | `law_half : LawHalf` | `Litt/Final.lean` |
| General letter laws, part (3) | `law_ordering_dominance : LawOrderingDominance` | `Litt/DomFinal.lean` |
| Special case of part (3): uniform letters, or no self-overlap of `B` heavier than that of `A` | `law_ordering : LawOrdering` | `Litt/Final.lean` |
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

Besides the ordinary build, the compiled files were replayed with `leanchecker` and exported and
checked with the independent kernel `nanoda`.

The proofs were developed with substantial assistance from AI systems.

## License

Copyright 2026 Vaios Laschos. Released under the Apache License 2.0, see [LICENSE](LICENSE).
