# General letter laws: both win probabilities stay below one half

This directory contains a complete proof of Theorem `thm:alllaws` of the paper
*Finite-horizon win probabilities in Litt's game* (`paper/litt-v8.tex`):

> Let the letters be independent with any common law on a finite alphabet, with all letter
> probabilities positive. Let `A != B` be words of equal length `l >= 2` and equal probability
> `p(A) = p(B)`. Then `p_A(n) < 1/2` and `p_B(n) < 1/2` for every `n`.

The proof is in [general-theorem.md](general-theorem.md). Labels such as `eq:order`,
`prop:test`, `thm:alllaws` refer to the LaTeX labels of `litt-v8.tex`. Lemmas that the paper
states only in outline, or that are needed here in a general-law form, are proved in the
document. No step relies on the finite-horizon uniform theorem except where explicitly stated
for the fair coin at bias `1/2`.

## Contents

| file | content |
|---|---|
| `general-theorem.md` | statement, notation, reduction, classes C, O, P, I, N0, short words, and the completeness tables |
| `scripts/` | exact-arithmetic certificates used in Sections 7 and 10, with stored outputs and commands |

## Reproducing the computer checks

Run the scripts from `scripts/` (the table in Section 11 of `general-theorem.md` gives the
certified statement, arithmetic model, and SHA-256 of each file):

```
cd scripts
python3 uniform.py 9 40 100 > uniform.out
python3 short.py 4,5,6,7 > short4-7.out
python3 short.py 8 > short8.out
gcc -O2 bb.c -o bb && ./bb 3 > bb_3.txt
./bb 4 > bb_4.txt
./bb 5 > bb_5.txt
./bb 6 > bb_6.txt
python3 cert56.py > cert56_final.out
python3 tmrun.py > tmrun_final.out
python3 c0run.py > c0run.out
python3 fairC0.py > fairC0.txt
python3 constshort.py
python3 implib.py
```

The stored outputs are `uniform.out`, `short4-7.out`, `short8.out`, `cert56_final.out`,
`tmrun_final.out`, `c0run.out`, `fairC0.txt` and `bb_3.txt` ... `bb_6.txt`; the four remaining
rows are libraries or exact rational checks with no stored output.

## What is proved where

The classification of a pair is in Section 4. The classes are:

- **(C)** one constant word: Section 5 (hand; `l >= 7`), Sections 10.3-10.4 (`l <= 6`);
- **(O)** one word with one letter out: Section 6;
- **(P)** pure slide: Section 7 (hand reduction and class bounds, computer inequalities);
- **(I)** impure and twin slides: Section 8;
- **(N0)** no slide and no letter more than `l-2` times: Section 9;
- **short lengths:** Section 10, with the certificates listed above.

The weighted circle formula and the denominator identities are taken from Sections 3 and 4 of
`litt-v8.tex`. The three short auxiliary facts that the paper states only as an outline or
does not state in this form -- the root lemma, the `E`-criterion (Lemma C), the transfer from
`E` to `D` and `C_0` (Lemma T) -- are proved in Section 2.
