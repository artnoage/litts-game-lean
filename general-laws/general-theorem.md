# Both win probabilities stay below one half, for every letter law

Complete proof of Theorem `thm:alllaws` of *Finite-horizon win probabilities in Litt's game*. Notation and identities are those of Sections 3, 4 and 11 of the paper; a label such as `eq:order` is its LaTeX label. Where the paper gives only an outline, or where an auxiliary lemma is not stated there, a short proof is included here. The computer certificates are in `scripts/`; Section 11 lists them and their SHA-256 hashes.

**Markers used throughout.**
* **[HAND]** the argument is complete on paper and can be checked line by line.
* **[COMPUTER]** the step is a finite verification by a script with exact rational arithmetic, fixed-point integers or outward rounding; Section 11 says what the script certifies and how to run it.
* **[PAPER]** the step is an identity or lemma of the paper, cited by its LaTeX label.

---

## 1. Statement

**Theorem.** Let the letters of a string be independent and identically distributed with an arbitrary law on an arbitrary finite alphabet
(all letter probabilities positive; letters that occur in neither word may be merged into one). Let A != B be words of equal length l >= 2
and equal probability, p(A) = p(B). Then for every n

    p_A(n) < 1/2   and   p_B(n) < 1/2,

where p_A(n) = P(N_A > N_B), p_B(n) = P(N_B > N_A), and N_A, N_B count the occurrences (overlaps allowed) in a string of length n.

This is Theorem `thm:alllaws` of the paper. The restriction `l >= 2` is necessary: for `l = 1` and a two-letter alphabet with `p_x = p_y = 1/2`, `A = x`, `B = y` gives `p_A(1) = p_B(1) = 1/2`. Every argument below uses `l >= 2`.

---

## 2. Notation and the identities used

We take the weights of the paper with `gamma = 1`, so weights are probabilities. `w(X)` is the product of the letter probabilities of a word `X`; `pi = p(A) = p(B)`. All power series are formal; `f >= 0` means that no coefficient is negative, and `f > 0` means that every coefficient is positive.

**Overlap polynomials.** For `X, Y` in `{A, B}` and `1 <= j < l`, `Y` *follows* `X` at shift `j` if the suffix of `X` of length `l-j` equals the prefix of `Y` of that length; the *new letters* are the last `j` letters `Y'` of `Y`. `o_XY` is the sum of `w(Y') z^j` over these shifts, and

    a = o_AA,  b = o_BB,  u = o_AB (A then B),  v = o_BA (B then A).

The common word of an overlap is the shared part (a border, if `X = Y`). The combinations used are those of Section 3 of the paper:

    L = 1-z,   S = pi z^l,   R = 1+a+b-u-v,   J = 1-a+b,   J' = 1+a-b,   P = a+ab-uv,
    E = 1+a+b+ab-uv,   G = 1+a+b+2ab-2uv = J+2P,   D = LE+S(1+R),   D_0 = L+2S.

**Hit series.** `U, V` (next hit by the same word), `Z = F_AB F_BA` (two changes of word), `H` (`eq:H`: `H-1 = ZH+UVH(H-1)`), `x = UH`, `y = VH`, `K_0 = H/(1-xy)`. All of `U, V, Z, H-1, x, y` have nonnegative coefficients [PAPER, Section 3]. We use the identities

    DU = LP+SR,   D(U-V) = L(a-b)                                  (`eq:du`)
    C_0 := D(1+UV-Z) = LG+2SR                                      (`eq:C`)
    Q := C_0-2DUy,   K_0 = D/Q                                      (definition of Q in Section 3)
    W_B - W_A = S ((a-b)/D) (R/D) K_0 H                            (`eq:order`)
    M_B := 1/L - 2W_B = G/C_0 + 2S (R/C_0)(J/Q) y                 (`eq:margin`)

where the last equality uses `G DU - P C_0 = SRJ`. Here `[z^n] M_B = 1-2p_B(n)`, so `M_B > 0` means `p_B(n) < 1/2` for every `n`. Exchanging the players turns `J` into `J'` and `y` into `x` and leaves `E, R, G, D, C_0, K_0` unchanged; `M_A` is `M_B` with these replacements.

We also use the denominator `T` of Proposition `prop:refined` of the paper, renamed `T~` here because `T` is also used for a letter:

    T~ := D(1-Z-UV),    F := (G-2PV)/T~,    M_B = F + 2S (R/T~)(J/Q) V (H-1),
    R/T~ = (R/C_0)(1+2UV/(1-Z-UV)),    F = G/C_0 + 2S (R/C_0)(J/T~) V.

These are the formulas of `prop:refined` with `Q = C_0-2DUy`, `C_0=D(1-Z+UV)`, `y=VH` and `G DU - P C_0 = SRJ`. Its proof uses only `eq:order`, `eq:margin`, `eq:H` and `G DU - P C_0 = SRJ`, so it is purely algebraic and holds for every law. Likewise `F_A := (G-2PU)/T~` is `F` with the players exchanged.

**Partial sums at a radius.** For `r > 1` and a series `f` put `f_[n] = sum_{j<=n} f_j r^j`. In inequalities between numbers a polynomial stands for its value at `r`. Sums "at 1" are values at `z = 1`. We use the identity `[z^n] f/(1-z/r) = r^{-n} f_[n]` and the product rule (`eq:prod` of the paper):

    (fh)_[n] = sum_{m=0}^n f_m r^m h_[n-m].

In particular, if `f >= 0` and `h` has nonnegative partial sums, so has `fh`.

**Root lemma (the general-law form of the proof of `lem:onerad`).** Let `c > 0`, `r > 1` and `r >= 1 + 2 pi c r^l`. Then `(1-z/r)/(1-z+2 pi c z^l) > 0` (every coefficient positive).

*Proof.* Put `D_c = 1-z+2 pi c z^l` and `e_n = [z^n] 1/D_c`. Then `e_0 = 1`, `e_n = e_{n-1}` for `1 <= n < l`, and `e_n = e_{n-1} - 2 pi c e_{n-l}` for `n >= l`. We show `e_n > e_{n-1}/r` by induction. For `n < l` this is `1 > 1/r`. For `n >= l` the induction hypothesis gives `e_{n-l} < r^{l-1} e_{n-1}`, hence `e_n > (1-2 pi c r^{l-1}) e_{n-1} >= e_{n-1}/r` by the hypothesis on `r`. Thus `(1-z/r)/D_c` has coefficients `e_n - e_{n-1}/r > 0`. QED

**Lemma `lem:divide`.** Let `A_1, B_1 >= 0` be polynomials without constant term and `B_1(r) < 1`. Let `m <= F_[n] <= M` for all `n`, with `M >= 0` and `A_1(r) M <= m(1-B_1(r))`. Then the partial sums of `F/(1+A_1-B_1)` lie in `[0, M/(1-B_1(r))]`. This is Lemma `lem:divide` of the paper; with `F = 1`, `A_1 = X`, `B_1 = Y` (`X, Y >= 0` without constant term, `Y(r) < 1`), it gives: if `X(r) M < 1` and `M = 1/(1-Y(r))`, then the partial sums of `1/N` for `N = 1+X-Y` lie in `[1-XM, M]`; the lower bound `1-XM` comes from the recurrence in the proof.

**Lemma C (criterion for `E`).** Put `T = a+b+ab+uv` at `r` and suppose `uv < 1`. Let `f` be a polynomial with `f(0) = 1`, and let `f^-` be the sum of `|f_j| r^j` over its negative coefficients. If `T+f^- <= 1`, then `(f/E)_[n] >= 0` for all `n`.

*Proof.* Write `e_n = (1/E)_[n]`, where `E = 1+(a+b+ab)-uv`. As `T <= 1`, Lemma `lem:divide` with `F = 1`, `A_1 = a+b+ab` and `B_1 = uv` gives `0 <= e_n <= 1/(1-uv)`; the same recurrence gives `e_n >= 1-(a+b+ab)/(1-uv) = (1-T)/(1-uv)`. By `eq:prod`, `(f/E)_[n] = sum_m f_m r^m e_{n-m} >= e_n - f^-/(1-uv) >= (1-T-f^-)/(1-uv) >= 0`. QED

**Lemma T (from `E` to `D` and `C_0`).** Put `E_i = 1+a+b+iab-iuv`, so `E_1 = E` and `E_2 = G`. Let `r > 1` and `D_0(r) <= 0`, and suppose that for all `n`

    0 <= ((E_j-R)/E_i)_[n] <= 1   (1 <= i <= j <= 2),    (1/E)_[n] >= 0.

Then (1) `R/D > 0`, `G/C_0 > 0` and `R/C_0 >= 0`; and (2) `f/D >= 0` for every polynomial `f` for which `f/E` has nonnegative partial sums.

*Proof.* A direct expansion from the definitions, using `D_0 = L+2S`, gives

    D = D_0 E - S(G-R+a+b),    C_0 = D_0 G - 2S(G-R).

Hence, since `D_0(r) <= 0`, the root lemma with `c = 1` gives `(1-z/r)/D_0 >= 0`; the coefficient identity and the partial-sum hypothesis give

    D = E D_0 (1-Gamma),   Gamma = S (G-R+a+b)/(E D_0),
    C_0 = G D_0 (1-Gamma'), Gamma' = 2S (G-R)/(G D_0).

By the hypothesis the quotients `(G-R)/E`, `(G-R)/G` and `(a+b)/E` have nonnegative partial sums; the last one follows from `eq:prod` applied to the nonnegative polynomials `a,b` and the nonnegative partial sums of `1/E`. Therefore `Gamma, Gamma' >= 0` with zero constant term, and `1/(1-Gamma), 1/(1-Gamma') >= 0` by geometric expansion. Now

    f/D = (f/E)/D_0 * 1/(1-Gamma),   G/C_0 = (1/D_0) * 1/(1-Gamma'),   R/C_0 = (R/G)/D_0 * 1/(1-Gamma').

The first formula gives (2). Since `R/E = 1-(E-R)/E` and `R/G = 1-(G-R)/G` have nonnegative partial sums by hypothesis and constant term one, the same formulas give (1). QED

**Proposition `prop:test` (transfer form).** Let `r > 1`, `D_0(r) <= 0`, and suppose that at `r`

    u+v+2ab <= 1,    a+b+2ab+m(u,v) <= 1,    m(u,v) = 2uv/(u+v),  m(0,0)=0.

Then the hypotheses of Lemma T hold.

*Proof.* By the first inequality `u+v <= 1`, so `uv <= 1/4` and `uv <= m(u,v)`. Hence `T <= 1`, and Lemma C with `f = 1` gives `(1/E)_[n] >= 0`.

Let `i <= j` and let `q_n` be the partial sums of `(E_j-R)/E_i`. Put `kappa_n = (u+v+jab)_[n]`; by the first inequality `0 <= kappa_n <= 1`, and it is nondecreasing in `n`. Since `E_j-R = u+v+jab-juv`, multiplication by `E_i` and `eq:prod` give

    q_n = kappa_n - sum_{m=1}^n [z^m](a+b+iab) r^m q_{n-m} - sum_{m=1}^n [z^m](uv) r^m (j-iq_{n-m}).

The earlier `q_{n-m}` lie in `[0,1]` and `i <= j`, so `q_n <= kappa_n`. For the lower bound compare `uv` with `u+v`: both `u(r) v_[n]` and `v(r) u_[n]` are upper bounds for `(uv)_[n]`, and their average with weights proportional to `v(r)` and `u(r)` gives

    (uv)_[n] <= (u(r) v(r)/(u(r)+v(r))) (u+v)_[n] <= m(u,v) kappa_n / 2.

This is trivial if `u=v=0`. Since `q_{n-m} <= kappa_{n-m} <= kappa_n`, the displayed formula yields `q_n >= kappa_n (1-(a+b+iab)-j m(u,v)/2) >= 0` by the second inequality and `i <= j <= 2`. QED

**The one-point test.** We say that *the one-point test holds* if some `r > 1` has `D_0(r) <= 0` and at `r`

    u+v+2ab <= 1,    a+b+2ab+2uv/(u+v) <= 1,    a+b+ab+uv+max(a,b) <= 1.

The first two are the test of `prop:test`; the third is Lemma C for `f = 1-+(a-b)`, whose negative part is at most `max(a,b)`. Together with Lemma T and the reduction of Section 3.1 the test gives `M_A, M_B > 0`. Every test quantity is nondecreasing in `a, b, u, v`, so upper bounds may be inserted, and it increases with every letter probability.

**Notation.** The letter `T` has probability `t` in Sections 6-8; the series `H` of `eq:H` is used in Section 3.1, while `H = 1-t` in Sections 6-7, as stated there; `h` is `1-t` in Section 7 and the coin probability `p_0` in Section 10. The constant of Lemma E is written `Y^` here because `Y` is also a word.

---

## 3. Tools: reduction, Lemma P, Lemma E, extension lemma, Lemma 1

### 3.1 Reduction to signs over C0  [HAND]

*Idea.* `eq:margin` writes M_B as G/C0 plus a product of series. The only factor in that product whose sign is not automatic is J/Q, and 1/Q
turns out to be 1/C0 times a nonnegative series. So everything reduces to four quotients over the single polynomial C0.

**Reduction.** If G/C0 > 0 and R/C0, J/C0, J'/C0 >= 0 ("the C0 signs"), then M_A > 0 and M_B > 0, so p_A(n), p_B(n) < 1/2 for all n.

*Proof.* By `eq:margin` M_B = G/C0 + 2S (R/C0)(J/Q) y with y >= 0. Now 1/Q = K_0/D and 1/D = (1-Z+UV)/C0 (`eq:C`), so

    1/Q = (1/C0)(1-Z+UV) K_0,   K_0 = H/(1-UVH^2).

From H = 1+ZH+UVH(H-1) we get (1-Z+UV)H = 1+UVH^2, so (1-Z+UV)K_0 = (1+UVH^2)/(1-UVH^2) >= 0. Hence J/Q = (J/C0)·(nonnegative series) >= 0,
and M_B >= G/C0 > 0. M_A is the same with J' = 1+a-b. QED

The alternative form with `T~` and `F` is used in Section 10.

If a = b the theorem is trivial: by `prop:exch` the two win probabilities are equal, and a tie has positive probability (for l >= 2: if neither
word is constant, a constant string avoids both; if A = x^l and B = y^l, the string xyxy... avoids both; one constant and one nonconstant word
never have a = b, since the constant word overlaps itself at shift 1 and the other does not). So we assume **a != b** from now on.

### 3.2 Lemma P: G comes for free  [HAND]

*Idea.* The identity C0 = LG+2SR says that L·(G/C0) = 1 - 2S·(R/C0). If R/C0 >= 0, the coefficients of G/C0 can only decrease. If they also tend
to zero, they must stay positive. The tending to zero comes from the fact that C0 has no zero in the closed unit disk.

**Lemma P.** Let a != b. If R/C0 >= 0 then G/C0 >= 0, and G/C0 > 0 if R/C0 has infinitely many positive coefficients.

*Proof.* C0 = LG+2SR gives L(G/C0) = 1-2S(R/C0), so (G/C0)_n = 1 - 2 pi sum_{j<=n-l} (R/C0)_j is nonincreasing in n.
C0 = D(1-Z+UV). The weighted circle formula (`thm:circle`) gives 1/D = exp(sum_k N_k z^k/k), where N_k is the weight of the k-periodic
sequences that avoid both words; the N_k decay exponentially, so this series has radius > 1 and D has no zero in |z| <= 1. For a != b, `lem:one` gives U(1) = V(1) = pi R(1)/D(1) in (0,1)
(if it were 0 then U = V = 0, and D(U-V) = L(a-b) would give a = b). Since 1+UV-Z-U-V = L/D vanishes at z = 1, Z(1) = (1-U(1))(1-V(1)), and
for |z| <= 1

    |Z-UV| <= Z(1)+U(1)V(1) = (1-U(1))(1-V(1)) + U(1)V(1) < 1.

So C0 has no zero in the closed disk, G/C0 has radius > 1 and its coefficients tend to 0. A nonincreasing sequence tending to 0 is >= 0, and it is
> 0 if it decreases strictly infinitely often. QED

(a != b is needed: for T^(l-1)X against XT^(l-1) with two letters, U = V = 0, Z(1) = 1 and C0(1) = 0.)

**Consequence.** For M_A, M_B > 0 it suffices to prove

    R/C0 >= 0 (with infinitely many positive coefficients)   and   (1 -+ (a-b))/C0 >= 0.

(The facts about `D` used here are those of `lem:one`.)

### 3.3 Lemma E: one radius and partial sums  [HAND]

*Idea.* If the words had no overlaps, C0 would be D_0 = L+2S, whose reciprocal is positive by the root lemma. In general we write C0 as G0 times a
slightly enlarged D_0, times a factor 1-(nonnegative series). The enlargement factor Y^ is chosen to dominate one quotient Psi/G0 in partial
sums at a radius r where the enlarged D_0 is nonpositive.

**Lemma E.** Let C0 = L G0 + 2S Psi with G0(0) = 1, let Y^ > 0 and r >= 1 + 2 pi Y^ r^l. If the partial sums at r of Psi/G0 are at most Y^, then
(1-z/r) G0/C0 >= 0, and f/C0 >= 0 for every f whose partial sums of f/G0 at r are >= 0.

*Proof.* With D_Y = L+2SY^, the root lemma gives (1-z/r)/D_Y >= 0, and C0 = G0 D_Y (1-(2S/D_Y)(Y^-Psi/G0)). The series `(Y^-Psi/G0)/(1-z/r)` is >= 0 by hypothesis (the identity `[z^n] f/(1-z/r) = r^{-n} f_[n]` of Section 2), so `(2S/D_Y)(Y^-Psi/G0) = 2S·[(1-z/r)/D_Y]·[(Y^-Psi/G0)/(1-z/r)] >= 0` has no constant term and 1 minus it has an inverse
>= 0. Multiply: f/C0 = [(f/G0)/(1-z/r)]·[(1-z/r)/D_Y]·[1/(1-...)]. QED

Only the upper bound on the partial sums of `Psi/G0` is used; no lower bound is needed.
With `Psi = R`, `G0 = G`, `Y^ = 1` this is the one-radius comparison of `lem:onerad` in the general-law normalization.

### 3.4 Extension lemma: unused letters  [HAND]

*Idea.* If both words use only letters from a set of total mass s < 1, then in the rescaled variable z' = sz the game looks like the
renormalised law on that set, except that L = 1-z becomes 1-g z' with g = 1/s. This adds a term of a fixed sign to C0, and dividing by it can
only help.

**Lemma.** Let both words use only letters of a set of total probability s < 1. Put z' = sz and g = 1/s. In z' every overlap weight and S are those
of the law renormalised on the set, and L = 1-gz' = (1-z') - (g-1)z'. So, writing C0^(s) for C0 of the original law and C0 for that of the
renormalised law,

    C0^(s) = C0 - (g-1) z' G,     f/C0^(s) = (f/C0) / (1 - (g-1) z' G/C0)

for every f. The last denominator is 1 minus a nonnegative series (when G/C0 >= 0), so its inverse is >= 0 with constant term 1. Hence the C0 signs
for the renormalised law imply them for the original law (strictness of G/C0 is kept). The one-point test also transfers (all weights and pi
decrease; monotonicity). QED

Thus two-letter pairs with equal letter counts reduce to the coin at h = p_x/s, and two-letter pairs with different counts force p_x = p_y and
reduce to the fair coin.

### 3.5 Lemma 1: a nonconstant word overlaps itself by at most 1/3  [HAND]

*Idea.* Successive self-overlaps of a word are linked: each border is a border of the previous one, and the step from one to the next costs the
weight of the letters added. These letters are all equal only when the border is a constant run, and a word made of two different letters weighs
at most 1/4. So the overlap weights decrease at least geometrically with ratio 1/4, except for one constant tail, which is again at most 1/4.

**Lemma 1 (the bound of `lem:third`).** If A is not constant then a(1) <= 1/3, under every letter law. If (A, B) is in class N0 (Section 9) then u(1), v(1) <= 1/3.

*Proof.* Let d_1 < d_2 < ... be the shifts of A and O_i the border of length l-d_i. The weight at d_{i+1} is the weight at d_i times
W_i = w(last d_{i+1}-d_i letters of O_i). O_{i+1} is a border of O_i, so if those letters all equal y, then O_i = y^b. Likewise the last d_1 letters
of A are not all equal. A word with two different letters has weight <= 1/4. So every factor before the constant borders y^b (1 <= b <= m) is
<= 1/4. The constant borders together contribute a factor W·Gamma, Gamma = 1+q+...+q^(m-1), q = p_y. Here W belongs to a nonconstant word O
(or A) that begins and ends with y^m, so |O| >= 2m+1, its last |O|-m letters contain y^m and another letter, and
W·Gamma <= q^m(1-q)(1-q^m)/(1-q) <= 1/4. Hence a(1) <= 1/4+1/16+... = 1/3.
For u replace borders by common words "suffix of A = prefix of B"; the weight at shift j is w(last j letters of B). The first factor is <= 1/4 because
there is no slide. If all common words are constant, y^b with b <= m, then u(1) = W·Gamma with W = w(last l-m letters of B). These contain at least
two letters != y (N0) and are not all equal. Either y occurs among them, W <= q(1-q)^2, or two different letters != y occur, W <= (1-q)^2/4.
So u(1) <= 1/4. QED

**Refinements.** (i) A word of >= 3 letters, not all equal, has weight <= 4/27; of >= 4 letters, <= 27/256.
(ii) In N0, if A is not alternating (no shift 2), its first shift is >= 3. If all its borders are constant, moreover
a(1) <= q^m(1-q^m)(1-q) <= x(1-x)^2 <= 4/27 (x = q^m).
(iii) At a radius r >= 1: a sum with first shift j, first weight W_0 and nonconstant longest border (or common word) is <= W_0 r^j (1 + r^(l-1-j)/3).
If that word is constant, use r^(l-1) times the value at 1.

(The u-part with impure slides of shift >= 2 instead of "no slide" is treated in Section 8.)

---

## 4. Covering lemma: every pair falls into a proved class  [HAND]

*Idea.* Classify a pair by how close its words are to being constant, and then by whether one word can run into the other with all new letters
equal (a "slide"). Near-constant words need special care because their self-overlaps are heavy; slides need care because a likely letter T makes
the cross overlap heavy. Everything else is "generic" and is handled by the one-point test.

**Definitions.** A *slide* is a cross overlap whose new letters are all the same letter T. Since p(A) = p(B), a slide gives A = X0 Y, B = Y T^i
with w(X0) = t^i (t = p_T). It is *pure* if X0 = T^i, i.e. A = T^i Y, B = Y T^i; otherwise it is *impure*. An impure slide of shift one,
A = U Y, B = Y T with U != T and p_U = p_T, is a *twin slide*. [With two letters and equal counts an impure slide is impossible; X0 != T^i forces a
letter of X0 other than T with probability >= t, so t <= 1/2 and t^i <= 1/4 for i >= 2.]

**Lemma.** Let a != b. Exactly one of the following holds.
* **(C)** One word is constant. -> Section 5 (l >= 7); Section 10.3-10.4 (l <= 6).
* **(O)** Not (C), and one word contains some letter exactly l-1 times. -> Section 6 (O1, O2 every l; O3 for l >= 7); for l <= 6, O3 is in Section 10 (10.3 for two letters, 10.5 for three or more).
* **(P)** Not (C), (O), and there is a pure slide A = T^i Y, B = Y T^i (or the mirrored one). Then Y has at least two letters != T (otherwise A has
  >= l-1 letters T, i.e. (C) or (O)). -> Section 7 (l >= 4). At l = 3 such a pair is TXZ/XZT with X != Z, where a = b = 0 (trivial).
* **(I)** Not (C), (O), (P), and there is a cross overlap whose new letters are all equal (an impure or twin slide). -> Section 8 (l >= 7); Section 10 (l <= 6: 10.3 for two letters, 10.5 for three or more).
* **(N)** None of these: no slide, every letter at most l-2 times in both words = class N0. -> Section 9 (l >= 7); Section 10 (l <= 6).

*Proof.* The classes are defined by successive exclusion, so exactly one holds. The only claims are the remarks inside (P), proved there. QED

For the biased coin (I) is empty (p_U = p_T forces p = 1/2), and the short coin pairs without slide are Section 10.2. The complete case lists by length
are the two tables of Section 12.

---

## 5. Class C: one constant word, l >= 7  [HAND]

*Idea.* A constant word x^l overlaps itself at every shift, so the one-point test fails. But its self-overlap a = zeta+...+zeta^(l-1)
(zeta = p_x z) is a geometric sum and collapses to two terms after multiplication by 1-zeta. After this multiplication only light overlaps are
left, and Lemma E with Y^ = 1 applies. Bob's side needs no estimate at all: J/Q >= 1 follows from an identity, because p_x <= 1/2.

**Theorem.** Let A = x^l, l >= 7, B != A, p(B) = p(A). Then p_A(n) < 1/2 and p_B(n) < 1/2 for all n, for every letter law and every alphabet.

**5.0 Setting.** Put p = p_x and zeta = pz. If B = y^l then p_y = p, a = b, and xyxy... contains neither word, so a tie has positive probability at every
length. So let B be nonconstant. B has a letter y != x with p_y >= p, hence p <= 1/2 (equality only for a fair two-letter pair). Let i, j be the numbers
of letters x at the two ends of B, i+j <= l-1, and let e <= f be l-i, l-j in increasing order, so e+f >= l+1. Then

    a = zeta+...+zeta^(l-1),   S = zeta^l,   {u,v} = {g,h},   g = zeta^e+...+zeta^(l-1),   h = zeta^f+...+zeta^(l-1).

(Here g, h are these two polynomials, not the letters.) The overlap in k letters x has weight p(B)/p^k = p^(l-k) in all of them (here p(B) = p(A) is
used). As x^k is a border of B for k <= min(i,j), b >= h coefficientwise. Also a >= g.

**5.1 Bob's side: J/Q >= 1.** [HAND]

    J - L(1+a+b) - 2S = z(1+a+b) - 2a - 2S = (1/p-2) zeta(1+a+b) + 2 zeta b,

because zeta(1+a) = a+S. This is >= 0 since p <= 1/2. `cor:circle` gives 1/D >= 0. Since Q = L(1+a+b)+2S-2D(Z+UV(H-1)) and
1/Q = K_0/D,

    J/Q = 1 + K_0 ( [(1/p-2) zeta(1+a+b) + 2 zeta b]/D + 2(Z+UV(H-1)) ) >= 1.

So M_B = G/C0 + 2S(R/C0)(J/Q)VH >= G/C0 > 0 once G/C0 > 0 and R/C0 >= 0. With J'/C0 >= 0 also M_A = G/C0 + 2S(R/C0)(J'/Q)UH >= G/C0 > 0 (Section 3.1).

**5.2 The radius.** r = 1+2.3 pi, pi <= 2^-l. Then r^l <= 1.15, so 1-r+2 pi r^l <= 0. Put rho = pr <= .5090; r^2 <= 1.0363, r^(l-1) <= 1.113,
S(r) <= .0089 (worst case l = 7). By Lemma E with Psi = R, G0 = G, Y^ = 1 it suffices that the partial sums at r satisfy

    (i) 1/G >= 0,    (ii) R/G >= 0,    (iii) J'/G >= 0.

The upper bound R/G <= 1 needed by Lemma E follows from (i), since G-R = g+h+2(a-g)b+2g(b-h) >= 0.

**5.3 Removing a.** Multiply by 1-zeta:

    (1-zeta)G  = 1 + (1+zeta)b - Y,    Y = S(1+2(b-h)) + 2 zeta^e h >= 0,
    (1-zeta)R  = 1 - zeta^e + (1-zeta)(b-h),
    (1-zeta)J' = 1 - S - (1-zeta)b.

(Here Y is a polynomial, not the constant of Lemma E.) Then apply Lemma `lem:divide` of Section 2.

**5.4 B does not alternate.** beta = b(r) <= .279: if the first shift is >= 3 and the longest border is not constant, b(1) <= (4/27)(4/3); if all
borders are constant, b(1) <= q^m(1-q^m) <= 1/4 (proof of Lemma 1). Then b(r) <= r^(l-1) b(1) <= 1.113/4. Y(r) <= .0323, M <= 1.034.

    (i)   1/G  >= 1 - ((1+rho)beta + rho)M >= .03.
    (ii)  e = 1 means B = x^(l-1)y or its reversal; then b = h = 0 and R/G >= 1 - rho M > 0. For e >= 2: R/G >= 1 - ((1+rho)beta + rho^2 + rho beta)M >= .14.
    (iii) J'/G >= 1 - ((1+rho)beta + S + beta)M >= .26.

**5.5 B alternates,** on two letters y, y', c = p_y p_y' <= 1/4, zeta' = c z^2, sigma = zeta'(r) <= .2591,
b = zeta'+...+zeta'^k, k >= 3, and e >= l-1 >= 6 (or g = h = 0). Multiply also by 1-zeta':

    (1-zeta)(1-zeta')G = 1 + zeta zeta' + zeta' Y - (1+zeta) zeta'^(k+1) - Y =: N.
Here `N = 1+X-Y_1` with `X = zeta zeta' + zeta' Y` and `Y_1 = (1+zeta) zeta'^(k+1) + Y >= 0`; here `Y(r) <= S(r)(1+2 sigma/(1-sigma)) + 2 rho^12 <= .0157`, so `Y_1(r) <= .0225`, `M <= 1.024` and `1 - X M >= .8610` at `l = 7`. The division lemma of Section 2 gives partial sums of `1/N` in `[.860, 1.024]`, and `1/N = 1` up to degree 2.
    (i)   (1-zeta)(1-zeta') = 1-zeta-zeta'+zeta zeta'. Degrees 0, 1, 2: 1, 1-rho, 1-rho-sigma > .23. From degree 3 on: >= .860(1+rho sigma) - 1.024(rho+sigma) >= .18.
    (ii)  (1-zeta)(1-zeta')R = 1 - zeta zeta' - zeta^e(1-zeta') - (1-zeta)zeta'^(k+1) - (1-zeta)(1-zeta')h,   R/G >= .65.
    (iii) (1-zeta)(1-zeta')J' = 1 - 2 zeta' + zeta zeta' - S(1-zeta') + (1-zeta)zeta'^(k+1),   J'/G >= .31.

All bounds improve with l and for smaller p. QED

*Checks.* The numbers were rechecked in exact fractions at `l = 6, 7, 8, 9, 12, 20, 40`; the identities of 5.1 and 5.3 are algebraic, and the inequalities were also tested on 694,304 random pair-law combinations.

---

## 6. Class O: one letter out  [HAND]

*Idea.* If A = T^i X T^m, all overlaps are powers of q = tz with a factor e = p_X/t, and C0 takes the form L(1+w)+2Hz·Phi with explicit
polynomials. Instead of the radius 1/t one uses a slightly larger "floating" ratio beta = t+gH, chosen so that (1-beta z)/C0 has a nonnegative
expansion; then dividing by C0 costs at most a factor beta^-j per shift, and the remaining signs are counted by hand. For the hard sub-case
(case III) a separate exact argument proves that R/C0 is positive. When B is not of the same form (O3) and l >= 7, the one-point test works.

Notation (in this section H = 1-t, not the series H of Section 3.1): t = p_T, k = p_X, kap = k/H in (0,1], h = H/t, e = k/t, q = tz, l = i+m+1,
pi = k t^(l-1), S = e q^l, c = 1/C0.

**Theorem.** Let A = T^i X T^m and let B != A be nonconstant with p(B) = p(A).
(O1) B = T^i' X T^m', every l. (O2) B = T^i' X' T^m', X' != X, every l. (O3) any other B, l >= 7.
Then p_A(n), p_B(n) < 1/2 for all n and every letter law.

By Lemma P (Section 3.2) it suffices to prove **R/C0 >= 0 (infinitely many > 0) and (1 -+ (a-b))/C0 >= 0.**

### 6.1 The floating factor  [HAND]

Let beta = t+gH with 0 <= g < 1, xi = t/beta. Suppose C0 = L(1+w)+2Hz Phi, w a polynomial >= 0 without constant and linear term. Writing
L = (1-beta z)-(1-beta)z,

    (1-beta z) c = 1/(1-X),   [z^(n+1)]X = beta^n { (1-beta)(1+w_[n]) - 2H Phi_[n] } - w_(n+1),   f_[n] = sum_{j<=n} f_j beta^-j.      (1)

If all these are >= 0 (the first is 1-beta > 0) then y := (1-beta z)c has y_n > 0 for all n. Consequences:

    c_(n-j) <= beta^-j c_n;   (f c)_n <= f(1/beta) c_n for polynomials f >= 0;   and f c >= 0 whenever f/(1-beta' z) >= 0 for some beta' in [t,beta].   (2)

A block e(q^(N+1)+...+q^(N+n)) has the value e n at beta = t, and kap xi^N (1-xi^n)/g for g > 0.
**Choice.** For an integer M: if hM <= 1 take g = 0 (beta = t). If hM > 1 let g in (0,1) solve **xi^M = 1-g**, i.e. (1+gh)^M (1-g) = 1 (exists:
derivative hM-1 > 0 at 0, value 0 at 1).

### 6.2 Cases

Put i' = i-s, s >= 1 (swap players if needed); reversal plus swapping maps (i,m; i',m') to (m',i'; m,i). Up to these symmetries:
Case I: i <= m (or m' <= i'). Case II: i' = m; then a = b, trivial. Case III: m < i' < m+s; write i' = m+lam, 1 <= lam < s.

### 6.3 O1, case I  [HAND]

W = a-b = e(q^(m+1)+...+q^(m+s)), R = 1-q^s, C0 = L(1+W)+2Hz q^i W (any k <= H). M = m, 1 <= s <= i <= m. Phi starts after the window of W.
*hm > 1.* In the window (1-beta) = (1-g)H >= kap H xi^m. Afterwards, with x = xi^s >= 1-g, d = 1-x <= g, W = kap(1-g)d/g, one needs
(1-g)+(1-g-2x)W >= 0; if 2x > 1-g it suffices that (1+g-2d)d <= g: for g <= 1/3 the left side increases on [0,g] up to (1-g)g; for g >= 1/3 it is
<= (1+g)^2/8 <= g.
*hm <= 1.* beta = t: 1-kap >= 0 and 1+es-2es >= 0 as es <= 1.
Final signs: R/(1-q) = 1+...+q^(s-1), so R c >= 0 with coefficients > 0. W(1/beta) <= 1 (d <= g, or es <= 1), so (1 -+ W)c >= 0. QED


### 6.4 O1, case III  [HAND]

    a = e sum_{j=1..m} q^(l-j),  b = a+W,  W = e(q^(m+s+1)+...+q^(i'+s)),  eps = e(q^(i'+1)+...+q^(m+s)),  R = 1-q^s-eps,
    C0 = L(1+W)+2Hz Phi,   Phi = q^i' W + a eps + (1-kap) q^(i'+s) eps.

M = m+s. The lowest exponent of Phi is l, the highest of W is i'+s < l, so Phi enters (1) only after the window of W.
*hM > 1.* In the window 1-beta = (1-g)H >= k xi^M. Afterwards put A = xi^m, Lam = xi^lam, Y = xi^s, al = 1-A, d = 1-Y, et = 1-Lam <= d,
1-g = AY, g = al+Ad, rho = al/g, psi = 1-rho. (A, Y are numbers here.) To show (1-g)(1+W) >= 2 Phi; divided by AY/g and by A it is

    d + al/A >= kap et(2 Lam - Y) + 2 Lam (d-et) Pk,   Pk = kap(1-kap psi).

If Pk <= 1/2, the right side is <= et(1+d-2et)+(1-et)(d-et) = d-et^2. If Pk > 1/2 then psi < 1/2, Pk <= 1-psi = rho, and the right side is
<= d+2d(rho-1/2) = d+d(al-Ad)/(al+Ad) <= d+al/A.
*hM <= 1.* beta = t; need 1 >= e lam + 2e(s-lam)(em+1-kap). With mu = hm, sig = hs, mu+sig <= 1, the right side is linear in lam and at most
max(kap sig, 2 kap sig(1-kap sig)) <= 1.
*W.* W(1/beta) = kap(1-g)et/g <= 1 (et <= d <= g), or e lam <= 1. So (1 -+ (a-b))c >= 0.

*R (valid for all h, kap, m).* Put om = 1-kap, del = s-lam >= 1, Hz = hq, kz = eq, and

    F = (1-q)(1+W) - e q^(i'+1),   N = 1+W-2 Phi-kap q^i'.    Then C0 = F - hq N  and  R = F(1+q+...+q^(s-1)) + q^s W.      (3)

[L = 1-q-hq; and e q^(i'+1)(1+...+q^(s-1)) = eps+W.] F = (1-q)(1-th) with th = e(sum_{i'<j<=m+s} q^j + sum_{j>i'+s} q^j) >= 0, so 1/F >= 0.
(In this step F, N, g, G(n) are local names; they are not the series F of Section 2, the floating g, or the polynomial G.)

**Claim.** g := N/F >= 0. More precisely g_n = 1 for n < i' and g_(i'+y) >= om + e min(y,m) for all y >= 0; for y <= i' exactly g_(i'+y) = om+ey.
*Proof.* g = N/(1-q) + th g. With G(n) = sum_{j<=n} g_j (0 for n < 0), and for n = i'+y,

    g_n = om + e min(lam,(y-del)_+) - 2 Phi'_n + e[G(y-1)-G(y-del-1)] + e G(y-s-1),   Phi'_n = sum_{j<=n} Phi_j.      (4)

For n < i' clear. Phi'_n = 0 for y <= m+s. Induction on y.
(a) y <= i': only values g_j = 1, j < i', enter; the e-terms add up to y (cases y <= del, del < y <= s, s < y). So g_n = om+ey.
(b) i' < y <= m+s: the e-terms are >= m. If y <= del: G(y-1) >= i'. If y > del: min(lam,y-del)+G(y-s-1) >= y-del (as y-s-1 < i'), enough if
y-del >= m; otherwise the bracket contains the i'-(y-del) ones with index in [y-del, i'-1], total >= i' >= m.
(c) y = m+s+tau, 1 <= tau <= lam: Phi'_n = e tau, G(y-s-1) = m+tau, so g_n = om+e(lam-tau+m)+e[...] >= om+em.
(d) tau = lam+rho, rho >= 1: Phi'_n = e lam + e^2 Phi2 + om e min(del,rho), Phi2 = sum_{b=1..del} min(m,(rho-b)_+), and
G(y-s-1) = i' + sum_{x<rho} g_(i'+x). So

    g_n = om+em + e{ sum_{0<=x<rho} g_(i'+x) + sum_{0<=j<del} g_(i'+lam+rho+j) - 2 om min(del,rho) - 2e Phi2 }.

All indices are < n, so by induction {...} >= om(rho+del-2 min(del,rho)) + e( sum_{b=1..rho} min(rho-b,m) + sum_{j<del} min(lam+rho+j,m) - 2 Phi2 ) >= 0,
since each of the two sums is >= Phi2 (term by term). QED (Claim)

Hence F c = 1/(1-hq g) >= 0 with all coefficients > 0 (g_0 = 1), and by (3) R c = (F c)(1+...+q^(s-1)) + q^s W c >= 0 with all coefficients > 0.
(Also c = (F c)/F >= 0 again.) QED

### 6.5 O2  [HAND]

For s = 0 (i' = i) a = b, trivial. X, X', T are different, so kap <= 1/2. With f_j = e(q^(l-1)+...+q^(l-j)):
a = f_min(i,m), b = f_min(i',m'), u = f_min(m,i'), v = f_min(m',i).
*Case I.* a = f_i, b = f_i', u = b, v = a: R = 1, C0 = L(1+a+b)+2Hz kap q^(l-1). M = m. In (1): where the windows of a and b overlap the subtracted
term is 2k xi^n <= H xi^m <= (1-g)H; at the end 2 kap xi^(l-1) <= 1-g. a-b = f_i-f_i' has value kap xi^m (1-xi^s)/g <= kap, or es <= 1.
*Case III.* a = u = f_m, b = f_i', v = f_(m+s), R = 1-eps, eps = f_(m+s)-f_i', w = a+b, Phi = kap q^(l-1) + a eps - kap q^(l-m-1) eps (the last term
only helps). M = m+s.
g > 0: windows as before. 2 kap xi^(l-1) <= (1-g)xi^i'; eps <= kap A(d-et)/g <= 1/2, so 2a eps <= a = kap(1-g)Lam al/g; and
(1-g)(w+1-xi^i') >= (1-g)(1-xi^i')(1+kap(1-g)/g) >= (1-g) al kap/g >= a.
g = 0: 2 kap <= 1 and 2a eps <= 2em/2 <= w since e(s-lam) <= kap <= 1/2.
R c = c - eps c >= c/2. b-a has value <= kap. QED

### 6.6 O3, l >= 7  [HAND]

B has at least two letters != T. An overlap with common word O weighs pi/w(O), from either side.
**Facts.**
(i) pi <= pi_l of Section 9.1 (B has no letter more than l-2 times); if B also has one letter out, with main letter U != T, then min(p_T, p_U) <= 1/2
and pi <= 2^-l.
(ii) kap <= min(1, (1-t)/t): for t >= 1/2 the N >= 2 letters != T of B give k t^(N-1) <= (1-t)^N.
(iii) a(1) <= 1/8: with j0 = min(i,m), E = l-1-j0 >= max(3, j0), a(1) = kap t^E (1-t^j0); for t <= 1/2 this is <= 1/8; for t >= 1/2 it is
<= (1-t)t^2(1-t^3) <= .114 for E = 3 and <= (1-t)t^3 <= .106 for E >= 4. The same for b if B has one letter out.
(iv) If the common word contains X, the rest of B is a word Y of weight t^|Y|, not all T (else O1), so some letter != T has probability >= t and
**t <= 1/2**. Then the sum is <= t^n(1+1/4), n = |Y| for the longest such common word.
(v) Constant common words T^1..T^c, c <= l-2: sum kap t^E (1-t^c), E = l-1-c >= 1; <= 1/2 for E = 1, <= 1/4 for E >= 2.
(vi) If n = 1 in (iv), say B = y T^i X T^(m-1), y != T, then the other cross sum is 0, or y = X and it is t^i with i >= m, i >= 3. If E = 1 in (v),
say B = y y' T^(l-2), y, y' != T, the other cross sum is 0 or t^(l-1) (and 0 if t > 1/2).
(vii) If B alternates, every common word has length <= 3, and u, v <= .09.

**t <= 1/2.** (Here pi = k t^(l-1) <= (1-t)t^(l-1) <= 2^-l.) r = 1+2.3 pi: r^2 <= 1.0363, r^(l-1) <= 1.113, r^l <= 1.15.
a <= .1391, b <= .2113 (not alternating) or .3498.
* n = 1: cross sums <= .651 and .132, B not alternating: the three test sums <= .85, .63, .68.
* E = 1: <= .557 and .02: <= .68, .63, .91.
* Otherwise u, v <= .331: u+v+2ab <= .76, a+b+2ab+m(u,v) <= .92, a+b+ab+uv+max(a,b) <= .71 (not alternating), <= .90 (alternating).

**t > 1/2.** Only constant common words. r = 1+2.66 pi (pi <= pi_l): a <= .1585, b <= .2296 or .3712, r^(l-1) <= 1.2682.
* E = 1: one cross sum <= .634, the other 0: <= .76, .65, .97.
* Otherwise u, v <= .317: <= .76, .97, .76 (not alternating), <= .97 (alternating, uv <= .01).

All sums are < 1, so the one-point test holds and M_A, M_B > 0. QED

*Checks.* The series and the inequalities of 6.4 were tested on random O1/O2 configurations for `l = 3..40`, the inequality of 6.4 on a grid, and the case bounds of 6.6 on about 29 million random O3 pair-law combinations for `l = 7..11`; all passed.

---

## 7. Class P: pure slides, l >= 4  [HAND, COMPUTER]

*Idea.* For a pure slide A = T^i Y, B = Y T^i the letter T can be very likely, and then the cross overlap of shift i is heavy. The key is an exact
identity (7.1): C0 = L·G0 + 2S·Psi in which the small number 1-t^i appears as an explicit factor, so that a very likely T costs nothing. Lemma E then
reduces everything to bounds on partial sums of a few quotients over G0. These bounds come from the structure of the shifts of the core of Y
(7.3-7.4); the resulting one-variable inequalities in h = 1-t are certified on cells by a computer with outward rounding (Section 11.1-11.2).

**Theorem.** Let A = T^i Y, B = Y T^i (i >= 1), l >= 4, and let Y contain at least two letters different from T. For every letter law over every
alphabet, p_A(n), p_B(n) < 1/2 for all n. [HAND for the reduction and the bounds; COMPUTER for the final inequalities]

If a = b this is trivial; assume a != b. Lengths l >= 9 are treated uniformly in l (`scripts/uniform.py`: l = 9..40 one by one and one run for all
l >= 41); lengths 4 to 8 pattern by pattern with the same conditions (`scripts/short.py`).

### 7.1 The slide identity  [HAND]

Let T be a letter, t = p_T, q = tz, H = 1-t (in this subsection). Write Y = T^al Y0 T^be with Y0 beginning and ending with a letter != T.
Put w = q^i, sig = 1+q+...+q^(i-1). For a shift d (1 <= d < l) of the core Y0 that is consistent with itself let c_d be the weight of the d new
letters, lam the run of T before the second core and mu the run of T after the first core (d >= |Y0|: both equal the gap). Let P = 0, 1, 2 for
lam < al, al <= lam < al+i, lam >= al+i; Q likewise with mu, be. x_PQ = sum of c_d z^d over the shifts of type (P,Q), P, Q >= 1. Then

    a = x21+x22,   b = x12+x22,   u = w(1+x11+x12+x21+x22) - S sig,   v = w^-1 (x22 + S sig),
    C0 = L G0 + 2S Psi,   G0 = 1+x12+x21+2 x12 x21 - 2 x11 x22,
    Psi = H z sig [1+x11+x12+x21 - w^-1 (1-w) x22 - w^-1 S sig] - x11.

*Proof.* AA needs lam >= al+i, mu >= be; BB needs lam >= al, mu >= be+i; AB needs lam >= al, mu >= be with shift d+i; BA both stronger with shift
d-i. The shifts d in [l-i, l) are missing in u, and d in [l, l+i) appear in v: these are the S sig terms. Insert, use 1-w = (1-q)sig and
1-q = L+Hz; the terms 2x22 and the S^2 terms cancel. QED

### 7.2 Set-up and the sufficient conditions  [HAND]

Now h = 1-t, s = hz(1+q+...+q^(i-1)) (= H z sig), n0 = |Y0|, mu = max(al,be), e = min(al,be). X = x11+x12+x21+x22, Lam = 1+X-v. Since
w v = x22 + S sig (so x22-v = -(1-w)v - S sig), the identity reads

    C0 = L G0 + 2S Psi,  G0 = 1+x12+x21+2x12x21-2x11x22,  Psi = s Lam - x11,  R = (1-w)Lam - x11,  G = G0 - 2S sig Lam.      (1)
    Lam - G0 = x11 + x22 + 2x11x22 - v - 2x12x21.                                                                            (2)

By Lemma E (Section 3.3): if r >= 1+2 pi Y^ r^l and the partial sums at r of Psi/G0 are at most Y^, then f/C0 >= 0 for every f such that f/G0 has
nonnegative partial sums. By Section 3.1 it remains to prove nonnegative partial sums for f = R, 1+a-b, 1-a+b, and (strictly) G; here a-b = x21-x12.
Y^ may depend on the law and the pair.

**Division by G0.** At r put beta = 2x11x22, pr = 2x12x21, alpha = x12+x21+pr, M = 1/(1-beta), C = 1/(1-beta-alpha^2 M), K = alpha C M, all values
at r. If alpha M <= 1 then
(D1) (1/G0)_[n] in [1-alpha M, M];
(D2) if 0 <= g_[n] <= g* for all n, then -K g* <= (g/G0)_[n] <= C g*. (Induction in G0·(g/G0) = g.)
Let th = max_n x11_[n]/s_[n] and eta = max(0, r^i(1-t^i)-1); then s(r) <= 1+eta. Sufficient conditions, from (1), (2), (D1), (D2):

    (Y) (1+eta)(1+K(v+pr)+C beta) + K(1+eta) x11 + eta C x11 <= Y^      gives (Psi/G0)_[n] <= Y^  [Psi = s G0 + s(Lam-G0-x11) - (1-s)x11];
    (J) M(alpha+x12+x21) <= 1                                           gives 1 -+ (a-b);
    (G) 2 pi r^l sig(r)(1 + C(x11+x22+beta) + K(v+pr)) < 1             gives G;
    (R) for n < i:  C(v+pr) + K x22(1+2x11) <= 1;
        for n >= i: C(v+pr) + K x22(1+2x11) + C(tr)^i x11 <= 1-(tr)^i.
        [R = (1-w)(1+x12+x21+x22-v) - w x11,  R/G0 = (1-w)(1+(x22+2x11x22-v-pr)/G0) - w x11/G0.]

In (R) everything is divided by 1-t^i; 1-(tr)^i >= (1-t^i)(1-d), d = t(r-1)r^(l-1)/h, because i h t^i <= t(1-t^i).
Alternatively to (G), Lemma P gives G from R. Sums at r are at most r^(l-1) times the sums at 1; below all sums are at z = 1.

### 7.3 The structure of the shifts  [HAND]

Shifts d of the core Y0 with both P, Q >= 1. *Overlap* shifts: d < n0. *Gap* shifts: d = n0+g, g >= mu, weight kappa t^g, kappa = w(Y0).
**Gap part.** With k = kappa t^mu/h: x11 <= k s termwise, v <= k (exactly (kappa/h)(t^mu - t^(mu+e+i))), x12+x21 <= (kappa/h) t^max(mu,e+i) (one side
only; 0 if mu = e), x22 <= k t^i. v/(1-t^i) <= k(1+e/i), and m h t^m <= 1/e for all m; in general (1+mu)h t^mu <= 1, so
v_gap/(1-t^i) <= (kappa/h)(1+mu)t^mu <= (kappa/h)/h (used in class N).
**Overlap part.** Consecutive shifts multiply the weight by W = weight of the last letters of a border of Y0. W <= 1/4 unless the border is constant,
X^b. The tail of constant borders X^m, ..., X has total W(1+p+...+p^(m-1)) <= 1/4 with W the first of these weights. It has type (1,1) at b < m (and
needs al = be = 0). For a shift of type (1,2), (2,1), (2,2) the d new letters contain T^i. v has no shift whose new letters are all equal: T is
impossible (it would shift the core by -j while A needs +i), and X^j would make both words windows of (T^i X^j)^*, hence a = b.
*Class S:* Y0 = X(T^g X)^k'. All overlap weights are (p t^g)^j, all of one type. al = be gives a = b, so e < mu, hence mu >= 1.
S0: g < mu (no overlap shift counts); S11: mu <= g < e+i (then g >= 1, i >= 2); S12: max(mu,e+i) <= g < mu+i; S22: g >= mu+i (>= 2).
*Class N:* all other Y0. Every overlap shift has at least two new letters != T, so its weight is <= D = max(h^2 t, h^2/4), <= h^2 t if a T occurs,
and kappa/h <= max(h^2 t, 4h^2/27) if Y0 has three letters != T.
N2: two different letters X T^j Z. N0: no counted overlap shift. N1: no (2,2); N1x/N1a: first counted shift (1,1) / (1,2),(2,1); N1t: all borders of
Y0 constant, m >= 2. N2a, N2at: the first counted shift is (2,2) (at: at a constant border, m >= 2). N2b: a (1,1) (x) or (1,2),(2,1) (a) shift precedes
it; then v has >= 3 letters != T, so its first weight is <= max(h^3 t, 4h^3/27), and kappa/h <= h^3 t.
These classes cover every slide pair with a != b.

### 7.4 Bounds for each class  [HAND proofs, COMPUTER evaluation]

For each class an upper bound for th, v, v/(1-t^i), x12+x21, 2x12x21, x11, x22 and w x11/(1-t^i) is used, each increasing in h and in t separately.
The authoritative list is the function `classes` of `scripts/uniform.py` (15 classes: S0, S12.1, S12.2, S11.1, S11.2, N2, N0, N1x, N1a, N1t, N2a,
N2at, N2bx, N2ba, and S22 treated separately). Typical bounds:
S11: th <= t/((1-ht)(1+t)) + k (s has two terms when the first overlap shift, of degree g+1 >= 2, appears); N1x: th <= (4/3)max(ht, h/4) + kappa/h;
N1t: th <= h^(m-1)t(1+...+h^(m-1)) + ..., at most .385 + ....
Write `D = max(h^2 t, h^2/4)`, `D3 = max(h^3 t, 4h^3/27)` and `W = max((4/3) max(t, h/4), 2/(3 sqrt 3))`. Before the proofs we record one structural fact.

*L4 (T-runs in a counted (2,2) block).* Here `mu = max(al,be)` as in Section 7.2. Take a counted overlap shift with `lam >= al+i` and `mu >= be+i`. In the cyclic period the two T-runs are maximal, so they are either disjoint or identical. If disjoint, the block contains `T^(lam+mu)`, so `c_d/t^i <= (letters of the block) t^i`; if identical, the run has length at least `mu+i`, so `c_d/t^i <= (letters) t^mu (other T's of the block)`. In the identical case with `al = be = 0`, a block `X^a T^r` would force either `mu = 0` (not (2,2)) or `Y0` to be a palindrome with `al = be` (hence `a = b`). Thus a (2,2) block with at least two letters has `c_d/t^i <= D`, and one with at least three letters has `c_d/t^i <= D3`.

**Proofs of the class bounds** (the same bounds are encoded in `scripts/uniform.py`; sums at z = 1; h = 1-t, k = kappa t^mu/h; "letter" = letter != T):
* P0. (m+1)h t^m <= h(1+..+t^m) <= 1; m h t^m <= (m/(m+1))^(m+1) < 1/e; m h t^(2m) < 1/(2e); (m+1)/2 · h t^(2m) <= 4/27 (m = 1 is the worst).
* P1. Gap part: v_gap - x22_gap = k z^(n0+mu-1) s exactly, v_gap = (kappa/h)(t^mu - t^(mu+e+i)); x11_gap <= k s; (1-t^(e+i))/(1-t^i) <= 1+e/i.
* P2. c_d'/c_d for consecutive borders O > O' is the weight of the last |O|-|O'| letters of O; they are all equal only if O is constant. So the factor is
  <= 1/4, and <= h max(t, h/4) (one T, or two different letters). From a nonconstant O to X^m, then X^(m-1), ...: total factor
  <= p^m(1-p)(1+..+p^(m-1)) = p^m(1-p^m) <= 1/4, and divided by h <= p^(m-1)(1-p^m) <= 2/(3 sqrt 3) for m >= 2. Hence sums <= (4/3)·first, the rest
  <= first/3, rest/h <= W·first. If X^m (m >= 2) is the first COUNTED border but a nonconstant O exists: first <= c_O p^m(1-p), same bounds.
* P3. pr = 2x12x21: the gap part is on one side only. First shift (1,1): <= 2(D/6)^2; first (1,2): 2(c+x)(c/3-x) <= 2c^2/3. Mixed term 2·ov·gap.
* P4. S0: mu >= 1, e <= mu-1, kappa/h <= h. x11 != 0 forces i > mu-e, i >= 2. S12: g >= mu: k <= h t^(g+mu). S11: i > g-e, so i >= mu-e+1 >= 2,
  1+e/i <= (mu+1)/2; the first overlap shift has degree g+1 >= 2 where s has at least two terms, s >= h(1+t). k' >= 2: kappa/h <= h^2 t^(2g).
* P5. N2b, and N2a/N2at with >= 4 letters in Y0: a (2,2) shift gives a T-run >= max(al,be)+i in Y0, kappa <= h^4 t^(i+mu), so k <= h^3 t and
  v_gap/(1-t^i) <= h^3 t^(i+2mu)(1+e/i) <= h^2 t·(1+mu)h t^(2mu) <= max(h^3 t, 2(4/27) h^2 t). By L4, `c_1/t^i <= D`, so the (2,2) overlap contribution is `<= (4/3)D t^i`; hence for N2a with >= 4 letters `x11 <= rest+k <= c_1 h W + h^3 t <= t D W + h^3 t = th`.
* P6. N2a with exactly 3 letters (Y0 = X T^.. Z T^.. X, the only border is X, two different T-runs; if al = be then x12 = x21 = 0 and a = b, so a != b forces mu >= e+1): kappa <= h^3 t^(2i+mu+e),
  NOT kappa/h <= h^3 t. v <= h^2 t^(i+mu+e)(1+t^(i+mu)(1-t^(e+i))) <= (5/4)h^2 t. x12+x21 <= h^2 t^(4j)(1-t^j) <= (4/27) h^2 t^2, j = min(i, mu-e) (zero if
  mu = e). v/(1-t^i) <= h t + h^2 t^(3e+4)(1+e) <= (7/6) h t. th <= h^2 t^4. x11 <= th only: the bound h t D W + h^3 t fails (about (4/27)h^2 for i h ~ 1).
* P7. N2at: if al = be = 0 then x12 = x21 = 0, a = b; otherwise X^(m-1), ... are not counted. v1 <= p^2 y with a letter or T y != X: <= 4/27, v1/h <= 1/4.
* P8. S22, F = (1-w)^2 v_ov, om = (tr)^i, v1 = p t^(g-i) r^(g+1-i), o = om v1. Group j of F runs through o^(j-1) v1·(1, 1-2om, (1-om)^2); groups do not
  interleave beyond one step because g+1 > i. So -v1 <= F_[n] <= v1, and F_[n] <= v1((1-om)^2+o) for n >= g+1. H = F/G0: |H_[n]| <= v1/(1-al-be), so
  H_[n] <= F_[n] + (al+be)v1/(1-al-be). R/G0 = (1-w) - H - (1-w)k z^(n0+mu-1)s/G0 + (1-w)2x11x22/G0 - w x11/G0.
  In the certified cells the scripts check `2 Y^ pi r^l r^(l-1) t/h < 1`; since `r-1 <= 2 Y^ pi r^l (1+10^-8)`, this gives `tr < 1` and `om = (tr)^i <= 1`. (For `i = 1` in S22, `d` is not checked separately, but the `i1 small n` bound gives `d < 1`.) (In P8, F and H are local names; al, be denote the values alpha, beta at r.)

**Radius.** pi <= max_{2<=j<=l-1} t^(l-j) h^j, with an extra factor (l-2)^(l-2)/(l-1)^(l-1) for j = l-1 (the other letters are then not all equal,
else a = b). r solves r = 1+2 pi Y^ r^l. For the run "all l >= 41" one uses y >= exp(2 l pi Y^ y) >= r^l, with l pi and pi/h bounded by functions
decreasing in l.

### 7.5 S22: the condition (R)  [HAND]

Here v starts with p t^(g-i) z^(g+1-i), and (R) as stated loses too much (for i = 1 the true room is of order h^2). With om = (tr)^i and
v1 = p t^(g-i) r^(g+1-i): the partial sums of F = (1-w)^2 v_overlap lie between -v1 and v1 (lower bound needed, proof P8), and are at most
v1((1-om)^2 + om v1) from degree g+1 on. x12+x21, x11 and the gap part of v start only at degree N = n0+mu > g+1.
* n < N: G0 = 1 up to there; needed 1-om >= v1 (n >= i). For i >= 2 clear from 1-t^i >= h(1+t). For i = 1, x11 = 0, beta = 0, and Y^ = 1.15 h r
  is allowed, so r-1 is of order h pi; since h(1-t^(g-1)) >= h^2 and g h t^(g-1) <= 1 it suffices that 2(1.15) r^(l+1)(pi/h)(t+r^l) <= 1.
* n >= N: the large term v1 has dropped by the factor (1-om)^2 + om v1; the remaining terms are the bounds `i2 R` and `i1 R` of uniform.py
  (for i >= 2 including the term beta·v1; with it the largest value is .656).

### 7.6 The computer check  [COMPUTER]

* `scripts/uniform.py`: conditions (Y), (J), (R) for n < i and n >= i, and (G) (with K(v+pr)), for all 15 classes, l = 9, ..., 40 each and one run for all
  l >= 41; rationals with every operation rounded outward to 2^-70; cells in h covering (0,1) including both ends. 49,622 cells, all pass. Largest
  values: J .9804 (S12.1), R .9984 (S0), S22 i1 Y .9899, all at l = 9.
* `scripts/short.py`: l = 4, ..., 8, every slide pattern (letters up to renaming, x_PQ computed directly from the two words, products of other letters
  bounded by h^m prod (m_i/m)^(m_i)), integers scaled by 2^64 rounded outward; the S22 pairs with k' = 1, i = 1 by the split argument of 7.5.
  838 classes with a != b, 33,538 cells, all of (0,1) certified.

*Searches without a counterexample* (not used in the proof): 1.43 million random pairs (series), a third of them by direct dynamic programming to n = 300; three letters exhaustively for l = 4, 5, 6 at 55 laws; every bound of 7.4 against the true sums on about 2 million pairs.

---

## 8. Class I: impure and twin slides, l >= 7  [HAND, COMPUTER]

*Idea.* An impure slide has new letters T^i but starts with a different word Z of the same weight t^i. Then some letter of Z other than T has
probability >= t, so t <= 1/2. A slide of shift >= 2 therefore weighs at most 1/4, which is all the N0 argument (Section 9) needs. The only new
case is a shift-one twin slide A = yY, B = YT with p_y = p_T; there the words are windows of a periodic sequence, and the one-point test is checked
by splitting according to the period.

It is not true that a cross overlap whose new letters are all `T` forces `A = T^i Y`: with three or more letters one can have `A = UY`, `B = YT` with `p_U = p_T`, and over two letters with different counts the fair coin gives examples. Hence the N0 proof (no slide at all) and Section 7 (pure slides only) leave out pairs in which no letter occurs more than `l-2` times and all slides are impure. Let `(A,B)` be such a pair:
no letter more than l-2 times, a slide, no pure slide. The slide's Z != T^i has w(Z) = t^i, so a letter of Z other than T has probability >= t and
**t <= 1/2**.

* **No cross overlap of shift one.** Every slide weighs t^i <= 1/4 (i >= 2), t^3 <= 1/8 <= 4/27, t^4 <= 1/16 <= 27/256. Lemma 1 and its refinements hold
  verbatim. In the constant-common-word case with a slide, B = y^m T^(l-m) and the sum is t^(l-m)(1-q^m)/(1-q) <= t^2 (l-m >= 3) or <= t/2 (l-m = 2;
  Z then contains a third letter with probability >= t). So the proof of Section 9 applies (both words alternating on the same pair means a = b or
  shift one).
* **Twin slide**, oriented A = yY, B = YT, p_y = p_T = t. pi <= max(2^-l, (l-2)^(l-2)/l^l) [with M copies of y and T together, M >= 2,
  pi <= 2^-M M^M (l-M)^(l-M)/l^l, which is convex in M, so the maximum is at an end; M = 1 is smaller], so l pi <= 7/128 for l >= 7, and l pi <= 1/l
  for l >= 200; r = 1+2.3 pi, r^2 <= 1.0366, r^3 <= 1.0554, r^(l-1) <= 1.1138, r^l <= 1.15 (so 1-r+2 pi r^l = pi(2r^l-2.3) <= 0).
  Let d1 be the first period of Y and j the first shift of the other direction, d = 1+j (A and B are windows of a d-periodic sequence; d = 2 gives
  a = b).
  (a) d1 = 2: then (a != b) the other cross sum is 0 (a common word must begin with y and end with T); v <= tr + t r^(l-1)/3; at most one word
      alternates. Sums <= .845, .714, .989.
  (b) d1 >= 3, and d >= 4 or no other direction: v <= tr + t r^(l-1)/4 [the first border ratio after shift one is <= 4/27, so the rest is
      <= (4/27)(4/3) < 1/4; a constant tail is <= 1/4]; the other common words begin with y and end with T (not constant), first shift >= 3:
      <= .2144; a, b <= .2144. Sums <= .955, .843, .828.
  (c) d = 3: period 3, Pi = weight of a period <= 1/8; shifts in residue classes mod 3 except possibly at l-1 (agreement in two places fixes a
      3-periodic word), weight there <= Pi^2 (a and b then differ only at shift l-1).
      v <= tr/(1-Pi r^3) + r^(l-1)/64, other <= (r^2/4)/(1-Pi r^3) + r^(l-1)/64, a, b <= Pi r^3/(1-Pi r^3) + r^(l-1)/64. Sums <= .977, .811, .728.
  A pure slide can only occur in v and weighs t^j <= 1/8, so "no pure slide" is not needed for twins.

The constants are verified in exact fractions by implib.py [COMPUTER] (its assertion ending in `or True` is vacuous; the real check is r^l <= 1.15).
The constants were also checked by an independent exact recomputation and the case split exhaustively; a random search over about 1.56 million pair-law combinations, `l = 7..12`, gave largest sums `.912 (d = 3), .678, .680, .548 (no shift one)`. [COMPUTER: `scripts/implib.py`]

---

## 9. Class N0: no slide, no letter more than l-2 times, l >= 7  [HAND]

*Idea.* In N0 every letter occurs at most l-2 times, so pi is at most about 4/(e^2 l^2) and the radius r can be taken very close to 1. By Lemma 1 each
overlap sum is at most 1/3 at z = 1, and the refinements give much better bounds once the first shift is >= 3. Plugging the bounds into the
one-point test leaves room in every case; only an alternating word (shift 2) needs a separate treatment, and there the quotient (1-a+b)/E is
handled by collapsing the geometric self-overlap as in Section 5.

Class **N0**: A != B, same length l and probability, no slide, and neither word contains any letter more than l-2 times (so no constant word and no
word with one odd letter). [As Section 8 shows, the argument applies unchanged when all slides are impure of shift >= 2.]

**Theorem.** Let l >= 7 and (A,B) in N0. For every letter law (all probabilities positive; letters not used in A or B may be merged into one), over
every alphabet, p_A(n) < 1/2 and p_B(n) < 1/2 for all n.
**Corollary (biased coin, p != 1/2).** True for every pair of length >= 7 with equal letter counts and no slide. (T^i X T^m against T^j X T^k is always a
slide.) Share of such pairs among all with equal counts, each letter at least twice: 1418/1610 (l = 7), 5824/6251 (l = 8), 23060/23982 (l = 9).

### 9.1 The radius  [HAND]

In N0, pi <= pi_l := (4/l^2)(1-2/l)^(l-2) (maximise prod p_i^(m_i) with all m_i <= l-2). pi_7 <= .015183, pi_8 = .011124.
(a) r = 1+2.66 pi_l. For l = 7: r^2 <= 1.0825, r^3 <= 1.1262, r^4 <= 1.1716, r^6 <= 1.2682, r^7 <= 1.3194. For l >= 8, k pi_l with k = l-4, l-3, l-1, l
is nonincreasing in l, so r^(l-4), r^(l-3), r^(l-1), r^l obey the same four bounds 1.1262, 1.1716, 1.2682, 1.33. Hence 1-r+2 pi r^l <= 0.
(b) If one word alternates: pi <= .008394 (l = 7), pi <= e^(1/l) 2^-l (l >= 8). r = 1+2.3 pi gives r^l <= 1.15, r^2 <= 1.0390, r^3 <= 1.0592,
r^4 <= 1.0797, r^6 <= 1.1217, and 1-r+2 pi r^l <= 0.

### 9.2 Neither word alternates  [HAND]

At r of (a): a, b <= .2296 [first shift 3: (4/27)(1.1262)(1+1.1262/3); first shift >= 4: (27/256)(4/3)(1.2682); constant borders: (4/27)(1.2682)],
u, v <= .3767 [first shift 2: (1/4)(1.0825)(1+1.1716/3); constant common words: 1.2682/4; first shift >= 3 as above].

    u+v+2ab <= .860,   a+b+2ab+2uv/(u+v) <= .942,   a+b+ab+uv+max(a,b) <= .884.   All < 1.

### 9.3 A word alternates  [HAND]

Both on the same two letters: shift one, a slide. At r of (b):
*Only A alternates, letters x, y, c = p_x p_y.* a <= .2598/.7402 = .3510; b <= .2124. u and v cannot both have shift 2 (copies A, B, A at 0, 2, 4 would
force B to alternate), neither has shift 1; constant common words have length 1. So {u,v} <= {.3533, .2124}.

    u+v+2ab <= .715,   a+b+2ab+2uv/(u+v) <= .978,   a+b+ab+uv+b <= .926.

The last one gives nonnegative partial sums of `(1+a-b)/E` (Lemma C). For `(1-a+b)/E` multiply by `1-zeta`, `zeta = c z^2`, `a = zeta+...+zeta^k`, `k >= 3`:

    (1-a+b)/E = [1 - 2zeta + zeta^(k+1) + (1-zeta)b] / [1 + (b+zeta uv) - (uv + zeta^(k+1)(1+b))].

Partial sums of the numerator lie in `[.480, 1.2124]`; `(b+zeta uv)·1.2124 <= .282 < .441 <= .480(1-.081)`. Lemma `lem:divide` applies.
*Both alternate, on different pairs.* c_A+c_B <= 1/4, so a+b <= .3510, ab <= .023; common words have length 1, so u, v <= .119. All three sums are < .75.

### 9.4 End of proof  [PAPER, HAND]

In all cases the test of `prop:test` holds at `r`, and the partial sums of `(1 -+ (a-b))/E` are nonnegative (Lemma C, or Section 9.3). Hence Lemma T gives `R/D > 0`, `G/C_0 > 0`, `R/C_0 >= 0`, and both `(1 -+ (a-b))/D >= 0`. By the definitions, `J/Q = (J/D) K_0 >= 0` and `J'/Q = (J'/D) K_0 >= 0`; `eq:margin` and the reduction of Section 3.1 then give `M_B > 0` and `M_A > 0`. QED

*Checks* (not used in the proof): every inequality was tested numerically: coin `l = 7` exhaustively at ten laws, `l = 8` sampled, fair coin with different letter counts, 3-4 letters with ties, `l <= 14`; 2.6 million pair-law combinations, all bounds respected. Largest values seen: nonalternating `.592/.565/.597`, alternating `.403/.656/.737`.

---

## 10. Short words, 2 <= l <= 6, including the biased coin  [HAND, COMPUTER]

*Idea.* For short words the uniform estimates have no room, but there are only finitely many patterns. Two-letter pairs are reduced, by the
extension lemma (Section 3.4), to the coin (equal counts) or to the fair coin (different counts). The coin is done by the one-point test on
h-intervals in exact arithmetic, and the few h-ranges where the test fails are closed by a rigorous dominant-root certificate and one exact
factorisation. Constant words are done by hand as in Section 5. All remaining pairs with three or more letters are checked by a branch-and-bound
over boxes of letter probabilities in rounded-up fixed point.

**Theorem.** Let 2 <= l <= 6, A != B of length l, p(A) = p(B), any alphabet and any letter law. Then p_A(n) < 1/2 and p_B(n) < 1/2 for all n.
Inputs: the coin theorem of 10.2, Section 7 (pure slides, l >= 4), Section 6 (O1, O2, every l), Section 10.3 (constant word, fair alphabets), and Theorem `thm:main` for the uniform case `h = 1/2`.

### 10.1 The biased coin without slide, l = 4, 5, 6  [HAND, COMPUTER]

Coin p_0 = h in (0,1) (in this subsection h is the coin probability). A != B with the same letter counts (equal probability forces this unless h = 1/2,
which is the fair-coin case of `thm:main`), no slide, neither word constant, a != b.

**Theorem.** p_A(n), p_B(n) < 1/2 for all n, for l = 4, 5, 6 and every h. With Section 9 (l >= 7; pairs in which one word has all but one letter equal are always slides):
**every coin pair without a slide, every length, every bias.** (For l <= 3 there is no such pair.)

**Step 1, one-point test** [COMPUTER: cert56.py, exact fractions]. All test quantities are increasing in the weights, so an h-interval [lo,hi] is
checked with h <= hi, 1-h <= 1-lo, at radii r = 1.01, ..., 1.59. Bisection to width 2^-11.
* l = 6: all 274 pairs (225 classes) certified on all of (0,1).
* l = 5: 54 pairs, certified except 01001/01010, 01010/10010 (h in [.4453, .6919]) and 01010/10001 ([.5234, .6406]), and their complements.
* l = 4: 9 pairs, certified outside a middle range contained in [.31, .69] (the exact ranges are in 10.2).

**Step 2, dominant root** [COMPUTER: tmcert.py, tmrun.py]. If rr is a zero of a polynomial M and M = (1-z/rr)E, then [z^n] N/M = rr^-n·(partial sum
of N/E at rr). First-order Taylor models in h with integer arithmetic and outward rounding; a fixed polynomial approximate inverse of E (degree 90)
and a remainder bound for all n. Certified positive on the full remaining ranges, for all pairs up to reversal and complement:
F, F_A (Section 2), R/T~, (1-a+b)/D, (1+a-b)/D. Then J/Q = (J/D)K_0 >= 0 and M_B = F + 2S(R/T~)(J/Q)V(H-1) >= F > 0; the same for M_A.
8 pairs x 5 series, about 18,000 boxes, none left open except the last two series of 0011/0101 for |h-1/2| < .013 (double root at h = 1/2):

**Step 3, 0011/0101 exactly** [HAND]. The word 0101 has self-overlap c z^2 with c = h(1-h); the other self-overlap and both cross overlaps vanish;
S = c^2 z^4. With s = 1+c z^2 and x = z s,

    D = (1-hx)(1-(1-h)x).    So 1/D = sum e_n x^n,   e_n = sum_(i+j=n) h^i (1-h)^j,   and e_(n+2) >= c e_n.

(1+c z^2)/D >= 0 is clear. (1-c z^2)/D >= 0 since e_(n+2) x^(n+2) >= c z^2 e_n x^n coefficientwise (x^2 >= z^2). These are the two quotients
(1 -+ (a-b))/D. QED (At `h = 1/2` this is the exceptional pair of `sec:short` / `eq:last`, `D = eta^2`.)

### 10.2 Two letters, equal counts (the coin, extended to any alphabet)  [HAND, COMPUTER]

* l = 2, 3: every such pair has a = b (01/10) or is O1 (Section 6).
* Pure slides, l = 4..6: Section 7 (it treats every law directly). Twin or impure slides cannot occur: Z has the counts of T^i.
* No slide, l = 4..6: 10.1 proves the coin (s = 1). For s < 1 one needs the C0 signs where the one-point test fails (where it holds, it transfers by
  Section 3.4). cert56.py gives the h-ranges not covered by the test:
  l = 4: 0011/1010 [.3564, .6436], 0101/0110 [.3135, .6523], 0101/1001 [.3477, .6865], 0110/1001 [.3521, .6479] (and images under reversal,
  complement, swap), 0011/0101 [.3564, .6436]; l = 5: 01001/01010 and 01010/10010 [.4453, .6919], 01010/10001 [.5234, .6406] (and images); l = 6: none.
  c0run.py [COMPUTER: the tmcert.py dominant-root certificate, first-order Taylor models in h, integer arithmetic with outward rounding, 64 boxes per
  range] certifies G/C0, R/C0, J/C0, J'/C0 > 0 on [.35,.65], [.31,.66], [.34,.69], [.35,.65], [.44,.70], [.52,.65], [.44,.70] respectively (the seven
  pairs other than 0011/0101): **no box left open**. These ranges contain the uncovered ones; complement, reversal and swapping A, B map the four
  series to each other. Section 3.4 then gives every s <= 1.
* 0011/0101: a = 0, b = c z^2 (c = p_0 p_1), u = v = 0, S = c^2 z^4. The game depends only on c <= 1/4, so every law equals a coin with h(1-h) = c,
  proved in 10.1 (step 3 for h near 1/2).

### 10.3 Two letters, different counts (the fair coin, extended)  [HAND, COMPUTER]

Here p_x = p_y = p <= 1/2.
* **Constant word** (x^l against a word over {x,y}; l = 2..6, and in fact every l). Put q = 1/p >= 2 and count strings with letters x, y of weight 1 (the counting normalization with L = 1-qz); the same argument then works for real q >= 2:
  J/T~ - 1 = [(q-2)zW/D + 2zb/D + 2Z]/(1-Z-UV) >= 0 (here a = A_* = z+...+z^(l-1), W = 1+a+b), and
  z(1-z) - DU = z(a-z-b) + (zb-S)(a-g) + zg(b-h) + Sh + (1-z)gh + (q-2)zP   (g, h the two cross-overlap polynomials, longer first);
  for b = 0 the right side is (z^2-S)(a-z^(l-1)) + S(g-z^(l-1)) + (q-2)za. All terms have nonnegative cumulative sums (at r = 1) for real q >= 2 (g >= z^(l-1) for
  every real q >= 2: b = 0 with B binary forces different end letters of B). Hence `D_* = DU/z` has constant term one and `(1-z) - D_*` has nonnegative cumulative sums (at r = 1); equivalently `psi = 1 - D_*/(1-z)` has nonnegative coefficients and no constant term, so `1/D_* = (1/(1-z)) * 1/(1-psi) > 0`. Thus `F = (P/z + z^(l-1) R J/T~)/D_* > 0`; also `1/D > 0` (the circle factor `1/(1-z)` for the weight-one letter `y`) and `J/Q >= 1` by Section 5.1 (`p <= 1/2`), hence `R/T~ > 0` and `M_B = F + 2S(R/T~)(J/Q)V(H-1) > 0`.
  For A: from the two expressions of Q one gets **M_A - M_B = 2S (R/D)(a-b) H/Q** (exact identity; it is `2(W_B - W_A)` by `eq:order`), and 1/D >= 0,
  R >= 1, a-b >= 0 coefficientwise (each shift of B weighs p^j as in a), so M_A >= M_B > 0.
  (This covers the four exceptions 000/011, 000/110, 0000/0111, 0000/1110 and their complements, where the C0 signs fail.)
* **Nonconstant pairs**, l = 2..6 [COMPUTER: fairC0.py, tmcert.certify at h = 1/2, exact rational coefficients, outward rounding]. All four C0 signs are
  certified for every nonconstant pair except 001/101, 010/011, 010/110 (double root). For these three [HAND, exact], a or b is z^2/4, the other
  self-overlap and one cross overlap vanish, and C0 = (1-z/2)^2, G = 1+z^2/4, R = 1, J/C0 or J'/C0 = (1+z/2)/(1-z/2), the other = (1+z^2/4)/(1-z/2)^2:
  all positive. This class contains all twin slides over {U,T} (fair binary, extended by unused letters). Section 3.4 gives every s <= 1.

### 10.4 One constant word, B with at least two letters other than x  [HAND, COMPUTER]

If B has m letters x and n = l-m >= 2 others, not all equal, then p^n = w(others) <= (1-p)^n (n-1)^(n-1)/n^n, so p/(1-p) <= C_l := ((l-1)^(l-1)/l^l)^(1/l)
(increasing in n). Bounds used: p <= 1/3, .3464, .3635, .3777, .3895 for l = 2..6 (checked: (p/(1-p))^l >= (l-1)^(l-1)/l^l).
* l = 2: B = yz (two different letters), b = g = h = 0, R = G, C0 = G(L+2S) with 8 pi <= 8/9 < 1, so 1/(1-z+2 pi z^2) > 0; J' = G, so Alice's side follows;
  Bob's side from J/Q >= 1 (Section 5.1, valid for l = 2). Done.
* l = 3..6: the argument of Section 5.1-5.4 with r = 1.12, 1.05, 1.02, 1.01 (1-r+2 pi r^l <= 0 checked), rho = pr, beta >= b(r) from b(1) <= 1/4 (l = 3: one
  border letter), 4/27 (l = 4: shift 3, or alternating yzyz with c = p^2 <= .133), 1/3 (l = 5, 6, Lemma 1), times r^(l-1);
  Y = S(1+2beta) + 2rho^(l+1)/(1-rho), M = 1/(1-Y). Lower bounds for the partial sums of 1/G, R/G, J'/G: l = 3: .0093, .1486, .0285;
  l = 4: .3456, .526, .5455; l = 5: .092, .1924, .1084; l = 6: .1085, .2105, .1483. All > 0. (e = 1 would need B = x^(l-1)y, excluded here.)
  J/Q >= 1 as p <= 1/2. The alternating refinement is not needed.

### 10.5 At least three letters in total, everything else  [COMPUTER]

bb.c enumerates every pair of words of length l = 3..6 as a restricted-growth string over up to 2l letter names with at least three letters in total,
and skips only: a constant word (10.4); both words with l-1 copies of the same letter (O1/O2, Section 6); a = b as polynomials for every law (trivial);
for l >= 4 a **pure** slide (Section 7). **Twin slides and other impure slides are not skipped** (6, 64, 430, 2702 such patterns for l = 3..6). O3 and
N0 pairs are included. For each pattern the one-point test is checked on boxes of the probabilities of the letters that occur (other letters merged
and dropped: they only lower the weights):
* fixed point 2^-44, every product rounded up; the weight of a common word is bounded by min(product of the box upper ends, max over all laws
  prod (m_i/m)^(m_i));
* upper ends are cut to 1 - (sum of the other lower ends); boxes with sum of lower ends > 1, or where the cancelled letter products of A and B cannot be
  equal, are discarded;
* r = 1 + k/400, k = 1..320, with 2 pi r^l <= r-1 checked in rounded-up arithmetic; 2uv/(u+v) rounded up (it increases in u and v);
* first a law-free box (all weights at their maxima), then bisection of the widest coordinate, depth <= 60.
Result (bb_3.txt ... bb_6.txt): l = 3: 46 patterns, 22 without bisection, 583 boxes; l = 4: 1568, 4962 boxes; l = 5: 42281, 4794 boxes; l = 6: 1415458,
17963 boxes; **no failure**. Largest law-free values .605, .635, .993, .987.

### 10.6 l = 2  [HAND]

Nonconstant words of length 2 have no self-overlap, so a = b = 0 unless a word is constant: two constant words give a = b; one constant word is 10.3
(B over {x,y}, fair) or 10.4.

---

## 11. Computer parts

The scripts are in `scripts/` next to this document. Python scripts use exact fractions or integers (except where a remark says that a run is only a pre-screen); `bb.c` uses fixed-point integers rounded upward. Run them from the `scripts/` directory; `scripts/RUN-COMMANDS.txt` records the commands. The SHA-256 values below were computed on 18 December 2026.

| script | certifies | arithmetic | command | stored output |
|---|---|---|---|---|
| `uniform.py` | Section 7.6: conditions (Y), (J), (R), (G) and S22, 15 classes, `l = 9..40` each and all `l >= 41` | fractions, every result rounded outward to `2^-70`; radius verified `r >= 1+2 pi Y^ r^l`; tail via `y >= exp(2 l pi Y^ y)` | `python3 uniform.py 9 40 100` (49,622 cells, all pass) | `uniform.out` |
| `short.py` | Section 7.6: every slide pattern `l = 4..8` (x_PQ computed from the words), all of `(0,1)` | integers scaled by `2^64`, products and quotients rounded outward | `python3 short.py 4,5,6,7` (4+22+70+206 classes, 170+888+2800+8240 cells); `python3 short.py 8` (536 classes, 21,440 cells); 838 / 33,538, all pass | `short4-7.out`, `short8.out` |
| `bb.c` | Section 10.5: one-point test for all patterns with `>= 3` letters, `l = 3..6` | fixed point `2^-44`, rounded up | `gcc -O2 bb.c -o bb; ./bb l` (each length under a second) | `bb_3.txt` ... `bb_6.txt` |
| `cert56.py` | Section 10.1 step 1 and the uncovered ranges of 10.2 | exact fractions | `python3 cert56.py` | `cert56_final.out` |
| `tmcert.py` | library: dominant-root certificate with first-order Taylor models in `h` | integers scaled by `2^150`, every rounding added to the error term | imported | - |
| `ivcert.py` | library: interval version of the same certificate, series construction | integers scaled by `2^160`, outward rounding | imported | - |
| `tmrun.py` | Section 10.1 step 2: `F`, `F_A`, `R/T~`, `(1-+(a-b))/D` for the 8 coin pairs on their ranges | via `tmcert` | `python3 tmrun.py` | `tmrun_final.out` |
| `c0run.py` | Section 10.2: the four `C_0` signs for 7 coin pairs on their ranges | via `tmcert` | `python3 c0run.py` | `c0run.out` |
| `fairC0.py` | Section 10.3: the four `C_0` signs at `h = 1/2`, all fair binary pairs with different counts, `l = 2..6` (1210 pairs up to complement, including those with a constant word) | via `tmcert`; a floating pre-screen to degree 60 only marks candidates for failure | `python3 fairC0.py` | `fairC0.txt` |
| `constshort.py` | Section 10.4: the bounds on `p`, the radii, and the three lower bounds for `l = 3..6` | exact fractions | `python3 constshort.py` | - |
| `implib.py` | Section 8: the `pi` bound for `l = 7..199`, radius powers, and the case sums (a), (b), (c) | exact fractions | `python3 implib.py` | - |

SHA-256 of the certificate scripts:

    uniform.py      884454005a53e04837f066eef428e7e515e242f91c37686253c9008104d6cd1d
    short.py        81b4fb653bc809bee6547e3ff2cc183e642dda6487ad7587981c2976576e063e
    bb.c            0e1309fdf89f24af9fd13011ef987caf70c37573d18450880ccd1833cfee50dd
    cert56.py       481d1ef9daca6e8694d7a510cf26c8dc0fb89a0f3c430575f00bb3533dd4fc5e
    tmcert.py       2a6c99101c2b469e4c4d1fa5f35c04169dda73f60575d0c706d177c381c3d50d
    ivcert.py       e991fd34256f68c4d130a9a72977d0fd7ab6ea03d74a9932ff5103bb84dcdc3b
    tmrun.py        583fb6f5d10099614fd63005822b4bc32bb3841f346bfe695730c4bfcd4d69c1
    c0run.py        b0444f69987c87bc91c2857b039f444a565f1705be9b95a606a15e2cc5b2be3e
    fairC0.py       5d4db206be03a4368ae0d95cb2fbd8a75bf50b08dd6372f30686e323e73ec6c2
    constshort.py   1a6ee82ca0d1873ebf7062d1fd660e69f09fbad4b674cfd3a78abfc2a17f2730
    implib.py       87ea611c2d2bf99c808bd08b9bafb7e3fb4679b55bbf07fcfd58d2784dc1186c

**What is by hand and what is computer-certified, by class.**
* Sections 3, 4, 5, 6, 9: by hand (numbers in 5 are also checked in exact fractions).
* Section 7: identity, reduction, class structure and the proofs P0-P8 of the class bounds by hand; the final inequalities in `h` by `uniform.py` and `short.py`.
* Section 8: by hand, constants in exact fractions (`implib.py`).
* Section 10: 10.1 steps 1-2 computer, step 3 by hand; 10.2 computer (`cert56.py`, `c0run.py`) plus hand reduction of 0011/0101; 10.3 constant word by hand, nonconstant pairs computer (`fairC0.py`) plus three pairs by hand; 10.4 by hand with exact fractions (`constshort.py`); 10.5 computer (`bb.c`); 10.6 by hand.

---

## 12. Completeness tables

**2 <= l <= 6** (pairs `A != B`, `p(A) = p(B)`)

| class | where |
|---|---|
| `a = b` (including two constant words, `l = 2` nonconstant) | trivial (tie), Section 3.1 |
| one constant word, `B` over `{x,y}` (fair, any `s`) | 10.3 |
| one constant word, `B` with `>= 2` letters `!= x` | 10.4 |
| both one odd letter, same majority letter (O1, O2) | Sections 6.3-6.5 |
| two letters, equal counts, pure slide, `l >= 4` | Section 7 (`short.py`) |
| two letters, equal counts, no slide, `l = 4..6` | 10.1 + 10.2 |
| two letters, equal counts, `l = 2, 3` | trivial or O1 |
| two letters, different counts, nonconstant (including twin slides) | 10.3 (`fairC0.py`) |
| `>= 3` letters, pure slide, `l >= 4` | Section 7 (`short.py`) |
| `>= 3` letters, all others (N0, O3, twin and impure slides) | 10.5 (`bb.c`) |

**`l >= 7`**

| class | where |
|---|---|
| `a = b` | trivial, Section 3.1 |
| one constant word | Section 5 |
| one odd letter, O1, O2, O3 | Section 6 |
| no letter `> l-2` times, no slide (N0) | Section 9 |
| pure slide (then `Y` has `>= 2` letters `!= T`) | Section 7 (`uniform.py` for `l >= 9`, `short.py` for `l = 7, 8`) |
| slides, none pure (including twin slides) | Section 8 |

*Random searches* (not part of the proof): about 500,000 random games, 2-5 letters, `l = 2..12`, to `n = 120`, found no failure; the searches of Sections 7 and 9 are listed there.
