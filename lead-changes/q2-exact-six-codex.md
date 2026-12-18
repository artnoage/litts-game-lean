# Exactly five and six changes of leader

Consider the two words $A=100111111100$ and $B=111100001111$ on a biased coin.
At each horizon compare the two probabilities of a strict win, counting overlapping
occurrences. Ignore horizons at which these probabilities agree.

| Probability of 0 | First strict lead | Subsequent changes | Total |
| --- | --- | --- | --- |
| $6182/17929$ | A at 20 | B at 26, A at 27, B at 29, A at 30, B at 2216, A at 4778 | 6 |
| $281/815$ | A at 20 | B at 26, A at 28, B at 29, A at 30, B at 34 | 5 |

The last two changes in the first row occur much later than the initial four.
To know that the table is complete, we bound the number of changes still possible
after toss 1000. The first row uses its entire allowance of two. In the second
row a positive difference forces B to stay ahead.

Run [the verification script](q2-tail-check.py) from the repository root with
Python 3.10 or later. It uses only the standard library.

```sh
uv run --offline --no-project python -B lead-changes/q2-tail-check.py
```

The script verifies the two sequences through horizon 6000 by integer arithmetic.
It separately checks the rational inequalities used below. The analytic tail
argument explains why these finite checks suffice for all horizons.

## Generating function and exact coefficients

Use probability normalization and let $p$ be the common word probability.
For words $X,Y$, the overlap at shift $j$ contributes the probability of the last
$j$ letters of $Y$ if $X$ without its first $j$ letters equals $Y$ without its
last $j$ letters. Use shifts $1$ to $11$. Denote the four resulting polynomials
for $AA,BB,AB,BA$ by $a,b,u,v$. In the notation of the paper put

$$
\begin{aligned}
L&=1-z,\qquad S=pz^{12},\qquad d=a-b,\qquad W=1+a+b,\\
R&=W-u-v,\qquad G=W+2ab-2uv,\\
C_0&=LG+2SR,\qquad Q_+=L(W^2-4uv)+4SR,\\
Y&=LQ_+,\qquad Q=\sqrt Y,\qquad Q(0)=1,\qquad E=2SRd .
\end{aligned}
$$

The ordering identity gives the generating function for the probability lead
$f_n=p_B(n)-p_A(n)$,

$$
F=\frac{E}{Q(C_0+Q)}.
$$

To compute many coefficients without summing a long convolution at each step,
write $Z=1/Q$ and $H=C_0^2-Y$. Direct differentiation and rationalization give

$$
 2Y Z'+Y'Z=0,\qquad HF=E(C_0Z-1).
$$

For a law with denominator $m$, substitute $mz$ for $z$ throughout. This gives
integer polynomials, and the new coefficients of $F$ are $m^nf_n$. Start with
$Z_0=1$ and compute

$$
 2i Z_i=\sum_{1\le j\le i}(j-2i)Y_j Z_{i-j}.
$$

With $k$ the least index such that $H_k\ne0$, the equation for $HF$ at degree
$i\ge k$ determines the coefficient of $F$ at $i-k$. All divisions are checked
for zero remainder. The program stores only the bounded number of previous
coefficients needed by these two recurrences.

## Why the real cut is enough

All finite decimals below denote exact rationals. For $r=1.08$ write
$\|P\|_r=\sum_i |P_i|r^i$. For either law substitution gives

$$
\begin{aligned}
 \|C_0'+1\|_r,\ \|Q_+'+1\|_r&<0.6,\\
 \|C_0-L\|_r&<0.04,\qquad \|Q_+-L\|_r<0.07,\qquad \|E\|_r<0.00005 .
\end{aligned}
$$

Thus $\Re C_0'$ and $\Re Q_+'$ are strictly negative throughout the disc.
Both polynomials decrease on the real axis. Their respective zeros $c,b_0$
satisfy $1.0009<c<1.001<b_0<1.002$ by evaluation at these endpoints.

In the upper half-disc both polynomials have negative imaginary part by
integration on vertical segments. The product of the principal roots of $L$
and $Q_+$ also has negative imaginary part. This product gives $Q$ by
continuation from zero, so $C_0+Q$ cannot vanish there or in the lower half-disc.
Across the real axis past $b_0$ the two continuations agree, with both $Q$ and
$C_0$ negative. To the left of $1$ both are positive. Thus the only cut needed
is $[1,b_0]$, with no further pole. On this interval $R>1/2$ by the bound
$\|u+v\|_{1.002}<1/2$.

On $|z|=r$, we have $|L|\ge0.08$, $\Re(C_0/L)>1/2$ and $|Q_+|>0.01$.
The ratio $Q/L$ has positive real part, as follows by dividing the two
principal square roots in either half-plane and taking limits on the real
axis. Hence $|C_0+Q|>0.04$, $|Q|>0.02$, and $|F|<1$.

## Removing the sign changes of the density

Write $d(t)=t^8g(t)$. The quadratic and cubic coefficients of the cubic $g$
are negative and $g'(1.002)>0$, so $g$ increases throughout the cut.
In the first row $g(1)<0<g(1.0001)$, giving a zero $a_0$ between those
arguments. In the second row $g(1)>0$. Use the polynomial

$$
J(X)=
\begin{cases}
 -(X-1/c)(X-1/a_0)&\text{in the first row},\\
 X-1/c&\text{in the second row}.
\end{cases}
$$

The product $d(t)C_0(t)J(1/t)$ is nonnegative on the cut. For the forward
shift $(\mathcal E f)_n=f_{n+1}$, the coefficient contour applied to
$J(\mathcal E)f$ inserts the factor $J(1/z)$. Put $s(t)=\sqrt{(t-1)Q_+(t)}$.
On the upper side $Q=-i s$. Moving the contour to the cut and the outer
circle therefore gives

$$
(J(\mathcal E)f)_n=\int_1^{b_0} t^{-n-1}
 \frac{2p t^{12} R(t)d(t) C_0(t)J(1/t)}
 {\pi s(t)(C_0(t)^2+s(t)^2)}\,dt+e_n,\qquad |e_n|\le4r^{-n}.
$$

Here $\pi$ is the circle constant. The error follows from $|J(1/z)|\le4$
on the outer circle. The endpoints have at worst inverse square-root growth.

To get an explicit lower bound, keep just $1.0003\le t\le1.0004$.
Substitution, monotonicity and the root intervals give

$$
 d(t)>10^{-9},\quad 0.0005<C_0(t)<0.001,\quad
 0<Q_+(t)<0.002,\quad |J(1/t)|>10^{-8}.
$$

Also $p>0.0004$, $s(t)<0.002$ and $\pi s(t)(C_0(t)^2+s(t)^2)<10^{-6}$.
The contribution from this interval alone is at least
$10^{-22}(1.0004)^{-n}$. This exceeds $4(1.08)^{-n}$ for every $n\ge1000$,
as one checks at 1000 and then by the ratio of the two bounds.

## Counting the remaining changes

Consequently $(J(\mathcal E)f)_n>0$ for all $n\ge1000$.
Taking $f_{n+1}-f_n/x$ for $x>0$ can remove at most one sign change.
Indeed, successive alternating nonzero values of $x^n f_n$ force alternating
increments in the disjoint intervals between them. The increments have the
signs of the stated differences.

The first row therefore allows at most two changes on this tail. Both have
already occurred by 4778. In the second row $f_{n+1}>f_n/c$ and the exact
calculation gives $f_{1000}>0$. It follows by induction that the second row
has no further change.
