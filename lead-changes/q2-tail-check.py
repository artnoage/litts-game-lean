"""Verify the two length-12 examples in 'Finite-horizon win probabilities in Litt's game'.

Run with Python 3.10+ and its standard library. All inequalities are exact.
See q2-exact-six-codex.md for why the checks settle every horizon.
"""
from fractions import Fraction
from math import prod
from itertools import zip_longest

A, B = "100111111100", "111100001111"
CASES = {
    Fraction(6182, 17929): (20, 26, 27, 29, 30, 2216, 4778),
    Fraction(281, 815): (20, 26, 28, 29, 30, 34),
}


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def plus(*polys):
    return [sum(row) for row in zip_longest(*polys, fillvalue=0)]


def times(*polys):
    result = [1]
    for poly in polys:
        terms = [0] * (len(result) + len(poly) - 1)
        for i, a in enumerate(result):
            for j, b in enumerate(poly):
                if a and b:
                    terms[i + j] += a * b
        result = terms
    return result


def value(poly, z):
    return sum(a * z**i for i, a in enumerate(poly))


def norm(poly, r):
    return value([abs(a) for a in poly], r)


def diff(poly):
    return [i * a for i, a in enumerate(poly) if i]


def model(bias):
    letters = {"0": bias, "1": 1 - bias}

    def weight(word):
        return prod(letters[c] for c in word)

    def overlap(x, y):
        return [0] + [
            weight(y[-j:]) if x[j:] == y[:-j] else 0 for j in range(1, len(y))
        ]

    p = weight(A)
    require(p == weight(B), "unequal word weights")
    a, b = overlap(A, A), overlap(B, B)
    u, v = overlap(A, B), overlap(B, A)
    L, S = [1, -1], [0] * len(A) + [p]
    W = plus([1], a, b)
    R = plus(W, times([-1], plus(u, v)))
    d = plus(a, times([-1], b))
    G = plus(W, times([2], a, b), times([-2], u, v))
    C = plus(times(L, G), times([2], S, R))
    Qplus = plus(times(L, plus(times(W, W), times([-4], u, v))), times([4], S, R))
    E = times([2], S, R, d)
    return p, u, v, d, C, Qplus, E


def tail(bias, data):
    p, u, v, d, C, Qplus, E = data
    # Finite decimals in the proof are rational numbers.
    q = Fraction
    r, right = q("1.08"), q("1.002")
    for poly, bound in [(C, q("0.04")), (Qplus, q("0.07"))]:
        require(norm(plus(diff(poly), [1]), r) < q("0.6"), "derivative estimate")
        require(norm(plus(poly, [-1, 1]), r) < bound, "outer circle estimate")
    require(norm(E, r) < q("0.00005"), "numerator bound")
    require(norm(plus(u, v), right) < q("0.5"), "cross overlaps")
    require(p > q("0.0004"), "word weight")
    require(value(C, q("1.0009")) > 0 > value(C, q("1.001")), "C root")
    require(value(Qplus, q("1.001")) > 0 > value(Qplus, right), "Q+ root")
    g = d[8:]
    require(not any(d[:8]) and len(g) == 4 and g[2] < 0 and g[3] < 0, "cubic shape")
    require(value(diff(g), right) > 0, "cubic monotonicity")
    first = bias == q(6182, 17929)
    if first:
        require(value(g, 1) < 0 < value(g, q("1.0001")), "cubic root")
    else:
        require(value(g, 1) > 0, "cubic sign")

    # The positive mass on this one short interval dominates the outer contour.
    left, end = q("1.0003"), q("1.0004")
    require(value(g, left) > q("1e-9"), "lower bound on d")
    require(q("0.0005") < value(C, end) < value(C, 1) < q("0.001"), "C on interval")
    require(value(Qplus, 1) < q("0.002"), "Q+ on interval")
    filter_min = 1 / end - 1 / q("1.0009")
    if first:
        filter_min *= 1 / q("1.0001") - 1 / left
    require(filter_min > q("1e-8"), "filter lower bound")
    s_max = q("0.002")
    require((end - 1) * q("0.002") < s_max**2, "root bound")
    require(4 * s_max * (q("0.001")**2 + s_max**2) < q("1e-6"), "density denominator")
    mass = (end - left) * q("0.0004") * q("1e-9") * q("0.0005") * q("1e-8") / q("1e-6")
    require(mass >= q("1e-22") > 4 * (end / r)**1000, "tail error")


def divide(a, b):
    quotient, remainder = divmod(a, b)
    require(remainder == 0, "unexpected nonintegral coefficient")
    return quotient


def leads(bias, data, horizon):
    """Yield W^n times the probability lead, an integer at every step."""
    *_, C, Qplus, E = data

    def scale(poly):
        return [divide(t.numerator * bias.denominator**i, t.denominator)
                for i, t in enumerate(poly)]

    # Substitute z -> W z, with W the common denominator of the two letter weights.
    Y = scale(times([1, -1], Qplus))
    C, E = scale(C), scale(E)
    H = plus(times(C, C), times([-1], Y))
    k = next(i for i, h in enumerate(H) if h)
    EC = times(E, C)
    # 2 Y Z' + Y' Z = 0 for Z = 1/sqrt(Y). H F = E (C Z - 1).
    # At step i the highest index of F determined so far is i-k.
    size = 1 + max(map(len, [Y, EC, H]))
    z, f = [0] * size, [0] * size
    z[0] = 1
    for i in range(horizon + k + 1):
        if i:
            s = sum((j - 2*i) * y * z[(i-j) % size]
                    for j, y in enumerate(Y) if y and 0 < j <= i)
            z[i % size] = divide(s, 2*i)
        t = sum(c * z[(i-j) % size] for j, c in enumerate(EC) if c and j <= i)
        if i < len(E):
            t -= E[i]
        if i < k:
            require(t == 0, "coefficient before initial power of H")
            continue
        t -= sum(h * f[(i-j) % size] for j, h in enumerate(H) if h and k < j <= i)
        f[(i-k) % size] = divide(t, H[k])
        yield f[(i-k) % size]


def check(bias, expected):
    data = model(bias)
    tail(bias, data)
    runs, last = [], 0
    for n, x in enumerate(leads(bias, data, 6000)):
        sign = (x > 0) - (x < 0)
        if n == 1000:
            require(sign == (-1 if len(expected) == 7 else 1), "tail starting sign")
        if sign and sign != last:
            runs.append((n, "A" if sign < 0 else "B"))
            last = sign
    require(runs == [(n, "AB"[i % 2]) for i, n in enumerate(expected)], "run list")
    print(f"P(0) = {bias}, first strict lead and changes through n = 6000")
    print("  " + ", ".join(f"{letter} at {n}" for n, letter in runs))
    print(f"  Tail inequalities verified. Total changes = {len(runs) - 1}.")


if __name__ == "__main__":
    for bias, expected in CASES.items():
        check(bias, expected)
