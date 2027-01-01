"""Exact two-centre certificate for three_rectangles.tex. No external packages."""

from collections import Counter
from fractions import Fraction as F
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

K = F(11, 25)
h = F(1, 2)
J = 3 * K / 2


def root(a):
    """Lower bound for a square root. The endpoint inequalities are rechecked."""
    return F(isqrt((a * 10**18).__floor__()), 10**9)


def chord(A, t, z, q, v0):
    # The two endpoints (t,r) and (V,q) must belong to the closed disk.
    if A <= (z - q) ** 2 or 2 * A <= (z + K - t) ** 2:
        return None
    V = max(v0, K + q - root(A - (z - q) ** 2))
    r = max(F(0), (z - K + t - root(2 * A - (z + K - t) ** 2)) / 2)
    if V >= t or r >= q:
        return None
    assert 0 <= r < q <= z and v0 <= V < t <= K
    assert (K - t + r) ** 2 + (z - r) ** 2 <= A
    assert (K - V + q) ** 2 + (z - q) ** 2 <= A
    return r, (q - r) / (t - V)


def check(x, X, t, T, D, Z, target, A):
    # Lower and upper endpoints of x, t and D. Contract only by necessary tests.
    b = 4 * target / (X * (1 - X))
    t = max(t, b)
    if t > T:
        return "domain"
    c = target / (x * (h - x)) if x >= h / 2 else 16 * target
    M = T + (1 - b / T) * (h - T)
    if M < c:
        return "domain"
    d = 1 - t - (h - t) / x
    L = b / 4
    if d <= 0:
        return None
    assert b > J / 2 and d < 1
    D = max(D, d + (L - K * (T - b) / (4 * (2 * T - J))) / T)
    if D > Z:
        return "mass"
    assert D > d
    o = max(J - t, min(T, (1 - A - 2 * t) / (2 * (1 - 2 * t))))
    W = T - (T - b) / min(1, 2 * (1 - Z)) if Z < 1 else -1
    if W > o:
        return "second"
    P = min(1 - b / T, (Z * T + (1 - Z) * o - b) / o)
    if P < 0:
        return "mass"

    # Lower bounds from the exterior of the first rectangle.
    e = x / (1 - x)
    E = X / (1 - X)
    G = (2 * M - 3 * b / 2) / e
    N = (max(0, K - e) + max(0, 2 * T - K - e)) / 2
    O = c * (1 - T) - (1 - c) * max(0, K - e)
    for p in (min(D, h), min(D, F(9, 20))):
        f = min(
            G, *[(b / 2 - p * (K - a)) / (a + (1 - 2 * p) * E) for a in (2 * t - K, K)]
        )
        if f >= 0:
            O = max(O, b / 2 + f * (e - T) - (G - f) * N)
    q = K - t
    base = o + P * (h - o)
    assert q <= o <= T
    if O > base - D * (o - q):
        return "outside"
    if O + L > base + Z * (T - o) - d * (T - q):
        return "centre"
    if W <= J - t:
        return None

    # W guarantees a mixed vertex disjoint from the first centre.
    z = 1 - t - W
    Q = K - W
    v0 = max(J - W, z)
    joint = chord(A, t, z, Q, v0)
    if joint is not None:
        r2, slope2 = joint
        coeff = max(0, slope2 - 1, (z - r2) / (t - v0) - 1, (h + z - r2) / t - 1)
        f = min(G, b / (2 * (K + E)))
        B = b / 2 + f * (e - o) - (G - f) * (max(0, K - e) + max(0, 2 * o - K - e)) / 2
        if B + O > T + r2 + coeff * (T - b):
            return "both"

    single = chord(A, t, z, q, J - W)
    if single is None:
        return None
    r, slope = single
    Delta = (T - b) / min(1, 2 * D)
    cap = min(q, r + slope * Delta)
    if O > base - D * (o - cap):
        return "triple1"
    if O + L > base + Z * (T - o) - d * (T - r) + max(0, d * (1 + slope) - D) * Delta:
        return "triple2"
    return None


def run(target, eps, expected, limit):
    A = K * (1 - 2 * K) - eps
    xmin, xmax, tmin = F(19, 100), F(401, 1000), F(331, 1000)
    assert xmin * (1 - xmin) < 8 * target
    assert xmax * (h - xmax) < 2 * target
    assert 4 * target / (xmax * (1 - xmax)) > tmin > J / 2
    stack = [((xmin, tmin, F(0)), (xmax, K, F(1)), 0)]
    stats = Counter()
    depth = 0
    while stack:
        lo, hi, n = stack.pop()
        result = check(lo[0], hi[0], lo[1], hi[1], lo[2], hi[2], target, A)
        if result:
            stats[result] += 1
            depth = max(depth, n)
            continue
        if n >= 55:
            raise ArithmeticError((lo, hi, stats))
        i = (n + 2) % 3
        mid = (lo[i] + hi[i]) / 2
        assert lo[i] < mid < hi[i]
        stack.append((lo[:i] + (mid,) + lo[i + 1 :], hi, n + 1))
        stack.append((lo, hi[:i] + (mid,) + hi[i + 1 :], n + 1))
    labels = (
        "domain",
        "mass",
        "second",
        "outside",
        "centre",
        "both",
        "triple1",
        "triple2",
    )
    counts = tuple(stats[tag] for tag in labels)
    print(target, eps, counts, sum(stats.values()), depth, flush=True)
    assert counts == expected and sum(counts) == sum(stats.values()) and depth == limit


if __name__ == "__main__":
    run(F(999, 50000), F(0), (118, 767, 81, 150, 972, 521, 232, 3604), 29)
    run(F(1999, 100000), F(1, 2000), (126, 1094, 71, 163, 1200, 972, 304, 5451), 33)
    print("PASS")
