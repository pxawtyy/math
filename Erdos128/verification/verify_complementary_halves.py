"""Exact certificate for complementary_halves.tex. No external packages."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

h = F(1, 2)
tau = F(1, 50)


def check(lo, hi, K, U, eps):
    x, t = lo
    X, T = hi
    b = 4 * tau / (X * (1 - X))
    t = max(t, b)
    if t > T:
        return "domain"
    c = tau / (x * (h - x)) if x >= h / 2 else 16 * tau
    M = T + (1 - b / T) * (h - T)
    if c > M:
        return "domain"

    e, E = x / (1 - x), X / (1 - X)
    d, z = h - (h - t) / e, h - (h - T) / E
    q, L = K - t, b / 4
    gap = b + 2 * t - 2 * K
    if d <= 0 or gap <= 0:
        return None
    assert 0 < d <= z <= h and 0 <= q < t <= T <= h
    # Bound overlap outside the group and internal cost of the exterior.
    v = T - b
    C = K * v / (2 * (gap + v))
    A = (min(U, 1 - t) * (1 - 2 * t) + eps) / (4 * e)

    # The case D <= d_actual must be excluded before using group means.
    if L <= C and L <= A + z * q + 2 * (C - L) / K * max(0, h - q - L / (1 - d)):
        return None
    if A + z * q < L:
        return "opposite"

    O = c * (1 - T) - (1 - c) * max(0, K - e)
    if O + L > M - d * (T - q):
        return "centre"

    # H is a lower bound on the conditional mean exterior contact.
    H = max(0, (L - A) / z, T - (M - O - L) / d)
    for _ in range(4):
        if H > q:
            return "trim"
        w = max(0, (L - C) / (T - H))
        if d + w > 1:
            return "mass"
        gamma = min(w, (1 - K) / (2 * E))
        f = e * gamma / (1 - t)
        assert 0 <= f <= h
        H = max(H, (L - A * (1 - 2 * f)) / ((z + gamma) * (1 - f)))
    return "trim" if H > q else None


def run(lower, upper, defect, expected, height):
    R, U, eps = F(lower, 1000), F(upper, 1000), F(defect, 1000)
    K = 1 - R
    assert 0 < R <= U <= 1 and (eps == 0 or R >= h)
    xmin, xmax, tmin = F(19, 100), F(2, 5), F(1, 3)
    assert xmin * (1 - xmin) < 8 * tau
    assert xmax * (h - xmax) == 2 * tau
    assert 4 * tau / (xmax * (1 - xmax)) == tmin > K / 2
    stack = [((xmin, tmin), (xmax, min(K, h)), 0)]
    stats = Counter()
    depth = 0
    while stack:
        lo, hi, n = stack.pop()
        tag = check(lo, hi, K, U, eps)
        if tag:
            stats[tag] += 1
            depth = max(depth, n)
            continue
        if n >= 44:
            raise ArithmeticError((lo, hi, stats))
        i = n % 2
        mid = (lo[i] + hi[i]) / 2
        assert lo[i] < mid < hi[i]
        stack.append((lo[:i] + (mid,) + lo[i + 1 :], hi, n + 1))
        stack.append((lo, hi[:i] + (mid,) + hi[i + 1 :], n + 1))
    counts = tuple(stats[k] for k in ("domain", "opposite", "centre", "mass", "trim"))
    print(R, U, eps, counts, sum(counts), depth, flush=True)
    assert sum(stats.values()) == sum(counts)
    assert counts == expected and depth == height
    return sum(counts)


if __name__ == "__main__":
    bands = (
        (498, 500, 0, (23, 27, 169, 0, 469), 20),
        (500, 502, 3, (23, 32, 175, 0, 464), 21),
        (502, 508, 3, (24, 26, 76, 0, 217), 17),
        (508, 520, 3, (18, 20, 32, 0, 81), 14),
        (520, 550, 3, (15, 12, 16, 0, 38), 11),
        (550, 1000, 3, (7, 6, 6, 0, 16), 9),
    )
    assert bands[0][:3] == (498, 500, 0) and bands[-1][1] == 1000
    assert all(prev[1] == cur[0] and cur[2] == 3 for prev, cur in pairwise(bands))
    print("PASS", sum(run(*band) for band in bands))
