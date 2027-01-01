"""Exact certificate for exterior_covariance.tex. Python 3.10 or later."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from math import isqrt

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

h, tau, theta = F(1, 2), F(1, 50), F(3, 10)
scale = 10**9


def root(x):
    y = F(isqrt((x * scale**2).__floor__()), scale)
    assert y**2 <= x < (y + F(1, scale)) ** 2
    return y


def off_bound(K, T, gap, v):
    cap = v / (gap + v)
    for i in range(1, 5):
        u = F(i, 20)
        slope = gap / (1 - 2 * u) ** 2
        cap = min(cap, (v + 2 * slope * u**2) / min(slope, gap + 2 * (K - T)))
    return K * cap / 2


def check(lo, hi, K, U):
    x, t = lo
    X, T = hi
    R = 1 - K
    b = 4 * tau / (X * (1 - X))
    t = max(t, b)
    if t > T:
        return "domain"
    c = tau / (x * (h - x)) if x >= h / 2 else 16 * tau
    v = T - b
    M = T + v * (h - T) / T
    if c > M:
        return "domain"

    e, E = x / (1 - x), X / (1 - X)
    d, z = h - (h - t) / e, h - (h - T) / E
    q, L = K - t, b / 4
    gap = b + 2 * t - 2 * K
    if d <= 0 or gap <= 0:
        return None
    assert 0 < d <= z <= h and 0 <= q < t <= T <= h
    C = off_bound(K, T, gap, v)
    A = min(U, 1 - t) * (1 - 2 * t) / (4 * e)
    if L <= C and L <= A + z * q + 2 * (C - L) / K * max(0, h - q - L / (1 - d)):
        return None
    if A + z * q < L:
        return "opposite"
    G = (2 * M - 3 * b / 2) / e
    N = (max(0, K - e) + max(0, 2 * T - K - e)) / 2
    O = c * (1 - T) - max(0, G - c) * N
    if O + L > M - d * (T - q):
        return "centre"

    H = max(0, (L - A) / z, T - (M - O - L) / d)
    for _ in range(8):
        if H > q:
            return "bias"
        w = max(0, (L - C) / (T - H))
        D = d + w
        if D > 1:
            return "mass"
        cov = R * (t * H / (1 - t) - (1 - 2 * t) * q * (q - H) / (1 - t) ** 2)
        cov -= q * (K - b + v * max(0, 1 / D - 2))
        new = H
        for cap in (F(1, 5), h):
            gamma = min(w, cap, R / (2 * E))
            f = e * gamma / (1 - t)
            assert 0 <= f <= h and q > 0
            lam = max(
                0,
                min(
                    f * (R + 2 * q) / (2 * q),
                    (R - 2 * E * gamma)
                    / (2 * (1 - t) * (theta + (1 - theta) * (2 * T - K) / K)),
                    (R + 2 * (K - T) - 2 * E * gamma) / (2 * (1 - t)),
                ),
            )
            a, j = (1 - theta) * (d + gamma) / K, theta / (2 * E)
            gain = lam * max(0, cov) * (a + j + 2 * root(a * j))
            updated = (L + gain - A * (1 - 2 * f)) / ((z + gamma) * (1 - f))
            new = max(new, F((updated * scale).__floor__(), scale))
        if new == H:
            break
        H = new
    return "bias" if H > q else None


def run(lower, upper, expected, height):
    R, U = F(lower, 1000), F(upper, 1000)
    K = 1 - R
    assert F(477, 1000) <= R <= U <= 1
    xmin, xmax, tmin = F(1, 5), F(2, 5), F(1, 3)
    assert xmin * (1 - xmin) == 8 * tau and xmax * (h - xmax) == 2 * tau
    assert 4 * tau / (xmax * (1 - xmax)) == tmin > K / 2
    stack = [((xmin, tmin), (xmax, min(K, h)), 0)]
    stats = Counter()
    depth = 0
    while stack:
        lo, hi, n = stack.pop()
        tag = check(lo, hi, K, U)
        if tag:
            stats[tag] += 1
            depth = max(depth, n)
            continue
        if n >= 46:
            raise ArithmeticError((lo, hi, stats))
        i = n % 2
        mid = (lo[i] + hi[i]) / 2
        assert lo[i] < mid < hi[i]
        stack.append((lo[:i] + (mid,) + lo[i + 1 :], hi, n + 1))
        stack.append((lo, hi[:i] + (mid,) + hi[i + 1 :], n + 1))
    counts = tuple(stats[k] for k in ("domain", "opposite", "centre", "mass", "bias"))
    print(R, U, counts, sum(counts), depth, flush=True)
    assert sum(stats.values()) == sum(counts)
    assert counts == expected and depth == height
    return sum(counts)


def barrier():
    # Point in the scalar relaxation, with the best allowed overlap cap.
    x, t, K = F(83, 250), F(91, 250), F(21, 40)
    R = 1 - K
    e = x / (1 - x)
    b, c = 4 * tau / (x * (1 - x)), tau / (x * (h - x))
    v, gap = t - b, b + 2 * t - 2 * K
    d, L, q = h - (h - t) / e, b / 4, K - t
    M = t + v * (h - t) / t
    C = off_bound(K, t, gap, v)
    A = R * (1 - 2 * t) / (4 * e)
    G = (2 * M - 3 * b / 2) / e
    N = (max(0, K - e) + max(0, 2 * t - K - e)) / 2
    O = c * (1 - t) - max(0, G - c) * N
    w = (L - C) / (t - q)
    D = d + w
    assert 0 < b <= t <= h and c <= M and gap > 0
    assert 0 < d < D <= 1 and 2 * e * w < R
    assert L <= A + d * q and O + L <= M - d * (t - q)
    assert L == C + (D - d) * (t - q)
    cov = max(0, R * t * q / (1 - t) - q * (K - b + v * max(0, 1 / D - 2)))
    for i in range(1024):
        lo, hi = w * i / 1024, w * (i + 1) / 1024
        Fmax = e * hi / (1 - t)
        upper = min(
            Fmax * (R + 2 * q) / (2 * q),
            (R - 2 * e * lo) / (2 * (1 - t) * (theta + (1 - theta) * (2 * t - K) / K)),
            (R + 2 * q - 2 * e * lo) / (2 * (1 - t)),
        )
        a, j = (1 - theta) * (d + hi) / K, theta / (2 * e)
        gain = upper * cov * (a + j + 2 * (root(a * j) + F(1, scale)))
        cost = A * (1 - 2 * Fmax) + (d + lo) * (1 - Fmax) * q
        assert cost - gain > L + F(1, 5000)
    assert check((x, t), (x, t), K, R) is None
    print("Scalar barrier PASS", x, t, R)


if __name__ == "__main__":
    bands = (
        (477, 478, (38, 37, 282, 0, 562), 24),
        (478, 480, (35, 38, 115, 0, 243), 18),
        (480, 485, (32, 31, 58, 0, 132), 16),
        (485, 500, (24, 23, 26, 0, 70), 14),
        (500, 515, (18, 11, 4, 0, 26), 10),
        (515, 540, (7, 8, 4, 0, 15), 8),
        (540, 1000, (7, 5, 2, 0, 13), 7),
    )
    assert bands[0][0] == 477 and bands[-1][1] == 1000
    assert all(prev[1] == cur[0] for prev, cur in pairwise(bands))
    barrier()
    print("PASS", sum(run(*band) for band in bands))
