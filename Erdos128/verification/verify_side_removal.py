"""Exact certificate for side_removal.tex. Python 3.10+, standard library only."""

from collections import Counter
from fractions import Fraction as F
from itertools import pairwise
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

h, tau = F(1, 2), F(1, 50)
scale = 10**10


def down(x):
    return F(x.numerator * scale // x.denominator, scale)


def root(x):
    y = F(isqrt(x.numerator * scale**2 // x.denominator), scale)
    assert y**2 <= x < (y + F(1, scale)) ** 2
    return y


def contact_cap(g, m, alpha, eta, T, b, v):
    cap = alpha / 2
    if g <= 0:
        return cap
    a = min(alpha, 2 * T - b + g)
    for i in range(5):
        s = v * i / 4
        z = v - s
        left, right = g + 2 * s, m + 2 * z
        value = a * s / left + eta * z / right
        slope = a * g / left**2 - eta * m / right**2
        cap = min(cap, (value + max(slope * z, -slope * s)) / 2)
    return cap


def check(lo, hi, K, U, eps=F(0)):
    x, t, l = lo
    X, T, u = hi
    R = 1 - K
    b = 4 * tau / (X * (1 - X))
    t = max(t, b)
    T = min(T, K - l)
    u = min(u, K - t)
    c = tau / (x * (h - x)) if x >= h / 2 else 16 * tau
    v = T - b
    M = T + v * (h - T) / T
    if l > u or t > T or c > M:
        return "domain"
    e, E = x / (1 - x), X / (1 - X)
    d, z = h - (h - t) / e, h - (h - T) / E
    if d <= 0:
        return None
    q, L = K - t, b / 4
    alpha, eta = K - l, 2 * T - K + u
    g, m = b + 2 * t - 2 * K + l, b - u
    assert m > 0 and 0 <= q < t <= T <= h and 0 < d <= z <= h

    # Two different ways to limit one-sided intersections.
    C = contact_cap(g, m, alpha, eta, T, b, v)
    A = (min(U, 1 - t) * (1 - 2 * t) + eps) / (4 * e)
    penalty = max(0, (2 * M - 3 * b / 2) / e - c)
    FA = 2 * M - max(c, b) - c * (1 - alpha) + penalty * max(0, alpha - e)
    FB = eta * v / (m + 2 * v)
    total = FA + FB
    if 2 * L <= min(total, max((total + v) * (1 - d), total + v - d * m)):
        if g <= 0:
            return None
        if L <= C:
            shortfall = (C - L) * v / ((g + v) * C)
            if L <= A + z * q + shortfall * max(0, h - q - L / (1 - d)):
                return None

    if L > A + z * q:
        return "opposite"
    O = c * (1 - T) - penalty * (max(0, alpha - e) + max(0, 2 * T - alpha - e)) / 2
    H = max(0, (L - A) / z, T - (M - O - L) / d)
    if H > q:
        return "centre"

    def side(j, J, a, delta, B, w):
        if j <= delta:
            return F(0)
        density = (j - delta) / (R + j)
        cov = R * (2 * t - K + j) * (1 - delta / j) / (R + j) - (K - B)
        internal = R * (1 - 2 * T) / (2 * E * (R + J))
        best = F(0)
        max_step = min(w, (R + j) / (2 * E))
        for step in dict.fromkeys(
            (min(j / (2 * E), max_step), min(F(1, 5), max_step), max_step)
        ):
            length = 2 * e * step
            gain = length * ((d + step) * density + internal)
            if cov > 0:
                weight = min(length, j * (R + j - 2 * E * step) / (U + delta / 2))
                p, f = (d + step) / a, 1 / (2 * E)
                gain += weight * cov * (p + f + 2 * root(p * f)) / 2
            best = max(best, (L - A + gain / 2) / (z + step))
        return down(best)

    j, J = max(K - T, 2 * (K - T) - u), 2 * q - l
    for _ in range(12):
        w = max(F(0), down((L - C) / (T - H)))
        for _ in range(6):
            D = d + w
            B = b - v * max(0, 1 / D - 2)
            refined = (total - D * max(0, B - u)) / 2
            if refined < 0:
                return "contact"
            new = max(w, down((L - refined) / (T - H)))
            if new == w:
                break
            w = new
        D = d + w
        if D > 1:
            return "mass"
        B = b - v * max(0, 1 / D - 2)
        candidate = side(j, J, alpha, 2 * (q - H), B, w)
        if candidate <= q and l > 0:
            left = side(l, u, eta, q - H, B, w)
            if left > max(H, candidate):
                right = side(j, J, alpha, q - H, B, w)
                candidate = max(candidate, min(left, right))
        if candidate > q:
            return "side"
        if candidate <= H:
            break
        H = candidate
    return None


def run(lower, upper, counts, depth, eps=F(0)):
    R, U = F(lower, 1000), F(upper, 1000)
    K = 1 - R
    assert F(23, 50) <= R <= U <= 1
    initial = (F(1, 5), F(1, 3), F(0))
    final = (F(2, 5), min(K, h), K - F(1, 3))
    stack = [(initial, final, 0)]
    stats = Counter()
    max_depth = 0
    while stack:
        lo, hi, n = stack.pop()
        tag = check(lo, hi, K, U, eps)
        if tag:
            max_depth = max(max_depth, n)
            stats[tag] += 1
            continue
        if n >= 48:
            raise ArithmeticError((R, U, lo, hi, stats))
        i = (0, 1, 0, 1, 2)[n % 5]
        mid = (lo[i] + hi[i]) / 2
        assert lo[i] < mid < hi[i]
        stack.append((lo[:i] + (mid,) + lo[i + 1 :], hi, n + 1))
        stack.append((lo, hi[:i] + (mid,) + hi[i + 1 :], n + 1))
    labels = ("domain", "opposite", "centre", "contact", "mass", "side")
    observed = tuple(stats[k] for k in labels)
    print(R, U, observed, sum(observed), max_depth, flush=True)
    assert sum(observed) == sum(stats.values())
    assert max_depth == depth
    if isinstance(counts, tuple):
        assert observed == counts
    else:
        assert sum(observed) == counts
    return sum(observed)


def old_profile():
    x, t, K = F(83, 250), F(91, 250), F(21, 40)
    # All possible imbalances at the old point, without fixing H or D.
    stack = [(F(0), K - t, 0)]
    stats = Counter()
    while stack:
        l, u, n = stack.pop()
        tag = check((x, t, l), (x, t, u), K, 1 - K)
        if tag:
            stats[tag] += 1
            continue
        assert n < 20
        mid = (l + u) / 2
        stack.extend(((l, mid, n + 1), (mid, u, n + 1)))
    print("Old profile excluded", stats, flush=True)
    assert stats == {"side": 2}


def irregular():
    # First exclude larger mixed contacts for r below 1/2.
    e0 = F(9, 41)
    d1 = h + F(3, 100) / e0
    extra = F(202, 470) - F(82, 265)
    assert extra > 0
    assert F(11, 1000) / (4 * e0) + d1 * F(3, 100) + extra * F(336, 1000) < F(82, 1000)
    # Endpoints and excess are in thousandths.
    bands = (
        (470, 475, 3, 1644, 20),
        (475, 480, 5, 976, 19),
        (480, 490, 8, 978, 19),
        (490, 500, 11, 494, 17),
        (500, 510, 16, 407, 16),
        (510, 520, 17, 259, 15),
        (520, 540, 20, 550, 25),
        (540, 550, 20, 286, 20),
        (550, 560, 20, 312, 25),
        (560, 570, 20, 307, 23),
        (570, 580, 16, 159, 16),
        (580, 590, 16, 142, 18),
        (590, 600, 16, 130, 17),
        (600, 610, 16, 140, 20),
        (610, 620, 16, 81, 17),
        (620, 640, 20, 25, 11),
        (640, 1000, 20, 8, 6),
    )
    assert bands[0][0] == 470 and bands[-1][1] == 1000
    assert all(a[1] == b[0] for a, b in pairwise(bands))
    total = 0
    for lower, upper, surplus, count, depth in bands:
        assert 470 <= lower < upper <= 1000
        assert 0 <= surplus <= (11 if lower < 500 else 20)
        total += run(lower, upper, count, depth, F(surplus, 1000))
    print("PASS irregular", total)


if __name__ == "__main__":
    old_profile()
    bands = (
        (460, 461, (306, 116, 86, 5, 0, 10781), 27),
        (461, 465, (299, 102, 77, 4, 0, 9459), 25),
        (465, 470, (202, 70, 44, 1, 0, 2036), 20),
        (470, 480, (141, 56, 27, 1, 0, 928), 19),
        (480, 500, (79, 29, 25, 0, 0, 359), 17),
        (500, 540, (37, 15, 24, 0, 0, 143), 14),
        (540, 1000, (31, 8, 24, 0, 0, 118), 18),
    )
    assert bands[0][0] == 460 and bands[-1][1] == 1000
    assert all(a[1] == b[0] for a, b in pairwise(bands))
    print("PASS regular", sum(run(*band) for band in bands))
    irregular()
