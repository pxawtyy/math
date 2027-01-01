"""Exact box certificate for neighbourhood_unions.tex. Run with python -B -S."""

from collections import Counter
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

h = F(1, 2)


def check(lo, hi, K, tau, eps):
    x, t, D = lo
    X, T, Z = hi
    R, J = 1 - K, 3 * K / 2
    b = 4 * tau / (X * (1 - X))
    t = max(t, b)
    if t > T:
        return "domain"
    c = tau / (x * (h - x)) if x >= h / 2 else 16 * tau
    P = 1 - b / T
    M = T + P * (h - T)
    if c > M:
        return "domain"

    # Mass meeting both sets. Subdivide until the denominator and gap are positive.
    d = 1 - t - (h - t) / x
    L = b / 4
    if d <= 0 or 2 * t <= J or b <= J - t:
        return None
    end = T if 2 * b >= J else t
    correction = K * (end - b) / (4 * (2 * end - J))
    if L <= correction:
        return None
    D = max(D, d + (L - correction) / T)
    if D > Z:
        return "mass"
    assert 0 < d < D <= Z <= 1

    # Keep both side lengths in the disjoint-rectangle inequality.
    gap = b * (R - t) - R * (h - t)
    bonus = max(0, 2 * (R - K) * T + K * K - R * h)
    if gap > eps / 2 + max(0, 2 * Z - 1) * bonus:
        return "pair"

    # Lower bounds on the mean exterior contact.
    e, E = x / (1 - x), X / (1 - X)
    G = (2 * M - 3 * b / 2) / e
    N = (max(0, K - e) + max(0, 2 * T - K - e)) / 2
    O = c * (1 - T) - (1 - c) * max(0, K - e)
    for p in (min(D, h), min(D, F(9, 20))):
        f = min(
            G, *[(b / 2 - p * (K - a)) / (a + (1 - 2 * p) * E) for a in (2 * t - K, K)]
        )
        if f >= 0:
            O = max(O, b / 2 + f * (e - T) - (G - f) * N)

    # Two affine lower bounds on H as functions of mean size loss.
    q, m = K - t, 2 * t - J
    assert 0 <= q < T and m > 0
    B = O + L - M + d * T
    loss = D * (h - T) / T
    lines = (
        ((O - M + D * T) / D, loss / D),
        (B / d, (D - d + loss) / d),
    )
    if lines[0][0] > q:
        return "outside"
    if lines[1][0] > q:
        return "centre"

    # Union of the first centre with a second vertex of the overlap group.
    removal = min(T / E, T * (D - d) / q) if q else T / E
    gain = removal - q / e - P - Z
    if gain <= 0:
        return None
    excess = (1 - D) * max(0, q - m)
    slope = q / e + (1 - D) * min(1, q / m) - loss
    limit = (T - b) / min(1, 2 * D)
    for a, s in lines:
        if B + gain * a > excess + max(0, slope - gain * s) * limit:
            return "union"
    return None


def run(K, tau, eps, expected, height):
    xmin, xmax, tmin = F(19, 100), F(201, 500), F(33, 100)
    assert 0 < K < h and 0 <= eps and tau > 0
    assert xmin * (1 - xmin) < 8 * tau
    assert xmax * (h - xmax) < 2 * tau
    assert 4 * tau / (xmax * (1 - xmax)) > tmin > K / 2
    stack = [((xmin, tmin, F(0)), (xmax, K, F(1)), 0)]
    stats = Counter()
    depth = 0
    while stack:
        lo, hi, n = stack.pop()
        tag = check(lo, hi, K, tau, eps)
        if tag:
            stats[tag] += 1
            depth = max(depth, n)
            continue
        if n >= 55:
            raise ArithmeticError((lo, hi, stats))
        i = (n + 2) % 3
        mid = (lo[i] + hi[i]) / 2
        assert lo[i] < mid < hi[i]
        stack.append((lo[:i] + (mid,) + lo[i + 1 :], hi, n + 1))
        stack.append((lo, hi[:i] + (mid,) + hi[i + 1 :], n + 1))
    labels = ("domain", "mass", "pair", "outside", "centre", "union")
    counts = tuple(stats[tag] for tag in labels)
    print(1 - K, tau, eps, counts, sum(stats.values()), depth, flush=True)
    assert sum(counts) == sum(stats.values())
    assert counts == expected and depth == height


if __name__ == "__main__":
    run(F(113, 250), F(1, 50), F(0), (78, 937, 2372, 344, 128, 8545), 36)
    run(F(9, 20), F(399, 20000), F(0), (63, 388, 876, 319, 123, 2902), 30)
    run(F(9, 20), F(1, 50), F(1, 1000), (81, 382, 905, 296, 113, 2917), 30)
    print("PASS")
