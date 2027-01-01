"""Exact dual bounds for empty_rectangles.tex. Run with python -B -S."""

from collections import Counter
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions are required")

half = F(1, 2)
split = F(9, 20)


def feasible(rows, lo, hi):
    # Solve a + b*lambda + c*mu > 0 for every row, with mu positive.
    lower = []
    upper = []
    lines = []
    for a, b, c in rows:
        assert all(isinstance(v, F) for v in (a, b, c))
        if c == 0:
            lines.append((a, b))
        elif c > 0:
            lower.append((-a / c, -b / c))
        else:
            upper.append((-a / c, -b / c))
    lower.append((0, 0))
    for a, b in lower:
        for u, v in upper:
            lines.append((u - a, v - b))
    for a, b in lines:
        if b > 0:
            lo = max(lo, -a / b)
        elif b < 0:
            hi = min(hi, -a / b)
        elif a <= 0:
            return False
    if lo >= hi:
        return False
    # Reconstruct a rational pair and check every inequality directly.
    lam = (lo + hi) * half
    left = max(a + b * lam for a, b in lower)
    right = min((a + b * lam for a, b in upper), default=left + 2)
    mu = (left + right) * half
    assert lo < lam < hi and mu > 0
    assert all(a + b * lam + c * mu > 0 for a, b, c in rows)
    return True


def check(x, X, t, T, h, H, K, regular):
    # Each lower-case endpoint and its upper-case partner enclose a variable.
    b = F(2, 25) / (X * (1 - X))
    t = max(t, b)
    H = min(H, T)
    if t > T or h > H:
        return "domain"
    c = F(1, 50) / (x * (half - x)) if x >= F(1, 4) else F(8, 25)
    if T + (1 - b / T) * (half - T) < c:
        return "fill"
    d = 1 - t - (half - t) / x
    L = b / 4
    if L > (1 - d) * H:
        return "domain"
    O = c * (1 - T) - (1 - c) * max(0, K - x / (1 - x))
    o = (
        min(T, (1 - K + 2 * K * K - 2 * t) / (2 * (1 - 2 * t)))
        if regular and K < half
        else T
    )
    l = min(T, 3 * K / 2 - t)
    u = L + d * h
    v = L - (1 - d) * H
    a = min(H, K / 2)
    w = L + d * max(h, a) - a

    def reject(O, p=0, P=1):
        # Mix the two-sided row with each other row at both possible endpoints.
        def gaps(rest):
            return [
                tuple(a * z + (1 - a) * y for z, y in zip(main, row))
                for a in (p, P)
                for row in rest
            ]

        main = (max(v, u + K - 2 * T), O - K + t, b - T)
        if feasible(
            gaps([(u, O - o, b - o), (u, O - l, b - l), (u, O - half, b)]), 1, 100
        ):
            return True
        main = (v, O - min(K - t, T - h), b - T)
        return feasible(
            gaps(
                [
                    (u, O - o, b - o),
                    (w, O - l + min(h, K / 2), b - l),
                    (w, O - half + min(h, K / 2), b),
                ]
            ),
            0,
            1,
        )

    if reject(O):
        return "basic"
    e = x / (1 - x)
    if e >= K:
        # Second outside estimate, split by the mass of two-sided intersections.
        for p, P in [(0, split), (split, 1)]:
            if 2 * t - K + (1 - 2 * p) * X / (1 - X) <= 0:
                return
            if b / 2 < p * (2 * K - 2 * t):
                return
            f = min(
                (b / 2 - p * (K - a)) / (a + (1 - 2 * p) * (X / (1 - X)))
                for a in [2 * t - K, K]
            )
            if not reject(max(O, b / 2 + (e - T) * f), p, P):
                return
        return "quota"


def run(amin, K, regular, expected):
    stats = Counter()
    stack = [((amin, F(1, 3), F(0)), (F(2, 5), min(K, half), min(K, half)), 0)]
    depth = 0
    while stack:
        lo, hi, d = stack.pop()
        tag = check(lo[0], hi[0], lo[1], hi[1], lo[2], hi[2], K, regular)
        if tag:
            stats[tag] += 1
            depth = max(d, depth)
            continue
        if d >= 54:
            raise ArithmeticError((lo, hi, stats))
        i = d % 3
        mid = (lo[i] + hi[i]) / 2
        stack.append((lo[:i] + (mid,) + lo[i + 1 :], hi, d + 1))
        stack.append((lo, hi[:i] + (mid,) + hi[i + 1 :], d + 1))
    result = tuple(stats[i] for i in ("domain", "fill", "basic", "quota"))
    assert result == expected and sum(result) == sum(stats.values())
    print(
        "x >=",
        amin,
        "degree >=",
        1 - K,
        "regular" if regular else "minimum",
        result,
        sum(result),
        "depth",
        depth,
    )
    return sum(result)


def example():
    # R records missing edges in the 49 by 49 bipartite block.
    n = 49
    R = [set() for i in range(n)]
    for i in range(36):
        start = 18 * (i // 18)
        R[i].update(range(start, start + 18))
        for j in range(3 * i, 3 * i + 3):
            v = 36 + j % 13
            R[i].add(v)
            R[v].add(i)
    for i in range(36, 49):
        R[i].update(range(36, 49))
        if i < 40:
            R[i].remove(i)
    assert all(len(row) == 21 for row in R)
    assert all(sum(j in row for row in R) == 21 for j in range(n))
    S = [set(range(18)), set(range(18, 36)), set(range(17))]
    w = [F(49, 100), F(49, 100), F(2, 100)]
    assert sum(w) == 1
    assert all(U <= R[i] for U in S for i in U)
    assert len({len(U) for U in S}) > 1
    assert len({sum(w[j] for j, U in enumerate(S) if i in U) for i in range(n)}) > 1
    x = F(33, 100)
    y = (1 - x) / 2

    def cheapest(items, quota):
        cost = F(0)
        for price, weight in sorted(items):
            amount = min(weight, quota)
            cost += price * amount
            quota -= amount
        assert quota == 0
        return cost

    first = x * y * cheapest([(F(len(U), n), p) for U, p in zip(S, w)], half)
    uniform = x * (half - x) * sum(p * len(U) for U, p in zip(S, w)) / n
    completions = []
    for center in S:
        rho = (half - 2 * y * len(center) / n) / x
        completions.append(
            2
            * x
            * y
            * cheapest([(F(len(U & center), n), p) for U, p in zip(S, w)], rho)
        )
    witness = cheapest(
        [(x * sum(w[j] for j, U in enumerate(S) if i in U), y / n) for i in range(n)],
        half - x,
    )
    assert witness == F(5247, 400000) < F(1, 50) < min(first, uniform, *completions)
    print("Example PASS", first, uniform, min(completions), witness)


def barrier():
    """Feasible scalar data, without a graph realization, at relative degree 14/25."""
    x = F(3, 10)
    K = F(11, 25)
    b = F(2, 25) / (x * (1 - x))
    c = F(1, 50) / (x * (half - x))
    e = x / (1 - x)
    t = b
    d = 1 - t - (half - t) / x
    h = 2 * t - K
    D = F(21, 40)
    atom = F(1, 1000)
    assert b == F(8, 21) and c == F(1, 3) and d == F(2, 9)
    assert c < t < K < half and h == F(169, 525)
    assert t <= (1 - K + 2 * K * K - 2 * t) / (2 * (1 - 2 * t))
    assert atom < d < D < 1 and t <= e < K
    rows = [(atom, t, F(0)), (D - atom, h, K - t), (1 - D, F(0), t)]
    assert all(weight > 0 and C + O == t for weight, C, O in rows)
    assert sum(weight * (C + O) for weight, C, O in rows) == b
    assert all(O <= K - t for _, _, O in rows[:2])
    assert (
        sum(weight * min(C, h) for weight, C, _ in rows) - d * h
        == F(18421, 189000)
        > b / 4
    )
    outside = sum(weight * O for weight, _, O in rows)
    assert outside > c * (1 - t)
    for p in (F(0), split, D):
        assert outside > b / 2 + (e - t) * (b / 2 - p * (K - t)) / (t + (1 - 2 * p) * e)
    print("Scalar barrier PASS, outside mean", outside)
    assert 0 < K - t < h and 0 < atom < D < 1
    unused = 1 - 3 * t + h
    required = 3 * t * t - h * h
    available = K * (1 - 2 * unused) + unused * unused
    assert required == F(91439, 275625) > F(86683, 275625) == available
    assert required - available == F(4756, 275625)
    print("Three-rectangle exclusion PASS, area deficit", required - available)


if __name__ == "__main__":
    cases = [
        (F(1, 5), F(3, 7), True, (40, 10, 333, 131)),
        (F(1, 3), F(9, 20), True, (15, 12, 425, 0)),
        (F(1, 5), F(5, 13), False, (32, 3, 69, 27)),
        (F(1, 3), F(3, 7), False, (8, 16, 313, 5)),
        (F(7, 20), F(9, 20), False, (10, 23, 232, 2)),
        (F(3, 8), half, False, (8, 39, 277, 1)),
        (F(39, 100), F(11, 20), False, (49, 80, 360, 0)),
    ]
    total = sum(run(*case) for case in cases)
    example()
    barrier()
    print("PASS", total, "boxes")
