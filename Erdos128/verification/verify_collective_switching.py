"""Exact checks for collective_switching.tex. Run with python -B -S."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt

# One mass unit is 1/S, one edge-cost unit is 1/S**2.
Q = 100 << 26
S = 100 * Q


def err(x):
    """Exact scaled eta at a box endpoint (16 divides Q)."""
    return min(10 * Q * Q, 25 * Q * (40 * Q - x) // 16)


def root(x, upper):
    """Outward bounds on S times the larger root P0."""
    v = 2 * S - x
    d = isqrt(v * v - 128 * (200 * Q * Q - err(x)))
    return (v + d + (8 if upper else 0)) // 8


def exclude(lo, hi):
    """Nonzero codes correspond to the eight exclusions in the note."""
    x, m, t, a = lo
    X, M, L, A = hi
    T = 200 * Q * Q - err(x)
    if 2 * M < S - X or 2 * t > M:
        return 1
    if a > L or (50 * Q - m) * L <= T or 3 * L <= m:
        return 2
    j = T - err(x) + (50 * Q - X) * t
    delta = X * (M - t) - 2 * j
    if delta <= 0:
        return 3
    if t - A >= 10 * Q:
        return 4

    # P0 decreases with x. Bound P from both sides and R, W from below.
    r = S - X - M
    p_lo = min(root(X, False), r)
    p_hi = min(root(x, True), S - x - m)
    R = max(0, r - root(x, True))
    W = max(0, p_lo - M + (2 * j) // X,
            a - (delta + a - 1) // a if a else 0)
    gap = (50 * Q - m) * L - T

    # Split at b = 8Q. Above it W >= p_lo - M + a + 8Q.
    if (p_lo - M + a + 8 * Q >= 7 * Q and R >= 7 * Q
            and R * (t - 8 * Q) >= gap):
        return 8
    if 15 * min(R, W) >= S:
        return 5
    loss = a * max(0, t + a - p_hi)
    b = min(A, M - t - a, 2 * M - t - a - (4 * j + loss) // X)
    if b < 0:
        return 6
    if W * max(t - A, 0) + R * max(t - b, 0) >= gap:
        return 7
    return 0


def verify():
    stack = [((30 * Q, 30 * Q, 10 * Q, 0),
              (40 * Q, 407 * Q // 10, 20 * Q, 20 * Q), 0)]
    counts = Counter()
    while stack:
        lo, hi, depth = stack.pop()
        code = exclude(lo, hi)
        if code:
            counts[code] += 1
            continue
        if depth >= 96:
            raise ArithmeticError(("unresolved", lo, hi, depth))
        axis = depth % 4
        mid = (lo[axis] + hi[axis]) // 2
        assert lo[axis] < mid < hi[axis]
        stack.append((lo, hi[:axis] + (mid,) + hi[axis+1:], depth+1))
        stack.append((lo[:axis] + (mid,) + lo[axis+1:], hi, depth+1))
    totals = [counts[i] for i in range(1, 9)]
    assert totals == [93, 2970, 497, 90, 241, 5423, 23395, 378]
    print("Excluded boxes:", sum(totals), totals)


def check_graph():
    mass = (79,) * 4 + (104,) * 4 + (68,)
    edges = [(4, 5), (6, 7)]
    for i in range(4):
        edges.extend([(i, 4 + i // 2), (i, 6 + i % 2), (i, 8)])
    assert len(set(edges)) == len(edges) and sum(mass) == 800
    assert not any((i, j) in edges and (i, k) in edges and (j, k) in edges
                   for i, j, k in combinations(range(9), 3))

    def cost(z):
        return sum(z[i] * z[j] for i, j in edges)

    def corners(ids):
        for bits in product((0, 1), repeat=len(ids)):
            z = [0] * 9
            for i, bit in zip(ids, bits):
                z[i] = mass[i] * bit
            yield z

    opt = []
    for z in corners(range(9)):
        internal = cost(z) + cost([m - v for m, v in zip(mass, z)])
        assert internal >= 21632
        if internal == 21632:
            opt.append(tuple(i for i in range(9) if z[i]))
    assert set(opt) == {tuple(range(4)), tuple(range(4, 9))}

    # The concave transfer argument leaves at most one partial vertex.
    def halves():
        for i in range(9):
            for z in corners([j for j in range(9) if i != j]):
                z[i] = 400 - sum(z)
                if 0 <= z[i] <= mass[i]:
                    yield z

    # With one shore uniform, collapse it to a vertex with a loop cost.
    # Along transfers to a single vertex on the other shore the second
    # coefficient is E(shore)/mass(shore)^2 - d_shore(v)/mass(shore).
    def uniform_minimum(shore, other):
        total = sum(mass[i] for i in shore)
        inside = sum(mass[i] * mass[j] for i, j in edges if i in shore and j in shore)
        for v in other:
            degree = sum(mass[i] for i in shore if (min(v, i), max(v, i)) in edges)
            assert inside <= degree * total
        values = []
        for z in corners(other):
            amount = 400 - sum(z)
            if 0 <= amount <= total:
                for i in shore:
                    z[i] = F(mass[i] * amount, total)
                values.append(cost(z))
        for z in halves():
            if all(z[i] == 0 for i in shore) or all(z[i] == mass[i] for i in shore):
                values.append(cost(z))
        return min(values)

    left, right = range(4), range(4, 9)
    values = (min(map(cost, halves())), uniform_minimum(left, right),
              uniform_minimum(right, left))
    assert cost([79, 79, 34, 0, 0, 104, 0, 104, 0]) == 11752
    print("All halves, uniform X, uniform Y:", *values)
    assert values == (11752, 12896, F(216320000, 14641))
    assert values[0] < 12800 < min(values[1:])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check_graph()
    verify()
    print("PASS")
