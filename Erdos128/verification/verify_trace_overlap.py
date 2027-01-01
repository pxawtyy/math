"""Exact box certificate and weighted example for trace_overlap.tex.
Run from the repository root with python -B -S Erdos128/verification/verify_trace_overlap.py.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product, combinations

if not __debug__:
    raise RuntimeError("Assertions are required")

# Affine forms: centre, four signed linear coefficients, unsigned error.
# All six entries are integers with implicit denominator S.
S = 10**12


def add(a, b):
    return (
        a[0] + b[0],
        a[1] + b[1],
        a[2] + b[2],
        a[3] + b[3],
        a[4] + b[4],
        a[5] + b[5],
    )


def sub(a, b):
    return (
        a[0] - b[0],
        a[1] - b[1],
        a[2] - b[2],
        a[3] - b[3],
        a[4] - b[4],
        a[5] + b[5],
    )


def rad(a):
    return abs(a[1]) + abs(a[2]) + abs(a[3]) + abs(a[4]) + a[5]


def mul(a, b):
    # Keep constant and linear terms, and bound all products of deviations.
    # Five rounded coefficients and one rounded error cost at most six units.
    u, v = a[0], b[0]
    return (
        u * v // S,
        (u * b[1] + v * a[1]) // S,
        (u * b[2] + v * a[2]) // S,
        (u * b[3] + v * a[3]) // S,
        (u * b[4] + v * a[4]) // S,
        (abs(u) * b[5] + abs(v) * a[5] + rad(a) * rad(b)) // S + 6,
    )


def box(a, b, i):
    z = [(a + b) // 2, 0, 0, 0, 0, 0]
    z[i] = (b - a + 1) // 2
    return tuple(z)


def const(a):
    return (a, 0, 0, 0, 0, 0)


one = const(S)
half = const(S // 2)
target = const(S // 50)
four = const(4 * S)
sixteenT = const(16 * S // 50)


def affine(y, z, s, t, limits):
    eps, bias, loss = map(const, limits)
    x = sub(sub(one, y), z)
    ys, zt = mul(y, s), mul(z, t)
    w = add(ys, zt)
    a = sub(half, w)
    j = sub(x, a)
    H = add(mul(ys, s), mul(zt, t))
    C = sub(mul(y, sub(half, y)), target)
    L = mul(mul(ys, zt), sub(mul(s, t), add(bias, bias)))
    ah = mul(a, H)
    g = add(
        mul(H, sub(ah, target)),
        mul(
            eps,
            add(sub(add(ah, ah), target), mul(const(5 * S // 4), mul(x, sub(w, H)))),
        ),
    )

    g = add(g, mul(loss, x))
    gap = sub(mul(sixteenT, mul(j, L)), mul(four, mul(C, g)))
    num = sub(mul(j, mul(w, a)), mul(target, x))
    # Test x*a^2*gap > C*max(num,0)^2.  On the admissible set C>0.
    m = num[0] + rad(num)
    if m <= 0:
        return gap[0] > rad(gap)
    lhs = mul(mul(x, mul(a, a)), gap)
    rhs = mul(C, mul(num, num)) if num[0] >= rad(num) else mul(C, const(m * m // S + 1))
    b = sub(lhs, rhs)
    return b[0] > rad(b)


T = S * S // 50


def lower(v):
    return T * S // (v * (S // 2 - v))


def cut(lo, hi, limits):
    # Lower-case names are lower endpoints. U,V bound s,t from above.
    y, z, s, t = lo
    Y, Z, U, V = hi
    x = max(S // 5, S - Y - Z)
    X = min(2 * S // 5, S - y - z)
    if Y < z or X < x:
        return 1
    y = max(y, z)
    Z = min(Z, Y)
    # v*(1/2-v) decreases from v=1/4 onwards.
    s = max(s, lower(max(S // 4, x, y)))
    t = max(t, lower(max(S // 4, x, z)))

    if s > U or t > V:
        return 2
    w = y * s + z * t
    if w > 2 * S * S // 5:
        return 3
    if affine(box(y, Y, 1), box(z, Z, 2), box(s, U, 3), box(t, V, 4), limits):
        return 4
    return 0


def run(limits):
    stack = [
        (
            (S // 5, S // 5, 31 * S // 100, 31 * S // 100),
            (2 * S // 5, 2 * S // 5, S, S),
            0,
        )
    ]
    counts = Counter()
    while stack:
        lo, hi, d = stack.pop()
        c = cut(lo, hi, limits)
        if c:
            counts[c] += 1
            continue
        if d >= 90:
            raise ArithmeticError((lo, hi, limits))
        i = d % 4
        m = (lo[i] + hi[i]) // 2
        assert lo[i] < m < hi[i]
        stack.append((lo[:i] + (m,) + lo[i + 1 :], hi, d + 1))
        stack.append((lo, hi[:i] + (m,) + hi[i + 1 :], d + 1))
    result = tuple(counts[i] for i in range(1, 5))
    print("Box counts", result, "total", sum(result))
    return result


def example():
    """A perturbation of a cyclic three-colouring, with no biregular pair."""
    n = 8
    X, A, B = (tuple(range(i, i + n)) for i in (0, n, 2 * n))
    vertices = X + A + B
    weights = [F(1, 24)] * 24
    for i, delta in [(0, F(1, 300)), (8, F(1, 200000))]:
        weights[i] += delta
        weights[i + 1] -= delta
    adj = [set() for i in vertices]
    for left, right, start in [(A, B, 0), (X, A, 0), (X, B, 5)]:
        for i, u in enumerate(left):
            for j in range(3):
                v = right[(i + j + start) % n]
                adj[u].add(v)
                adj[v].add(u)
    assert all(not adj[u] & adj[v] for u in vertices for v in adj[u])

    def mass(S):
        return sum((weights[u] for u in S), F(0))

    def deg(u, S):
        return mass(adj[u].intersection(S))

    for left, right in combinations([X, A, B], 2):
        assert (
            len({deg(u, right) for u in left}) > 1
            or len({deg(v, left) for v in right}) > 1
        )
    x, y, z = map(mass, (X, A, B))
    assert x == y == z == F(1, 3)

    def mean(f):
        return sum(weights[u] * f(u) for u in X) / x

    s = mean(lambda u: deg(u, A)) / y
    t = mean(lambda u: deg(u, B)) / z
    w = y * s + z * t
    edges = [(a, b) for a, b in product(A, B) if b in adj[a]]
    ab = sum(weights[a] * weights[b] for a, b in edges)
    L = {v: deg(v, X) / x - (s if v in A else t) for v in A + B}
    V = sum(weights[v] * L[v] ** 2 for v in A + B)
    xi = sum(weights[a] * weights[b] * (t * L[a] + s * L[b]) for a, b in edges) / ab
    p = lambda u: deg(u, A) - y * s
    q = lambda u: deg(u, B) - z * t
    M = mean(lambda u: abs(p(u) + q(u)))
    U = mean(lambda u: (s * p(u) + t * q(u)) ** 2)
    bias = max(F(0), -xi - mean(lambda u: p(u) * q(u)) / (y * z))
    budget = 2000 * V + 250 * bias + F(20000, 3) * (5 * U + M)
    assert ab + x * w == F(7500001, 60000000)
    assert all(d > 0 for d in (M, V, U, bias))
    assert F(41, 1000) < budget < F(42, 1000)

    # Optimize the independent mass by enumerating X and A and adding all eligible B.
    def subsets(S):
        for k in range(len(S) + 1):
            yield from combinations(S, k)

    alpha = F(0)
    for part in subsets(X):
        avoid = set().union(*(adj[u] for u in part))
        for extra in subsets(set(A) - avoid):
            excluded = avoid.union(*(adj[u] for u in extra))
            alpha = max(alpha, mass(part) + mass(extra) + mass(set(B) - excluded))
    assert alpha == F(227, 600)
    print("Example PASS, independence mass", alpha, "budget", budget)


if __name__ == "__main__":
    assert S % 20000 == 0
    assert run((S // 2000, 0, 0)) == (537, 805, 924, 9437)
    assert run((0, S // 250, 0)) == (501, 715, 926, 8687)
    assert run((0, 0, 3 * S // 20000)) == (545, 812, 924, 9478)
    example()
    print("PASS")
