"""Exact subdivision, Petersen endpoint and connected example for regular_cut.tex."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

T = F(1, 50)
h = F(1, 2)


def check(x, X, s, S):
    # x <= actual x <= X, s <= actual s <= S
    # b decreases on the range of x. Use the larger endpoint.
    b = 4 * T / (X * (1 - X))
    if S < b or S * (x * (h - x) if x >= h / 2 else h * h / 4) < T:
        return "domain"
    s = max(s, b)
    m = S - b
    # Lower denominator and upper numerator for U/H.
    j = x - h + (1 - x) * s
    if j <= 0:
        return
    G = (h - (1 - X) * s) * S * S - T / (1 - x)
    if G < 0:
        return "gain"
    U = S * S * G / j
    H = s * s

    # Lower envelope if the conditional second moment is at most q.
    def base(q):
        return b * H * H + max(0, b * H - q) ** 2 / (1 - b)

    if U < base(S * m):
        return "all"
    delta = 1 - 2 * s
    if H - (1 - s) * m > (1 - b) * delta:
        extra = (
            b * (max(0, H - S * m - (1 - b) * delta)) ** 2 / ((1 - 2 * b) * (1 - b))
            if b < h
            else 0
        )
        if U < base(S * m) + extra:
            return "far"
    # Lower bound for s-d. It is important to retain the factor 1-2X.
    margin = (h - S) * (1 - 2 * X) / X
    p = min(margin, F(1, 8))
    k = 1 - b - s
    q = max(k * m, (S * m - p * H) / (1 - p))
    if U < H * H and U < base(q):
        return "trim"


def run():
    todo = [(F(1, 5), F(2, 5), F(1, 3), h, 0)]
    counts = Counter()
    depth = 0
    while todo:
        x, X, s, S, d = todo.pop()
        result = check(x, X, s, S)
        if result:
            counts[result] += 1
            depth = max(d, depth)
        else:
            if d >= 40:
                raise ArithmeticError((x, X, s, S))
            if d % 2 == 0:
                mid = (x + X) / 2
                todo.extend([(x, mid, s, S, d + 1), (mid, X, s, S, d + 1)])
            else:
                mid = (s + S) / 2
                todo.extend([(x, X, s, mid, d + 1), (x, X, mid, S, d + 1)])
    assert counts == {"domain": 56, "all": 195, "far": 471, "trim": 445}
    assert depth == 16
    print("Boxes", counts, "total", sum(counts.values()), "depth", depth)


def petersen():
    # The star consists of the four pairs containing 0.
    vertices = list(combinations(range(5), 2))

    def adjacent(a, b):
        return not set(a).intersection(b)

    X = vertices[:4]
    Y = vertices[4:]
    assert all(sum(adjacent(u, v) for v in Y) == 3 for u in X)
    assert all(
        sum(adjacent(u, v) for v in X) == 2 and sum(adjacent(u, v) for v in Y) == 1
        for u in Y
    )
    histogram = Counter(
        sum(adjacent(u, v) for u, v in combinations(part, 2))
        for part in combinations(vertices, 5)
    )
    assert sum(histogram.values()) == 252 and min(histogram) == 2
    print("Petersen five-sets", histogram)


def connected():
    # Three families on X: mixed, A only, B only. Vertices 24..39 form Y.
    X, A, B = range(24), range(24, 32), range(32, 40)
    Y = set(A) | set(B)
    mass = [F(26, 648)] * 8 + [F(1, 1296)] * 16 + [F(1, 24)] * 16
    N = [set() for _ in mass]

    def join(u, v):
        N[u].add(v)
        N[v].add(u)

    for i in range(8):
        for j in range(3):
            join(A[i], B[(i + j) % 8])
            join(i, A[(i + j) % 8])
            join(i, B[(i + j + 5) % 8])
        for j in range(6):
            join(i + 8, A[(i + j) % 8])
            join(i + 16, B[(i + j) % 8])

    def size(S):
        return sum((mass[v] for v in S), F(0))

    assert size(X) == size(A) == size(B) == F(1, 3)
    assert all(not (N[u] & N[v]) for u in range(40) for v in N[u])
    assert all(size(neighbours) == F(1, 4) for neighbours in N)
    assert all(size(N[v] & Y) == F(1, 8) for v in Y)
    seen = {A[0]}
    for _ in range(len(Y)):
        seen |= set().union(*(N[v] & Y for v in seen))
    assert seen == Y
    q = sum(
        mass[u] * (size(N[u].intersection(A)) / size(A) - F(3, 8)) ** 2 for u in X
    ) / size(X)
    assert q == F(1, 192) > F(1, 250)
    # Complete the neighbourhood of 0 by the cheapest vertices of X.
    left = h - size(N[0])
    cost = F(0)
    for price, weight in sorted((size(N[v] & N[0]), mass[v]) for v in X):
        take = min(left, weight)
        left -= take
        cost += take * price
    assert left == 0 and cost == F(109, 7776) < T
    print("Connected example: variance", q, "witness cost", cost)


if __name__ == "__main__":
    run()
    petersen()
    connected()
    print("PASS")
