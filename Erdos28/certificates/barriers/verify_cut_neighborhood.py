"""Independent one-exchange neighborhoods of the four cut pairs. Run python -B verify_cut_neighborhood.py."""

import ast
from functools import lru_cache
from math import isqrt
from pathlib import Path

from mpmath import iv

import verify_global_trace as gt
from verify_local_norm import losses, prev

iv.dps = 50
R = 10**8
CAP = 135136 * 100


def audit():
    gt.audit()
    bad = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in bad | {"complex"}
        for key in ("id", "attr", "module", "name", "asname"):
            x = getattr(node, key, None)
            if isinstance(x, str):
                assert not bad.intersection(x.split("."))
    assert (10 - 2 * iv.sqrt(6) - 2 * iv.sqrt(2) - iv.sqrt(3)) / 4 < iv.mpf(CAP) / R
    print("PASS AST cut neighborhoods")


def centers(row):
    p, k, _, _, nums = row
    angles = [iv.mpf(x) / 10**13 for x in nums]
    h1, h2 = [
        [
            v / iv.sqrt(p)
            for v in prev.synthesis(p, [(iv.cos(i * u), iv.sin(i * u)) for u in angles])
        ]
        for i in (1, 2)
    ]
    _, _, t = losses(p, k, h1, h2)

    def top(h, n):
        I = sorted(range(p), key=lambda j: h[j].a, reverse=True)
        assert min(h[j].a for j in I[:n]) > max(h[j].b for j in I[n:])
        return frozenset(I[:n])

    return p, top(h1, k), top(h2, t)


def neighbors(p, S, vary):
    yield S
    for x in S:
        if vary:
            yield S - {x}
        for y in range(p):
            if y not in S:
                yield (S - {x}) | {y}
    if vary:
        for y in range(p):
            if y not in S:
                yield S | {y}


def magnitude(p, S, second):
    (c, dc), (s, ds) = prev.roots(p)
    n = len(S)
    upper = 0
    for j in range(1, p // 2 + 1):
        x = abs(sum(c[i * j % p] for i in S)) + n * dc
        y = abs(sum(s[i * j % p] for i in S)) + n * ds
        upper += isqrt(x * x + y * y) + 1
    # ceil bound on R times the mean modulus, including conjugates.
    M = isqrt((4 * R * R * upper * upper) // (prev.B**2 * p * n * (p - n))) + 1
    f = R * (p - 1) // p
    return f - (M * M + R - 1) // R if second else R + f - 2 * M


def scaled(x):
    n = int((x * R).a)
    assert iv.mpf(n - 2) / R < x < iv.mpf(n + 2) / R
    return n


@lru_cache(None)
def spectrum(p, S, square):
    n = len(S)
    l = iv.sqrt(iv.mpf(p) / (n * (p - n)))
    c = [l * iv.cos(2 * iv.pi * j / p) for j in range(p)]
    s = [-l * iv.sin(2 * iv.pi * j / p) for j in range(p)]
    result = [None]
    for j in range(1, p):
        a = sum(c[i * j % p] for i in S)
        b = sum(s[i * j % p] for i in S)
        mag = iv.sqrt(a * a + b * b)
        assert mag > 0
        x, y = a / mag, b / mag
        if square:
            x, y = x * x - y * y, 2 * x * y
        result.append((scaled(mag) - 2, scaled(x), scaled(y)))
    return result


@lru_cache(None)
def rotations(p, S):
    # Store B_j times every root of unity at precision R.
    roots = [
        (scaled(iv.cos(2 * iv.pi * i / p)), scaled(-iv.sin(2 * iv.pi * i / p)))
        for i in range(p)
    ]
    return [None] + [
        (m, [(x * c - y * s, x * s + y * c) for c, s in roots])
        for m, x, y in spectrum(p, S, False)[1:]
    ]


def coupled(p, S, T, base):
    A = spectrum(p, S, True)
    B = rotations(p, T)
    # Three complex factors, each component within 2/R. The product
    # differs by at most (1+3/R)^3-1 < 10/R in absolute value.
    assert (R + 3) ** 3 - R**3 < 10 * R**2
    den = R**3
    for u in range(1, p):
        scores = [0] * p
        for i, (a, x, y) in enumerate(A[1 : p // 2 + 1], 1):
            b, Y = B[u * i % p]
            assert min(a, b) > 0
            w = 9 * a * b // (36 * b + 10 * a)
            for v in range(p):
                c, s = Y[v * i % p]
                scores[v] += w * max(0, 2 * (den - x * c - y * s - 10 * R**2))
        assert base * p * den + 2 * min(scores) > CAP * p * den, (p, u, S, T)


def check(row, expected):
    p, S, T = centers(row)
    assert 100 * ((p - 1) * R - p * CAP) > 81 * p * R
    left = [(magnitude(p, X, False), X) for X in neighbors(p, S, False)]
    right = [(magnitude(p, Y, True), Y) for Y in neighbors(p, T, True)]
    n = 0
    for x, X in left:
        for y, Y in right:
            if x + y <= CAP:
                n += 1
                coupled(p, X, Y, x + y)
    print("PASS cuts", p, len(T), len(left), len(right), n, flush=True)
    assert n == expected


if __name__ == "__main__":
    assert __debug__
    audit()
    rows = [
        gt.read("gk.json")["phase"][0],
        gt.read("local_norm61.json"),
        *gt.read("global_trace.json")["phase"],
    ]
    for row, n in zip(rows, [73, 12, 57, 0], strict=True):
        check(row, n)
    print("PASS all independent affine images of neighboring cuts")
