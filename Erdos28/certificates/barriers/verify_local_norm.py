"""Exact certificates for the local norm barrier. Run python -B verify_local_norm.py.
Python integers, rationals, SymPy ZZ (python-flint backend) and 50-digit intervals.
No search results are trusted. The 61 phase angles are integer numerators.
"""

import ast
import json
from fractions import Fraction as Q
from math import gcd, isqrt, prod
from pathlib import Path

from mpmath import iv
from sympy import ZZ

import verify_gk as gk
from verify_controls import counts, old, phase, prev, witnesses

iv.dps = 50
ROOT = Path(__file__).resolve().parent


def audit():
    gk.audit()
    bad = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in bad | {"complex"}
        for key in ("id", "attr", "module", "name", "asname"):
            x = getattr(node, key, None)
            if isinstance(x, str):
                assert not bad.intersection(x.split("."))
    print("PASS AST local norm")


def isprime_small(n):
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def order(q, p):
    x = q % p
    for i in range(1, p):
        if x == 1:
            return i
        x = x * q % p
    raise ValueError(q)


def parameters():
    for p, k, fac in [
        (17, 8, [(2, 4, 8)]),
        (53, 14, [(97, 1, 13)]),
        (61, 15, [(3, 2, 10), (13, 1, 3)]),
        (233, 29, [(2, 4, 29), (37, 1, 29)]),
        (673, 49, [(2, 1, 48), (3, 1, 168), (317, 1, 336)]),
        (701, 50, [(1987, 1, 175)]),
        (881, 56, [(2, 3, 55), (317, 1, 220)]),
        (1153, 64, [(2, 2, 288), (3, 1, 576), (281, 1, 192)]),
        (1993, 84, [(2, 1, 996), (3, 1, 498), (997, 1, 996)]),
        (2393, 92, [(2, 1, 598), (3617, 1, 598)]),
        (3121, 105, [(2, 1, 156), (3, 2, 1560), (23, 2, 520)]),
    ]:
        assert isprime_small(p) and 2 * k * (k - 1) == 7 * (p - 1)
        assert 4 * prod(q**e for q, e, d in fac) == (2 * k - 7) ** 2 - p
        for q, e, d in fac:
            assert isprime_small(q) and order(q, p) == d and pow(q, p // 2, p) == 1
            if d % 2 == 0 and e % 2:
                assert d > 4 and p > 61
                assert pow(q, d // 2, p) == p - 1
    print("PASS exact norm valuations, orders, splitting")


def lucas(n):
    # A complete Lucas certificate for the 61 real norm.
    if n < 10000:
        assert isprime_small(n)
        return
    factors = {
        9091556452266423836508857604293: [2, 2, 61, 577, 2791, 23137304584112577091699],
        23137304584112577091699: [2, 3, 1103674162931, 3493981793],
        1103674162931: [2, 5, 53, 331, 1229, 5119],
        3493981793: [2, 2, 2, 2, 2, 7, 15598133],
        15598133: [2, 2, 11, 71, 4993],
    }[n]
    assert prod(factors) == n - 1
    for q in set(factors):
        lucas(q)
        assert any(
            pow(a, n - 1, n) == 1 and gcd(pow(a, (n - 1) // q, n) - 1, n) == 1
            for a in range(2, 100)
        )


def target(p, k):
    return [k] + [3 + int(pow(i, p // 2, p) == 1) for i in range(1, p)]


def half(x):
    assert x % 2 == 0
    return x // 2


def norm(p, k, b):
    # Power traces of beta = D + U. Only U must be convolved.
    n = p // 2
    a = 2 * k - 7
    N = half(half(a * a - p))
    D = target(p, k)
    v = [1] + [0] * (p - 1)
    tr = [0] * (n + 1)
    for j in range(n + 1):
        mass = int(j == 0)
        assert sum(v) == mass and v[1:] == v[:0:-1]
        s = half(p * v[0] - mass)
        t = half(p * sum(x * y for x, y in zip(D, v, strict=True)) - k * k * mass)
        choose = 1
        for i in range(n - j + 1):
            tr[i + j] += choose * s
            s, t = t, a * t - N * s
            choose = choose * (i + j + 1) // (i + 1)
        v = [v[(i + b) % p] + v[i - b] - v[(i + 1) % p] - v[i - 1] for i in range(p)]
    assert tr[0] == n and tr[1] == half(p * k - k * k)
    coeff = [1]
    for m in range(1, n + 1):
        x = -sum(coeff[m - j] * tr[j] for j in range(1, m + 1))
        assert x % m == 0
        coeff.append(x // m)
    return (-1) ** n * coeff[-1]


def local():
    for p, k, b, digits, head, wt in [
        (61, 15, 2, 31, 909155645226, 28),
        (233, 29, 82, 161, 577053869016, 120),
        (673, 49, 22, 551, 746075620280, 336),
    ]:
        assert pow(b, p // 2, p) == p - 1 and 2 * k - 7 > 8 + isqrt(p)
        D = target(p, k)
        u = [int(i in (b, p - b)) - int(i in (1, p - 1)) for i in range(p)]
        B = [x + y for x, y in zip(D, u, strict=True)]
        assert B[0] == k and set(B[1:]) == {3, 4} and sum(B) == k * k
        assert sum(x * x for x in u) == 4
        v = norm(p, k, b)
        print("real norm", p, v, flush=True)
        assert len(str(v)) == digits and str(v).startswith(str(head)) and v % p == 1
        if p == 61:
            lucas(v)
        else:
            assert v.bit_length() > 256
            # Exact integer primality proof, never the probable-prime test.
            assert ZZ(v).is_prime() == 1
        # Formal histograms: the first two moments and the range budget alone pass.
        d = int(k % 4 == 1)
        s6 = (k * k - 2 * p - 3 * k + 6 - 2 * d) // 4
        s = [0, 0, p - k - (k - 3) - s6, k - d, k - 3, d, s6, 0]
        assert min(s) >= 0 and sum(s) == p and sum(s[1::2]) == k
        assert sum(i * x for i, x in enumerate(s)) == k * k
        assert sum(i * i * x for i, x in enumerate(s)) == sum(x * x for x in B)
        assert 4 * s[4] + 8 * (s[3] + s[5]) == 12 * k - 12
        assert (
            sum(x * ((i - 2) * (i - 6)) ** 2 for i, x in enumerate(s))
            + 48 * (s[3] + s[5])
            == 73 * k - 48
        )
        assert sum(mask(B)) == wt
        paley(p, k, B)
    print("PASS prime real norms and formal budgets")


def mask(d):
    p = len(d)
    return [
        half(sum(d[x] * d[(h - x) % p] for x in range(p)) - d[h * ((p + 1) // 2) % p])
        % 2
        for h in range(p)
    ]


def mixed(p, A):
    d = counts(p, A, A, -1)
    r = counts(p, A, A)
    B = {2 * x % p for x in A}
    W = {x for x, v in enumerate(r) if (v // 2) % 2 == 0}
    if 1 <= min(r) and max(r) <= 7:
        assert W == {x for x, v in enumerate(r) if v in (1, 4, 5)}
        assert len(W) <= 4 * len(A) - 3
    v = counts(p, B, W, -1)
    assert mask(d) == [(x + v[-i]) % 2 for i, x in enumerate(v)]
    return d, r


def paley(p, k, d):
    D = target(p, k)
    m, m0 = mask(d), mask(D)
    c = (k - 4 + int(pow(2, p // 2, p) == p - 1)) % 2
    chi = [0] + [2 * int(x == 4) - 1 for x in D[1:]]
    S = {i for i, x in enumerate(d) if (x - D[i]) % 2}
    H = {i for i, x in enumerate(d) if x != D[i]}
    E = H | {(i + j) % p for i in H for j in H}
    G = sum((x - y) ** 2 for x, y in zip(d, D, strict=True))
    assert len(S) % 2 == 0 and 0 not in S and 2 * len(E) <= G * G + 3 * G
    for h in range(1, p):
        assert (m0[h] - m0[1] - c * int(chi[h] == -1)) % 2 == 0
        if h not in E:
            assert (-1) ** (m[h] + m0[h]) == prod(chi[(h - i) % p] for i in S)
    bias = abs(sum(chi[h] ** (1 - c) * (-1) ** m[h] for h in range(1, p)))
    assert max(0, bias - G * G - 3 * G) ** 2 <= len(S) ** 2 * p
    assert bias**2 <= 9 * G * G * p
    # All nonzero translates, including the repeated roots of the product.
    roots = S | ({0} if c else set())
    t = len(roots)
    if t:
        assert t < p or G >= p - 1
        bits = sum(x << i for i, x in enumerate(m))
        full = (1 << p) - 1
        error = 4 * (len(E) + 1) + t
        for j in range(1, p):
            rotated = ((bits >> j) | (bits << (p - j))) & full
            corr = abs(p - 2 * (bits ^ rotated).bit_count())
            assert max(0, corr - error) ** 2 <= (2 * t - 1) ** 2 * p
    print("parity", p, G, c, sum(m), bias)


def losses(p, k, h1, h2):
    f = iv.mpf(p - 1) / p
    Dk = 1 + f - 2 * list(old.top_sums(h1))[k - 1] / iv.sqrt(k * (p - k))
    vals = [
        f - x * x / (i * (p - i)) for i, x in enumerate(list(old.top_sums(h2))[:-1], 1)
    ]
    j = min(range(p - 1), key=lambda i: vals[i].a)
    assert all(i == j or vals[j].b < v.a for i, v in enumerate(vals))
    return Dk, vals[j], j + 1


def controls():
    data = json.loads((ROOT / "gk.json").read_text(encoding="ascii"))
    for p, A in data["sets"]:
        d, r = mixed(p, A)
        paley(p, len(A), d)
    for p, A in witnesses():
        _, r = mixed(p, A)
        assert 1 <= min(r) <= max(r) <= 7
        assert not isprime_small(p) or 2 * len(A) * (len(A) - 1) != 7 * (p - 1)
    assert len(witnesses()) == 10 and all(
        2 * k * (k - 1) != 7 * 400 for k in range(402)
    )
    old.adversaries()
    p, A = data["sets"][2]
    assert p == 53 and len(A) == 14 and gk.score(p, A) == (0, 0, 0, 0, 1, 6)
    r = counts(p, A, A)
    assert [r.count(i) for i in range(1, 8)] == [1, 13, 13, 13, 0, 13, 0]
    h1, h2, _ = old.signals(p, A)
    T = {i for i, v in enumerate(r) if v in (1, 4, 6)}
    assert min(h1[i].a for i in A) > max(h1[i].b for i in range(p) if i not in A)
    assert min(h2[i].a for i in T) > max(h2[i].b for i in range(p) if i not in T)
    assert len(T) == 27 and sum(r[i] for i in T) == 131
    chi = [0] + [1 if pow(i, 26, 53) == 1 else -1 for i in range(1, 53)]
    assert sum(r[y] * chi[(x - y) % p] for x in T for y in range(p)) == 39
    t = (Q(21, 2) * (131 - Q(27 * 196, 53)) - Q(39, 2)) / 97
    db = Q(52, 53) - 53 * t * t / (27 * 26)
    assert db == Q(6266, 28227)
    D, V, j = losses(53, 14, h1, h2)
    exact = (
        2 - iv.mpf(1) / 53 - 52 * iv.sqrt(21 + 2 * iv.sqrt(97)) / iv.sqrt(53 * 14 * 39)
    )
    assert 0 in D - exact and 0 in V - old.enclose(db) and j == 27
    assert prev.box(D, 10**12) == 31044551743
    print("PASS binary 53", D, V)
    row = json.loads((ROOT / "local_norm61.json").read_text("ascii"))
    assert row[:3] == [61, 15, 1] and all(
        type(x) is int for x in row[:3] + row[3] + row[4]
    )
    cap = (10 - 2 * iv.sqrt(6) - 2 * iv.sqrt(2) - iv.sqrt(3)) / 4
    for a, expected in [
        (data["phase"][0], (385813, 116747, 22)),
        (row, (373460, 133366, 26)),
    ]:
        p, k, _, _, nums = a
        boxes = phase(a)
        if p == 61:
            assert boxes == [0, 1864949, 1035389, 6856363, 133366, 380]
        angles = [iv.mpf(v) / 10**13 for v in nums]
        signals = [
            [
                x / iv.sqrt(p)
                for x in prev.synthesis(
                    p, [(iv.cos(i * u), iv.sin(i * u)) for u in angles]
                )
            ]
            for i in (1, 2)
        ]
        D, V, j = losses(p, k, *signals)
        assert (prev.box(D), prev.box(V), j) == expected
        assert V < cap < D + V
        print("PASS continuous", p, D, V, j)


def product(a, b):
    t = 0
    while b:
        j = b & -b
        t ^= a << (j.bit_length() - 1)
        b ^= j
    return (t & ((1 << 61) - 1)) ^ (t >> 61)


def power(a, n):
    y = 1
    while n:
        if n % 2:
            y = product(y, a)
        a = product(a, a)
        n //= 2
    return y


def star(a):
    return sum(1 << ((-i) % 61) for i in range(61) if (a >> i) & 1)


def binary61():
    n = 2**30 + 1
    fac = [5, 13, 41, 61, 1321]
    assert (
        order(2, 61) == 60 and n == 5 * prod(fac) and all(isprime_small(q) for q in fac)
    )
    a = power(11, 2**30 - 1)
    assert power(a, n) == 1 and all(power(a, n // q) != 1 for q in fac)
    assert product(a, star(a)) == 1 and power(a, n // 61).bit_count() == 1
    target = [15] + [
        3 + int(pow(i, 30, 61) == 1) + int(i in [2, 59]) - int(i in [1, 60])
        for i in range(1, 61)
    ]
    d = sum(1 << i for i, v in enumerate(target) if v % 2)
    start = power(d, 2**59)
    assert product(start, star(start)) == d
    assert start == 510004709547438649
    t, u, v, w = (
        [product(a, i << j) for i in range(1 << min(16, 61 - j))]
        for j in (0, 16, 32, 48)
    )
    x = start
    hits = 0
    best = 10**4
    hist = [0] * 62
    for _ in range(n // 61):
        bits = x.bit_count()
        hist[bits] += 1
        if bits == 15:
            hits += 1
            h = [(x & ((x >> i) | (x << (61 - i)))).bit_count() for i in range(61)]
            best = min(best, sum((q - b) ** 2 for q, b in zip(target, h, strict=True)))
        x = t[x & 65535] ^ u[(x >> 16) & 65535] ^ v[(x >> 32) & 65535] ^ w[x >> 48]
    assert x == product(start, power(a, n // 61))
    assert hits == 2180 and best == 48 and sum(hist) == 17602325
    assert all(not m or i % 4 == 3 for i, m in enumerate(hist))
    print("PASS binary lifts at 61", hits, best)


if __name__ == "__main__":
    assert __debug__
    audit()
    parameters()
    controls()
    local()
    binary61()
    print("PASS local norms and mixed parity")
