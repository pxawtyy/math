"""Verify global trace obstructions, parity samples and phase bounds.
Run with python -B verify_global_trace.py and SymPy ZZ backed by python-flint.
All searches for trace witnesses and phases are external to this verifier.
"""

import ast
import json
from math import gcd, isqrt, prod
from pathlib import Path
from random import Random

from mpmath import iv
from sympy import ZZ

import verify_local_norm as prior
from verify_local_norm import (
    isprime_small,
    losses,
    mask,
    mixed,
    phase,
    prev,
    target,
    witnesses,
)

ROOT = Path(__file__).resolve().parent
iv.dps = 50


def read(name):
    def reject(value):
        raise ValueError(value)

    return json.loads(
        (ROOT / name).read_text("ascii"), parse_float=reject, parse_constant=reject
    )


def audit():
    prior.audit()
    banned = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in banned | {"complex"}
        for key in ("id", "attr", "module", "name", "asname"):
            x = getattr(node, key, None)
            if isinstance(x, str):
                assert not banned.intersection(x.split("."))
    print("PASS AST global trace")


def profiles(p):
    nr = next(i for i in range(2, p) if pow(i, p // 2, p) == p - 1)
    for a in (1, nr):
        for j in range(1, p // 2 + 1):
            if a != j:
                yield a, j


def crt(p, k):
    n = p // 2
    rows = list(profiles(p))
    C = [0] * len(rows)
    M = 1
    q = 1
    qr = [i for i in range(1, n + 1) if pow(i, n, p) == 1]
    while M <= (k - 3) ** n:
        q += 2 * p
        while not isprime_small(q):
            q += 2 * p
        a = 2
        while (u := pow(a, (q - 1) // p, q)) == 1:
            a += 1
        assert pow(u, p, q) == 1
        y = [(pow(u, i, q) + pow(u, p - i, q)) % q for i in range(p)]
        plus = (k - 3 + sum(y[i] for i in qr)) % q
        minus = (2 * k - 7 - plus) % q
        base = [plus if pow(i, n, p) == 1 else minus for i in range(1, n + 1)]
        values = [[y[i * j % p] for i in range(1, n + 1)] for j in range(n + 1)]
        inv = pow(M, -1, q)
        for r, (a, b) in enumerate(rows):
            v = 1
            for e, f, g in zip(base, values[a], values[b], strict=True):
                v = v * (e - f + g) % q
            C[r] += M * ((v - C[r]) * inv % q)
        M *= q
    assert all(x > 2 and x % p == 1 for x in C)
    return [(a, b, x) for (a, b), x in zip(rows, C)]


def prove_prime(n, fac):
    if n < 10000:
        assert isprime_small(n)
    elif n.bit_length() > 256:
        assert type(ZZ(n)).__module__.startswith("flint")
        assert ZZ(n).is_prime() == 1
    else:
        factors = fac[str(n)]
        assert prod(factors) == n - 1 and min(factors) > 1
        for q in set(factors):
            prove_prime(q, fac)
            assert any(
                pow(a, n - 1, n) == 1 and gcd(pow(a, (n - 1) // q, n) - 1, n) == 1
                for a in range(2, 200)
            )


def convolution(x, y):
    return [sum(x[i - j] * v for j, v in enumerate(y)) for i in range(len(x))]


def trace_test(p, k, a, b, d, T, x, z):
    h, r = divmod(p - 1, d)
    assert h > 0 and h % 2 and not r and len(x) == len(z) == d
    H = [i for i in range(1, p) if pow(i, h, p) == 1]
    cosets = sorted({tuple(sorted(i * j % p for j in H)) for i in range(1, p)})
    assert len(cosets) == d and len(H) == h

    def expand(coeff):
        c = [0] * p
        for C, val in zip(cosets, coeff, strict=True):
            assert type(val) is int
            for j in C:
                c[j] = val
        return c

    B = target(p, k)
    for i in (a, p - a):
        B[i] -= 1
    for i in (b, p - b):
        B[i] += 1
    assert sum(B) == k * k and B[0] == k and B[1:] == B[:0:-1]
    # Multiplication in Z[C_p], with equality modulo Phi_p checked last.
    v = expand(z)
    for j in H:
        v = convolution(v, [B[j * i % p] for i in range(p)])
    u = expand(x)
    w = convolution(u, u[:1] + u[:0:-1])
    assert len({a - b for a, b in zip(v, w, strict=True)}) == 1
    assert T == -sum(z) > 0
    for s in range(isqrt(d * T) + 1):
        q, r = divmod(s, d)
        m, rem = divmod(T + h * s * s, p)
        assert rem or m < d * q * q + (2 * q + 1) * r or (m - s) % 2
    return B


def certify(data):
    rows = {(p, a, b): row for row in data["trace"] for p, k, a, b in [row[:4]]}
    assert len(rows) == len(data["trace"]) == 25
    for p, k, total, expected, example, d0, T0, bal, corr in (
        (61, 15, 58, 12, 2, 20, 74, 4, 21),
        (233, 29, 230, 6, 82, 8, 92, 8, 45),
        (673, 49, 670, 7, 22, 32, 1490, 0, 99),
    ):
        assert isprime_small(p) and p % 4 == 1 and 7 * (p - 1) == 2 * k * (k - 1)
        assert 2 * k - 7 > 10 and (2 * k - 7 - 10) ** 2 > p
        candidates = crt(p, k)
        assert len(candidates) == total
        hits = 0
        for a, b, P in candidates:
            if pow(2, P - 1, P) != 1:
                continue
            prove_prime(P, data["factors"])
            row = rows.pop((p, a, b))
            assert row[1] == k
            B = trace_test(*row)
            if a == 1 and b == example:
                assert row[4:6] == [d0, T0] and P == prior.norm(p, k, b)
                assert measures(p, sum(v << i for i, v in enumerate(mask(B)))) == (
                    bal,
                    corr,
                )
            hits += 1
        assert hits == expected
        print("PASS trace exclusions", p, hits, total, flush=True)
    assert not rows


def separation():
    # Every cost-four word, before quotienting by square dilations.
    def word(a, b):
        d = target(61, 15)
        d[a] -= 1
        d[-a] -= 1
        d[b] += 1
        d[-b] += 1
        return sum(v << i for i, v in enumerate(mask(d)))

    words = [word(a, b) for a in range(1, 31) for b in range(1, 31) if a != b]
    assert len(words) == 870
    assert min((v ^ u).bit_count() for i, v in enumerate(words) for u in words[:i]) == 4
    origin = word(1, 1)
    assert min((v ^ origin).bit_count() for v in words) == 22
    for p, limit in ((233, 4), (673, 12)):
        margin = p - (limit * limit + 3 * limit + 28)
        assert margin > 8 and (margin - 8) ** 2 > (limit + 3) ** 2 * p
    print("PASS separation of mixed parity words")


def stats(p, Y, W):
    full = (1 << p) - 1
    a = sum(1 << x for x in W)
    b = sum(1 << ((-x) % p) for x in W)
    word = 0
    for y in Y:
        word ^= (a >> y) | (a << (p - y))
        word ^= (b << y) | (b >> (p - y))
    word &= full
    assert word & 1 == 0

    return *measures(p, word), word


def measures(p, word):
    full = (1 << p) - 1
    bal = abs(p - 1 - 2 * word.bit_count())
    corr = max(
        abs(p - 2 * ((word ^ (word >> j) ^ (word << (p - j))) & full).bit_count())
        for j in range(1, p // 2 + 1)
    )
    return bal, corr


def sample(rng, p, k):
    s = set()
    while len(s) < k:
        i = rng.getrandbits(p.bit_length())
        if i < p:
            s.add(i)
    return s


def control(p, k, w):
    rng = Random((p << 32) + (k << 16) + w)
    rows = [stats(p, sample(rng, p, k), sample(rng, p, w))[:2] for _ in range(1024)]
    return [sorted(v)[j] for v in zip(*rows, strict=True) for j in (511, 972)]


def diagnose(data, gk):
    sets = gk["sets"]
    assert len(witnesses()) == 10 and len(sets) == 12
    for i, ((p, A), expected) in enumerate(
        zip(witnesses() + sets, data["mixed"], strict=True)
    ):
        k = len(A)
        d, r = mixed(p, A)
        if i < 10:
            assert 1 <= min(r) <= max(r) <= 7
            assert not isprime_small(p) or 7 * (p - 1) != 2 * k * (k - 1)
        else:
            G, penalty, *_ = prior.gk.score(p, A)
            assert G == [0, 4, 0, 0, 0, 16, 84, 268, 476, 924, 460, 640][i - 10]
            assert (penalty == 0) == (i in (11, 12, 13, 15))
        Y = {2 * x % p for x in A}
        W = {x for x, v in enumerate(r) if v % 4 in (0, 1)}
        b, c, m = stats(p, Y, W)
        assert m == sum(z << i for i, z in enumerate(mask(d)))
        w = len(W)
        assert [p, k, w, b, c, *control(p, k, w)] == expected
        print("mixed", expected)
    for p, k, result in [
        (233, 29, [16, 40, 57, 73]),
        (673, 49, [24, 68, 111, 139]),
        (701, 50, [24, 76, 115, 145]),
    ]:
        assert control(p, k, 4 * k - 3) == result
    prior.old.adversaries()
    assert all(2 * k * (k - 1) != 7 * 400 for k in range(402))
    print("PASS mixed parity and capped controls")


def cell(p, h, t):
    top = sorted(range(p), key=lambda i: h[i].a, reverse=True)
    S = top[:t]
    assert min(h[i].a for i in S) > max(h[i].b for i in top[t:])
    l = iv.sqrt(iv.mpf(p) / (t * (p - t)))
    c = [l * iv.cos(2 * iv.pi * j / p) for j in range(p)]
    s = [-l * iv.sin(2 * iv.pi * j / p) for j in range(p)]
    return [
        (sum(c[x * j % p] for x in S), sum(s[x * j % p] for x in S))
        for j in range(1, p // 2 + 1)
    ]


def dual(p, A, B, L, N=256):
    U = 0
    R = [(iv.cos(2 * iv.pi * j / N), iv.sin(2 * iv.pi * j / N)) for j in range(N)]
    for (x, y), (z, w) in zip(A, B, strict=True):
        u = max(
            (2 * (x * c + y * s) + L * (z * R[2 * j % N][0] + w * R[2 * j % N][1])).b
            for j, (c, s) in enumerate(R)
        )
        U += u + (iv.pi / N) ** 2 * (
            iv.sqrt(x * x + y * y) + 2 * L * iv.sqrt(z * z + w * w)
        )
    return 2 * U / p


def joint(row, expected, mag, price):
    p, k, _, _, nums = row
    assert row[2] == 1 and all(type(x) is int for x in row[:3] + row[3] + nums)
    boxes = phase(row)
    angles = [iv.mpf(v) / 10**13 for v in nums]
    h1, h2 = [
        [
            x / iv.sqrt(p)
            for x in prev.synthesis(p, [(iv.cos(i * u), iv.sin(i * u)) for u in angles])
        ]
        for i in (1, 2)
    ]
    D, V, j = losses(p, k, h1, h2)
    assert boxes + [prev.box(D), prev.box(D + V), j] == expected
    print("PASS coupled phase", p, D, V, D + V, j)
    A, B = cell(p, h1, k), cell(p, h2, j)
    f = iv.mpf(p - 1) / p
    cap = (10 - 2 * iv.sqrt(6) - 2 * iv.sqrt(2) - iv.sqrt(3)) / 4
    assert D + V > cap

    def mean_abs(pair):
        return 2 * sum(iv.sqrt(x * x + y * y) for x, y in pair) / p

    lower = 1 + 2 * f - 2 * mean_abs(A) - mean_abs(B) ** 2
    assert lower > iv.mpf(mag) / 1000 > cap
    # Fixed cuts. At D_bin <= C_PD the second moment overlap is >= sqrt(f-C_PD).
    paid = 1 + f + 2 * iv.sqrt(f - cap) - dual(p, A, B, 2)
    assert paid > iv.mpf(price) / 1000 > cap
    print("PASS cut bounds", p, lower, paid)


if __name__ == "__main__":
    assert __debug__
    audit()
    data = read("global_trace.json")
    gk = read("gk.json")
    diagnose(data, gk)
    separation()
    joint(
        gk["phase"][0],
        [0, 1747118, 1000001, 6426183, 116747, 296, 385813, 502561, 22],
        193,
        271,
    )
    joint(
        read("local_norm61.json"),
        [0, 1864949, 1035389, 6856363, 133366, 380, 373460, 506827, 26],
        201,
        258,
    )
    joint(
        data["phase"][0],
        [0, 1658511, 1197004, 6604974, 151755, 207, 255271, 407027, 27],
        158,
        170,
    )
    joint(
        data["phase"][1],
        [0, 1867046, 1000000, 6797811, 166160, 528, 295229, 461389, 28],
        240,
        262,
    )
    certify(data)
    print("PASS global trace and coupled diagnostics")
