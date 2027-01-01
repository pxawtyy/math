"""Verify the 80 cofactors, orientation witnesses and the partial trace cutoff.
Run python -B verify_cofactors233.py. The factors in the input ledger
are proposals, not trusted primality claims.
"""

import ast
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path

from sympy import ZZ

import verify_global_trace as gt
import verify_profile233 as history
from verify_local_norm import isprime_small


def audit():
    history.audit()
    bad = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in bad | {"complex"}
        for key in ("id", "attr", "module", "name", "asname"):
            x = getattr(node, key, None)
            if isinstance(x, str):
                assert not bad.intersection(x.split("."))
    print("PASS AST cofactor audit")


def residual_degree(a, b, R):
    B = gt.target(233, 29)
    for i in (a, 233 - a):
        B[i] -= 1
    for i in (b, 233 - b):
        B[i] += 1
    x, y = [1] * 233, B
    # Every division uses a unit. Reduction commutes with this sequence
    # in each residue field, preserving the degrees and final monic gcd.
    while y:
        v = pow(y[-1], -1, R)
        while len(x) >= len(y):
            j = len(x) - len(y)
            c = x[-1] * v % R
            for i, w in enumerate(y):
                x[i + j] = (x[i + j] - c * w) % R
            while x and x[-1] == 0:
                x.pop()
        x, y = y, x
    h = [v * pow(x[-1], -1, R) % R for v in x]
    assert len(h) == 3 and h[0] == h[2] == 1
    return h[1]


def progression_gcd(residuals):
    # All possible split primes up to 270^4 in degree one.
    n = (270**4 - 1) // 466
    keep = bytearray([1]) * (n + 1)
    for l in range(3, 270**2 + 1, 2):
        if l == 233 or not isprime_small(l):
            continue
        i = (-pow(466, -1, l)) % l
        if 1 + 466 * i == l:
            i += l
        if i <= n:
            keep[i : n + 1 : l] = bytes(1 + (n - i) // l)
    total = ZZ(prod(residuals))
    acc = ZZ(1)
    for start in range(1, n + 1, 512):
        acc *= ZZ(
            prod(466 * i + 1 for i in range(start, min(start + 512, n + 1)) if keep[i])
        )
        acc %= total
    return int(total.gcd(acc))


def check():
    ledger = gt.read("cofactors233.json")
    old = gt.read("profile233.json")
    known = {(a, b): (f, R) for a, b, t, f, R in old["profiles"] if t == "partial"}
    norms = history.norms()
    orientations = {(r[2], r[3]): r for r in ledger["orientations"]}
    assert len(orientations) == len(ledger["orientations"])
    assert len(known) == len(ledger["profiles"]) == 80
    start = []
    sizes = Counter()
    counts = Counter()
    pure = []
    updated = []
    for a, b, e, n, label, f, C in ledger["profiles"]:
        f0, R = known.pop((a, b))
        P = norms[a, b]
        assert all(type(t) is int for t in (a, b, e, n, C, *f0, *f))
        assert e == 4 * ((a == 3) + (pow(b, 116, 233) == 1))
        assert R > 1 and R * prod(f0) == P and gcd(R, prod(f0)) == 1
        for q in set(f0):
            gt.prove_prime(q, old["lucas"])
        assert n == len(str(R)) and pow(2, R - 1, R) != 1 and isqrt(R) ** 2 != R
        assert 124 <= n <= 161
        start.append(R)
        sizes[e, n // 10] += 1
        if e == 0:
            pure.append((b, n))
        residual_degree(a, b, R)
        assert C >= 1 and C * prod(f) == R and gcd(C, prod(f)) == 1
        assert f == sorted(f)
        for q in set(f):
            gt.prove_prime(q, ledger["lucas"])
            assert q % 233 in (1, 232)
        if C > 1:
            assert pow(2, C - 1, C) != 1
        inert = [q for q, v in Counter(f).items() if q % 233 == 232 and v % 2]
        if inert:
            status = "local"
        elif C == 1:
            row = orientations.pop((a, b))
            assert row[:5] == [233, 29, a, b, sorted(f0 + f)]
            history.ct.check_split(row, P, {**old["lucas"], **ledger["lucas"]})
            print("trace", a, b, [w[1] for w in row[-1]])
            status = "trace"
        else:
            assert isqrt(C) ** 2 != C
            status = "open"
        assert label == status
        counts[e, status] += 1
        if f:
            updated.append((a, b, status, len(str(C)) if C > 1 else 0))
    assert not known and not orientations
    assert min(start) >= 10**123 and min(start) < 10**124
    assert ZZ(1).primorial_ui(10**8).gcd(ZZ(prod(start))) == 1
    assert progression_gcd(start) == 1
    assert 270**4 == 5314410000 and 8 * 270 * 8 > 116**2 + 2 * 233 * 8
    assert max(r * (8 - r) for r in range(8)) == 16
    assert sizes == {
        (0, 14): 5,
        (0, 15): 11,
        (0, 16): 7,
        (4, 12): 1,
        (4, 13): 3,
        (4, 14): 10,
        (4, 15): 13,
        (4, 16): 13,
        (8, 12): 1,
        (8, 13): 1,
        (8, 14): 3,
        (8, 15): 4,
        (8, 16): 8,
    }
    assert pure == [
        (5, 146),
        (6, 161),
        (11, 161),
        (20, 156),
        (24, 151),
        (27, 156),
        (35, 154),
        (41, 161),
        (45, 161),
        (53, 147),
        (57, 151),
        (67, 161),
        (70, 154),
        (73, 145),
        (80, 157),
        (83, 145),
        (86, 156),
        (87, 145),
        (95, 161),
        (99, 154),
        (111, 161),
        (114, 153),
        (115, 158),
    ]
    print("updates", updated)
    print("partition", counts)
    assert updated == [
        (1, 70, "local", 0),
        (1, 86, "trace", 0),
        (1, 99, "local", 0),
        (1, 114, "local", 129),
        (3, 2, "local", 138),
        (3, 27, "local", 141),
    ]
    assert counts == {
        (0, "open"): 19,
        (0, "trace"): 1,
        (0, "local"): 3,
        (4, "open"): 39,
        (4, "local"): 1,
        (8, "open"): 16,
        (8, "local"): 1,
    }


if __name__ == "__main__":
    assert __debug__
    audit()
    check()
    print("PASS cofactor audit and degree-eight trace cutoff")
