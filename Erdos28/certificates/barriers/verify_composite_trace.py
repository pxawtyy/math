"""Composite exchange certificates for barriers. Run python -B verify_composite_trace.py.
Requires the integer backend of verify_global_trace. No search routines are used.
"""

import ast
from collections import Counter
from math import gcd, isqrt, prod
from pathlib import Path

from sympy import ZZ

import verify_global_trace as gt
from verify_local_norm import isprime_small, target

LIMIT = 10**8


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
    print("PASS AST composite trace")


def exclude_powers(P, exponents):
    # Binary search for the floor e-th root with exact integer endpoints.
    for e in exponents:
        if e >= P.bit_length():
            break
        lo = 1 << ((P.bit_length() - 1) // e)
        hi = lo * 2
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if mid**e <= P:
                lo = mid
            else:
                hi = mid
        assert lo**e < P < hi**e


def small_split_product(p):
    # Sieve 1+2pi up to LIMIT. Keep the prime itself if it occurs.
    n = (LIMIT - 1) // (2 * p)
    keep = bytearray([1]) * (n + 1)
    for l in range(3, isqrt(LIMIT) + 1, 2):
        if l == p or not isprime_small(l):
            continue
        i = (-pow(2 * p, -1, l)) % l
        if 1 + 2 * p * i == l:
            i += l
        for j in range(i, n + 1, l):
            keep[j] = 0
    primes = [1 + 2 * p * i for i in range(1, n + 1) if keep[i]]
    return primes, prod(primes)


def check_split(row, P, fac):
    p, k, a, b, f, roots, certs = row
    assert len(f) == len(set(f)) >= 2 and prod(f) == P
    assert len(certs) == 1 << (len(f) - 1)
    B = target(p, k)
    for i in (a, p - a):
        B[i] -= 1
    for i in (b, p - b):
        B[i] += 1
    for q, r in zip(f, roots, strict=True):
        gt.prove_prime(q, fac)
        assert q % p == 1 and 1 < r < q and pow(r, p, q) == 1
        assert sum(c * pow(r, i, q) for i, c in enumerate(B)) % q == 0
    # The last prime is fixed. Each other bit reverses one conjugate pair.
    for m, (d, T, x, z) in enumerate(certs):
        assert gt.trace_test(p, k, a, b, d, T, x, z) == B
        h = (p - 1) // d
        H = [i for i in range(1, p) if pow(i, h, p) == 1]
        cosets = sorted({tuple(sorted(i * j % p for j in H)) for i in range(1, p)})
        for j, (q, r) in enumerate(zip(f, roots, strict=True)):
            u = pow(r, -1, q) if (m >> j) & 1 else r
            assert (
                sum(
                    v * sum(pow(u, i, q) for i in C)
                    for v, C in zip(x, cosets, strict=True)
                )
                % q
                == 0
            )


def residuals():
    # The lists identify rows only. Reconstruct every norm from scratch.
    data = gt.read("composite_trace.json")
    excluded = {(p, a, b) for p, a, b, q in data["local"]}
    for rows in (data["split"], gt.read("global_trace.json")["trace"]):
        excluded.update((row[0], row[2], row[3]) for row in rows)
    primorial = ZZ(1).primorial_ui(LIMIT)
    assert isprime_small(89) and 89**2 % 233 == 232 and pow(89, 4, 233) == 1
    for p, k, expected in [(233, 29, (62, 83, 4)), (673, 49, (267, 183, 0))]:
        rows = [(a, b, P) for a, b, P in gt.crt(p, k) if (p, a, b) not in excluded]
        small = int(primorial.gcd(ZZ(prod(P for a, b, P in rows))))
        untouched = local = 0
        for a, b, P in rows:
            R = P
            while (g := gcd(R, small)) > 1:
                R //= g
            untouched += R == P
            assert R > 2 and R % 2 and pow(2, R - 1, R) != 1
            if p == 233 and P % 89 == 0:
                assert P % 89**2 == 0 and P % 89**3 != 0
                local += 1
                print("order four", p, a, b)
        assert (untouched, len(rows) - untouched, local) == expected
        print("PASS residuals", p, expected, flush=True)


def check():
    data = gt.read("composite_trace.json")
    loc = {(p, a, b): q for p, a, b, q in data["local"]}
    split = {(r[0], r[2], r[3]): r for r in data["split"]}
    assert len(loc) == len(data["local"]) and len(split) == len(data["split"])
    assert loc.keys().isdisjoint(split)
    for p, k, n, prime, local, hist, orient in [
        (61, 15, 58, 12, 30, {2: 11, 3: 4, 4: 1}, 46),
        (233, 29, 230, 6, 69, {2: 9, 3: 1}, 22),
        (673, 49, 670, 7, 210, {2: 3}, 6),
    ]:
        rows = gt.crt(p, k)
        assert len(rows) == n and isprime_small(p) and 7 * (p - 1) == 2 * k * (k - 1)
        assert 2 * k - 17 > isqrt(p)
        exponents = [
            e
            for e in range(2, max(P.bit_length() for a, b, P in rows))
            if isprime_small(e)
        ]
        small, product = small_split_product(p)
        L = 0
        S = Counter()
        O = 0
        remaining = []
        for a, b, P in rows:
            exclude_powers(P, exponents)
            key = p, a, b
            if key in loc:
                q = loc.pop(key)
                gt.prove_prime(q, data["lucas"])
                assert q % p == p - 1 and P % q == 0 and P % (q * q) != 0 and P > q
                L += 1
            elif key in split:
                row = split.pop(key)
                assert row[1] == k
                check_split(row, P, data["lucas"])
                S[len(row[4])] += 1
                O += len(row[6])
            else:
                remaining.append(P)
                # Reject a split semiprime with a small factor by an explicit
                # compositeness witness for the cofactor.
                if gcd(P, product) > 1:
                    q = next(q for q in small if P % q == 0)
                    R = P // q
                    assert R > 2 and pow(2, R - 1, R) != 1
        assert L == local and S == hist and O == orient
        if p == 61:
            assert len(remaining) == prime
            for P in remaining:
                gt.prove_prime(P, gt.read("global_trace.json")["factors"])
        print(
            "PASS",
            p,
            "profiles",
            n,
            "local",
            L,
            "split",
            dict(S),
            "orientations",
            O,
            "outside new lists",
            len(remaining),
            flush=True,
        )
    assert not loc and not split


if __name__ == "__main__":
    assert __debug__
    audit()
    check()
    residuals()
    print("PASS composite trace, semiprime cutoff and perfect power exclusions")
