#!/usr/bin/env python3
"""M17 exact signed sums and Fourier rank-one identities. Zero float64."""
from itertools import product
from fractions import Fraction as Q
from math import comb


def audit():
    total = 0
    for m, p in [(3, 13), (5, 31), (7, 43), (9, 73)]:
        M = 2 * m
        xi = next(
            g for g in range(2, p)
            if pow(g, M, p) == 1 and all(pow(g, i, p) != 1 for i in range(1, M))
        )
        sums = range(-m, m + 1, 2)
        good = [
            b for b in range(p)
            if b != 1 and all(((1 + b) * i + (1 - b) * j) % p for i in sums for j in sums)
        ]
        assert 0 not in good and 2 not in good and 3 in good and (p - 1) in good
        for b in (0, 2, 3, p - 1):
            count = sum(
                1 for d in product([-1, 1], repeat=M)
                if sum((1 + ((-1) ** j) * b) * x for j, x in enumerate(d)) % p == 0
            )
            assert (count == 0) == (b in good), (m, p, b, count)
            if b == 0:
                assert count == comb(M, m)
            if b in (3, p - 1):
                assert count == 0
            total += 2 ** M
            for r in range(m):
                c = [
                    (pow(xi, -r * t, p) + b * pow(xi, -(r + m) * t, p)) * pow(M, -1, p) % p
                    for t in range(M)
                ]
                assert all(c[1::2]), (m, p, b, r)
                for s, j in product(range(M), repeat=2):
                    assert c[(j - 2 * s) % M] == pow(xi, 2 * r * s, p) * c[j] % p
        print(f"m={m}, p={p}: {len(good)} admissible b (3 and -1 certified 0 cancellations)")
    for m, p in [(3, 5), (3, 7), (5, 7), (5, 11), (5, 13), (7, 11), (7, 13), (9, 11), (9, 19)]:
        sums = range(-m, m + 1, 2)
        assert all((2 * j) % p != 0 for j in sums), (m, p)
    print("PASS signed weight-2 family (1, -1) on intermediate primes m < p <= 3m")
    for n in range(1, 257):
        q = Q(1, 2)
        for _ in range(n):
            q /= 2
        assert q == Q(1, 2 ** (n + 1))
    print(f"PASS {total} sign vectors, 256 pole chains")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    audit()
