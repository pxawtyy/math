#!/usr/bin/env python3
"""
verify_paper5_m14_descent.py - Standalone zero-float64 verifier for
filtered descent in Paper #5 (Theorem M9 and its binary extension).

[M9-1] Binary cyclotomic norms for m = 7, 11, 13 by exact determinants.
[M9-2] Support saturation and minimal periods for M = 14.
[M9-3] Composite obstructions at M = 18, 30.

Python standard library only. Checks finite arithmetic, not the field proof.
"""
from collections import Counter


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def norm(word, m):
    """Multiplication determinant in Z[T]/Phi_m for prime m."""
    c = [(word >> i) & 1 for i in range(m)]
    n = m - 1
    # T^m = 1 and T^(m-1) = -(1 + ... + T^(m-2)).
    a = [[c[(i-j) % m] - c[(n-j) % m] for j in range(n)] for i in range(n)]
    sign = prev = 1
    for k in range(n-1):
        if not a[k][k]:
            row = next((i for i in range(k+1, n) if a[i][k]), None)
            if row is None:
                return 0
            a[k], a[row] = a[row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                q, r = divmod(pivot*a[i][j] - a[i][k]*a[k][j], prev)
                require(r == 0, (m, word, k))
                a[i][j] = q
        prev = pivot
    return sign*a[-1][-1]


def prime_factors(n):
    require(n > 0, n)
    p = 2
    while p*p <= n:
        if n % p == 0:
            yield p
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        yield n


def rotate(word, h, size):
    return ((word << h) | (word >> (size-h))) & ((1 << size)-1)


def period(word, size):
    return next(h for h in range(1, size+1) if rotate(word, h, size) == word)


def main():
    expected = {7: set(), 11: {3, 23, 67, 89},
                13: {3, 5, 53, 79, 131, 157, 313, 547, 599, 911}}
    for m, bad in expected.items():
        counts = Counter(norm(w, m) for w in range(1, (1 << m)-1))
        primes = {p for n in counts for p in prime_factors(n)} - {2, m}
        require(primes == bad, (m, primes))
        if m == 7:
            require(counts == {1: 98, 8: 28}, counts)
        print("[M9-1] PASS", m, sorted(counts.items()), sorted(primes))

    supports, masks = Counter(), Counter()
    for w in range(1 << 14):
        h = period(w, 14)
        masks[h] += 1
        parts = [sum(((w >> (2*i+b)) & 1) << i for i in range(7)) for b in (0, 1)]
        if h == 14:
            require(any(a not in (0, 127) for a in parts), w)
        if all(parts):
            supports[14//h] += 1
            if h < 14 and 127 in parts:
                require(w == 16383, w)
    require(supports == {1: 16002, 2: 126, 14: 1}, supports)
    require(masks == {1: 2, 2: 2, 7: 126, 14: 16254}, masks)
    print("[M9-2] PASS", supports, masks)

    for m in (9, 15):
        # Both parity words equal 1 + T + T^2, zero at primitive cube roots.
        w = 63
        require(period(w, 2*m) == 2*m and m % 3 == 0, m)
        for b in (0, 1):
            residues = Counter(i % 3 for i in range(m) if (w >> (2*i+b)) & 1)
            require(residues == {0: 1, 1: 1, 2: 1}, residues)
        print("[M9-3] PASS", 2*m)


if __name__ == "__main__":
    main()
