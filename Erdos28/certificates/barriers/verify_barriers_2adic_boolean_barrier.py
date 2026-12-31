#!/usr/bin/env python3
"""
Explicit Boolean exact-Teichmuller barrier family for even moduli m = 6q,
q == 1 (mod 4).

Construction:
  N = 3q, m = 2N = 6q, H = 3 Z / N (|H| = q),
  B0 = {0} union (1+H) union (2+H)  (size 2q+1),
  B1 = H                             (size q),
  A  = {2 b : b in B0} union {2 c + 1 : c in B1} subset Z/mZ.

It satisfies:
  * A is Boolean (0/1 indicator), |A| = N+1 = m/2 + 1.
  * Carry set V^c = empty: for every n, R(n)=(r_A(n)-c(n))/2 is ODD,
    where c(n)=#{a in A: 2a=n mod m}.
  * Hence coefficientwise f_A(x)^2 - f_A(x^2) == 2 J mod 4, and at
    every m-th root of unity zeta (including 1),
        f_A(zeta)^2 == f_A(zeta^2) (mod 4).
  * Yet max_n r_A(n) >= 2q -> infinity, so the pointwise Boolean cap
    1 <= r_A(n) <= 7 (and the density bound |A|=O(sqrt(m))) fails.

All arithmetic below is exact integer arithmetic.
"""

from collections import Counter


def build_family(q: int):
    assert q % 4 == 1 and q >= 5
    N = 3 * q
    m = 2 * N
    H = [3 * h for h in range(q)]
    B0 = [0] + [(3 * h + 1) % N for h in range(q)] + [(3 * h + 2) % N for h in range(q)]
    B1 = H
    assert len(set(B0)) == 2 * q + 1
    assert len(set(B1)) == q
    A = sorted({(2 * b) % m for b in B0} | {(2 * c + 1) % m for c in B1})
    assert len(A) == 3 * q + 1 == N + 1
    return m, N, A, B0, B1


def check_q(q: int):
    m, N, A, B0, B1 = build_family(q)
    r = [0] * m
    c = [0] * m
    for a in A:
        c[(2 * a) % m] += 1
        for b in A:
            r[(a + b) % m] += 1
    assert all((r[n] - c[n]) % 2 == 0 for n in range(m))
    R = [(r[n] - c[n]) // 2 for n in range(m)]

    # Exact carry congruence: f_A(x)^2 - f_A(x^2) == 2 J mod 4.
    # Coefficient at n is r[n]-c[n].
    assert all((r[n] - c[n]) % 4 == 2 for n in range(m))
    # Equivalently R(n) odd at every n, so V^c is empty.
    assert all(x % 2 == 1 for x in R)
    assert all(x >= 1 for x in R)

    # Quantitative obstruction: the construction is dense and has unbounded reps.
    assert max(r) >= 2 * q
    # Explicit odd-sum distribution: realizability of 2 and 2q.
    odd_vals = Counter(r[(2 * j + 1) % m] for j in range(N))
    assert odd_vals[2] == q and odd_vals[2 * q] == 2 * q
    # Exact total identity K(K-1)=4|W|+2m (since V=all).
    K = len(A)
    assert K * (K - 1) == 2 * m + 4 * sum((x - 1) // 2 for x in R)
    # Density diverges: mu=K^2/m -> infinity.
    mu_num = K * K
    mu_den = m
    assert mu_num * 4 > 4 * 4 * mu_den  # mu > 4 for all q >= 5 (indeed grows)
    return {
        "q": q,
        "m": m,
        "K": K,
        "max_r": max(r),
        "min_r": min(r),
        "Vc": 0,
        "mu_num": mu_num,
        "mu_den": mu_den,
    }


def main():
    rows = [check_q(q) for q in range(5, 102, 4)]
    print("Exact Boolean Teichmuller barrier family: m=6q, q=1 mod 4")
    print("q    m     K    min_r max_r  |V^c|")
    for row in rows:
        print(f"{row['q']:3d} {row['m']:4d} {row['K']:4d} "
              f"{row['min_r']:5d} {row['max_r']:5d} {row['Vc']:5d}")
    print("\nPASS: all 25 exact checks; V^c=empty, congruence holds mod 4,")
    print("and max r_A -> infinity while 0 <= 1_A <= 1.")
    print("Certified exact integer arithmetic, zero floating point.")


if __name__ == "__main__":
    main()
