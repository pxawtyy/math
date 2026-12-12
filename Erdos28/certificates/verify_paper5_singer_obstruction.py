#!/usr/bin/env python3
"""
verify_paper5_singer_obstruction.py - Paper 5, Singer/Graham-MacWilliams
obstruction remark following Theorem M11. Exact integer arithmetic only:
no floating-point arithmetic anywhere in this file (timings are integer
nanosecond counts from time.perf_counter_ns).

[S1] Arithmetic at the first Singer pair (307, 17), at the removed sieve
     pair (223, 7) with 2^32 = 7 (mod 223), and at the next Singer-prime
     pair (1723, 41).
[S2] Census of odd-prime pairs (m, p) with 293 < m < 2000, 4p <= m+1 and
     ord_m(p) <= 6. Membership in the census is decided by the six exact
     powers p^1, ..., p^6 modulo m (ord_m(p) <= 6 iff one of them is 1),
     never by a full order loop over all pairs.
[S3] Singer difference sets over F_{p^3} for p = 3, 5, 17, built in
     F_p[X]/(f) with f an irreducible cubic (a cubic over F_p is
     irreducible iff it has no root in F_p, checked exactly).
     A primitive element alpha is found by deterministic lexicographic
     search using the exact criterion alpha^(p^3-1) = 1 and
     alpha^((p^3-1)/q) != 1 for every prime q dividing p^3-1, with
     exponentiation by squaring in degree < 3 (this is the optimisation
     over naive repeated multiplication; measured times are printed).
     The trace-zero exponents give the perfect difference set D, and the
     discrete Fourier transform over F_p is computed exactly in F_{p^3}
     at a primitive m-th root zeta = alpha^(p-1).
"""
import sys
import time
from collections import Counter

sys.dont_write_bytecode = True


def check(ok):
    if not ok:
        raise ArithmeticError("Singer obstruction check failed")


def elapsed_ms(start_ns):
    return (time.perf_counter_ns() - start_ns) // 1000000


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1 if d == 2 else 2
    return True


def prime_factors(n):
    out = set()
    d = 2
    t = n
    while d * d <= t:
        if t % d == 0:
            out.add(d)
            while t % d == 0:
                t //= d
        d += 1 if d == 2 else 2
    if t > 1:
        out.add(t)
    return sorted(out)


def ord_mod(a, m):
    cur = 1
    for k in range(1, m + 1):
        cur = (cur * a) % m
        if cur == 1:
            return k
    raise ArithmeticError("no order found")


def primes_upto(n):
    sieve = [1] * (n + 1)
    sieve[0] = 0
    if n >= 1:
        sieve[1] = 0
    d = 2
    while d * d <= n:
        if sieve[d]:
            for multiple in range(d * d, n + 1, d):
                sieve[multiple] = 0
        d += 1
    return [i for i in range(2, n + 1) if sieve[i]]


# ---------------------------------------------------------------- S1
def section_s1():
    start = time.perf_counter_ns()
    check(17 * 17 + 17 + 1 == 307 and is_prime(307))
    check(ord_mod(17, 307) == 3)
    d2 = ord_mod(2, 307)
    check(d2 == 102 and 306 % d2 == 0 and 306 // d2 == 3)
    print("[S1] 17^2+17+1 = 307 prime, ord_307(17) = 3")
    print("[S1] ord_307(2) = 102, index of <2> in F_307^x = 306/102 = 3")

    check(is_prime(223))
    check(pow(2, 32, 223) == 7)
    d7 = ord_mod(7, 223)
    d2_223 = ord_mod(2, 223)
    check(d7 == 37 and 222 % d7 == 0 and 222 // d7 == 6)
    check(d2_223 == 37)
    print("[S1] 2^32 = 7 (mod 223), ord_223(7) = 37, index = 222/37 = 6")
    print("[S1] ord_223(2) = 37 (so <7> = <2>, the former sieve orbit)")

    check(41 * 41 + 41 + 1 == 1723 and is_prime(1723))
    check(ord_mod(41, 1723) == 3)
    # 1723 is the next Singer-prime case after 307: for every prime q
    # with 17 < q < 41, q^2+q+1 is composite (exact trial division).
    between = [q for q in primes_upto(40) if 17 < q < 41]
    check(all(not is_prime(q * q + q + 1) for q in between))
    print("[S1] 41^2+41+1 = 1723 prime, ord_1723(41) = 3")
    print("[S1] next Singer-prime after (307,17) is (1723,41);",
          "intervening prime q:", between, "all give composite q^2+q+1")
    print("[S1] PASS in %d ms" % elapsed_ms(start))


# ---------------------------------------------------------------- S2
def ord_at_most_6(p, m):
    cur = 1
    for k in range(1, 7):
        cur = (cur * p) % m
        if cur == 1:
            return k
    return None


def section_s2():
    start = time.perf_counter_ns()
    primes = primes_upto(1999)
    prime_set = set(primes)
    census = []
    for m in primes:
        if not 293 < m < 2000:
            continue
        for p in primes:
            if 4 * p > m + 1 or p == m:
                continue
            o = ord_at_most_6(p, m)
            if o is not None:
                census.append((m, p, o))
    check(len(census) == 54)
    by_order = Counter(o for _, _, o in census)
    check(by_order[3] == 14)
    check(sorted(by_order.items()) == [(3, 14), (4, 14), (5, 14), (6, 12)])

    enriched = {}
    for m, p, o in census:
        o2 = ord_mod(2, m)
        check((m - 1) % o2 == 0)
        enriched[(m, p)] = (o, (m - 1) // o2)
    check(enriched[(307, 17)] == (3, 3))
    check(enriched[(331, 31)] == (3, 11))
    check(enriched[(631, 43)] == (3, 14))
    check(enriched[(1723, 41)][0] == 3)

    ord3 = [(m, p, enriched[(m, p)][1]) for m, p, o in census if o == 3]
    print("[S2] census 293 < m < 2000 prime, p prime, 4p <= m+1, ord_m(p) <= 6")
    print("[S2] total pairs =", len(census),
          "by ord_m(p) =", sorted(by_order.items()))
    print("[S2] pairs with ord_m(p) = 3 (m, p, index of <2>):")
    for entry in ord3:
        print("[S2]   (m, p, ord, idx2) =", (entry[0], entry[1], 3, entry[2]))
    print("[S2] PASS in %d ms" % elapsed_ms(start))


# ---------------------------------------------------------------- S3
class CubicField:
    """F_p[X]/(X^3 + a X^2 + b X + c); elements are triples modulo p."""

    def __init__(self, p, a, b, c):
        self.p = p
        self.a = a
        self.b = b
        self.c = c

    def mul(self, x, y):
        p = self.p
        tmp = [0, 0, 0, 0, 0]
        for i in range(3):
            for j in range(3):
                tmp[i + j] = (tmp[i + j] + x[i] * y[j]) % p
        for k in (4, 3):
            coef = tmp[k] % p
            if coef:
                tmp[k] = 0
                tmp[k - 3] = (tmp[k - 3] - coef * self.c) % p
                tmp[k - 2] = (tmp[k - 2] - coef * self.b) % p
                tmp[k - 1] = (tmp[k - 1] - coef * self.a) % p
        return (tmp[0] % p, tmp[1] % p, tmp[2] % p)

    def pow(self, x, e):
        result = (1, 0, 0)
        base = x
        while e > 0:
            if e % 2 == 1:
                result = self.mul(result, base)
            base = self.mul(base, base)
            e //= 2
        return result

    def add(self, x, y):
        p = self.p
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p, (x[2] + y[2]) % p)

    def scalar_mul(self, s, x):
        p = self.p
        return ((s * x[0]) % p, (s * x[1]) % p, (s * x[2]) % p)


def find_irreducible_cubic(p):
    for a in range(p):
        for b in range(p):
            for c in range(p):
                if all((s * s * s + a * s * s + b * s + c) % p != 0
                       for s in range(p)):
                    return (a, b, c)
    raise ArithmeticError("no irreducible cubic found")


def find_primitive(field, p):
    total = p * p * p - 1
    factors = prime_factors(total)
    tried = 0
    for u0 in range(p):
        for u1 in range(p):
            for u2 in range(p):
                cand = (u0, u1, u2)
                if cand == (0, 0, 0):
                    continue
                tried += 1
                if field.pow(cand, total) != (1, 0, 0):
                    continue
                if all(field.pow(cand, total // q) != (1, 0, 0)
                       for q in factors):
                    return cand, tried
    raise ArithmeticError("no primitive element found")


def section_s3_one(p):
    start = time.perf_counter_ns()
    a, b, c = find_irreducible_cubic(p)
    field = CubicField(p, a, b, c)
    m = p * p + p + 1
    check(is_prime(m))
    alpha, tried = find_primitive(field, p)

    # Frobenius precomputed on the basis, then applied linearly:
    # trace(x) = x + x^p + x^(p^2) lies in F_p for every x.
    basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    frob_basis = [field.pow(e, p) for e in basis]

    def frob(x):
        out = (0, 0, 0)
        for i in range(3):
            out = field.add(out, field.scalar_mul(x[i], frob_basis[i]))
        return out

    def trace(x):
        out = field.add(field.add(x, frob(x)), frob(frob(x)))
        check(out[1] == 0 and out[2] == 0)
        return out[0]

    total = p * p * p - 1
    diff_set = set()
    cur = (1, 0, 0)
    for i in range(total):
        if trace(cur) == 0:
            diff_set.add(i % m)
        cur = field.mul(cur, alpha)
    D = sorted(diff_set)
    check(len(D) == p + 1)

    # Perfect difference set, exact integer autocorrelation counts:
    # r_0 = p+1 and r_t = 1 for t != 0 (over Z, hence also mod p).
    counts = Counter((x - y) % m for x in D for y in D)
    check(counts[0] == p + 1)
    check(all(counts[t] == 1 for t in range(1, m)))

    # DFT over F_p, computed in F_{p^3} at zeta = alpha^(p-1) of order m.
    zeta = field.pow(alpha, p - 1)
    check(zeta != (1, 0, 0) and field.pow(zeta, m) == (1, 0, 0))
    zeta_powers = [(1, 0, 0)]
    for _ in range(1, m):
        zeta_powers.append(field.mul(zeta_powers[-1], zeta))

    hats = []
    for j in range(m):
        value = (0, 0, 0)
        for d in D:
            value = field.add(value, zeta_powers[(j * d) % m])
        hats.append(value)
    check(hats[0] == (1, 0, 0))
    support = [j for j in range(m) if hats[j] != (0, 0, 0)]
    nonzero_support = [j for j in support if j != 0]
    neg_support = {(-j) % m for j in nonzero_support}
    check(len(support) == (m + 1) // 2)
    check(len(nonzero_support) == (m - 1) // 2)
    check(set(nonzero_support).isdisjoint(neg_support))
    check(set(nonzero_support) | neg_support == set(range(1, m)))
    check(all(field.mul(hats[j], hats[(-j) % m]) == (0, 0, 0)
              for j in range(1, m)))

    dim = (p + 1) * p // 2 + 1
    check(dim == (m + 1) // 2 == len(support))
    print("[S3] p = %d: f = X^3 + %dx^2 + %dx + %d, primitive alpha = %s"
          " (tried %d)" % (p, a, b, c, alpha, tried))
    print("[S3]   D = %s, |D| = %d = p+1" % (D, len(D)))
    print("[S3]   perfect difference set: r_0 = p+1, r_t = 1 (t != 0)")
    print("[S3]   DFT support size = %d = (m+1)/2 with m = %d;"
          " T disjoint, T union (-T) = (Z/mZ)^x" % (len(support), m))
    print("[S3]   cyclic-code dimension (p+1)p/2 + 1 = %d" % dim)
    print("[S3]   PASS for p = %d in %d ms" % (p, elapsed_ms(start)))


def main():
    section_s1()
    section_s2()
    for p in (3, 5, 17):
        section_s3_one(p)
    print("PASS: all Singer obstruction checks [S1]-[S3]")


if __name__ == "__main__":
    main()
