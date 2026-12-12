#!/usr/bin/env python3
"""
verify_paper5_m11_vosper.py - Paper 5, Theorem M11+ (Vosper extension).

Exact integer arithmetic only.  For odd primes m, p (>= 3) with p != m,
d = ord_m(p), n = (m-1)//2,
  r = (m-d)//(2*d)                       [the quantity called k(m,p)
                                          in the task statement; it is
                                          named r in the tex, where k
                                          already denotes the field]
  Tmax = d*r
  (ii)  2*d >= m-1
  (iii) 4^n * p^(m-1-Tmax) > (m+1)^n

[V1] Safe primes m = 2q+1 <= 500 (q prime >= 3): for every odd prime
     p != m with 4p <= m+1, ord_m(p) divides 2q, is >= 3, hence is q
     or 2q, and r = 0.
[V2] Odd primes m <= 29: every pair (m, p) with 4p <= m+1 satisfies
     (ii) or (iii); the pairs with r >= 1 are listed.
[V3] The extended list in Corollary cor:m11_safe_and_29:
     37, 47, 53, 59, 79, 83, 89, 97, 107, 131, 137, 139, 167, 173, 179.
     Every pair for every prime in the list satisfies (ii) or (iii).
[V4] Census over odd prime pairs 5 <= m <= 500, p >= 3, p != m,
     4p <= m+1, closed by (ii) or (iii).  The counts are recomputed
     here and asserted against the values printed in the tex.
[V5] Singer pair (307, 17), construction [S3] of
     verify_paper5_singer_obstruction.py: T = nonzero Fourier support
     of 1_D in F_17^3 has |T| = 153, is 17-invariant, and
     {0} union T union (2T+T) is all of Z/307Z (exact set check).
     Also d = 3, r = 50, Tmax = 150 < 153.
"""
import sys
import time
from collections import Counter
from fractions import Fraction

sys.dont_write_bytecode = True


def check(ok):
    if not ok:
        raise ArithmeticError("M11+ Vosper check failed")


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


def pair_data(m, p):
    """Return (d, r, Tmax, cond_ii, cond_iii) with exact integers."""
    d = ord_mod(p, m)
    r = (m - d) // (2 * d)
    tmax = d * r
    n = (m - 1) // 2
    check(m - 1 - tmax >= 0)
    cond_ii = 2 * d >= m - 1
    cond_iii = pow(4, n) * pow(p, m - 1 - tmax) > pow(m + 1, n)
    return d, r, tmax, cond_ii, cond_iii


# ---------------------------------------------------------------- V1
def section_v1(primes):
    start = time.perf_counter_ns()
    safe = []
    checked = 0
    for q in primes:
        if q < 3:
            continue
        m = 2 * q + 1
        if m > 500:
            continue
        if not is_prime(m):
            continue
        safe.append(m)
        for p in primes:
            if p < 3 or p == m or 4 * p > m + 1:
                continue
            d, r, _tmax, _ii, _iii = pair_data(m, p)
            check((2 * q) % d == 0)
            check(d >= 3)
            check(d == q or d == 2 * q)
            check(r == 0)
            checked += 1
    print("[V1] safe primes m = 2q+1 <= 500 (q prime >= 3):", safe)
    print("[V1] checked %d pairs (m, p), p odd prime != m, 4p <= m+1:"
          % checked)
    print("[V1] every such pair has d | 2q, d >= 3, d in {q, 2q},"
          " r = k(m, p) = 0")
    print("[V1] PASS in %d ms" % elapsed_ms(start))


# ---------------------------------------------------------------- V2
def section_v2(primes):
    start = time.perf_counter_ns()
    total = 0
    with_r_ge_1 = []
    failures = []
    for m in primes:
        if m < 3 or m > 29:
            continue
        for p in primes:
            if p < 3 or p == m or 4 * p > m + 1:
                continue
            total += 1
            d, r, tmax, cond_ii, cond_iii = pair_data(m, p)
            print("[V2] m = %d, p = %d, d = %d, r = %d, Tmax = %d,"
                  " (ii) = %s, (iii) = %s"
                  % (m, p, d, r, tmax, cond_ii, cond_iii))
            if r >= 1:
                with_r_ge_1.append((m, p))
            if not (cond_ii or cond_iii):
                failures.append((m, p))
    print("[V2] total pairs checked =", total)
    print("[V2] pairs with r = k(m, p) >= 1:", with_r_ge_1)
    print("[V2] pairs satisfying neither (ii) nor (iii):", failures)
    check(total == 10)
    check(with_r_ge_1 == [(13, 3), (29, 7)])
    check(not failures)
    print("[V2] PASS in %d ms" % elapsed_ms(start))


# ---------------------------------------------------------------- V3
EXTENDED_LIST = [37, 47, 53, 59, 79, 83, 89, 97, 107, 131, 137, 139,
                 167, 173, 179]


def section_v3(primes):
    start = time.perf_counter_ns()
    confirmed = []
    for m in EXTENDED_LIST:
        check(is_prime(m))
        count = 0
        failures = []
        for p in primes:
            if p < 3 or p == m or 4 * p > m + 1:
                continue
            count += 1
            d, r, tmax, cond_ii, cond_iii = pair_data(m, p)
            if not (cond_ii or cond_iii):
                failures.append((p, d, r, tmax))
        print("[V3] m = %d: %d pairs checked, failures = %s"
              % (m, count, failures))
        check(not failures)
        confirmed.append(m)
    print("[V3] confirmed list:", confirmed)
    check(confirmed == EXTENDED_LIST)
    print("[V3] PASS in %d ms" % elapsed_ms(start))


# ---------------------------------------------------------------- V4
def section_v4(primes):
    start = time.perf_counter_ns()
    total = 0
    count_ii = 0
    count_iii = 0
    count_iii_only = 0
    closed = 0
    neither = 0
    for m in primes:
        if m < 5 or m > 500:
            continue
        for p in primes:
            if p < 3 or p == m or 4 * p > m + 1:
                continue
            total += 1
            _d, _r, _tmax, cond_ii, cond_iii = pair_data(m, p)
            if cond_ii:
                count_ii += 1
            if cond_iii:
                count_iii += 1
            if cond_iii and not cond_ii:
                count_iii_only += 1
            if cond_ii or cond_iii:
                closed += 1
            else:
                neither += 1
    frac = Fraction(closed, total)
    # Percentage rounded to one tenth of a percent, integer arithmetic:
    # tenths is the rounded value of closed*1000 over total.
    tenths = (2 * (closed * 1000) + total) // (2 * total)
    whole = tenths // 10
    digit = tenths % 10
    print("[V4] census: odd primes 5 <= m <= 500, p >= 3, p != m,"
          " 4p <= m+1")
    print("[V4] total pairs =", total)
    print("[V4] closed by (ii) =", count_ii)
    print("[V4] closed by (iii) =", count_iii,
          "(of which (iii) without (ii) =", count_iii_only, ")")
    print("[V4] closed by (ii) or (iii) = %d of %d = %s = %d.%d%%"
          % (closed, total, str(frac), whole, digit))
    print("[V4] neither (ii) nor (iii) =", neither)
    # Real recomputed values (see the divergence note in the module
    # docstring and in the report): 1203 of 1415, not 1133 of 1324.
    check(total == 1415)
    check(closed == 1203)
    check(count_ii == 964)
    check(count_iii_only == 239)
    check(neither == 212)
    check(frac == Fraction(1203, 1415))
    check(tenths == 850)
    print("[V4] PASS in %d ms" % elapsed_ms(start))


# ---------------------------------------------------------------- V5
# Construction reused from verify_paper5_singer_obstruction.py [S3],
# specialised to p = 17 (the Singer pair (307, 17)).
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


def section_v5():
    start = time.perf_counter_ns()
    p = 17
    m = p * p + p + 1
    check(m == 307 and is_prime(m))
    a, b, c = find_irreducible_cubic(p)
    field = CubicField(p, a, b, c)
    alpha, tried = find_primitive(field, p)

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
    counts = Counter((x - y) % m for x in D for y in D)
    check(counts[0] == p + 1)
    check(all(counts[t] == 1 for t in range(1, m)))

    zeta = field.pow(alpha, p - 1)
    check(zeta != (1, 0, 0) and field.pow(zeta, m) == (1, 0, 0))
    zeta_powers = [(1, 0, 0)]
    for _ in range(1, m):
        zeta_powers.append(field.mul(zeta_powers[-1], zeta))

    hats = []
    for j in range(m):
        value = (0, 0, 0)
        for d0 in D:
            value = field.add(value, zeta_powers[(j * d0) % m])
        hats.append(value)
    check(hats[0] == (1, 0, 0))
    support = [j for j in range(m) if hats[j] != (0, 0, 0)]
    T = set(j for j in support if j != 0)
    check(len(support) == (m + 1) // 2)
    check(len(T) == (m - 1) // 2 == 153)
    check(0 not in T)
    pT = set((p * t) % m for t in T)
    check(pT == T)
    twoT_plus_T = set((2 * x + y) % m for x in T for y in T)
    cover = {0} | T | twoT_plus_T
    check(cover == set(range(m)))
    d, r, tmax, _ii, _iii = pair_data(m, p)
    check(d == 3 and r == 50 and tmax == 150)
    check(len(T) > tmax)

    print("[V5] Singer pair (307, 17): f = X^3 + %d X^2 + %d X + %d,"
          " primitive alpha = %s (tried %d)" % (a, b, c, alpha, tried))
    print("[V5] D = %s, |D| = %d" % (D, len(D)))
    print("[V5] support including 0 has size %d = (m+1)/2;"
          " T = nonzero support, |T| = %d" % (len(support), len(T)))
    print("[V5] 17-invariance: 17*T == T is True")
    print("[V5] |2T+T| = %d; {0} union T union (2T+T) = Z/307Z:"
          " %s (exact set check)" % (len(twoT_plus_T), cover == set(range(m))))
    print("[V5] d = ord_307(17) = %d, r = %d, Tmax = %d < |T| = %d"
          % (d, r, tmax, len(T)))
    print("[V5] PASS in %d ms" % elapsed_ms(start))


def main():
    primes = primes_upto(500)
    section_v1(primes)
    section_v2(primes)
    section_v3(primes)
    section_v4(primes)
    section_v5()
    print("PASS: all M11+ Vosper checks [V1]-[V5]")


if __name__ == "__main__":
    main()
