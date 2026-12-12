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
[S4] The characteristic-3 example behind the sharpness remark after the
     Singer obstruction: p = 3, m = 1093 (3^7 - 1 = 2*1093, ord_1093(3) = 7).
     F_{3^7} is built as F_3[X]/(f) with f the first irreducible degree-7
     polynomial in deterministic base-3 code order (no monic divisor of
     degree 1, 2 or 3 divides f, checked by exact polynomial division).
     For zeta of order 1093 (a square, != 1) set
     v(j) = 1_{Tr_{F_{3^7}/F_3}(zeta^j) != 0}.  Two exact transforms are
     computed: (i) over Z[xi_1093], reducing sum_j v(j) X^{js} modulo
     Phi_1093(X) = 1 + X + ... + X^{1092} (integer count vectors), and
     (ii) in characteristic 3, hat v(s) = sum_j v(j) zeta^{-js} in
     F_{3^7}.  They are reported separately (see section_s4).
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


# ---------------------------------------------------------------- S4
def _poly_remainder(coeffs, divisor, p):
    """Remainder of coeffs modulo divisor over F_p (lists, low to high)."""
    rem = [c % p for c in coeffs]
    deg = len(divisor) - 1
    while deg > 0 and divisor[deg] % p == 0:
        deg -= 1
    lead_inv = pow(divisor[deg] % p, -1, p)
    for k in range(len(rem) - 1, deg - 1, -1):
        coef = rem[k] * lead_inv % p
        if coef:
            for i in range(deg + 1):
                rem[k - deg + i] = (rem[k - deg + i] - coef * divisor[i]) % p
    return rem[:deg]


def _monic_poly(code, deg, p):
    coeffs = [0] * (deg + 1)
    coeffs[deg] = 1
    t = code
    for i in range(deg):
        coeffs[i] = t % p
        t //= p
    return coeffs


class DegreeSevenField:
    """F_3[X]/(X^7 + c6 X^6 + ... + c0); elements are 7-tuples over F_3."""

    def __init__(self, coeffs):
        self.p = 3
        self.c = coeffs[:7]  # c0, ..., c6 (coefficient of X^7 is 1)

    def mul(self, x, y):
        p = self.p
        tmp = [0] * 13
        for i in range(7):
            if x[i]:
                for j in range(7):
                    tmp[i + j] = (tmp[i + j] + x[i] * y[j]) % p
        for k in range(12, 6, -1):
            coef = tmp[k] % p
            if coef:
                tmp[k] = 0
                for i in range(7):
                    tmp[k - 7 + i] = (tmp[k - 7 + i] - coef * self.c[i]) % p
        return tuple(v % p for v in tmp[:7])

    def pow(self, x, e):
        result = (1, 0, 0, 0, 0, 0, 0)
        base = x
        while e > 0:
            if e % 2 == 1:
                result = self.mul(result, base)
            base = self.mul(base, base)
            e //= 2
        return result

    def add(self, x, y):
        p = self.p
        return tuple((a + b) % p for a, b in zip(x, y))

    def scalar_mul(self, s, x):
        p = self.p
        return tuple((s * a) % p for a in x)


def section_s4():
    start = time.perf_counter_ns()
    zero7 = (0, 0, 0, 0, 0, 0, 0)
    one7 = (1, 0, 0, 0, 0, 0, 0)
    m = 1093

    # (a) Arithmetic: 3^7 - 1 = 2 * 1093, 1093 prime, ord_1093(3) = 7.
    check(3 ** 7 - 1 == 2 * m)
    check(is_prime(m))
    check(ord_mod(3, m) == 7)
    print("[S4] 3^7 - 1 = 2186 = 2*1093, 1093 prime, ord_1093(3) = 7")

    # (b) F_{3^7} = F_3[X]/(f), f irreducible of degree 7 found by a
    # deterministic search in base-3 code order; a degree-7 polynomial is
    # irreducible iff no monic divisor of degree 1, 2 or 3 divides it.
    divisors = [_monic_poly(code, deg, 3)
                for deg in (1, 2, 3) for code in range(3 ** deg)]
    f = None
    f_code = None
    for code in range(3 ** 7):
        cand = _monic_poly(code, 7, 3)
        if cand[0] % 3 == 0:
            continue  # divisible by X
        if all(any(c % 3 for c in _poly_remainder(cand, g, 3))
               for g in divisors):
            f, f_code = cand, code
            break
    check(f == [2, 0, 1, 0, 0, 0, 0, 1])  # X^7 + X^2 + 2 over F_3
    field = DegreeSevenField(f)
    print("[S4] irreducible f = X^7 + X^2 + 2 (base-3 code %d), "
          "no divisor of degree 1, 2 or 3" % f_code)

    # zeta of order 1093: the square of the first nonzero element whose
    # square is != 1 (1093 is prime, so zeta != 1 and zeta^1093 = 1 give
    # ord(zeta) = 1093).
    zeta = None
    zeta_root = None
    for code in range(3 ** 7):
        x = tuple((code // 3 ** i) % 3 for i in range(7))
        if x == zero7:
            continue
        cand = field.mul(x, x)
        if cand != one7 and field.pow(cand, m) == one7:
            zeta, zeta_root = cand, x
            break
    check(zeta is not None and zeta != one7)
    print("[S4] zeta = %s of order %d (square of %s)"
          % (zeta, m, zeta_root))

    # Frobenius-linear trace Tr(x) = x + x^3 + ... + x^{3^6} in F_3.
    basis = [tuple(1 if i == j else 0 for j in range(7)) for i in range(7)]
    frob_basis = [field.pow(e, 3) for e in basis]

    def frob(x):
        out = zero7
        for i in range(7):
            if x[i]:
                out = field.add(out, field.scalar_mul(x[i], frob_basis[i]))
        return out

    def trace(x):
        out = x
        cur = x
        for _ in range(6):
            cur = frob(cur)
            out = field.add(out, cur)
        check(out[1:] == (0, 0, 0, 0, 0, 0))
        return out[0]

    zeta_powers = [one7]
    for _ in range(1, m):
        zeta_powers.append(field.mul(zeta_powers[-1], zeta))
    check(zeta_powers[-1] != one7
          and field.mul(zeta_powers[-1], zeta) == one7)
    v = [1 if trace(zeta_powers[j]) != 0 else 0 for j in range(m)]
    weight = sum(v)
    check(weight == 729)
    print("[S4] v(j) = 1_{Tr(zeta^j) != 0}: weight = %d, zeros = %d"
          % (weight, m - weight))

    # (c)(i) DFT over Z[xi_m]: for each s reduce
    # sum_j v(j) X^{js mod m} modulo Phi_m(X) = 1 + X + ... + X^{m-1}.
    # Only the X^{m-1} coefficient needs reduction (X^{m-1} = -(1 + ...
    # + X^{m-2})); the remainder is nonzero iff the counts are not all
    # equal.  Over C this gives every frequency, including s = 0.
    support_z = []
    for s in range(m):
        counts = [0] * m
        if s == 0:
            counts[0] = weight
        else:
            for j in range(m):
                if v[j]:
                    counts[(j * s) % m] += 1
        top = counts[m - 1]
        if any(counts[k] - top for k in range(m - 1)):
            support_z.append(s)
    check(support_z == list(range(m)))
    print("[S4] over Z[xi_%d]: remainder mod Phi_%d is nonzero for all "
          "%d frequencies (s = 0 included, hat v(0) = %d); over C the "
          "support is all of Z/%dZ" % (m, m, m, weight, m))

    # (c)(ii) DFT in characteristic 3: hat v(s) = sum_j v(j) zeta^{-js}
    # in F_{3^7}.  Here hat v(0) = weight = 729 = 0 in F_3.
    hats = []
    for s in range(m):
        value = zero7
        for j in range(m):
            if v[j]:
                value = field.add(value, zeta_powers[(-j * s) % m])
        hats.append(value)
    check(hats[0] == zero7)
    supp3 = [s for s in range(m) if hats[s] != zero7]
    predicted = sorted({(3 ** a + 3 ** b) % m
                        for a in range(7) for b in range(a, 7)})
    check(supp3 == predicted)
    check(0 not in supp3)
    print("[S4] over F_{3^7}: hat v(0) = 0, support T = {3^a + 3^b mod "
          "%d : 0 <= a <= b <= 6}, |T| = %d" % (m, len(supp3)))
    print("[S4]   T = %s" % (supp3,))

    def sumset(A, B):
        return {(a + b) % m for a in A for b in B}

    T = set(supp3)
    TT = sumset(T, T)
    T4 = sumset(TT, TT)
    check(len(TT) == 189 and len(T4) == 903)
    check(len(TT - T) == 161)
    print("[S4]   |T+T| = %d, |4T| = %d < %d, |(T+T)\\T| = %d"
          % (len(TT), len(T4), m, len(TT - T)))

    # No element of (T+T)\T has a unique unordered representation in T:
    # uniqueness fails, and the convolution identity below (the one-line
    # proof from v^2 = v) forces cancellation among >= 2 representations.
    slist = sorted(T)
    rep_count = Counter()
    for ii, a in enumerate(slist):
        for b in slist[ii:]:
            rep_count[(a + b) % m] += 1
    check(all(rep_count[s] >= 2 for s in TT - T))
    print("[S4]   every s in (T+T)\\T has >= 2 unordered representations "
          "s = t + t' with t, t' in T (max rep count in T+T = %d)"
          % max(rep_count.values()))

    # Convolution from v^2 = v, checked on T+T in F_{3^7}:
    # sum_t hat v(t) hat v(s-t) = m * hat v(s), with m = 1 in F_3.
    for s in TT:
        value = zero7
        for t in slist:
            u = (s - t) % m
            if u in T:
                value = field.add(value, field.mul(hats[t], hats[u]))
        check(value == field.scalar_mul(m % 3, hats[s]))
    print("[S4]   convolution hat v * hat v = m * hat v holds on T+T in "
          "F_{3^7} (m = 1 mod 3); coefficients on (T+T)\\T vanish by "
          "cancellation, although representations exist")
    print("[S4] PASS in %d ms" % elapsed_ms(start))


def main():
    section_s1()
    section_s2()
    for p in (3, 5, 17):
        section_s3_one(p)
    section_s4()
    print("PASS: all Singer obstruction checks [S1]-[S4]")


if __name__ == "__main__":
    main()
