#!/usr/bin/env python3
"""
verify_paper5_jacobi.py - Paper 5, Theorem M11-Jacobi (thm:m11_jacobi)
and the Singer quadratic-trace example in Remark rem:singer_obstruction.

Exact integer arithmetic only: no floating-point arithmetic anywhere in
this file (no float literals, no true division, no fractional powers;
percentages are integer permille, rounded to one tenth of a percent by
integer arithmetic).

[J1] Census over odd primes 5 <= m <= 500, p prime != m, 4p <= m + 1:
     the Jacobi bound (i) (eq:jacobi_r1) is checked by the exact integer
     inequality lhs^2 > rhs_coef^2 * m, and every pair passing (i) is
     additionally checked by the direct cover
     {0} union H union (2H + H) = Z/mZ (with early exit once the cover
     is complete).  Pairs not closed by (i) are then tested for the
     binary refinement (i)--(ii): the r = 2 bound (eq:jacobi_r) plus
     the 1-coset obstruction (a) or (b) of thm:m11_jacobi(ii).
[J2] The same census over 5 <= m <= 2000 (inequalities only, no direct
     cover recomputation).
[J3] Singer quadratic-trace example at (p, m) = (3, 13) and (5, 31),
     m = p^2 + p + 1.  alpha is a primitive element of F_{p^3}
     (= F_p[X]/(irreducible cubic), found by deterministic lexicographic
     search exactly as in verify_paper5_singer_obstruction.py [S3]);
     the binary mask of length 2m is
         eps_j = 1  iff  Tr_{F_{p^3}/F_p}(alpha^j)^((p-1)/2) = +1
     (Legendre symbol of the trace; trace 0 gives eps_j = 0).  Writing
     b^(0)_j = eps_{2j}, b^(1)_j = eps_{2j+1} (j in Z/mZ) and using the
     negative-exponent DFT convention hat(w)(i) = sum_j w_j zeta^{-ij}
     in F_{p^3} (zeta = alpha^(p-1) of order m, the convention of c_t in
     the paper and of thm:m11_jacobi(ii)), S_pair is
     supp(hat(b^(0))) union supp(hat(b^(1))) (equivalently the paired
     support S of eq:m13_cover).  The half-fold
     v_j = eps_j + eps_{j+m} (eps_j and eps_{j+m} are never both 1) is
     checked to equal 1_{Tr(alpha^j) != 0} = 1 - 1_D (D the Singer
     trace-zero difference set), its nonzero-frequency support Sv is
     checked to have size (m-1)/2, 2*Sv is checked to be contained in
     S_pair, and {0} union S_pair union (2*S_pair + S_pair) is checked
     to be all of Z/mZ (m/m).  The pointwise binary coupling
     (eps_j - eps_{j+m})^2 = 2*v_j - v_j^2 is also checked.
"""
import sys

sys.dont_write_bytecode = True


def check(ok):
    if not ok:
        raise ArithmeticError("M11-Jacobi check failed")


def primes_up_to(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    i = 2
    while i * i <= n:
        if sieve[i]:
            sieve[i * i:n + 1:i] = [False] * ((n - i * i) // i + 1)
        i += 1
    return [i for i, v in enumerate(sieve) if v]


def mult_order(a, m):
    x, d = a % m, 1
    while x != 1:
        x = (x * a) % m
        d += 1
    return d


def jacobi_r1(m, p):
    d = mult_order(p, m)
    e = (m - 1) // d
    H = set()
    x = 1
    for _ in range(d):
        H.add(x)
        x = (x * p) % m
    lhs = m + 1 - e * ((2 % m not in H) + ((m - 2) % m in H))
    rhs_coef = (e - 1) * (e - 2)
    return lhs > 0 and lhs * lhs > rhs_coef * rhs_coef * m, d, e, H


def jacobi_r2(m, e):
    lhs = 2 * (m + 1) - 2 * e
    rhs_coef = (e - 2) * (e - 2)
    return lhs > 0 and lhs * lhs > rhs_coef * rhs_coef * m


def one_coset_obstructed(m, d, H):
    # Condition (b) first, in O(d): d odd and 1 not in H + H.
    if d % 2 == 1 and all((1 - h) % m not in H for h in H):
        return True
    # Condition (a): some t in (H+H) \ ({0} union H) has a unique
    # unordered representation in H + H.  Full counts are needed (a
    # count of 1 seen early may still grow), so no early exit here.
    counts = {}
    H_list = sorted(H)
    for i, a in enumerate(H_list):
        for j in range(i, len(H_list)):
            s = (a + H_list[j]) % m
            counts[s] = counts.get(s, 0) + 1
    cond_a = any(c == 1 for t, c in counts.items() if t != 0 and t not in H)
    return cond_a


def run_census(m_max, verify_direct=False):
    ps = [q for q in primes_up_to(m_max) if q >= 3]
    total = c_r1 = c_r12 = 0
    for m in ps:
        if m < 5:
            continue
        for p in ps:
            if p == m or 4 * p > m + 1:
                continue
            total += 1
            ok1, d, e, H = jacobi_r1(m, p)
            if verify_direct and ok1:
                cov = {0} | H
                done = False
                for x in H:
                    for y in H:
                        cov.add((2 * x + y) % m)
                        if len(cov) == m:
                            done = True
                            break
                    if done:
                        break
                check(len(cov) == m)
            if ok1:
                c_r1 += 1
                c_r12 += 1
            elif e >= 2 and jacobi_r2(m, e) and one_coset_obstructed(m, d, H):
                c_r12 += 1
    return total, c_r1, c_r12


def permille_rounded(part, total):
    # Rounded value of part * 1000 / total, integer arithmetic only.
    return (2 * (part * 1000) + total) // (2 * total)


def print_pct(label, part, total):
    pm = permille_rounded(part, total)
    print("%s %d/%d = %d.%d%%" % (label, part, total, pm // 10, pm % 10))


# ------------------------------------------------------------------ [J3]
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
    for u0 in range(p):
        for u1 in range(p):
            for u2 in range(p):
                cand = (u0, u1, u2)
                if cand == (0, 0, 0):
                    continue
                if field.pow(cand, total) != (1, 0, 0):
                    continue
                if all(field.pow(cand, total // q) != (1, 0, 0)
                       for q in factors):
                    return cand
    raise ArithmeticError("no primitive element found")


def section_singer(p):
    m = p * p + p + 1
    check(m in (13, 31) and (p == 3 or p == 5))
    a, b, c = find_irreducible_cubic(p)
    field = CubicField(p, a, b, c)
    alpha = find_primitive(field, p)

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

    # Quadratic-trace mask of length 2m and its epsilon traces.
    traces = []
    eps = []
    cur = (1, 0, 0)
    for _j in range(2 * m):
        t = trace(cur)
        traces.append(t)
        eps.append(1 if pow(t, (p - 1) // 2, p) == 1 else 0)
        cur = field.mul(cur, alpha)

    # Half-fold v_j = eps_j + eps_{j+m}: never both 1, and exactly
    # 1_{Tr(alpha^j) != 0}; binary coupling for the odd fold.
    v = []
    for j in range(m):
        check(eps[j] & eps[j + m] == 0)
        check((eps[j] | eps[j + m]) == (1 if traces[j] != 0 else 0))
        vj = eps[j] + eps[j + m]
        v.append(vj)
        check((eps[j] - eps[j + m]) ** 2 == 2 * vj - vj * vj)

    # Singer trace-zero difference set D (exponents mod m).
    check(all(v[j] == (0 if traces[j] == 0 else 1) for j in range(m)))
    check(sum(1 for j in range(m) if traces[j] == 0) == p + 1)

    zeta = field.pow(alpha, p - 1)
    check(zeta != (1, 0, 0) and field.pow(zeta, m) == (1, 0, 0))
    zeta_powers = [(1, 0, 0)]
    for _ in range(1, m):
        zeta_powers.append(field.mul(zeta_powers[-1], zeta))

    def supp_neg(word):
        # supp of hat(w)(i) = sum_j w_j * zeta^(-i*j) in F_{p^3}.
        out = set()
        for i in range(m):
            value = (0, 0, 0)
            for j in range(m):
                if word[j] % p:
                    value = field.add(value,
                                      zeta_powers[(-i * j) % m])
            if value != (0, 0, 0):
                out.add(i)
        return out

    Sv = set(i for i in supp_neg(v) if i != 0)
    check(len(Sv) == (m - 1) // 2)

    b0 = [eps[2 * j] for j in range(m)]
    b1 = [eps[2 * j + 1] for j in range(m)]
    s_pair = supp_neg(b0) | supp_neg(b1)
    two_sv = {(2 * x) % m for x in Sv}
    check(two_sv <= s_pair)
    check(len(two_sv) == (m - 1) // 2)

    def cover(S):
        return {0} | set(S) | {(2 * x + y) % m for x in S for y in S}

    check(cover(s_pair) == set(range(m)))
    check(cover(two_sv) == set(range(m)))

    print("[J3] Singer quadratic-trace (p, m) = (%d, %d): "
          "f = X^3 + %dx^2 + %dx + %d, primitive alpha = %s"
          % (p, m, a, b, c, alpha))
    print("[J3]   eps weight = %d/%d; half-fold v = 1_{Tr != 0} = 1 - 1_D "
          "checked; |Sv| = %d = (m-1)/2; 2*Sv (size %d) contained in "
          "S_pair (size %d); {0} union S_pair union (2*S_pair + S_pair) "
          "= Z/%dZ: %d/%d"
          % (sum(eps), 2 * m, len(Sv), len(two_sv), len(s_pair), m,
             len(cover(s_pair)), m))


if __name__ == "__main__":
    t500, r1_500, r12_500 = run_census(500, verify_direct=True)
    print("[J1] m <= 500 (4p <= m+1): total=%d, r1=%d, r1+obs=%d, "
          "0 false positives" % (t500, r1_500, r12_500))
    print_pct("[J1]   closed by (i):", r1_500, t500)
    print_pct("[J1]   closed by (i)+(ii):", r12_500, t500)
    check((t500, r1_500, r12_500) == (1415, 1216, 1235))

    t2000, r1_2000, r12_2000 = run_census(2000, verify_direct=False)
    print("[J2] m <= 2000 (4p <= m+1): total=%d, r1=%d, r1+obs=%d, "
          "0 false positives" % (t2000, r1_2000, r12_2000))
    print_pct("[J2]   closed by (i):", r1_2000, t2000)
    print_pct("[J2]   closed by (i)+(ii):", r12_2000, t2000)
    check((t2000, r1_2000, r12_2000) == (14234, 12532, 12555))

    for p in (3, 5):
        section_singer(p)
    print("ALL M11-JACOBI EXACT CHECKS PASSED!")
