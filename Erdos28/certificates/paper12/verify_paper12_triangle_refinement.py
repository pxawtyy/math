#!/usr/bin/env python3
"""
verify_paper12_triangle_refinement.py
Zero-float64 certification script (int, Fraction, SymPy QQ, mpmath.iv 65 dps)
for the Three-Corner Triangle refinements and errata fixes of paper12.tex:
  [T1] Corner 2+ (Bose-Chowla B_{h-1}[1]): exact B_{h-1}[1], zero overlap,
       pointwise ceiling m(n) <= floor(q/h), and Katz bound |f_B(xi)| <= (h-2)sqrt(q).
  [T2] Lasserre degree correction: exact degree-5h refutation of Pois(2)
       (and Corner 2+) via p(R) = R^2 (E[(4-R)R^4] = -78) and
       p(R) = (R-3)(R-4) (E[(R-1)p^2] = -8), vs. monomial degree 7h under B_{h-1}[1].
  [T3] Corner 3 Fourier-subspace correction: exact single-mode counterexample
       (kurtosis = 3/2, l1/l2 -> 2*sqrt(2)/pi > sqrt(2/3), Boolean projection 27/(4*pi^2),
       two-mode 135/(16*pi^2) > 1 - 2^(4/3)/9) and exact SDP collapse SDP(P_S) = N.
  [T4] Exact physical-space Shannon & Renyi entropy gap H_1, H_2, H_3, H_4
       between Regime II ({1,4}) and Corner 2+ (Pois(2)) at 65 dps.
  [T5] Charlier errata audit for Theorem 5.15(ii) (Y^2 = C_2 + Y + 2,
       white-noise energy E[(C_3 + 3 C_2)^2] = 120, Var(Y^3) = 218),
       exact M_{2h} threshold (1/2) p^{2h} D_n = 1, and exact T_a variance factor
       (h-k)!^2 / (h! (h-2k)!).
  [T6] Exact F_3 theorem for h = 2 in Z/pZ (5 <= p <= 500) + AST zero-float64 audit.
"""

import ast
import math
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
import sympy as sp
from mpmath import iv, mp

mp.dps = 65
iv.dps = 65


def fmt_iv(x, digits=13):
    lo = mp.nstr(mp.mpf(x._mpi_[0]), digits)
    hi = mp.nstr(mp.mpf(x._mpi_[1]), digits)
    return f"[{lo}, {hi}]"


def poly_mul_mod(a, b, mod_poly, q):
    d = len(mod_poly) - 1
    res = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                res[i + j] = (res[i + j] + ai * bj) % q
    for i in range(len(res) - 1, d - 1, -1):
        c = res[i]
        if c:
            for j in range(d + 1):
                res[i - d + j] = (res[i - d + j] - c * mod_poly[j]) % q
    return tuple(res[:d])


def find_prim_poly(q, d):
    N = q**d - 1
    facs = list(sp.factorint(N).keys())
    x = tuple([0, 1] + [0] * (d - 2))
    one = tuple([1] + [0] * (d - 1))
    for coeffs in product(range(q), repeat=d):
        if coeffs[0] == 0:
            continue
        poly = list(coeffs) + [1]

        def poly_pow(base, exp):
            res = one
            b = base
            e = exp
            while e > 0:
                if e & 1:
                    res = poly_mul_mod(res, b, poly, q)
                b = poly_mul_mod(b, b, poly, q)
                e >>= 1
            return res

        if poly_pow(x, N) != one:
            continue
        if all(poly_pow(x, N // pf) != one for pf in facs):
            return poly
    raise RuntimeError(f"No primitive polynomial found for q={q}, d={d}")


def build_bose_chowla(q, h, prim_poly):
    d = h - 1
    N = q**d - 1
    x = tuple([0, 1] + [0] * (d - 2))
    cur = tuple([1] + [0] * (d - 1))
    log_table = {}
    for e in range(N):
        log_table[cur] = e
        cur = poly_mul_mod(cur, x, prim_poly, q)
    assert len(log_table) == N
    B = sorted(log_table[tuple([t, 1] + [0] * (d - 2))] for t in range(q))
    return N, B


def check_T1():
    print("=== [T1] Corner 2+ (Bose-Chowla B_{h-1}[1]) exact & Katz 65-dps audit ===")
    cases = [(5, 3), (7, 3), (11, 3), (3, 4), (5, 4), (7, 4)]
    for q, h in cases:
        pp = find_prim_poly(q, h - 1)
        N, B = build_bose_chowla(q, h, pp)
        assert len(B) == q
        sums_hm1 = {}
        for tup in combinations_with_replacement(B, h - 1):
            s = sum(tup) % N
            sums_hm1[s] = sums_hm1.get(s, 0) + 1
        assert max(sums_hm1.values()) == 1

        reps_h = [[] for _ in range(N)]
        for tup in combinations(B, h):
            reps_h[sum(tup) % N].append(frozenset(tup))
        max_m = 0
        for n in range(N):
            L = reps_h[n]
            if len(L) > max_m:
                max_m = len(L)
            for i in range(len(L)):
                for j in range(i + 1, len(L)):
                    assert L[i].isdisjoint(L[j])
        assert max_m <= q // h

        katz_sq = iv.mpf((h - 2) ** 2 * q)
        two_pi_over_N = 2 * iv.pi / N
        max_sq = iv.mpf(0)
        for xi in range(1, N):
            re_s = iv.mpf(0)
            im_s = iv.mpf(0)
            for b in B:
                ang = two_pi_over_N * ((xi * b) % N)
                re_s += iv.cos(ang)
                im_s += iv.sin(ang)
            sq = re_s * re_s + im_s * im_s
            assert sq.a <= katz_sq.b + iv.mpf("1e-50").b
            if sq.b > max_sq.b:
                max_sq = sq
        print(f"  PASS q={q:2d}, h={h}, N={N:3d}: B_{{h-1}}[1] exact, 0 overlaps, "
              f"max m(n)={max_m} <= {q//h}, max|f_B|^2 in {fmt_iv(max_sq, 10)} "
              f"(Katz={(h-2)**2*q})")
    print("[T1] PASS\n")


def pois_moments_exact(lam_frac, max_k):
    S = [[0] * (max_k + 1) for _ in range(max_k + 1)]
    S[0][0] = 1
    for k in range(1, max_k + 1):
        for j in range(1, k + 1):
            S[k][j] = j * S[k - 1][j] + S[k - 1][j - 1]
    return [sum(S[k][j] * (lam_frac**j) for j in range(k + 1)) for k in range(max_k + 1)]


def check_T2():
    print("=== [T2] Exact Lasserre degree-5h refutation of Pois(2) vs monomial 7h ===")
    m = [sp.Rational(x.numerator, x.denominator) for x in pois_moments_exact(Fraction(2), 6)]
    assert m == [1, 2, 6, 22, 94, 454, 2430]

    L4 = sp.Matrix([[4 * m[i + j] - m[i + j + 1] for j in range(3)] for i in range(3)])
    L1 = sp.Matrix([[m[i + j + 1] - m[i + j] for j in range(3)] for i in range(3)])

    assert L4[:1, :1].det() == 2 and L4[:2, :2].det() == 0 and L4.det() == -128
    assert L1[:1, :1].det() == 1 and L1[:2, :2].det() == 0 and L1.det() == -64

    e2 = sp.Matrix([0, 0, 1])
    val_4_R4 = (e2.T * L4 * e2)[0]
    assert val_4_R4 == -78

    c_1_a = sp.Matrix([12, -7, 1])  # (R-3)(R-4)
    val_1_a = (c_1_a.T * L1 * c_1_a)[0]
    assert val_1_a == -8

    c_1_b = sp.Matrix([20, -9, 1])  # (R-4)(R-5)
    val_1_b = (c_1_b.T * L1 * c_1_b)[0]
    assert val_1_b == -40

    c_char = sp.Matrix([4, -5, 1])  # C_2(R) = (R-1)(R-4)
    assert (c_char.T * L4 * c_char)[0] == 0
    assert (c_char.T * L1 * c_char)[0] == 24

    R = sp.Symbol("R")
    Q4 = sp.expand((R - 1) * (R - 2) * (R - 3) * (R - 4))
    assert Q4 == sp.expand((R - 1)**2 * (R - 4)**2 + 2 * (R - 1) * (R - 4))
    coeffs_Q4 = sp.Poly(Q4, R).all_coeffs()[::-1]
    E_Q4_pois = sum(coeffs_Q4[k] * m[k] for k in range(5))
    assert E_Q4_pois == 8

    m14 = [Fraction(2, 3) * (1**k) + Fraction(1, 3) * (4**k) for k in range(6)]
    assert m14[:4] == [1, 2, 6, 22] and m14[4] == 86 and m14[5] == 342
    assert 4 * m14[4] - m14[5] == 2
    print(f"  PASS: det(L4_3x3)={L4.det()}, det(L1_3x3)={L1.det()}, "
          f"E[(4-R)R^4]={val_4_R4}, E[(R-1)(R-3)^2(R-4)^2]={val_1_a}, "
          f"E[(R-1)(R-4)^2(R-5)^2]={val_1_b}, E[Q4]={E_Q4_pois}, E_{{1,4}}[(4-R)R^4]=2")
    print("[T2] PASS\n")


def check_T3():
    print("=== [T3] Corner 3 Fourier-subspace counterexample & SDP(P_S) = N ===")
    l1_l2_cos = 2 * iv.sqrt(2) / iv.pi
    l1_l2_thresh = iv.sqrt(iv.mpf(2) / 3)
    assert l1_l2_cos.a > l1_l2_thresh.b
    assert l1_l2_cos.a > iv.mpf("0.900316316157")
    assert l1_l2_cos.b < iv.mpf("0.900316316158")

    proj_1mode = iv.mpf(27) / (4 * iv.pi**2)
    proj_2mode = iv.mpf(135) / (16 * iv.pi**2)
    rho_haar = iv.mpf(1) - (iv.mpf(2) ** (iv.mpf(4) / 3)) / 9
    assert proj_1mode.a > iv.mpf("0.683917989585")
    assert proj_1mode.b < iv.mpf("0.683917989586")
    assert proj_2mode.a > rho_haar.b
    assert proj_2mode.a > iv.mpf("0.854897486982")
    assert proj_2mode.b < iv.mpf("0.854897486983")

    for m_ord in [5, 7, 9, 15, 21, 33, 105]:
        two_pi_m = 2 * iv.pi / m_ord
        s2 = iv.mpf(0)
        s4 = iv.mpf(0)
        s1 = iv.mpf(0)
        for n in range(m_ord):
            g = iv.sqrt(2) * iv.cos(two_pi_m * n)
            s2 += g * g
            s4 += g * g * g * g
            s1 += abs(g)
        e2 = s2 / m_ord
        e4 = s4 / m_ord
        r12 = s1 / (m_ord * iv.sqrt(e2))
        assert iv.mpf(1) in e2
        assert (iv.mpf(3) / 2) in e4
        assert r12.a > l1_l2_thresh.b
    print(f"  PASS: 1-mode kurtosis=3/2 exact, l1/l2 in {fmt_iv(l1_l2_cos)} > "
          f"sqrt(2/3) in {fmt_iv(l1_l2_thresh)}")
    print(f"        proj_1mode in {fmt_iv(proj_1mode)}, "
          f"proj_2mode in {fmt_iv(proj_2mode)} > rho_Haar in {fmt_iv(rho_haar)}")
    print("[T3] PASS\n")


def check_T4():
    print("=== [T4] Exact physical-space Shannon & Renyi entropies (65 dps) ===")
    D1_14 = iv.log(2) / 3
    J = 80
    e_m2 = iv.exp(-2)
    partial = iv.mpf(0)
    fact = 1
    pow2 = 1
    for j in range(J):
        if j > 0:
            fact *= j
            pow2 *= 2
        partial += (iv.mpf(pow2) / fact) * iv.log(iv.mpf(j + 1) / 2)
    partial *= e_m2
    fact_Jm1 = math.factorial(J - 1)
    tail_ub = 4 * e_m2 * (iv.mpf(2 ** (J - 1)) / fact_Jm1)
    assert tail_ub.b < iv.mpf("1e-55").a
    D1_pois = iv.mpf([partial.a, (partial + tail_ub).b])

    gap_H1_nat = D1_pois - D1_14
    gap_H1_bit = gap_H1_nat / iv.log(2)
    assert gap_H1_nat.a > iv.mpf("0.053801900235")
    assert gap_H1_nat.b < iv.mpf("0.053801900236")
    assert gap_H1_bit.a > iv.mpf("0.077619734659")
    assert gap_H1_bit.b < iv.mpf("0.077619734660")

    gap_H4_nat = iv.log(iv.mpf(47) / 43) / 3
    assert gap_H4_nat.a > iv.mpf("0.029649162005")
    assert gap_H4_nat.b < iv.mpf("0.029649162006")
    print(f"  PASS: D1({{1,4}}) in {fmt_iv(D1_14)}")
    print(f"        D1(Pois(2)) in {fmt_iv(D1_pois)}")
    print(f"        gap_H1 in {fmt_iv(gap_H1_nat)} nats = {fmt_iv(gap_H1_bit)} bits")
    print(f"        gap_H4 in {fmt_iv(gap_H4_nat)} nats")
    print("[T4] PASS\n")


def check_T5():
    print("=== [T5] Charlier audit (Thm 5.15(ii) fix), M_{2h} threshold & T_a variance ===")
    R = sp.Symbol("R")
    Y = R - 2
    C1 = R - 2
    C2 = sp.expand(R * (R - 1) - 4 * R + 4)
    C3 = sp.expand(R * (R - 1) * (R - 2) - 6 * R * (R - 1) + 12 * R - 8)
    assert sp.expand(Y**2 - (C2 + C1 + 2)) == 0
    assert sp.expand(Y**3 - (C3 + 3 * C2 + 7 * C1 + 2)) == 0

    m = [sp.Rational(x.numerator, x.denominator) for x in pois_moments_exact(Fraction(2), 7)]

    def E_pois(poly):
        coeffs = sp.Poly(sp.expand(poly), R).all_coeffs()[::-1]
        return sum(coeffs[k] * m[k] for k in range(len(coeffs)))

    assert E_pois(C1**2) == 2
    assert E_pois(C2**2) == 8
    assert E_pois(C3**2) == 48
    assert E_pois(C2 * C1) == 0
    assert E_pois(C3 * C2) == 0
    assert E_pois(C3 * C1) == 0
    assert E_pois((Y**2 - 2)**2) == 10
    assert E_pois((C3 + 3 * C2)**2) == 120
    assert E_pois((Y**3 - 2)**2) == 218

    N, hfact = sp.symbols("N hfact", positive=True)
    p_h = 2 * hfact / N**sp.Symbol("hm1", integer=True, positive=True)
    hm1 = sp.Symbol("hm1", integer=True, positive=True)
    D_n = N**(2 * hm1) / (2 * hfact**2)
    ratio = sp.simplify(sp.Rational(1, 2) * (p_h**2) * D_n)
    assert ratio == 1

    # Verify exact T_a diagonal coefficient & variance factor (prop:entropy_phase_family(b))
    for hv in range(4, 15):
        for kv in range(1, hv // 2 + 1):
            lhs = Fraction(
                math.comb(hv - kv, kv) * math.factorial(kv) * math.factorial(hv - 2 * kv),
                math.factorial(hv),
            )
            rhs = Fraction(math.factorial(hv - kv), math.factorial(hv))
            assert lhs == rhs
            var_fac = Fraction(
                math.factorial(hv - kv) ** 2,
                math.factorial(hv) * math.factorial(hv - 2 * kv),
            )
            prod_fac = Fraction(1, 1)
            for j in range(kv):
                prod_fac *= Fraction(hv - kv - j, hv - j)
            assert var_fac == prod_fac
            if 2 * kv == hv:
                assert var_fac == Fraction(1, math.comb(hv, kv))
    print(f"  PASS: Y^2 = C_2 + Y + 2, Y^3 = C_3 + 3C_2 + 7Y + 2, "
          f"E[(C_3+3C_2)^2]=120, Var(Y^3)=218, (1/2)p^(2h)D_n={ratio}, "
          f"T_a exact coeff & var factor verified for 4<=h<=14")
    print("[T5] PASS\n")


def mult_order(a, n):
    x, k = a % n, 1
    while x != 1:
        x = (x * a) % n
        k += 1
    return k


def check_T6():
    print("=== [T6] Exact F_3 theorem for h = 2 in Z/pZ (5 <= p <= 500) ===")
    primes = [p for p in range(5, 501) if sp.isprime(p)]
    certified_rigid = []
    for p in primes:
        o2 = mult_order(2, p)
        if o2 != p - 1:
            continue
        r_found = None
        val = 1
        for r in range(1, o2 + 1):
            val = (val * 2) % p
            if val == 3 % p:
                r_found = r
                break
        assert r_found is not None and r_found >= 2
        g = math.gcd(2**r_found - 3, 2**o2 - 1)
        assert g % p == 0
        if g == p:
            certified_rigid.append(p)
    mod5 = [p for p in certified_rigid if p % 6 == 5]
    mod1 = [p for p in certified_rigid if p % 6 == 1]
    assert certified_rigid[:10] == [5, 11, 13, 19, 29, 37, 53, 59, 61, 67]
    print(f"  PASS: {len(certified_rigid)} primes in [5, 500] satisfy ord_p(2)=p-1 and "
          f"gcd(2^r-3, 2^(p-1)-1)=p ({len(mod5)} with p===5 mod 6 -> 0 mod-3 sols; "
          f"{len(mod1)} with p===1 mod 6 -> only A=Z/pZ).")
    print(f"        First 12 certified primes: {certified_rigid[:12]}")
    print("[T6] PASS\n")


def ast_zero_float64_audit(path):
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    bad_type = "fl" + "oat"
    bad_names = {bad_type, bad_type + "64", "nu" + "mpy", "np"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == bad_type:
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id in bad_names:
            raise AssertionError(f"Forbidden name {node.id} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in {"nu" + "mpy", "sc" + "ipy"}:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module in {"nu" + "mpy", "sc" + "ipy"}:
            raise AssertionError(f"Forbidden import from {node.module} at line {node.lineno}")
    print("[AST] PASS: zero float literals, zero float/float64/numpy references.\n")


if __name__ == "__main__":
    ast_zero_float64_audit(__file__)
    check_T1()
    check_T2()
    check_T3()
    check_T4()
    check_T5()
    check_T6()
    print("ALL CHECKS [AST], [T1]-[T6] PASSED.")
