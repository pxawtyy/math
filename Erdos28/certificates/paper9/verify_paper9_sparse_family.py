#!/usr/bin/env python3
"""
verify_paper9_sparse_family.py -- Zero-float64 Certification for Theorem thm:sparse_sos_optimal
and the h = 14, 15, 16, 20, 24, 28, 32 exact SOS thresholds in paper9.tex:
  [S1] SymPy QQ proof of exact W_{h,r} ratio L_{h,s}(k) and K_0 symbolic identity
  [S2] mpmath.iv (40 dps) certification of 1/ln(2), 1/ln(4/3), K_0, and c_ord
  [S3] Exact rationalized square SOS thresholds for h = 14, 15, 16 (unordered & ordered)
  [S4] Exact integer/rational thresholds for the sparse family P_h*(z) = z^{h-2}(z-h)^2
       at h = 20, 24, 28, 32 (unordered & ordered)

Uses exclusively int, fractions.Fraction, SymPy QQ, and mpmath.iv (ZERO float64).
"""

import math
import os
import time
from collections import Counter
from fractions import Fraction
from functools import lru_cache

os.environ.setdefault("SYMPY_GROUND_TYPES", "python")
import sympy as sp
from mpmath import mp, iv

mp.dps = 40
iv.dps = 40

k = sp.Symbol("k", positive=True)
z = sp.Symbol("z")
u = sp.Symbol("u")


def falling(expr, r):
    res = sp.Integer(1)
    for i in range(r):
        res *= expr - i
    return res


def partitions(n, maxv=None):
    if maxv is None:
        maxv = n
    if n == 0:
        yield ()
        return
    for f in range(min(n, maxv), 0, -1):
        for rest in partitions(n - f, f):
            yield (f,) + rest


@lru_cache(None)
def exact_E_diag(j):
    if j == 0:
        return sp.Integer(1)
    poly = sp.Integer(0)
    fj = math.factorial(j)
    for lam in partitions(j):
        counts = Counter(lam)
        dmu = dm = 1
        for part, mult in counts.items():
            dmu *= math.factorial(part) ** mult
            dm *= math.factorial(mult)
        mu = fj // dmu
        ell = len(lam)
        poly += sp.Rational(mu * mu, dm) * falling(k, ell)
    return sp.expand(poly)


def poly_coeffs_Q(P_expr, h):
    P_poly = sp.Poly(sp.expand(P_expr), z, domain="QQ")
    assert P_poly.degree() == h and P_poly.LC() == 1
    return [sp.Rational(P_poly.nth(j)) for j in range(h + 1)]


def W_hr_expr(coeffs, h, r):
    expr = sp.Integer(0)
    for j in range(r, h):
        neg = -coeffs[j]
        if neg == 0:
            continue
        pref = neg * math.factorial(j) * math.comb(j, r)
        if neg > 0:
            expr += pref * falling(k - 2 * r, j - r) / (k ** (j - r))
        else:
            expr += pref * falling(k + j - r - 1, j - r) / (k ** (j - r))
    return sp.together(expr)


def check_nonneg_from(poly_expr, x0):
    shifted = sp.Poly(sp.expand(poly_expr.subs(k, x0 + u)), u, domain="QQ")
    cs = shifted.all_coeffs()
    assert all(c >= 0 for c in cs) and cs[-1] > 0, (x0, cs)
    return cs


def build_B_unordered(h, coeffs, E_map):
    fact_h = math.factorial(h)
    B = 3 * fact_h * fact_h * falling(k + h - 1, h) / fact_h
    for j in range(h + 1):
        if coeffs[j] != 0:
            B += coeffs[j] * (k ** (h - j)) * E_map[j]
    return sp.expand(B)


def build_B_ordered(h, coeffs, E_map):
    fact_h = math.factorial(h)
    binom_kh = falling(k + h - 1, h) / fact_h
    N_le = binom_kh - falling(k, h) / fact_h - k * falling(k - 1, h - 2) / math.factorial(h - 2)
    B = (
        (4 * fact_h + 3 * fact_h - 1) * (k**h)
        - (3 * fact_h - 1) * falling(k, h)
        + (3 * fact_h * fact_h - 7 * fact_h + 2) * N_le
    )
    for j in range(h):
        if coeffs[j] != 0:
            B += coeffs[j] * (k ** (h - j)) * E_map[j]
    return sp.expand(B)


def max_root_ceil_exact(a_lead, b_int, d_int):
    fl = (b_int + math.isqrt(d_int)) // (2 * a_lead)
    assert (2 * a_lead * fl - b_int) ** 2 <= d_int
    while (2 * a_lead * (fl + 1) - b_int) ** 2 <= d_int:
        fl += 1
    while fl > 0 and (2 * a_lead * fl - b_int) ** 2 > d_int:
        fl -= 1
    return fl + 1


def certify_case(label, h, P_expr, kpos, ordered, expected_k1, expected_m0, E_map):
    coeffs = poly_coeffs_Q(P_expr, h)
    fact_h = math.factorial(h)
    for r in range(2, h):
        num, den = sp.fraction(W_hr_expr(coeffs, h, r))
        nump = sp.expand(num)
        if nump != 0:
            check_nonneg_from(nump, kpos)
            assert sp.expand(den).subs(k, kpos) > 0

    a_lead = 3 * fact_h * fact_h
    B_expr = build_B_ordered(h, coeffs, E_map) if ordered else build_B_unordered(h, coeffs, E_map)
    P_at_k = sp.expand(P_expr.subs(z, k))
    neg_Delta = sp.expand(12 * fact_h * fact_h * (k**h) * P_at_k - B_expr**2)

    neg_poly = sp.Poly(neg_Delta, k)
    last_bad = kpos - 1
    for kv in range(kpos, max(kpos, expected_k1 + 2) + 1):
        if neg_poly.eval(kv) <= 0:
            last_bad = kv
    k1 = last_bad + 1
    assert k1 == expected_k1, (label, k1, expected_k1)
    check_nonneg_from(neg_Delta, k1)

    best_m = 0
    best_k = None
    B_poly = sp.Poly(B_expr, k)
    for kv in range(kpos, k1):
        nd = neg_poly.eval(kv)
        if nd > 0:
            continue
        b_rat = sp.Rational(B_poly.eval(kv))
        d_rat = sp.Rational(-nd)
        L = math.lcm(b_rat.denominator, d_rat.denominator)
        m_req = max_root_ceil_exact(a_lead * L, int(b_rat * L), int(d_rat * L * L))
        if m_req > best_m:
            best_m = m_req
            best_k = kv
    if best_m == 0:
        best_m = 1
    triv_max = math.comb((kpos - 1) + h - 1, h)
    threshold = max(best_m, triv_max)
    assert threshold == expected_m0, (label, threshold, expected_m0)
    kind = "ord" if ordered else "unord"
    print(f"  PASS {label} ({kind}): k_pos={kpos}, k_1={k1} (peak k={best_k}), m_0 <= {threshold:,}", flush=True)


def verify_s1_s2_asymptotics():
    # [S1] Symbolic identities: L_{h,s}(k) ratio and K_0 formula
    for h_v in (5, 6, 8, 10):
        for r in range(2, h_v - 1):
            w_pos = 2 * h_v * math.factorial(h_v - 1) * math.comb(h_v - 1, r) * falling(k - 2 * r, h_v - 1 - r) / k ** (h_v - 1 - r)
            w_neg = h_v**2 * math.factorial(h_v - 2) * math.comb(h_v - 2, r) * falling(k + h_v - 3 - r, h_v - 2 - r) / k ** (h_v - 2 - r)
            s = h_v - 1 - r
            num_p = sp.Integer(1)
            for t in range(s):
                num_p *= k - 2 * h_v + 3 + s + t
            den_p = k
            for j in range(s - 1):
                den_p *= k + j
            L_hs = sp.Rational(2 * (h_v - 1) ** 2, h_v * s) * num_p / den_p
            assert sp.simplify(w_pos / w_neg - L_hs) == 0

    L_s = sp.log(sp.Rational(4, 3))
    alpha_s = sp.Rational(4, 3) ** (-sp.Rational(1, 4))
    C1_c0 = 4 * sp.sqrt(3) * alpha_s + 12 * L_s - 4 * L_s**2
    K0_s = 1 / L_s + sp.sqrt(3) * alpha_s / (3 * L_s**2) - sp.Rational(1, 3)
    assert sp.simplify(C1_c0 / (12 * L_s**2) - K0_s) == 0
    print("[S1] PASS: Symbolic W_{h,r} ratio L_{h,s}(k) and K_0 identity verified.")

    # [S2] Interval enclosures (40 dps)
    L_iv = iv.log(iv.mpf(4) / 3)
    c_pos = 1 / iv.log(2)
    c0 = 1 / L_iv
    alpha_iv = (iv.mpf(4) / 3) ** (-iv.mpf(1) / 4)
    K0_iv = 1 / L_iv + iv.sqrt(3) * alpha_iv / (3 * L_iv * L_iv) - iv.mpf(1) / 3

    def G(c):
        x = 1 / (2 * c)
        return 7 + 3 * iv.exp(x) - (6 + 6 * x) * iv.exp(-x) - iv.exp(-x / 2) - 2 * iv.sqrt(3)

    c_ord_lo = iv.mpf("4.298832628171742")
    c_ord_hi = iv.mpf("4.298832628171744")
    assert G(c_ord_lo).a > 0 and G(c_ord_hi).b < 0
    assert iv.mpf("1.44269504") < c_pos.a and c_pos.b < iv.mpf("1.44269505")
    assert iv.mpf("3.476059496") < c0.a and c0.b < iv.mpf("3.476059497")
    assert iv.mpf("9.634734832") < K0_iv.a and K0_iv.b < iv.mpf("9.634734833")
    print(
        f"[S2] PASS: 40-dps iv constants: 1/ln(2)={mp.nstr(c_pos.mid, 10)}, "
        f"1/ln(4/3)={mp.nstr(c0.mid, 11)}, K_0={mp.nstr(K0_iv.mid, 11)}, "
        f"c_ord in (4.298832628171742, 4.298832628171744)."
    )


def verify_s3_h14_16():
    print("[S3] Certifying rationalized square SOS thresholds h = 14, 15, 16 ...")
    cases = [
        (14, [Fraction(-22769, 1000), Fraction(-3039, 1000), Fraction(19, 100),
              Fraction(99, 125), Fraction(709, 200), Fraction(7581, 1000), Fraction(6851, 500)],
         675, 708, 52369542389628673381684532475,
         863, 839152020903117570150922311936),
        (15, [Fraction(-564, 25), Fraction(-3, 1), Fraction(9, 50), Fraction(17, 25),
              Fraction(102, 25), Fraction(833, 100), Fraction(368, 25)],
         777, 813, 19492884457253960175065473610554,
         988, 365367785407238398095070259885096),
        (16, [Fraction(-23, 1), Fraction(-177, 50), Fraction(-9, 25), Fraction(3, 20),
              Fraction(61, 100), Fraction(227, 50), Fraction(233, 25), Fraction(1573, 100)],
         885, 923, 7607274184623242703934698700060296,
         1122, 173187678171477708689387271993019217),
    ]
    for h, roots, kpos, k1_u, m0_u, k1_o, m0_o in cases:
        A = sp.Integer(1)
        for r in roots:
            A *= z - sp.Rational(r.numerator, r.denominator)
        P = sp.expand((z * A**2) if (h % 2 == 1) else (A**2))
        E_map = {j: exact_E_diag(j) for j in range(h + 1)}
        certify_case(f"h={h} rat-sq", h, P, kpos, False, k1_u, m0_u, E_map)
        certify_case(f"h={h} rat-sq", h, P, kpos, True, k1_o, m0_o, E_map)
    print("[S3] PASS: All 6 rationalized h=14..16 SOS thresholds certified.")


def verify_s4_sparse_family():
    print("[S4] Certifying sparse family P_h*(z) = z^{h-2}(z-h)^2 for h = 20, 24, 28, 32 ...")
    cases = [
        (20, 433, 1622, 3702465057291031974440712361560213527605468336,
         1945, 140857533729006392147883341866624167063246187157),
        (24, 656, 2271, 325168983935880795460228636099809577093327301587685239503,
         2737, 28809080658743680410100561782130639852867373667848813910551),
        (28, 924, 3032, 57554248840033165997917116740507443449013859946587432222614043660606,
         3667, 11882629127109601003413882883220775419139224285365321641271290804328134),
        (32, 1239, 3904, 18418657300297520667211572654933240554376747138619271212752944030313875802625092,
         4735, 8883452312502730114436919793530144281444005527323461889582265788411164797132330842),
    ]
    for h, kpos, k1_u, m0_u, k1_o, m0_o in cases:
        P = sp.expand(z ** (h - 2) * (z - h) ** 2)
        E_map = {h: exact_E_diag(h), h - 1: exact_E_diag(h - 1), h - 2: exact_E_diag(h - 2)}
        certify_case(f"sparse h={h}", h, P, kpos, False, k1_u, m0_u, E_map)
        certify_case(f"sparse h={h}", h, P, kpos, True, k1_o, m0_o, E_map)
    print("[S4] PASS: All 8 sparse-family h=20,24,28,32 SOS thresholds certified.")


def main():
    t0 = time.time()
    verify_s1_s2_asymptotics()
    verify_s3_h14_16()
    verify_s4_sparse_family()
    print(f"\nALL [S1]--[S4] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
