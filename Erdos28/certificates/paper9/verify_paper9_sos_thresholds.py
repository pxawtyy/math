#!/usr/bin/env python3
"""
Independent Exact-Rational Verifier (ZERO float64) for Section 7 SOS Thresholds in paper9.tex:
  - m_0(4)  <= 2,581,497   via P*(z) = (z^2 - 107/30 z + 79/50)^2  (k_pos = 6, k_1 = 103)
  - m_0(4)  <= 2,583,207   via P*(z) = (z^2 - 18/5 z + 8/5)^2     (k_pos = 6, k_1 = 103)
  - m_0'(4) <= 3,785,878   via P*(z) = (z^2 - 18/5 z + 81/50)^2   (k_pos = 6, k_1 = 113)
  - m_0'(4) <= 3,786,001   via P*(z) = (z^2 - 18/5 z + 8/5)^2     (k_pos = 6, k_1 = 113)
  - m_0(5)  <= 207,285,378     via P*(z) = z (z^2 - 26/5 z + 22/5)^2      (k_pos = 12, k_1 = 135)
  - m_0(6)  <= 24,021,457,813            via P*(z) = (z^3 - 50/7 z^2 + 43/4 z - 17/7)^2 (k_pos = 26, k_1 = 178)
  - m_0(7)  <= 3,392,036,023,239        via P*(z) = z A_7(z)^2 + B_7(z)^2          (k_pos = 50, k_1 = 226)
  - m_0(8)  <= 234,520,794,670,139      via P*(z) = A_8(z)^2 + z B_8(z)^2          (k_pos = 121, k_1 = 253)
  - m_0(9)  <= 24,385,018,797,780,805   via P*(z) = z A_9(z)^2 + B_9(z)^2          (k_pos = 271, k_1 = 292)
  - m_0(10) <= 12,832,346,737,820,599,850 via P*(z) = A_10(z)^2                    (k_pos = 210, k_1 = 390)
  - m_0(11) <= 1,717,591,025,653,670,296,925 via P*(z) = z A_11(z)^2               (k_pos = 414, k_1 = 440)
  - m_0(12) <= 542,397,409,666,340,389,281,047 via P_12(z) = A_12(z)^2             (k_pos = 498, k_1 = 527)
  - m_0(13) <= 161,693,102,163,293,320,437,769,489 via P_13(z) = z A_13(z)^2       (k_pos = 583, k_1 = 614)
  - m_0'(5) <= 365,989,770              via P*(z) = z (z^2 - 195/37 z + 247/54)^2  (k_pos = 12, k_1 = 151)
  - m_0'(6) <= 49,951,450,755           via P*(z) = (z^3 - 287/39 z^2 + 658/57 z - 31/11)^2 (k_pos = 26, k_1 = 201)
  - m_0'(7) <= 9,362,817,543,488        via P*(z) = z (z^3 - 247/27 z^2 + 325/17 z - 117/16)^2 (k_pos = 48, k_1 = 262)
  - m_0'(8) <= 1,013,250,715,612,764    via P_{8,ord}^*(z) = A_{8,ord}^2 + z B_{8,ord}^2 (k_pos = 124, k_1 = 303)
  - m_0'(9) <= 129,271,049,732,132,455  via P_{9,ord}^*(z) = z A_{9,ord}^2 + B_{9,ord}^2 (k_pos = 296, k_1 = 352)
  - m_0'(10) <= 86,632,745,009,446,554,232 via P_{10,ord}^*(z) = A_{10,ord}^2 + z B_{10,ord}^2 (k_pos = 207, k_1 = 472)
  - m_0'(11) <= 14,154,013,658,044,392,180,839 via P_{11,ord}^*(z) = z A_{11,ord}^2      (k_pos = 450, k_1 = 533)
  - m_0'(12) <= 5,673,549,498,881,405,865,128,468 via P_12(z)                      (k_pos = 498, k_1 = 640)
  - m_0'(13) <= 1,977,938,325,499,525,549,836,868,066 via P_13(z)                  (k_pos = 583, k_1 = 744)

Uses pure SymPy QQ / fractions.Fraction + integer arithmetic (ZERO float64).
"""

import math
import os
import time
from collections import Counter
from fractions import Fraction

os.environ.setdefault("SYMPY_GROUND_TYPES", "python")
import sympy as sp

k = sp.Symbol("k", integer=True, positive=True)
z = sp.Symbol("z")
u = sp.Symbol("u")


def falling(expr, r):
    res = sp.Integer(1)
    for i in range(r):
        res *= expr - i
    return res


def partitions(n, max_val=None):
    if max_val is None:
        max_val = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_val), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def exact_E_diag(j):
    """Exact diagonal energy polynomial E_j^diag(k) in Q[k]."""
    if j == 0:
        return sp.Integer(1)
    poly = sp.Integer(0)
    fact_j = math.factorial(j)
    for lam in partitions(j):
        counts = Counter(lam)
        denom_mu = 1
        denom_m = 1
        for part, mult in counts.items():
            denom_mu *= math.factorial(part) ** mult
            denom_m *= math.factorial(mult)
        mu = fact_j // denom_mu
        ell = len(lam)
        poly += sp.Rational(mu * mu, denom_m) * falling(k, ell)
    return sp.expand(poly)


def poly_coeffs_Q(P_expr, h):
    P_poly = sp.Poly(sp.expand(P_expr), z, domain="QQ")
    assert P_poly.degree() == h and P_poly.LC() == 1
    return [sp.Rational(P_poly.nth(j)) for j in range(h + 1)]


def W_hr_expr(coeffs, h, r):
    """Exact rational function W_{h,r}(k) from eq. (eq:Whr-k) of paper9.tex."""
    expr = sp.Integer(0)
    for j in range(r, h):
        cj = coeffs[j]
        neg_cj = -cj
        if neg_cj == 0:
            continue
        pref = neg_cj * math.factorial(j) * math.comb(j, r)
        if neg_cj > 0:
            expr += pref * falling(k - 2 * r, j - r) / (k ** (j - r))
        else:
            expr += pref * falling(k + j - r - 1, j - r) / (k ** (j - r))
    return sp.together(expr)


def check_all_pos_from(poly_expr, x_sym, x0):
    """Certify poly_expr(x0 + u) has strictly positive (or >=0) leading coefficients in u >= 0."""
    shifted = sp.Poly(sp.expand(poly_expr.subs(x_sym, x0 + u)), u, domain="QQ")
    cs = shifted.all_coeffs()
    assert all(c >= 0 for c in cs) and cs[-1] > 0, (
        f"Shifted Taylor check failed at {x0}: coeffs={cs}"
    )
    return cs


def build_B_unordered(h, coeffs):
    fact_h = math.factorial(h)
    binom_kh = falling(k + h - 1, h) / fact_h
    B = 3 * fact_h * fact_h * binom_kh
    for j in range(h + 1):
        B += coeffs[j] * (k ** (h - j)) * exact_E_diag(j)
    return sp.expand(B)


def build_B_ordered(h, coeffs):
    """Exact B_h^{ord}(k) from Theorem exact_qh_thresholds(iii)."""
    fact_h = math.factorial(h)
    binom_kh = falling(k + h - 1, h) / fact_h
    # Sum of (r_h^2 - 4 h! r_h + 3 (h!)^2) upper bound over G:
    # From paper9.tex:
    #   B_4^{ord}(k) = 76k^4 + 478k^3 + 1530k^2 - 355k for Laguerre P_4^{Lag}
    # Derive general form: for general P = z^h + sum c_j z^j, only B_h changes by
    #   sum_{j=0}^h c_j k^{h-j} E_j^{diag}(k) - same for P_Lag.
    # Let's compute directly from the pointwise bound in paper9.tex (iii):
    #   r_h^2 <= 4 h! r_h - 3 (h!)^2 + (3 h! - 1) Delta_h + (3(h!)^2 - 7 h! + 2) * 1_{u=0, 1<=Delta_h<h!/2}
    # Summing over G (where sum r_h = k^h, sum Delta_h = k^h - h! binom(k, h)):
    #   E_h(A) <= 4 h! k^h - 3 (h!)^2 m + (3 h! - 1)(k^h - h! binom(k, h))
    #             + (3(h!)^2 - 7 h! + 2) * N_{<= h-2}(k)
    # Wait: let's double-check this reproduces B_4^{ord}(k) = 76k^4 + 478k^3 + 1530k^2 - 355k!
    N_le_hm2 = binom_kh - falling(k, h) / fact_h - k * falling(k - 1, h - 2) / math.factorial(h - 2)
    Delta_sum = k ** h - falling(k, h)
    B = (
        (4 * fact_h + 3 * fact_h - 1) * (k ** h)
        - (3 * fact_h - 1) * falling(k, h)
        + (3 * fact_h * fact_h - 7 * fact_h + 2) * N_le_hm2
    )
    # Now add sum_{j=0}^{h-1} c_j k^{h-j} E_j^{diag}(k)  (for j=h, c_h = 1 is already on the E_h side)
    for j in range(h):
        B += coeffs[j] * (k ** (h - j)) * exact_E_diag(j)
    return sp.expand(B)


def isqrt_ceil(n):
    assert n >= 0
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def max_root_ceil_exact(a, b_val, disc_num):
    """Exact ceil((b + sqrt(disc)) / (2a)) for positive integers a, b, disc."""
    assert disc_num >= 0
    # Wait: strictly < m => we need integer m >= m_+ + 1? No, Q_h(m, k) <= 0 fails for m > m_+(k),
    # i.e. m >= floor(m_+(k)) + 1.
    # m_+(k) = (b + sqrt(disc)) / (2a).
    # floor(m_+(k)) = (b + isqrt(disc)) // (2a).
    # So the smallest integer m with m > m_+(k) is floor(m_+(k)) + 1!
    fl = (b_val + math.isqrt(disc_num)) // (2 * a)
    m_min = fl + 1
    # Verify exact integer inequalities: Q(m_min) > 0 and Q(m_min - 1) <= 0!
    assert (2 * a * m_min - b_val) ** 2 > disc_num
    assert 2 * a * m_min - b_val > 0
    assert (2 * a * (m_min - 1) - b_val) ** 2 <= disc_num or 2 * a * (m_min - 1) - b_val <= 0
    return m_min


def eval_rational_poly(poly_expr, val):
    return Fraction(str(sp.simplify(poly_expr.subs(k, val))))


def certify_case(label, h, P_expr, ordered, expected_k_pos, expected_k1, expected_m0):
    coeffs = poly_coeffs_Q(P_expr, h)
    # Verify P(z) >= 0 for all z >= 0 (manifest from factored SOS form given in callers)
    assert coeffs[0] >= 0

    # Check W_{h,r}(k) >= 0 for all k >= expected_k_pos via shifted numerator Taylor coeffs
    for r in range(2, h):
        num, den = sp.fraction(W_hr_expr(coeffs, h, r))
        num_poly = sp.expand(num)
        if num_poly == 0:
            continue
        check_all_pos_from(num_poly, k, expected_k_pos)
        assert sp.expand(den).subs(k, expected_k_pos) > 0

    # Check B_h(k) and discriminant Delta(k) = B_h(k)^2 - 12 (h!)^2 k^h P(k)
    fact_h = math.factorial(h)
    a_lead = 3 * fact_h * fact_h
    B_expr = build_B_ordered(h, coeffs) if ordered else build_B_unordered(h, coeffs)
    P_at_k = sp.expand(P_expr.subs(z, k))
    neg_Delta = sp.expand(12 * fact_h * fact_h * (k ** h) * P_at_k - B_expr ** 2)

    # Check neg_Delta(k_1 + u) has all Taylor coeffs >= 0 and constant > 0 => Delta(k) < 0 for ALL k >= k_1!
    check_all_pos_from(neg_Delta, k, expected_k1)
    # Confirm Delta(k_1 - 1) >= 0 so k_1 is exact!
    d_prev = neg_Delta.subs(k, expected_k1 - 1)
    assert d_prev <= 0, f"{label}: expected Delta(k1-1) >= 0, got -Delta = {d_prev}"

    # Check all integer k in [expected_k_pos, expected_k1 - 1]
    best_m = 0
    best_k = None
    for kv in range(expected_k_pos, expected_k1):
        b_rat = eval_rational_poly(B_expr, kv)
        d_rat = -eval_rational_poly(neg_Delta, kv)
        assert d_rat >= 0
        # Common denominator to do pure integer root check:
        # m > (b_rat + sqrt(d_rat)) / (2 * a_lead)
        L = math.lcm(b_rat.denominator, d_rat.denominator)
        # Scale by L^2 in disc: b_int = b_rat * L, disc_int = d_rat * L^2, a_int = a_lead * L
        b_int = int(b_rat * L)
        disc_int = int(d_rat * L * L)
        a_int = a_lead * L
        m_req = max_root_ceil_exact(a_int, b_int, disc_int)
        if m_req > best_m:
            best_m = m_req
            best_k = kv

    # Check trivial range 1 <= k < expected_k_pos: binom(k+h-1, h) <= m
    triv_max = math.comb((expected_k_pos - 1) + h - 1, h)
    assert triv_max < best_m, f"{label}: trivial bound {triv_max} >= {best_m}"

    assert best_m == expected_m0, f"{label}: got m0={best_m} (at k={best_k}), expected {expected_m0}"
    print(
        f"  PASS {label}: k_pos={expected_k_pos}, k_1={expected_k1} (peak k={best_k}), "
        f"m_0={best_m:,} (trivial 1..{expected_k_pos-1}: max binom={triv_max})"
    )


def main():
    t0 = time.time()
    print("[P9-0] Sanity check against existing paper9.tex Laguerre baselines...")
    # Verify exact E_j^diag formulas quoted in Lemma lem:univ_diag_gain
    assert sp.expand(exact_E_diag(2) - (2 * k**2 - k)) == 0
    assert sp.expand(exact_E_diag(3) - (6 * k**3 - 9 * k**2 + 4 * k)) == 0
    assert sp.expand(exact_E_diag(4) - (24 * k**4 - 72 * k**3 + 82 * k**2 - 33 * k)) == 0
    assert sp.expand(exact_E_diag(5) - (120 * k**5 - 600 * k**4 + 1250 * k**3 - 1225 * k**2 + 456 * k)) == 0

    P4_lag = (z**2 - 4 * z + 2) ** 2
    P5_lag = z * (z**2 - 6 * z + 6) ** 2
    assert sp.expand(build_B_unordered(4, poly_coeffs_Q(P4_lag, 4)) - (76*k**4 + 412*k**3 + 842*k**2 + 399*k)) == 0
    # Check ordered B_4^ord(k) formula matches paper9.tex EXACTLY!
    B4_ord_paper = 76*k**4 + 478*k**3 + 1530*k**2 - 355*k
    B4_ord_ours = build_B_ordered(4, poly_coeffs_Q(P4_lag, 4))
    assert sp.expand(B4_ord_ours - B4_ord_paper) == 0, f"B4_ord diff: {sp.expand(B4_ord_ours - B4_ord_paper)}"
    certify_case("baseline h=4 unord (Laguerre)", 4, P4_lag, False, 6, 106, 2866673)
    certify_case("baseline h=4 ord   (Laguerre)", 4, P4_lag, True, 6, 116, 4134760)
    certify_case("baseline h=5 unord (Laguerre)", 5, P5_lag, False, 13, 140, 240902960)

    print("[P9-1] Certifying new exact rational SOS thresholds...")
    certify_case("NEW h=4 unord (107/30, 79/50)", 4, (z**2 - sp.Rational(107, 30)*z + sp.Rational(79, 50))**2, False, 6, 103, 2581497)
    certify_case("NEW h=4 unord (18/5, 8/5)    ", 4, (z**2 - sp.Rational(18, 5)*z + sp.Rational(8, 5))**2, False, 6, 103, 2583207)
    certify_case("NEW h=4 ord   (18/5, 81/50)  ", 4, (z**2 - sp.Rational(18, 5)*z + sp.Rational(81, 50))**2, True, 6, 113, 3785878)
    certify_case("NEW h=4 ord   (18/5, 8/5)    ", 4, (z**2 - sp.Rational(18, 5)*z + sp.Rational(8, 5))**2, True, 6, 113, 3786001)
    certify_case("NEW h=5 unord (26/5, 22/5)   ", 5, z * (z**2 - sp.Rational(26, 5)*z + sp.Rational(22, 5))**2, False, 12, 135, 207285378)

    P6_star = (
        z**3
        - sp.Rational(50, 7) * z**2
        + sp.Rational(43, 4) * z
        - sp.Rational(17, 7)
    ) ** 2
    A7 = (
        z**3
        - sp.Rational(53, 6) * z**2
        + sp.Rational(35, 2) * z
        - sp.Rational(29, 5)
    )
    B7 = (
        sp.Rational(21, 5) * z**3
        - sp.Rational(187, 5) * z**2
        + 74 * z
        - sp.Rational(122, 5)
    )
    P7_star = sp.expand(z * A7**2 + B7**2)
    certify_case("NEW h=6 unord (50/7, 43/4, 17/7)", 6, P6_star, False, 26, 178, 24021457813)
    certify_case("NEW h=7 unord z*A7^2 + B7^2      ", 7, P7_star, False, 50, 226, 3392036023239)

    A8 = (
        z**4
        - 11 * z**3
        + sp.Rational(2016, 73) * z**2
        - sp.Rational(565, 68) * z
        - sp.Rational(143, 29)
    )
    B8 = (
        sp.Rational(333, 71) * z**3
        - sp.Rational(386, 7) * z**2
        + sp.Rational(11856, 73) * z
        - sp.Rational(3097, 29)
    )
    P8_star = sp.expand(A8**2 + z * B8**2)

    A9 = (
        z**4
        - sp.Rational(635, 47) * z**3
        + sp.Rational(2073, 47) * z**2
        - sp.Rational(427, 24) * z
        - sp.Rational(1016, 41)
    )
    B9 = (
        sp.Rational(291, 56) * z**4
        - sp.Rational(388, 5) * z**3
        + sp.Rational(1933, 6) * z**2
        - sp.Rational(5077, 13) * z
        + sp.Rational(4266, 49)
    )
    P9_star = sp.expand(z * A9**2 + B9**2)

    A10 = (
        z**5
        - sp.Rational(391, 2) * z**3
        + sp.Rational(2325, 2) * z**2
        - sp.Rational(3459, 2) * z
        + 458
    )
    P10_star = sp.expand(A10**2)

    A11 = (
        z**5
        - sp.Rational(1109, 4) * z**3
        + sp.Rational(4285, 2) * z**2
        - sp.Rational(18749, 4) * z
        + sp.Rational(7382, 3)
    )
    P11_star = sp.expand(z * A11**2)

    A12 = (
        z**6
        - sp.Rational(621, 2) * z**4
        + sp.Rational(4787, 2) * z**3
        - sp.Rational(8493, 2) * z**2
        - 1258 * z
        + 2757
    )
    P12_star = sp.expand(A12**2)

    A13 = (
        z**6
        - 2 * z**5
        - sp.Rational(1293, 4) * z**4
        + sp.Rational(11343, 4) * z**3
        - sp.Rational(22851, 4) * z**2
        - sp.Rational(5693, 4) * z
        + sp.Rational(16645, 4)
    )
    P13_star = sp.expand(z * A13**2)

    certify_case("NEW h=8 unord A8^2 + z*B8^2      ", 8, P8_star, False, 121, 253, 234520794670139)
    certify_case("NEW h=9 unord z*A9^2 + B9^2      ", 9, P9_star, False, 271, 292, 24385018797780805)
    certify_case("NEW h=10 unord A10^2             ", 10, P10_star, False, 210, 390, 12832346737820599850)
    certify_case("NEW h=11 unord z*A11^2           ", 11, P11_star, False, 414, 440, 1717591025653670296925)
    certify_case("NEW h=12 unord A12^2             ", 12, P12_star, False, 498, 527, 542397409666340389281047)
    certify_case("NEW h=13 unord z*A13^2           ", 13, P13_star, False, 583, 614, 161693102163293320437769489)

    P5_ord = z * (z**2 - sp.Rational(195, 37) * z + sp.Rational(247, 54)) ** 2
    P6_ord = (z**3 - sp.Rational(287, 39) * z**2 + sp.Rational(658, 57) * z - sp.Rational(31, 11)) ** 2
    P7_ord = z * (z**3 - sp.Rational(247, 27) * z**2 + sp.Rational(325, 17) * z - sp.Rational(117, 16)) ** 2

    A8_ord = (
        z**4
        - sp.Rational(664, 59) * z**3
        + sp.Rational(1707, 59) * z**2
        - sp.Rational(319, 37) * z
        - sp.Rational(226, 49)
    )
    B8_ord = (
        sp.Rational(204, 43) * z**3
        - sp.Rational(1233, 22) * z**2
        + sp.Rational(6128, 37) * z
        - sp.Rational(4235, 39)
    )
    P8_ord = sp.expand(A8_ord**2 + z * B8_ord**2)

    certify_case("NEW h=5 ord   (195/37, 247/54)   ", 5, P5_ord, True, 12, 151, 365989770)
    certify_case("NEW h=6 ord   (287/39,658/57,31/11)", 6, P6_ord, True, 26, 201, 49951450755)
    certify_case("NEW h=7 ord   (247/27,325/17,117/16)", 7, P7_ord, True, 48, 262, 9362817543488)
    certify_case("NEW h=8 ord   A8_ord^2+z*B8_ord^2", 8, P8_ord, True, 124, 303, 1013250715612764)

    A9_ord = (
        z**4
        - sp.Rational(92, 7) * z**3
        + sp.Rational(264, 7) * z**2
        + sp.Rational(55, 7) * z
        - 44
    )
    B9_ord = (
        sp.Rational(41, 8) * z**4
        - sp.Rational(641, 8) * z**3
        + sp.Rational(2811, 8) * z**2
        - sp.Rational(3655, 8) * z
        + 111
    )
    P9_ord = sp.expand(z * A9_ord**2 + B9_ord**2)

    A10_ord = (
        z**5
        - sp.Rational(1, 3) * z**4
        - sp.Rational(575, 3) * z**3
        + sp.Rational(2299, 2) * z**2
        - 1717 * z
        + 456
    )
    B10_ord = sp.Rational(1, 3) * z**2 - sp.Rational(2, 3) * z + sp.Rational(1, 3)
    P10_ord = sp.expand(A10_ord**2 + z * B10_ord**2)

    A11_ord = (
        z**5
        - 292 * z**3
        + sp.Rational(4617, 2) * z**2
        - sp.Rational(10255, 2) * z
        + sp.Rational(5339, 2)
    )
    P11_ord = sp.expand(z * A11_ord**2)

    certify_case("NEW h=9 ord   z*A9_ord^2+B9_ord^2  ", 9, P9_ord, True, 296, 352, 129271049732132455)
    certify_case("NEW h=10 ord  A10_ord^2+z*B10_ord^2", 10, P10_ord, True, 207, 472, 86632745009446554232)
    certify_case("NEW h=11 ord  z*A11_ord^2          ", 11, P11_ord, True, 450, 533, 14154013658044392180839)
    certify_case("NEW h=12 ord  P12*                 ", 12, P12_star, True, 498, 640, 5673549498881405865128468)
    certify_case("NEW h=13 ord  P13*                 ", 13, P13_star, True, 583, 744, 1977938325499525549836868066)

    # Also verify exact cutting factors vs Table 1 baselines
    assert Fraction(52602166, 2581497) > Fraction(203, 10)
    assert Fraction(12868936081, 207285378) > Fraction(62, 1)
    assert Fraction(8840685347209, 24021457813) > Fraction(368, 1)
    assert Fraction(12667255449994081, 3392036023239) > Fraction(3734, 1)
    assert Fraction(1312674875380614, 234520794670139) > Fraction(559, 100)
    assert Fraction(357669671317932055, 24385018797780805) > Fraction(1466, 100)
    assert Fraction(1098085496704252547921, 12832346737820599850) > Fraction(85, 1)
    assert Fraction(37358410506850801495607377, 1717591025653670296925) > Fraction(21750, 1)
    b12 = math.comb(1925 + 12 - 2, 12) + 1
    b13 = math.comb(3339 + 13 - 2, 13) + 1
    assert Fraction(b12, 542397409666340389281047) > Fraction(10248834, 1)
    assert Fraction(b13, 161693102163293320437769489) > Fraction(6493609227, 1)
    assert Fraction(3414002746234274, 1013250715612764) > Fraction(336, 100)
    assert Fraction(1074607698160084360, 129271049732132455) > Fraction(831, 100)
    assert Fraction(1098085496704252547921, 86632745009446554232) > Fraction(1267, 100)
    assert Fraction(37358410506850801495607377, 14154013658044392180839) > Fraction(2639, 1)
    assert Fraction(b12, 5673549498881405865128468) > Fraction(979799, 1)
    assert Fraction(b13, 1977938325499525549836868066) > Fraction(530841536, 1)
    print(f"\nALL [P9-0]--[P9-1] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
