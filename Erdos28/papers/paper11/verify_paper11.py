#!/usr/bin/env python3
"""
verify_paper11.py - Self-contained verifier (Fraction + SymPy QQ + mpmath.iv 30 dps,
zero float64) for all polynomial certificates and exact bounds in the archived
full version of Paper #11 (preserved in the git history prior to commit 5850f91):
  - Theorem 2: h = 3..6 (t=1), h = 7..10 (Sidon B_2[1] excision),
               h = 7 with exceptions (g=4, g_3=2, p_0*(7) > 0.01359),
               h >= 11 (t = floor(h/2)) and algebraic line t = 6 / floor(h/3) for h >= 19
  - Theorem 3: c = 1 asymptotic 1-tilings (55861199/12288000000 > 1/220 and Regime A)
"""

from fractions import Fraction as F
import math
import sympy as sp
from mpmath import mp, iv

mp.dps = 30
iv.dps = 30


def iv_from_frac(q: F):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def poly_mul_frac(p, q):
    res = [F(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def to_sympy_qq(coeffs_asc, Z):
    expr = sp.Integer(0)
    for j, c in enumerate(coeffs_asc):
        expr += sp.Rational(c.numerator, c.denominator) * (Z ** j)
    return sp.Poly(expr, Z, domain=sp.QQ)


R2_CERTS = [
    (7, False, [F(1217575, 357774), F(-1933123, 357774), F(1)], [F(2318483, 680123)], [(F(455353, 634427), F(4870819, 445192))]),
    (8, False, [F(1900749, 492889), F(-2886527, 492889), F(1)], [], [(F(2970649, 927610), F(964012, 248741)), (F(-349626, 786749), F(13656956, 978053))]),
    (9, False, [F(4079287, 948407), F(-5976101, 948407), F(1)], [F(960829, 232554)], [(F(2419448, 996799), F(8579557, 770150)), (F(-1365393, 948298), F(321263, 20911))]),
    (10, False, [F(4336827, 915173), F(-6167173, 915173), F(1)], [], [(F(3367973, 814218), F(3109791, 970454)), (F(-241667, 104957), F(5550457, 348834)), (F(1268822, 851415), F(17399977, 959670))]),
]

H7_EXC_CERT = (
    7, 4, False,
    [F(527617, 492875), F(-3972689, 948144), F(1)],
    [F(471076, 867201)],
    [(F(1199467, 921801), F(101641, 28577))]
)


def check_sos_cert(h, zero_root, S_asc, lin_a, quad_bd, r_free, g_list):
    Z = sp.Symbol("Z")
    Q_asc = poly_mul_frac(S_asc, S_asc)
    if zero_root:
        Q_asc = [F(0)] + Q_asc
    for a in lin_a:
        assert a > 0
        Q_asc = poly_mul_frac(Q_asc, [a, F(1)])
    for b, d in quad_bd:
        assert d > 0
        Q_asc = poly_mul_frac(Q_asc, [b * b + d, 2 * b, F(1)])
    assert len(Q_asc) == h + 1 and Q_asc[h] == F(1)
    P_asc = [-Q_asc[j] for j in range(h)]

    sym_Q = to_sympy_qq(Q_asc, Z)
    sym_P = to_sympy_qq(P_asc, Z)
    assert sym_P + sym_Q == sp.Poly(Z ** h, Z, domain=sp.QQ)

    expr_f = to_sympy_qq(S_asc, Z).as_expr() ** 2
    if zero_root:
        expr_f *= Z
    for a in lin_a:
        expr_f *= (Z + sp.Rational(a.numerator, a.denominator))
    for b, d in quad_bd:
        expr_f *= ((Z + sp.Rational(b.numerator, b.denominator)) ** 2 + sp.Rational(d.numerator, d.denominator))
    assert sp.Poly(expr_f, Z, domain=sp.QQ) == sym_Q

    V = F(0)
    for j in range(h):
        cj = P_asc[j]
        if j <= r_free or cj >= 0:
            V += cj * math.factorial(j)
        else:
            V += cj * g_list[j] * math.factorial(j)
    return V, F(V.numerator, V.denominator * math.factorial(h))


def check_two_term_cert(h: int, t: int, z_star: F):
    m = h - t
    assert m >= 2 and z_star > 0
    Z = sp.Symbol("Z")
    z_sp = sp.Rational(z_star.numerator, z_star.denominator)
    R_sp = sum(sp.Rational(m - 1 - j, m - 1) * (z_sp ** j) * (Z ** (m - 2 - j)) for j in range(m - 1))
    Q_sp = sp.Poly((Z ** t) * ((Z - z_sp) ** 2) * R_sp, Z, domain=sp.QQ)
    P_sp = sp.Poly(sp.Rational(m, m - 1) * z_sp * (Z ** (h - 1)) - sp.Rational(1, m - 1) * (z_sp ** m) * (Z ** t), Z, domain=sp.QQ)
    assert P_sp + Q_sp == sp.Poly(Z ** h, Z, domain=sp.QQ)

    V_frac = F(m, m - 1) * z_star * math.factorial(h - 1) - F(1, m - 1) * (z_star ** m) * math.factorial(t)
    c_frac = V_frac / math.factorial(h)
    return c_frac


def approx_opt_zstar_iv(h: int, t: int) -> F:
    m = h - t
    ratio = iv.mpf(math.factorial(h - 1)) / iv.mpf(math.factorial(t))
    z_iv = ratio ** (iv.mpf(1) / iv.mpf(m - 1))
    scaled = int(mp.nint(mp.mpf(z_iv.mid) * 1000000))
    return F(scaled, 1000000)


def run_all():
    print("=" * 78)
    print("VERIFY_PAPER11.PY (Fraction + SymPy QQ + mpmath.iv 30 dps, ZERO float64)")
    print("=" * 78)

    thresh_iv = iv.mpf(4) - iv.mpf(2) * iv.sqrt(iv.mpf(3))
    print(f"Threshold c_h > 4 - 2*sqrt(3) = {mp.nstr(thresh_iv.b, 10)}")

    print("\n[1] Order h = 3, 4, 5, 6 (algebraic t = 1):")
    for h in [3, 4, 5, 6]:
        z_star = approx_opt_zstar_iv(h, 1)
        c_frac = check_two_term_cert(h, 1, z_star)
        c_iv = iv_from_frac(c_frac)
        assert c_iv.a > thresh_iv.b
        p0_iv = iv.mpf(1) - ((iv.mpf(4) - c_iv) ** 2) / iv.mpf(12)
        print(f"  h={h}: z*={z_star}, c_{h} >= {mp.nstr(c_iv.a, 8)}, p_0* >= {mp.nstr(p0_iv.a, 6)} [PASS]")

    print("\n[2] Order h = 7, 8, 9, 10 (Sidon B_2[1] excision, QQ[Z]):")
    for h, zr, S_asc, lin_a, quad_bd in R2_CERTS:
        g_list_ord = [1, 1, 1] + [3] * (h - 3)
        V_frac, c_frac = check_sos_cert(h, zr, S_asc, lin_a, quad_bd, r_free=2, g_list=g_list_ord)
        c_iv = iv_from_frac(c_frac)
        assert c_iv.a > thresh_iv.b
        p0_iv = iv.mpf(1) - ((iv.mpf(4) - c_iv) ** 2) / iv.mpf(12)
        print(f"  h={h:2d}: c_{h} = {mp.nstr(c_iv.a, 8)}, p_0* = {mp.nstr(p0_iv.a, 6)} [PASS]")

    print("\n[3] Order h = 7 with exceptions (g = 4 => g_3 = 2 via Theorem 1):")
    h7, g7, zr7, S7, L7, Q7 = H7_EXC_CERT
    g_list_7 = [1] + [1 + (g7 - 1) // (h7 // j) for j in range(1, h7)]
    V7_frac, c7_frac = check_sos_cert(h7, zr7, S7, L7, Q7, r_free=1, g_list=g_list_7)
    c7_iv = iv_from_frac(c7_frac)
    p0_7_iv = iv.mpf(1) - ((iv.mpf(4) - c7_iv) ** 2) / iv.mpf(12)
    assert c7_iv.a > thresh_iv.b and p0_7_iv.a > iv.mpf("0.01359")
    print(f"  h=7 (g=4): g_list={g_list_7}, c_7 = {mp.nstr(c7_iv.a, 8)}, p_0*(7) = {mp.nstr(p0_7_iv.a, 7)} > 0.01359 [PASS]")

    print("\n[4] Order h >= 11 (ordered padding) and algebraic line t >= 6 for h >= 19:")
    min_c_t6 = None
    for h in range(19, 35):
        z_star = approx_opt_zstar_iv(h, 6)
        if h in [19, 25, 34]:
            c_frac = check_two_term_cert(h, 6, z_star)
        else:
            m = h - 6
            V_frac = F(m, m - 1) * z_star * math.factorial(h - 1) - F(1, m - 1) * (z_star ** m) * math.factorial(6)
            c_frac = V_frac / math.factorial(h)
        c_iv = iv_from_frac(c_frac)
        assert c_iv.a > thresh_iv.b, f"Failed t=6 at h={h}"
        if min_c_t6 is None or c_iv.a < min_c_t6.a:
            min_c_t6 = c_iv
    print(f"  Algebraic line t=6 (h=19..34): min c_h = {mp.nstr(min_c_t6.a, 8)} > {mp.nstr(thresh_iv.b, 8)} [PASS]")

    min_c_t3 = None
    for h in range(19, 101):
        t = h // 3
        z_star = approx_opt_zstar_iv(h, t)
        if h in [19, 24, 30, 45]:
            c_frac = check_two_term_cert(h, t, z_star)
        else:
            m = h - t
            V_frac = F(m, m - 1) * z_star * math.factorial(h - 1) - F(1, m - 1) * (z_star ** m) * math.factorial(t)
            c_frac = V_frac / math.factorial(h)
        c_iv = iv_from_frac(c_frac)
        assert c_iv.a > thresh_iv.b, f"Failed t=floor(h/3) at h={h}"
        if min_c_t3 is None or c_iv.a < min_c_t3.a:
            min_c_t3 = c_iv
    print(f"  Family t=floor(h/3) >= 6 (h=19..100): min c_h = {mp.nstr(min_c_t3.a, 8)} > {mp.nstr(thresh_iv.b, 8)} [PASS]")

    min_c_half = None
    for h in range(11, 101):
        t = h // 2
        z_star = approx_opt_zstar_iv(h, t)
        if h in [11, 12, 15, 19, 20, 30]:
            c_frac = check_two_term_cert(h, t, z_star)
        else:
            m = h - t
            V_frac = F(m, m - 1) * z_star * math.factorial(h - 1) - F(1, m - 1) * (z_star ** m) * math.factorial(t)
            c_frac = V_frac / math.factorial(h)
        c_iv = iv_from_frac(c_frac)
        assert c_iv.a > thresh_iv.b
        if min_c_half is None or c_iv.a < min_c_half.a:
            min_c_half = c_iv
    print(f"  Family t=floor(h/2) (h=11..100): min c_h = {mp.nstr(min_c_half.a, 8)} > {mp.nstr(thresh_iv.b, 8)} [PASS]")

    h0 = iv.mpf(101)
    tail_exact_iv = (iv.mpf(2) / iv.e) * ((iv.mpf(1) - iv.mpf(1) / h0) ** 2) * (iv.mpf(1) - iv.mpf(1) / (iv.mpf(2) * (h0 ** 3)))
    assert tail_exact_iv.a > thresh_iv.b
    print(f"  Analytic tail (all h >= 101): c_h >= {mp.nstr(tail_exact_iv.a, 8)} > {mp.nstr(thresh_iv.b, 8)} [PASS]")

    print("\n[5] Theorem 3 (c = 1 asymptotic 1-tilings, K = 7 and Regime A K = 9):")
    c2 = F(17401, 16000)
    mu_star = (8 - c2) / 2
    val_min = mu_star ** 2 + (c2 - 8) * mu_star + 12
    p0_t3 = val_min / 12
    assert p0_t3 == F(55861199, 12288000000)
    assert p0_t3 > F(1, 220)
    print(f"  D_bar_Abel(E) >= {p0_t3} > 1/220 (and D_bar_Abel(E_even) >= {val_min/6} > 1/110) [PASS]")

    c2_iv = iv_from_frac(c2)
    disc_iv = (iv.mpf(10) - c2_iv) ** 2 - iv.mpf(64)
    mu_low = (iv.mpf(10) - c2_iv - iv.sqrt(disc_iv)) / iv.mpf(2)
    a_low = (mu_low - iv.sqrt(mu_low ** 2 - iv.mpf(4))) / iv.mpf(2)
    a_high = (mu_low + iv.sqrt(mu_low ** 2 - iv.mpf(4))) / iv.mpf(2)
    assert a_low.b < iv.mpf("0.50267") and a_high.a > iv.mpf("1.98940")
    print(f"  Regime A K=9: alpha_0 in ({mp.nstr(a_low.b, 6)}, {mp.nstr(a_high.a, 6)}) [PASS]")

    print("\n[PASS] ALL PAPER #11 CERTIFICATES VERIFIED SUCCESSFULLY.")


if __name__ == "__main__":
    run_all()
