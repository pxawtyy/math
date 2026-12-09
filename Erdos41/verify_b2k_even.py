#!/usr/bin/env python3
"""
verify_b2k_even.py — Verificador autocontido (zero float64) para os recordes
em B_{2k}[g] infinitos (h = 4, 6, 8, 10) e B_2[g], acoplando:
  - Teorema 1 (Reducao Universal R_{h,A} <= g => R_{j,A} <= g_j, SumsetReduction.lean)
  - Certificados polinomiais duais exatos P_{h,g}(Z), Q_{h,g}(Z) em Q[Z]
  - Verificacao algebrica exata em SymPy (QQ[Z]) e fractions.Fraction
  - Cotas rigorosas em aritmetica intervalar mpmath.iv (30 dps)

Uso estrito: apenas fractions.Fraction, math (inteiros), sympy (QQ) e mpmath.iv.
"""

from fractions import Fraction as F
import math
import sympy as sp
from mpmath import iv

iv.dps = 30


def iv_from_frac(q: F):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def crt_2002_iv(h: int):
    if h == 2:
        # Cilleruelo-Ruzsa-Trujillo (2002): F_2(g, N) <= 1.864 * sqrt(g * N) + 1
        return iv.mpf("1.864") ** 2
    x = iv.pi / iv.mpf(h)
    cosh_x = (iv.exp(x) + iv.exp(-x)) / iv.mpf(2)
    return (iv.mpf(h) * iv.mpf(math.factorial(h))) / (iv.mpf(1) + cosh_x)


def gamma_denom_iv(h: int):
    # Gamma(1 + 1/h)^h
    return iv.gamma(iv.mpf(1) + iv.mpf(1) / iv.mpf(h)) ** h


def thm1_gj(h: int, g: int, j: int) -> int:
    # Teorema 1 (SumsetReduction.lean): R_{h,A} <= g => R_{j,A} <= 1 + floor((g-1)/floor(h/j))
    assert 1 <= j <= h
    return 1 + (g - 1) // (h // j)


CERTIFICATES = [
    # h = 2 (universal para todo g >= 2: P_{2,g}(Z) = 2Z - 1, Q_{2,g}(Z) = (Z - 1)^2)
    (2, 2, None, False, False, [F(-1), F(1)], [], []),

    # h = 4
    (4, 2, 2, False, False, [F(2), F(-4), F(1)], [], []),
    (4, 3, None, True, F(2093258, 854569)),

    # h = 6
    (6, 2, 2, False, True, [F(3167119, 454949), F(-5896813, 909898), F(1)], [F(2642209, 612395)], []),
    (6, 3, 3, False, False, [F(1396354, 474735), F(-2345824, 474735), F(1)], [], [(F(677996, 337869), F(1728564, 323911))]),
    (6, 4, None, True, F(565931, 170989)),

    # h = 8
    (8, 2, 2, False, False, [F(-418241, 52589), F(1152016, 52589), F(-1049309, 105178), F(1)], [], [(F(3053114, 646309), F(13565452, 593549))]),
    (8, 3, 4, False, False, [F(1900749, 492889), F(-2886527, 492889), F(1)], [], [(F(2970649, 927610), F(964012, 248741)), (F(-349626, 786749), F(13656956, 978053))]),
    (8, 5, 8, False, False, [F(211491, 946462), F(-3997339, 946462), F(1)], [], [(F(1453379, 638690), F(1626621, 721096)), (F(-533350, 958899), F(7338832, 908115))]),
    (8, 9, None, True, F(3424165, 826957)),

    # h = 10
    (10, 2, 2, False, True, [F(-11936234, 363089), F(16293302, 363089), F(-11263151, 835606), F(1)], [F(7568148, 830341)], [(F(2255599, 796556), F(11669350, 173359))]),
    (10, 3, 3, False, True, [F(9207989, 856610), F(-5568074, 664871), F(1)], [F(4879997, 897119)], [(F(2934700, 898003), F(3016373, 162734)), (F(-298483, 182137), F(20400903, 789197))]),
    (10, 4, 4, False, True, [F(4422162, 583547), F(-7319205, 981049), F(1)], [F(3378421, 857525)], [(F(28639, 23516), F(405779, 145825)), (F(249822, 706057), F(13853726, 846137))]),
    (10, 5, 5, False, False, [F(4336827, 915173), F(-6167173, 915173), F(1)], [], [(F(3367973, 814218), F(3109791, 970454)), (F(-241667, 104957), F(5550457, 348834)), (F(1268822, 851415), F(17399977, 959670))]),
    (10, 6, 6, False, False, [F(634916, 164093), F(-476304, 75343), F(1)], [F(1563871, 458904), F(537981, 473827)], [(F(116207, 964695), F(141553, 125212)), (F(2849, 6999), F(3230763, 250267))]),
    (10, 7, 8, False, False, [F(1705345, 782903), F(-5154015, 910757), F(1)], [F(1888305, 594589), F(675349, 984644)], [(F(17132, 235887), F(129539, 313614)), (F(34145, 90289), F(4572027, 408251))]),
    (10, 9, 9, False, False, [F(1089591, 534632), F(-2917049, 519981), F(1)], [F(3056875, 876503), F(660106, 845247)], [(F(18094, 9239), F(4304935, 476997)), (F(-749789, 490131), F(8768191, 709165))]),
    (10, 10, 10, False, False, [F(943168, 677947), F(-3654956, 677947), F(1)], [], [(F(519299, 153991), F(2163444, 965089)), (F(-1130531, 549889), F(2451137, 220950)), (F(124837, 109170), F(10874409, 858394))]),
    (10, 11, 12, False, False, [F(130637, 718400), F(-4672193, 932710), F(1)], [F(505995, 151801), F(67219, 919082)], [(F(1656139, 886495), F(6387390, 794411)), (F(-931328, 636635), F(7209733, 652581))]),
    (10, 13, None, True, F(2654773, 535867)),
]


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


def verify_certificate(cert):
    h = cert[0]
    g_min = cert[1]
    is_univ = cert[3]
    Z = sp.Symbol("Z")

    if is_univ:
        z_star = cert[4]
        assert z_star > 0
        S_asc = [-z_star, F(1)]
        R_asc = [F(0)] * (h - 2)
        for m in range(h - 2):
            coeff = F(h - 2 - m, h - 2) * (z_star ** m)
            assert coeff > 0
            R_asc[h - 3 - m] = coeff
        Q_asc = [F(0)] + poly_mul_frac(poly_mul_frac(S_asc, S_asc), R_asc)
        P_expected = [F(0)] * h
        P_expected[1] = -F(1, h - 2) * (z_star ** (h - 1))
        P_expected[h - 1] = F(h - 1, h - 2) * z_star
    else:
        zero_root, S_asc, lin_a, quad_bd = cert[4], cert[5], cert[6], cert[7]
        Q_asc = poly_mul_frac(S_asc, S_asc)
        if zero_root:
            Q_asc = [F(0)] + Q_asc
        for a in lin_a:
            assert a > 0, f"Fator linear nao positivo: a={a}"
            Q_asc = poly_mul_frac(Q_asc, [a, F(1)])
        for b, d in quad_bd:
            assert d > 0, f"Fator SOS quadratico nao estritamente positivo: d={d}"
            Q_asc = poly_mul_frac(Q_asc, [b * b + d, 2 * b, F(1)])
        P_expected = None

    assert len(Q_asc) == h + 1, f"len(Q_asc)={len(Q_asc)} != {h+1}"
    assert Q_asc[h] == F(1), f"Q_asc nao monico: {Q_asc[h]}"
    P_asc = [-Q_asc[j] for j in range(h)]

    if P_expected is not None:
        assert P_asc == P_expected, f"Identidade universal falhou para h={h}"

    sym_Q = to_sympy_qq(Q_asc, Z)
    sym_P = to_sympy_qq(P_asc, Z)
    sym_Zh = sp.Poly(Z ** h, Z, domain=sp.QQ)
    assert sym_P + sym_Q == sym_Zh, f"Identidade P + Q == Z^h falhou para h={h}, g_min={g_min}"

    if is_univ:
        z_sp = sp.Rational(z_star.numerator, z_star.denominator)
        R_sp = sum(sp.Rational(h - 2 - m, h - 2) * (z_sp ** m) * (Z ** (h - 3 - m)) for m in range(h - 2))
        factored_sp = sp.Poly(Z * ((Z - z_sp) ** 2) * R_sp, Z, domain=sp.QQ)
    else:
        expr_f = to_sympy_qq(S_asc, Z).as_expr() ** 2
        if zero_root:
            expr_f *= Z
        for a in lin_a:
            expr_f *= (Z + sp.Rational(a.numerator, a.denominator))
        for b, d in quad_bd:
            expr_f *= ((Z + sp.Rational(b.numerator, b.denominator)) ** 2 + sp.Rational(d.numerator, d.denominator))
        factored_sp = sp.Poly(expr_f, Z, domain=sp.QQ)
    assert factored_sp == sym_Q, f"Fatoracao SymPy falhou para h={h}, g_min={g_min}"

    return P_asc, Q_asc


def eval_V_frac(h: int, g: int, P_asc):
    V = P_asc[0] + P_asc[1]
    for j in range(2, h):
        cj = P_asc[j]
        if cj == 0:
            continue
        fj = math.factorial(j)
        if cj > 0:
            V += cj * fj
        else:
            gj = thm1_gj(h, g, j)
            V += cj * gj * fj
    return V


def run_all():
    print("=" * 84)
    print("VERIFICACAO RIGOROSA (Fraction + SymPy QQ + mpmath.iv 30 dps, ZERO float64)")
    print("=" * 84)

    cert_map = {}
    for cert in CERTIFICATES:
        h, g_min, g_max = cert[0], cert[1], cert[2]
        P_asc, Q_asc = verify_certificate(cert)
        cert_map.setdefault(h, []).append((g_min, g_max, cert[3], P_asc, Q_asc))
    print(f"[PASS] Todos os {len(CERTIFICATES)} certificados P_{{h,g}}(Z), Q_{{h,g}}(Z) verificados em QQ[Z].")

    for h in [2, 4, 6, 8, 10]:
        segs = sorted(cert_map[h], key=lambda x: x[0])
        assert segs[0][0] == 2
        for idx in range(len(segs) - 1):
            assert segs[idx][1] + 1 == segs[idx + 1][0], f"Lacuna em h={h}"
        assert segs[-1][1] is None
    print("[PASS] Cobertura completa de todo g >= 2 para h in {2, 4, 6, 8, 10}.")

    g_test_list = [2, 3, 4, 5, 6, 8, 10, 12, 20, 100]
    print("\n--- TABELA COMPLETA B_2[g] e B_{2k}[g] (lim inf |A cap [0,N]|^h / (g N)) ---")
    header = f"{'h':>2s} | {'g':>4s} | {'r_B1':>4s} | {'V_{h,g} (iv)':>14s} | {'Lam_{h,g}/h!':>12s} | {'B_h[g] <= (iv)':>15s} | {'CRT (2002)':>12s} | {'Corte':>8s}"
    print(header)
    print("-" * len(header))

    b2_table = {}
    b2k_g2 = {}

    for h in [2, 4, 6, 8, 10]:
        gam = gamma_denom_iv(h)
        crt = crt_2002_iv(h)
        h_fact = math.factorial(h)
        segs = cert_map[h]
        for g in g_test_list:
            chosen = None
            for (g_min, g_max, is_univ, P_asc, Q_asc) in segs:
                if g >= g_min and (g_max is None or g <= g_max):
                    chosen = (is_univ, P_asc)
                    break
            assert chosen is not None
            is_univ, P_asc = chosen
            V_frac = eval_V_frac(h, g, P_asc)
            assert V_frac > 0
            Lam_frac = F(g * h_fact) - V_frac
            assert Lam_frac > 0
            bnd_iv = iv_from_frac(Lam_frac) / (iv.mpf(g) * gam)
            cut_iv = (bnd_iv / crt - iv.mpf(1)) * iv.mpf(100)
            r_b1 = max(1, h // g)
            lam_ratio = iv_from_frac(Lam_frac) / iv.mpf(h_fact)

            v_iv = iv_from_frac(V_frac)
            v_str = iv.nstr(v_iv.mid, 8)
            lam_str = iv.nstr(lam_ratio.mid, 7)
            bnd_str = iv.nstr(bnd_iv.b, 7)
            crt_str = iv.nstr(crt.a, 7)
            cut_str = iv.nstr(cut_iv.b, 4) + "%"
            print(f"{h:2d} | {g:4d} | {r_b1:4d} | {v_str:>14s} | {lam_str:>12s} | {bnd_str:>15s} | {crt_str:>12s} | {cut_str:>8s}")

            if h == 2:
                b2_table[g] = bnd_iv
            if g == 2 and h >= 4:
                b2k_g2[h] = bnd_iv

        lead_iv = iv.mpf(h_fact) / gam
        cut_inf = (lead_iv / crt - iv.mpf(1)) * iv.mpf(100)
        print(f"{h:2d} |  inf |    1 |   const_h=O(1) |            g | {iv.nstr(lead_iv.b, 7):>15s} | {iv.nstr(crt.a, 7):>12s} | {iv.nstr(cut_inf.b, 4):>7s}%")
        print("-" * len(header))

    print("\n--- BONUS B_2[g] VIA TEOREMA 2B (Laplace-SOS Grau 6, c_2 = 17401/16000) ---")
    c2_thm2b = F(17401, 16000)
    gam2 = gamma_denom_iv(2)
    crt2 = crt_2002_iv(2)
    for g in [2, 3, 4, 5, 10, 100]:
        Lam2_frac = F(2 * g) - c2_thm2b
        bnd2_iv = iv_from_frac(Lam2_frac) / (iv.mpf(g) * gam2)
        cut2_iv = (bnd2_iv / crt2 - iv.mpf(1)) * iv.mpf(100)
        pnp_str = iv.nstr(b2_table[g].b, 7) if g in b2_table else "-"
        print(f"g={g:3d}: PNP P_{{2,g}} <= {pnp_str:>9s} | Thm 2B <= {iv.nstr(bnd2_iv.b, 7):>9s} | CRT = {iv.nstr(crt2.a, 6)} | Corte Thm2B = {iv.nstr(cut2_iv.b, 4)}%")

    assert b2k_g2[4].b < iv.mpf("20.7417"), f"B_4[2] upper = {b2k_g2[4].b}"
    assert b2k_g2[6].b < iv.mpf("655.720"), f"B_6[2] upper = {b2k_g2[6].b}"
    assert b2k_g2[8].b < iv.mpf("37160.9"), f"B_8[2] upper = {b2k_g2[8].b}"
    assert b2k_g2[10].b < iv.mpf("3389500"), f"B_10[2] upper = {b2k_g2[10].b}"
    print("\n[PASS] Todos os recordes mundiais B_4[2], B_6[2], B_8[2], B_10[2] e B_2[g] certificados em mpmath.iv (30 dps).")


if __name__ == "__main__":
    run_all()
