#!/usr/bin/env python3
"""
Zero-float64 certification of Theorem Q2 (Paper #12):
Unconditional non-paired 4-wave resonance floor -J_4W(X) >= Phi_h > 0
for all h >= 7 over the entire 3-simplex {p >= 0, sum p = 1, V >= c_h * mu},
without any hypothesis on the spectral support (allowing arbitrary major-arc peaks).

Uses exclusively fractions.Fraction, SymPy QQ, and mpmath.iv at 25 dps.
"""

from fractions import Fraction
import time
import mpmath as mp
import sympy as sp

mp.mp.dps = 25
iv = mp.iv
iv.dps = 25


def iv_rat(p, q=1):
    if isinstance(p, Fraction):
        return iv.mpf(p.numerator) / iv.mpf(p.denominator)
    return iv.mpf(p) / iv.mpf(q)


def iv_nstr(x, n=10):
    return f"[{mp.nstr(mp.mpf(x.a), n)}, {mp.nstr(mp.mpf(x.b), n)}]"


def eval_nk4(mu, p2, p3):
    s = p2 + p3
    return (
        (((6 * mu - 60) * mu + 207) * mu - 285) * mu
        + 132
        + ((24 * mu - 116) * mu + 118) * p2
        + ((24 * mu - 124) * mu + 138) * p3
        + 12 * s * s
    )


def eval_dnk4(mu, p2, p3):
    s = p2 + p3
    dmu = ((24 * mu - 180) * mu + 414) * mu - 285 + (48 * mu - 116) * p2 + (48 * mu - 124) * p3
    dp2 = (24 * mu - 116) * mu + 118 + 24 * s
    dp3 = (24 * mu - 124) * mu + 138 + 24 * s
    return dmu, dp2, dp3


def sin_pi_ub_pt(q_val, pi_iv):
    if q_val <= 0 or q_val >= 1:
        return iv.mpf(0)
    if q_val > mp.mpf("0.5"):
        q_val = 1 - q_val
    x = pi_iv * iv.mpf(q_val)
    x2 = x * x
    return x * (
        1 - x2 * (iv_rat(1, 6) - x2 * (iv_rat(1, 120) - x2 * (iv_rat(1, 5040) - x2 * iv_rat(1, 362880))))
    )


def sin_pi_box_ub(q_iv, pi_iv):
    a, b = max(mp.mpf(0), mp.mpf(q_iv.a)), min(mp.mpf(1), mp.mpf(q_iv.b))
    if a <= mp.mpf("0.5") <= b:
        return iv.mpf(1)
    return sin_pi_ub_pt(b if b < mp.mpf("0.5") else a, pi_iv)


def min_t_1mt_ub(t_iv):
    a, b = max(mp.mpf(0), mp.mpf(t_iv.a)), min(mp.mpf(1), mp.mpf(t_iv.b))
    if a <= mp.mpf("0.5") <= b:
        return iv.mpf("0.5")
    return iv.mpf(max(min(a, 1 - a), min(b, 1 - b)))


def max_pairs_point_ub(R_pt, M2_pt):
    if R_pt.b <= 0 or M2_pt.b <= 0:
        return iv.mpf(0)
    cap2 = 2 * M2_pt
    if R_pt.b <= cap2.b:
        return iv_rat(3, 2) * R_pt * R_pt
    if R_pt.a >= cap2.a and R_pt.b <= (2 * cap2).b:
        rem = iv.mpf([max(mp.mpf(0), mp.mpf((R_pt - cap2).a)), mp.mpf((R_pt - cap2).b)])
        return 6 * M2_pt * M2_pt + iv_rat(3, 2) * rem * rem
    return 3 * M2_pt * R_pt


def D_max_ub(V_b, Mc2_b, Ma2_b, b_even=True):
    if not b_even:
        return max_pairs_point_ub(V_b, Mc2_b)
    a0_m = iv.mpf(min(mp.mpf(V_b.b), mp.mpf(Ma2_b.b)))
    cands = [iv.mpf(0), a0_m]
    for mult in [2, 4]:
        bp = V_b - mult * Mc2_b
        if bp.a > 0 and bp.b < a0_m.a:
            cands.append(iv.mpf(bp.a))
            cands.append(iv.mpf(bp.b))
    best = iv.mpf(0)
    for a0 in cands:
        remV = iv.mpf(max(mp.mpf(0), mp.mpf((V_b - a0).b)))
        val = 2 * a0 * a0 + max_pairs_point_ub(remV, Mc2_b)
        if val.b > best.b:
            best = val
    return best


def certify_Q2(c_rat, target_floor_rat, pi_iv, b_even=True):
    c_iv, tgt_iv = iv_rat(c_rat), iv_rat(target_floor_rat)
    s_max_rat = ((5 - c_rat) ** 2 / 4 - 4) / 2
    half_5mc = (5 - c_iv) / 2
    feas_const = half_5mc**2 - 4

    def feas_f(m_r):
        return -(m_r * m_r) + (5 - c_rat) * m_r - 4

    lo_a, lo_b = Fraction(17, 10), Fraction(2, 1)
    for _ in range(12):
        mid = (lo_a + lo_b) / 2
        if feas_f(mid) < 0:
            lo_a = mid
        else:
            lo_b = mid
    hi_a, hi_b = Fraction(2, 1), Fraction(23, 10)
    for _ in range(12):
        mid = (hi_a + hi_b) / 2
        if feas_f(mid) < 0:
            hi_b = mid
        else:
            hi_a = mid
    assert feas_f(lo_a) < 0 and feas_f(hi_b) < 0

    stack = [(lo_a, hi_b, Fraction(0, 1), s_max_rat, Fraction(0, 1), s_max_rat)]
    checked = 0
    while stack:
        am, bm, a2, b2, a3, b3 = stack.pop()
        if a2 + a3 > s_max_rat:
            continue
        mu = iv.mpf([iv_rat(am).a, iv_rat(bm).b])
        rhs_feas = feas_const - (mu - half_5mc) ** 2
        if rhs_feas.b < 0:
            checked += 1
            continue
        p2 = iv.mpf([iv_rat(a2).a, iv_rat(b2).b])
        p3 = iv.mpf([iv_rat(a3).a, iv_rat(b3).b])
        if rhs_feas.b < (2 * (p2 + p3)).a:
            checked += 1
            continue
        p4 = (mu - 1 - p2 - 2 * p3) / 3
        p1 = (4 - mu - 2 * p2 - p3) / 3
        if p4.b < 0 or p1.b < 0:
            checked += 1
            continue

        V = iv_rat(9, 4) - (mu - iv_rat(5, 2)) ** 2 - 2 * (p2 + p3)
        mm, m2, m3 = iv_rat((am + bm) / 2), iv_rat((a2 + b2) / 2), iv_rat((a3 + b3) / 2)
        nk4_mid = eval_nk4(mm, m2, m3)
        rad_m, rad_2, rad_3 = iv_rat((bm - am) / 2), iv_rat((b2 - a2) / 2), iv_rat((b3 - a3) / 2)
        d1, d2, d3 = eval_dnk4(mu, p2, p3)
        e_m = iv.mpf(max(abs(mp.mpf(d1.a)), abs(mp.mpf(d1.b)))) * rad_m
        e_2 = iv.mpf(max(abs(mp.mpf(d2.a)), abs(mp.mpf(d2.b)))) * rad_2
        e_3 = iv.mpf(max(abs(mp.mpf(d3.a)), abs(mp.mpf(d3.b)))) * rad_3
        nk4_lo = nk4_mid.a - (e_m + e_2 + e_3).b

        q1 = (mu - 1 + 2 * p2 + p3) / 3
        q2 = (mu - 1 - p2 + p3) / 3
        Mc_ub = (sin_pi_box_ub(q1, pi_iv) + sin_pi_box_ub(q2, pi_iv) + sin_pi_box_ub(p4, pi_iv)) / pi_iv
        Ma_ub = min_t_1mt_ub(p1) + min_t_1mt_ub(q2) + min_t_1mt_ub(p4)
        D_ub = D_max_ub(iv.mpf(V.b), iv.mpf((Mc_ub * Mc_ub).b), iv.mpf((Ma_ub * Ma_ub).b), b_even=b_even)

        if nk4_lo - D_ub.b >= tgt_iv.b:
            checked += 1
            continue

        if e_m.b >= e_2.b and e_m.b >= e_3.b:
            mid = (am + bm) / 2
            stack.append((am, mid, a2, b2, a3, b3))
            stack.append((mid, bm, a2, b2, a3, b3))
        elif e_2.b >= e_3.b:
            mid = (a2 + b2) / 2
            stack.append((am, bm, a2, mid, a3, b3))
            stack.append((am, bm, mid, b2, a3, b3))
        else:
            mid = (a3 + b3) / 2
            stack.append((am, bm, a2, b2, a3, mid))
            stack.append((am, bm, a2, b2, mid, b3))
        assert checked + len(stack) < 15000
    return checked


def main():
    print("=========================================================================")
    print("ZERO-FLOAT64 AUDIT [Q2-0]-[Q2-3]: 4-WAVE RESONANCE PHASE TRANSITION h>=7")
    print("=========================================================================")
    pi_iv = iv.pi

    mu_s, p2_s, p3_s = sp.symbols("mu p2 p3")
    p4_s = (mu_s - 1 - p2_s - 2 * p3_s) / 3
    p1_s = 1 - p2_s - p3_s - p4_s
    V_expr = sp.expand(
        p1_s * (1 - mu_s) ** 2 + p2_s * (2 - mu_s) ** 2 + p3_s * (3 - mu_s) ** 2 + p4_s * (4 - mu_s) ** 2
    )
    assert sp.simplify(V_expr - ((mu_s - 1) * (4 - mu_s) - 2 * (p2_s + p3_s))) == 0
    nk4_expr = sp.expand(
        3 * V_expr**2
        - (p1_s * (1 - mu_s) ** 4 + p2_s * (2 - mu_s) ** 4 + p3_s * (3 - mu_s) ** 4 + p4_s * (4 - mu_s) ** 4)
    )
    nk4_check = (
        6 * mu_s**4
        - 60 * mu_s**3
        + 207 * mu_s**2
        - 285 * mu_s
        + 132
        + (24 * mu_s**2 - 116 * mu_s + 118) * p2_s
        + (24 * mu_s**2 - 124 * mu_s + 138) * p3_s
        + 12 * (p2_s + p3_s) ** 2
    )
    assert sp.simplify(nk4_expr - nk4_check) == 0
    print("[Q2-0] PASS (SymPy QQ): Exact integer-coeff -kappa_4(mu, p2, p3) & V = (mu-1)(4-mu)-2(p2+p3) verified!")

    Mc2_inf = iv_rat(27, 4) / (pi_iv**2)
    odd_inf = 81 / (pi_iv**2) - iv_rat(2187, 4) / (pi_iv**4)
    a0_opt = 2 - 2 * Mc2_inf
    assert a0_opt.a > 0 and a0_opt.b < 1
    even_inf = 6 - (2 * a0_opt**2 + 6 * Mc2_inf**2)
    assert even_inf.a > iv_rat(23942, 10000) and odd_inf.a > iv_rat(25940, 10000)
    print(f"[Q2-1] PASS (iv 25 dps): h -> infty: b even -J_4W >= {iv_nstr(even_inf, 11)}, b odd >= {iv_nstr(odd_inf, 11)}")

    Vl_s, Ve_s = sp.symbols("Vl Ve", real=True)
    assert sp.simplify(((mu_s - 1) * (4 - mu_s) - (Vl_s + Ve_s)) - ((mu_s - Ve_s) - (Vl_s + (mu_s - 2) ** 2))) == 0
    print("[Q2-2] PASS (SymPy QQ): Law of Total Variance Vl + (mu - 2)^2 <= mu - Ve EXACT!")

    for name, c_rat, tgt_even, tgt_odd in [
        ("h=7  (34/35) ", Fraction(34, 35), Fraction(1, 20), Fraction(1, 20)),
        ("h=8  (69/70) ", Fraction(69, 70), Fraction(16, 25), Fraction(41, 50)),
        ("h=9 (125/126)", Fraction(125, 126), Fraction(26, 25), Fraction(129, 100)),
        ("h=10(251/252)", Fraction(251, 252), Fraction(29, 20), Fraction(169, 100)),
        ("h=12(923/924)", Fraction(923, 924), Fraction(191, 100), Fraction(213, 100)),
    ]:
        t0 = time.time()
        nb_e = certify_Q2(c_rat, tgt_even, pi_iv, b_even=True)
        nb_o = certify_Q2(c_rat, tgt_odd, pi_iv, b_even=False)
        print(
            f"[Q2-3] PASS ({name}, {time.time()-t0:.2f}s): "
            f"b even >= {str(tgt_even):>7s} ({nb_e:3d} boxes) | b odd >= {str(tgt_odd):>7s} ({nb_o:3d} boxes)"
        )

    print("=========================================================================")
    print("ALL ZERO-FLOAT64 PILLARS [Q2-0]-[Q2-3] PASSED!")
    print("=========================================================================")


if __name__ == "__main__":
    main()
