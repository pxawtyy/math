#!/usr/bin/env python3
"""
Zero-float64 verification of Theorems T6, T7, T8 (Paper #11) and Theorem O3 (barriers.tex).
Uses exclusively fractions.Fraction, SymPy exact algebra (QQ), and mpmath.iv at 40 dps.
No IEEE-754 float64 operations occur in any verification step.
"""

from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.mp.dps = 40
iv = mp.iv
iv.dps = 40


def iv_rat(p, q=1):
    if isinstance(p, Fraction):
        return iv.mpf(p.numerator) / iv.mpf(p.denominator)
    return iv.mpf(p) / iv.mpf(q)


def iv_sinh(x):
    return (iv.exp(x) - iv.exp(-x)) / 2


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / 2


def iv_nstr(x, n=12):
    return f"[{mp.nstr(mp.mpf(x.a), n)}, {mp.nstr(mp.mpf(x.b), n)}]"


def main():
    print("=========================================================================")
    print("ZERO-FLOAT64 AUDIT [V1]-[V6]: T6-T8 (Paper #11) + O3 (barriers.tex)")
    print("=========================================================================")

    # [V1] Exact Dyadic & Continuous Scale Bounds (SymPy QQ + mpmath.iv)
    M_sym, D_sym = sp.symbols("M D", positive=True)
    f_sym = (M_sym - 1) * D_sym - (M_sym**2 - 1) / sp.Rational(3) * D_sym**2
    D_star = sp.solve(sp.diff(f_sym, D_sym), D_sym)[0]
    f_star = sp.simplify(f_sym.subs(D_sym, D_star))
    assert sp.simplify(D_star - sp.Rational(3, 2) / (M_sym + 1)) == 0
    assert sp.simplify(f_star - sp.Rational(3, 4) * (M_sym - 1) / (M_sym + 1)) == 0
    assert sp.simplify(D_star - 1 / M_sym) == (M_sym - 2) / (2 * M_sym * (M_sym + 1))
    assert sp.simplify(2 / M_sym - D_star) == (M_sym + 4) / (2 * M_sym * (M_sym + 1))

    half_iv = iv_rat(1, 2)
    B_dyad = 3 * iv_sinh(half_iv)
    B_cont = 4 * iv_sinh(half_iv)
    assert B_dyad.a > iv_rat(156328591648, 100000000000) and B_dyad.b < iv_rat(156328591649, 100000000000)
    assert B_cont.a > iv_rat(208438122197, 100000000000) and B_cont.b < iv_rat(208438122198, 100000000000)
    print("[V1] PASS (QQ + iv): f_m(Delta*) = (3/4)(M-1)/(M+1) < 3/4;")
    print(f"     3*sinh(1/2) in {iv_nstr(B_dyad, 14)}")
    print(f"     4*sinh(1/2) in {iv_nstr(B_cont, 14)}")

    # [V2] Exact Log-Period Floor L_min & Frequency Ceiling w_max (mpmath.iv)
    def R_periodic_iv(L_iv, N=80):
        a = L_iv / 2
        s1 = iv.mpf(0)
        s2 = iv.mpf(0)
        for n in range(N):
            x = (iv.mpf(n) + half_iv) * a
            s1 += 1 / iv_sinh(x)
            s2 += 1 / iv_cosh(x)
        xN = (iv.mpf(N) + half_iv) * a
        geom = 2 * iv.exp(-xN) / (1 - iv.exp(-a))
        t1_lo, t1_hi = geom, geom / (1 - iv.exp(-2 * xN))
        t2_lo, t2_hi = geom / (1 + iv.exp(-2 * xN)), geom
        return (s1 + iv.mpf([t1_lo.a, t1_hi.b])) / (s2 + iv.mpf([t2_lo.a, t2_hi.b]))

    L_lo = iv_rat(1228229175, 1000000000)
    L_hi = iv_rat(1228229177, 1000000000)
    assert R_periodic_iv(L_lo).a > 2
    assert R_periodic_iv(L_hi).b < 2
    L_box = iv.mpf([L_lo.a, L_hi.b])
    exp_L_box = iv.exp(L_box)
    w_max_box = 2 * iv.pi / L_box
    R_debruijn = R_periodic_iv(iv.log(4))
    assert R_debruijn.b < 2
    print(f"[V2] PASS (iv): L_min in {iv_nstr(L_box, 11)}, e^L_min in {iv_nstr(exp_L_box, 10)},")
    print(f"     w_max in {iv_nstr(w_max_box, 10)}; R(log 4) in {iv_nstr(R_debruijn, 10)} < 2")

    # [V3] One-line Positivity of Phi_N (pi^2/2 > 4) + hat{W}_4(w) > 0 on R
    pi_iv = iv.pi
    margin_pi = pi_iv**2 / 2 - 4
    assert margin_pi.a > iv_rat(9348, 10000)

    K4_0_exact = sum(Fraction(4, 2 * k + 1) for k in range(4))
    assert K4_0_exact == Fraction(704, 105)
    W4_0 = iv_rat(704, 105) - 2 * pi_iv
    assert W4_0.a > iv_rat(4215, 10000)

    def hat_W4_iv(w_iv):
        s = iv.mpf(0)
        for k in range(4):
            c = iv.mpf(2 * k + 1)
            s += c / ((c / 2) ** 2 + w_iv**2)
        return s - 2 * pi_iv / iv_cosh(pi_iv * w_iv)

    N_sub = 250
    min_W4_a = iv.mpf(100)
    for j in range(N_sub):
        a_r, b_r = iv_rat(j, N_sub), iv_rat(j + 1, N_sub)
        val = hat_W4_iv(iv.mpf([a_r.a, b_r.b]))
        assert val.a > 0
        if val.a < min_W4_a.a:
            min_W4_a = val

    c4_tail = iv_rat(2, 3) * pi_iv**4
    c2_tail = 8 * pi_iv**2 - 2 * pi_iv
    c0_tail = -iv_rat(49, 2) * pi_iv
    assert c4_tail.a > 0 and c2_tail.a > 0
    tail_min = c4_tail + c2_tail + c0_tail
    assert tail_min.a > 60
    print(f"[V3] PASS (QQ + iv): pi^2/2 - 4 in {iv_nstr(margin_pi, 11)}; K_4(0)=704/105, hat{{W}}_4(0) in {iv_nstr(W4_0, 11)};")
    print(f"     min_[0,1] hat{{W}}_4 >= {mp.nstr(mp.mpf(min_W4_a.a), 11)} > 0 (250 boxes); tail(w>=1) >= {mp.nstr(mp.mpf(tail_min.a), 10)} > 0")

    # [V4] Exact Mellin-Pole Closed Form + Exact K_A Gram Kernel Identity (SymPy)
    a_s, w1_s, w2_s = sp.symbols("a w1 w2", positive=True)
    lhs_pf = 2 * a_s**2 / ((a_s**2 + w1_s**2) * (a_s**2 + w2_s**2))
    rhs_pf = 2 / (w2_s**2 - w1_s**2) * (w2_s**2 / (a_s**2 + w2_s**2) - w1_s**2 / (a_s**2 + w1_s**2))
    assert sp.simplify(lhs_pf - rhs_pf) == 0

    v_s, w_s = sp.symbols("v w", real=True, positive=True)
    int_exact = sp.integrate(sp.exp(-2 * w_s * v_s), (v_s, -sp.atan(a_s), sp.atan(a_s)))
    ratio_mp = sp.simplify(w_s / sp.sinh(sp.pi * w_s) * int_exact)
    assert sp.simplify(ratio_mp - sp.sinh(2 * w_s * sp.atan(a_s)) / sp.sinh(sp.pi * w_s)) == 0

    x_s, y_s = sp.symbols("x y", positive=True)
    trig_id = sp.simplify(4 / (sp.coth(x_s) + sp.coth(y_s)) / (sp.sinh(x_s) * sp.sinh(y_s)) - 4 / sp.sinh(x_s + y_s))
    assert trig_id == 0
    print("[V4] PASS (SymPy exact): Partial-fraction G(w1,w2), Mellin-Pole sinh(2w atan K)/sinh(pi w), and 4/sinh(x+y) ZERO RESIDUAL!")

    # [V5] Exact Binary de Bruijn Uniqueness (Pure Python BigInt / Fraction)
    K_db = 9
    A0_int = [sum(((mask >> j) & 1) << (2 * j) for j in range(K_db)) for mask in range(1 << K_db)]
    A1_int = [2 * a for a in A0_int]
    seen = {}
    max_u_frac = Fraction(0, 1)
    for a in A0_int:
        for b in A1_int:
            d = a - b
            if 100 <= d <= 10000:
                assert d not in seen
                seen[d] = (a, b)
                u_f = Fraction(a + b, d)
                if u_f > max_u_frac:
                    max_u_frac = u_f
    assert len(seen) == 10000 - 100 + 1
    assert max_u_frac < Fraction(5, 1)
    print(f"[V5] PASS (exact Z/Q): Binary de Bruijn (K=9): {len(seen)}/{10000-100+1} unique cross-diffs, max u = {max_u_frac} < 5")

    # [V6] Theorem O3 (barriers.tex) Exact Algebraic Maxima (SymPy QQ + iv)
    mu_s = sp.Symbol("mu", positive=True)
    f_ctr_ub = sp.simplify((mu_s / 4) * (7 - mu_s - 12 / mu_s))
    assert sp.simplify(f_ctr_ub - (mu_s - 3) * (4 - mu_s) / 4) == 0
    assert sp.simplify(f_ctr_ub.subs(mu_s, sp.Rational(7, 2)) - sp.Rational(1, 16)) == 0

    f_tw_ub = 6 * (7 - mu_s - 12 / mu_s)
    crit_tw = [c for c in sp.solve(sp.diff(f_tw_ub, mu_s), mu_s) if c > 0][0]
    assert sp.simplify(crit_tw - 2 * sp.sqrt(3)) == 0
    assert sp.simplify(f_tw_ub.subs(mu_s, crit_tw) - (42 - 24 * sp.sqrt(3))) == 0

    f_jop_ub = sp.simplify((6 + mu_s / 4) * (7 - mu_s - 12 / mu_s))
    num_crit = sp.expand(sp.numer(sp.together(sp.diff(f_jop_ub, mu_s))))
    assert sp.simplify(num_crit - (-2 * mu_s**3 - 17 * mu_s**2 + 288)) == 0

    def P_iv(x):
        return 2 * x**3 + 17 * x**2 - 288

    lo_f, hi_f = Fraction(346, 100), Fraction(347, 100)
    for _ in range(30):
        mid_f = (lo_f + hi_f) / 2
        if P_iv(iv_rat(mid_f)).b < 0:
            lo_f = mid_f
        else:
            hi_f = mid_f
    m_box = iv.mpf([iv_rat(lo_f).a, iv_rat(hi_f).b])
    assert P_iv(iv_rat(lo_f)).b < 0 and P_iv(iv_rat(hi_f)).a > 0
    J_max_box = (6 + m_box / 4) * (7 - m_box - 12 / m_box)
    assert J_max_box.b < iv_rat(493, 1000)
    assert f_jop_ub.subs(mu_s, 3) == 0 and f_jop_ub.subs(mu_s, 4) == 0
    print("[V6] PASS (QQ + iv): Theorem O3 exact caps: F_PD^ctr <= 1/16; ||T-W||_F^2 <= 42 - 24*sqrt(3);")
    print(f"     J_op <= {iv_nstr(J_max_box, 12)} < 0.493 at mu* in {iv_nstr(m_box, 10)}, J_op(3)=J_op(4)=0")
    print("=========================================================================")
    print("ALL 6 ZERO-FLOAT64 PILLARS [V1]-[V6] PASSED!")
    print("=========================================================================")


if __name__ == "__main__":
    main()
