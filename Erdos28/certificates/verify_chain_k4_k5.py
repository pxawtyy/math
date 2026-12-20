#!/usr/bin/env python3
"""
Zero-float64 certification (SymPy QQ + mpmath.iv at 30 dps) of the K=4 and K=5
Scale-Chain Lower Bounds for h = 3 (Theorem for Erdos28/papers/paper12/paper12.tex):

  K = 4 (S = 23/20, theta = 4, c0 = -1/2500):
      max_{1<=k<=4} E_Omega[Z_k^3] >= 4.050522509251...  =>  c_3 >= 0.675087084875...
  K = 5 (S = 7/5,   theta = 4, c0 = -1/1000):
      max_{1<=k<=5} E_Omega[Z_k^3] >= 4.053454693716...  =>  c_3 >= 0.675575782286...
"""

import time
from fractions import Fraction
import sympy as sp
from mpmath import iv, mp

mp.dps = 30
iv.dps = 30


def frac_to_iv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / iv.mpf(2)


def iv_pow_neg23(x):
    return iv.exp((iv.mpf(-2) / iv.mpf(3)) * iv.log(x))


def iv_abs_max(x):
    a_abs = -x.a if x.a < 0 else x.a
    b_abs = -x.b if x.b < 0 else x.b
    return a_abs if a_abs > b_abs else b_abs


def iv_max_thin(x, y):
    return x if x >= y else y


def iv_g_min(w_iv, b_iv, a_iv, L_iv):
    """
    Exact interval enclosure of g(L) = min_{z >= 0} (w z^3 - b z^2 - (a + L) z)
    and of the set Z_opt(L) of all minimizers z* >= 0 for L in L_iv.
    Uses monotonicity of g(L) (decreasing in L) and z*(L) (increasing in L).
    """
    L_lo = L_iv.a
    L_hi = L_iv.b
    ZERO = iv.mpf(0)
    THREE = iv.mpf(3)

    def eval_at_point(L_pt):
        c = a_iv + L_pt
        D = b_iv * b_iv + THREE * w_iv * c
        if D.b <= 0:
            return ZERO, ZERO, True
        if D.a <= 0:
            z_hi = (b_iv + iv.sqrt(D.b)) / (THREE * w_iv)
            phi_val = z_hi * (w_iv * z_hi * z_hi - b_iv * z_hi - c)
            lo_p = phi_val.a if phi_val.a < 0 else ZERO
            return iv.mpf([lo_p, ZERO]), iv.mpf([ZERO, z_hi.b]), False
        z_star = (b_iv + iv.sqrt(D)) / (THREE * w_iv)
        phi = z_star * (w_iv * z_star * z_star - b_iv * z_star - c)
        if phi.b < 0:
            return phi, z_star, False
        elif phi.a > 0:
            return ZERO, ZERO, True
        else:
            lo_p = phi.a if phi.a < 0 else ZERO
            return iv.mpf([lo_p, ZERO]), iv.mpf([ZERO, z_star.b]), False

    g_hi, z_hi_iv, is0_hi = eval_at_point(L_hi)
    g_lo, z_lo_iv, is0_lo = eval_at_point(L_lo)
    g_enc = iv.mpf([g_hi.a, g_lo.b])
    if is0_hi:
        z_enc = ZERO
    elif (not is0_lo) and (g_lo.b < 0):
        z_enc = iv.mpf([z_lo_iv.a, z_hi_iv.b])
    else:
        z_enc = iv.mpf([ZERO, z_hi_iv.b])
    return g_enc, z_enc


def get_cert_K4():
    D = 10000000
    w = [Fraction(1974668, D), Fraction(2936395, D), Fraction(2952672, D)]
    w.append(Fraction(1, 1) - sum(w))  # exact 2136265 / 10^7
    return dict(
        K=4,
        S=Fraction(23, 20),
        theta=Fraction(4, 1),
        c0=Fraction(-4, 10000),
        w=w,
        a=[Fraction(-2138345, D), Fraction(-17708070, D), Fraction(-18012886, D), Fraction(-2652368, D)],
        b=[Fraction(4109758, D), Fraction(1994090, D), Fraction(2150940, D), Fraction(4760740, D)],
        beta=[Fraction(11076624, D), Fraction(12184691, D), Fraction(11021197, D)],
        gamma=Fraction(7077200, D),
    )


def get_cert_K5():
    D = 10000000
    w = [Fraction(1548053, D), Fraction(1940848, D), Fraction(2724781, D), Fraction(2044100, D)]
    w.append(Fraction(1, 1) - sum(w))  # exact 1742218 / 10^7
    return dict(
        K=5,
        S=Fraction(7, 5),
        theta=Fraction(4, 1),
        c0=Fraction(-10, 10000),
        w=w,
        a=[
            Fraction(-1560865, D),
            Fraction(-11608872, D),
            Fraction(-13098971, D),
            Fraction(-12076985, D),
            Fraction(-2201985, D),
        ],
        b=[
            Fraction(3108892, D),
            Fraction(419417, D),
            Fraction(2702128, D),
            Fraction(879302, D),
            Fraction(3917315, D),
        ],
        beta=[Fraction(8096379, D), Fraction(8993368, D), Fraction(9093292, D), Fraction(7949490, D)],
        gamma=Fraction(4929400, D),
    )


def verify_all(cert, R_int=6):
    t_all = time.time()
    K = cert["K"]
    S = cert["S"]
    w, a, b = cert["w"], cert["a"], cert["b"]
    beta, gamma, theta, c0 = cert["beta"], cert["gamma"], cert["theta"], cert["c0"]

    # --- PILLAR 1: Exact SymPy QQ + Minkowski-Cauchy Feasibility (mpmath.iv 30 dps) ---
    w_qq = [sp.Rational(q.numerator, q.denominator) for q in w]
    assert sum(w_qq) == sp.Integer(1) and all(x > 0 for x in w_qq)
    assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in beta)
    assert sp.Rational(gamma.numerator, gamma.denominator) >= 0
    assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in b[1:-1])
    assert sp.Rational(theta.numerator, theta.denominator) > 0

    S_iv = frac_to_iv(S)
    kap_iv = iv.exp(iv.mpf(2) * S_iv / iv.mpf(3))
    th_iv = frac_to_iv(theta)
    gam_iv = frac_to_iv(gamma)
    req_b1 = gam_iv * (iv.mpf(1) + th_iv) / (iv.mpf(4) * kap_iv)
    req_bK = gam_iv * (iv.mpf(1) + iv.mpf(1) / th_iv) * kap_iv / iv.mpf(4)
    gap_b1 = (frac_to_iv(b[0]) - req_b1).a
    gap_bK = (frac_to_iv(b[-1]) - req_bK).a
    assert gap_b1 > 0 and gap_bK > 0

    # --- PILLAR 2: Exact Algebraic AM-GM Tail on max(z_k) >= R_int ---
    b_tilde = [b[k] for k in range(K)]
    for k in range(K - 1):
        b_tilde[k] += beta[k] / 2
        b_tilde[k + 1] += beta[k] / 2
    R_iv = iv.mpf(R_int)
    m_list = []
    fR_list = []
    for k in range(K):
        wk = frac_to_iv(w[k])
        bk = frac_to_iv(b_tilde[k])
        ak = frac_to_iv(a[k])
        d1 = iv.mpf(3) * wk * R_iv**2 - iv.mpf(2) * bk * R_iv - ak
        d2 = iv.mpf(6) * wk * R_iv - iv.mpf(2) * bk
        assert d1.a > 0 and d2.a > 0
        mk, _ = iv_g_min(wk, bk, ak, iv.mpf(0))
        m_list.append(mk)
        fR_list.append(wk * R_iv**3 - bk * R_iv**2 - ak * R_iv)
    c0_iv = frac_to_iv(c0)
    sum_m = sum(m_list)
    tail_margins = [(fR_list[k] + (sum_m - m_list[k]) - c0_iv).a for k in range(K)]
    assert all(m > 0 for m in tail_margins)
    min_tail = min(tail_margins)

    # --- PILLAR 3: Exact Reduced 2D/3D Adaptive Interval Bisection (mpmath.iv 30 dps) ---
    w_iv = [frac_to_iv(q) for q in w]
    a_iv = [frac_to_iv(q) for q in a]
    b_iv = [frac_to_iv(q) for q in b]
    beta_iv = [frac_to_iv(q) for q in beta]
    TWO = iv.mpf(2)
    THREE = iv.mpf(3)
    ZERO = iv.mpf(0)

    def anchor_and_pen(lo, hi, deriv_iv):
        if deriv_iv.a >= 0:
            return lo, ZERO
        if deriv_iv.b <= 0:
            return hi, ZERO
        p = ((lo + hi) / TWO).a
        rad = iv_max_thin((hi - p).b, (p - lo).b)
        return p, rad * iv_abs_max(deriv_iv)

    t3 = time.time()
    certified = 0
    min_anchor = iv.mpf(1000)

    if K == 4:
        def eval_H4(z1, z3):
            g2, _ = iv_g_min(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * z1 + beta_iv[1] * z3)
            g4, _ = iv_g_min(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * z3 - gam_iv * z1)
            return (
                z1 * (w_iv[0] * z1 * z1 - b_iv[0] * z1 - a_iv[0])
                + z3 * (w_iv[2] * z3 * z3 - b_iv[2] * z3 - a_iv[2])
                + g2
                + g4
                - c0_iv
            )

        stack = []
        step = iv.mpf(R_int) / iv.mpf(6)
        for i in range(6):
            for j in range(6):
                stack.append((
                    (iv.mpf(i) * step).a, (iv.mpf(i + 1) * step).b,
                    (iv.mpf(j) * step).a, (iv.mpf(j + 1) * step).b,
                ))
        while stack:
            x1_lo, x1_hi, x3_lo, x3_hi = stack.pop()
            Z1 = iv.mpf([x1_lo, x1_hi])
            Z3 = iv.mpf([x3_lo, x3_hi])
            _, z2_e = iv_g_min(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * Z1 + beta_iv[1] * Z3)
            _, z4_e = iv_g_min(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * Z3 - gam_iv * Z1)
            d1 = THREE * w_iv[0] * Z1 * Z1 - TWO * b_iv[0] * Z1 - a_iv[0] - beta_iv[0] * z2_e + gam_iv * z4_e
            d3 = THREE * w_iv[2] * Z3 * Z3 - TWO * b_iv[2] * Z3 - a_iv[2] - beta_iv[1] * z2_e - beta_iv[2] * z4_e
            p1, pen1 = anchor_and_pen(x1_lo, x1_hi, d1)
            p3, pen3 = anchor_and_pen(x3_lo, x3_hi, d3)
            Hp = eval_H4(p1, p3)
            if Hp.b < min_anchor:
                min_anchor = Hp.b
            if (Hp.a - pen1 - pen3).a > 0:
                certified += 1
                continue
            assert Hp.b > 0, f"Counterexample in K=4 box ({x1_lo},{x3_lo})"
            if pen1 >= pen3:
                mid = ((x1_lo + x1_hi) / TWO).a
                stack.append((x1_lo, mid, x3_lo, x3_hi))
                stack.append((mid, x1_hi, x3_lo, x3_hi))
            else:
                mid = ((x3_lo + x3_hi) / TWO).a
                stack.append((x1_lo, x1_hi, x3_lo, mid))
                stack.append((x1_lo, x1_hi, mid, x3_hi))
    elif K == 5:
        def eval_H5(z1, z3, z5):
            g2, _ = iv_g_min(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * z1 + beta_iv[1] * z3)
            g4, _ = iv_g_min(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * z3 + beta_iv[3] * z5)
            return (
                z1 * (w_iv[0] * z1 * z1 - b_iv[0] * z1 - a_iv[0])
                + z3 * (w_iv[2] * z3 * z3 - b_iv[2] * z3 - a_iv[2])
                + z5 * (w_iv[4] * z5 * z5 - b_iv[4] * z5 - a_iv[4])
                + gam_iv * z1 * z5
                + g2
                + g4
                - c0_iv
            )

        stack = []
        step = iv.mpf(R_int) / iv.mpf(4)
        for i in range(4):
            for j in range(4):
                for k in range(4):
                    stack.append((
                        (iv.mpf(i) * step).a, (iv.mpf(i + 1) * step).b,
                        (iv.mpf(j) * step).a, (iv.mpf(j + 1) * step).b,
                        (iv.mpf(k) * step).a, (iv.mpf(k + 1) * step).b,
                    ))
        while stack:
            x1_lo, x1_hi, x3_lo, x3_hi, x5_lo, x5_hi = stack.pop()
            Z1 = iv.mpf([x1_lo, x1_hi])
            Z3 = iv.mpf([x3_lo, x3_hi])
            Z5 = iv.mpf([x5_lo, x5_hi])
            _, z2_e = iv_g_min(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * Z1 + beta_iv[1] * Z3)
            _, z4_e = iv_g_min(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * Z3 + beta_iv[3] * Z5)
            d1 = THREE * w_iv[0] * Z1 * Z1 - TWO * b_iv[0] * Z1 - a_iv[0] - beta_iv[0] * z2_e + gam_iv * Z5
            d3 = THREE * w_iv[2] * Z3 * Z3 - TWO * b_iv[2] * Z3 - a_iv[2] - beta_iv[1] * z2_e - beta_iv[2] * z4_e
            d5 = THREE * w_iv[4] * Z5 * Z5 - TWO * b_iv[4] * Z5 - a_iv[4] - beta_iv[3] * z4_e + gam_iv * Z1
            p1, pen1 = anchor_and_pen(x1_lo, x1_hi, d1)
            p3, pen3 = anchor_and_pen(x3_lo, x3_hi, d3)
            p5, pen5 = anchor_and_pen(x5_lo, x5_hi, d5)
            Hp = eval_H5(p1, p3, p5)
            if Hp.b < min_anchor:
                min_anchor = Hp.b
            if (Hp.a - pen1 - pen3 - pen5).a > 0:
                certified += 1
                continue
            assert Hp.b > 0, f"Counterexample in K=5 box ({x1_lo},{x3_lo},{x5_lo})"
            if pen1 >= pen3 and pen1 >= pen5:
                mid = ((x1_lo + x1_hi) / TWO).a
                stack.append((x1_lo, mid, x3_lo, x3_hi, x5_lo, x5_hi))
                stack.append((mid, x1_hi, x3_lo, x3_hi, x5_lo, x5_hi))
            elif pen3 >= pen5:
                mid = ((x3_lo + x3_hi) / TWO).a
                stack.append((x1_lo, x1_hi, x3_lo, mid, x5_lo, x5_hi))
                stack.append((x1_lo, x1_hi, mid, x3_hi, x5_lo, x5_hi))
            else:
                mid = ((x5_lo + x5_hi) / TWO).a
                stack.append((x1_lo, x1_hi, x3_lo, x3_hi, x5_lo, mid))
                stack.append((x1_lo, x1_hi, x3_lo, x3_hi, mid, x5_hi))
    else:
        raise ValueError(f"Unsupported K={K}")

    # --- PILLAR 4: Exact Dual Evaluation (mpmath.iv 30 dps) ---
    step_iv = S_iv / iv.mpf(K - 1)
    G2_step = iv_pow_neg23(iv_cosh(step_iv))
    G2_tot = iv_pow_neg23(iv_cosh(S_iv))
    val_iv = c0_iv
    for k in range(K):
        val_iv += a_iv[k] + TWO * b_iv[k]
    for k in range(K - 1):
        val_iv += beta_iv[k] * (iv.mpf(1) + G2_step)
    val_iv -= gam_iv * (iv.mpf(1) + G2_tot)
    c3_iv = val_iv / iv.mpf(6)

    print(f"=== K={K} (S={S}, theta={theta}, c0={c0}): ALL 4/4 PILLARS PASS ({time.time() - t_all:.2f}s) ===")
    print(f"  [P1] QQ sum(w)=1 PASS | Minkowski gaps: b1 > +{gap_b1}, b{K} > +{gap_bK}")
    print(f"  [P2] AM-GM tail max(z)>={R_int} PASS | min margin > +{min_tail}")
    print(f"  [P3] {K - 2}D reduced bisection on [0,{R_int}]^{K - 2} PASS | {certified} boxes ({time.time() - t3:.2f}s), min anchor > +{min_anchor}")
    print(f"  [P4] CERTIFIED E[Z^3] >= {val_iv.a} (exc >= {(val_iv - 4).a})")
    print(f"       CERTIFIED c_3    >= {c3_iv.a}\n")


if __name__ == "__main__":
    verify_all(get_cert_K4(), R_int=6)
    verify_all(get_cert_K5(), R_int=6)
