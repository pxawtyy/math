#!/usr/bin/env python3
"""
Zero-float64 certification (SymPy QQ + mpmath.iv at 30 dps) of the
Zero-Regularity K-Scale Chain Lower Bounds for h = 3 (K = 4, 5), h = 4 (K = 4),
and h = 5 (K = 4) for Erdos28/papers/paper12/paper12.tex.

Certifies unconditionally (NO regularity, NO upper-growth hypothesis) for every
asymptotic additive basis A of order h:
  - h = 3, K = 4:  c_3 >= 0.675064796027...  (Laguerre = 2/3)
  - h = 3, K = 5:  c_3 >= 0.675373574281...  (Laguerre = 2/3; 6.72x old zero-reg excess)
  - h = 4, K = 4:  c_4 >= 0.835345981156...  (Laguerre = 5/6)
  - h = 5, K = 4:  c_5 >= 0.900354707656...  (Laguerre = 9/10)
"""

import time
from fractions import Fraction
import sympy as sp
from mpmath import iv, mp

mp.dps = 30
iv.dps = 30


# ==============================================================================
# PURE mpmath.iv 30-DPS PRIMITIVES (ZERO float64)
# ==============================================================================

def frac_to_iv(q: Fraction):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / iv.mpf(2)


def iv_pow_neg2h(x, h: int):
    return iv.exp((iv.mpf(-2) / iv.mpf(h)) * iv.log(x))


def iv_abs_max(x):
    a_abs = -x.a if x.a < 0 else x.a
    b_abs = -x.b if x.b < 0 else x.b
    return a_abs if a_abs > b_abs else b_abs


def iv_max_thin(x, y):
    return x if x >= y else y


def anchor_and_pen(lo, hi, deriv_iv):
    TWO = iv.mpf(2)
    ZERO = iv.mpf(0)
    if deriv_iv.a >= 0:
        return lo, ZERO
    if deriv_iv.b <= 0:
        return hi, ZERO
    p = ((lo + hi) / TWO).a
    rad = iv_max_thin((hi - p).b, (p - lo).b)
    return p, rad * iv_abs_max(deriv_iv)


# --- Closed-form exact 1D cubic minimizer for h = 3 ---

def iv_g_min_h3(w_iv, b_iv, a_iv, L_iv):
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


# --- Concave secant table + argmin monotonicity for general degree h = 4, 5 ---

def eval_poly_and_deriv_iv(coeffs_asc, z):
    val = coeffs_asc[-1]
    for c in reversed(coeffs_asc[:-1]):
        val = val * z + c
    deg = len(coeffs_asc) - 1
    dval = iv.mpf(deg) * coeffs_asc[deg]
    for m in range(deg - 1, 0, -1):
        dval = dval * z + iv.mpf(m) * coeffs_asc[m]
    return val, dval


def iv_1d_poly_min_on_box(coeffs_asc, R_int, tol_num=1, tol_den=10000):
    TWO = iv.mpf(2)
    ZERO = iv.mpf(0)
    tol = iv.mpf(tol_num) / iv.mpf(tol_den)
    N0 = 16
    step = iv.mpf(R_int) / iv.mpf(N0)
    best_ub = eval_poly_and_deriv_iv(coeffs_asc, ZERO)[0].b
    for i in range(1, N0 + 1):
        pt = (iv.mpf(i) * step).a
        v = eval_poly_and_deriv_iv(coeffs_asc, pt)[0].b
        if v < best_ub:
            best_ub = v

    active = [((iv.mpf(i) * step).a, (iv.mpf(i + 1) * step).b) for i in range(N0)]
    final_boxes = []
    while active:
        lo, hi = active.pop()
        Z = iv.mpf([lo, hi])
        _, dZ = eval_poly_and_deriv_iv(coeffs_asc, Z)
        p, pen = anchor_and_pen(lo, hi, dZ)
        vp = eval_poly_and_deriv_iv(coeffs_asc, p)[0]
        if vp.b < best_ub:
            best_ub = vp.b
        lb = (vp.a - pen).a
        if lb > best_ub:
            continue
        if (best_ub - lb).b <= tol or (hi - lo).b <= iv.mpf(1) / iv.mpf(100000):
            final_boxes.append((lo, hi, lb))
        else:
            mid = ((lo + hi) / TWO).a
            active.append((lo, mid))
            active.append((mid, hi))

    kept = [bx for bx in final_boxes if bx[2] <= best_ub]
    g_lo, z_lo, z_hi = kept[0][2], kept[0][0], kept[0][1]
    for lo, hi, lb in kept[1:]:
        if lb < g_lo:
            g_lo = lb
        if lo < z_lo:
            z_lo = lo
        if hi > z_hi:
            z_hi = hi
    return g_lo, best_ub, z_lo, z_hi


def build_concave_table(base_coeffs_asc, L_min_q: Fraction, L_max_q: Fraction, M_pts: int, R_int: int, tol_den=10000):
    L_set = {L_min_q + (L_max_q - L_min_q) * Fraction(j, M_pts) for j in range(M_pts + 1)}
    for q in [Fraction(0, 1), Fraction(-1, 100), Fraction(1, 100), Fraction(1, 20), Fraction(1, 10)]:
        if L_min_q <= q <= L_max_q:
            L_set.add(q)
    L_grid = sorted(L_set)
    M_actual = len(L_grid) - 1
    L_iv_grid = [frac_to_iv(q) for q in L_grid]
    g_lo_tab, z_lo_tab, z_hi_tab = [], [], []
    for j in range(M_actual + 1):
        c_mod = list(base_coeffs_asc)
        c_mod[1] = c_mod[1] - L_iv_grid[j]
        glo, _, zlo, zhi = iv_1d_poly_min_on_box(c_mod, R_int, tol_num=1, tol_den=tol_den)
        g_lo_tab.append(glo)
        z_lo_tab.append(zlo)
        z_hi_tab.append(zhi)
    return M_actual, L_iv_grid, g_lo_tab, z_lo_tab, z_hi_tab


def bisect_lo_idx(L_iv_grid, M_pts, x_thin):
    lo, hi = 0, M_pts - 1
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if L_iv_grid[mid].a <= x_thin:
            lo = mid
        else:
            hi = mid - 1
    return lo


def bisect_hi_idx(L_iv_grid, M_pts, x_thin):
    lo, hi = 0, M_pts
    while lo < hi:
        mid = (lo + hi) // 2
        if L_iv_grid[mid].b >= x_thin:
            hi = mid
        else:
            lo = mid + 1
    return lo


def lookup_g_secant(tab, L_pt_iv):
    M_pts, L_iv_grid, g_lo_tab, _, _ = tab
    j = bisect_lo_idx(L_iv_grid, M_pts, L_pt_iv.a)
    while j < M_pts - 1 and L_pt_iv.b > L_iv_grid[j + 1].b:
        j += 1
    assert L_pt_iv.a >= L_iv_grid[j].a and L_pt_iv.b <= L_iv_grid[j + 1].b
    t = (L_pt_iv - L_iv_grid[j]) / (L_iv_grid[j + 1] - L_iv_grid[j])
    t_lo = t.a if t.a > 0 else iv.mpf(0)
    t_hi = t.b if t.b < 1 else iv.mpf(1)
    T = iv.mpf([t_lo, t_hi])
    return (iv.mpf(1) - T) * g_lo_tab[j] + T * g_lo_tab[j + 1]


def lookup_z_enc(tab, L_iv):
    M_pts, L_iv_grid, _, z_lo_tab, z_hi_tab = tab
    ja = bisect_lo_idx(L_iv_grid, M_pts, L_iv.a)
    jb = bisect_hi_idx(L_iv_grid, M_pts, L_iv.b)
    assert L_iv.a >= L_iv_grid[ja].a and L_iv.b <= L_iv_grid[jb].b
    return iv.mpf([z_lo_tab[ja], z_hi_tab[jb]])


# ==============================================================================
# EXACT RATIONAL CERTIFICATES (DENOMINATOR D = 10^7)
# ==============================================================================

def get_zeroreg_h3_K4():
    D = 10000000
    w = [Fraction(1976890, D), Fraction(2880879, D), Fraction(2988730, D)]
    w.append(Fraction(1, 1) - sum(w))
    return dict(
        h=3, K=4, S=Fraction(23, 20), eta=Fraction(19, 200), theta=Fraction(4, 1),
        c0=Fraction(-4, 10000),
        w=w,
        a=[Fraction(-2340349, D), Fraction(-17357333, D), Fraction(-17832008, D), Fraction(-2882936, D)],
        b=[Fraction(4301917, D), Fraction(2056986, D), Fraction(2462965, D), Fraction(4983337, D)],
        beta=[Fraction(10665971, D), Fraction(11948611, D), Fraction(10643839, D)],
        gamma=Fraction(6887700, D),
    )


def get_zeroreg_h3_K5():
    D = 10000000
    w = [Fraction(1596329, D), Fraction(1873608, D), Fraction(2702818, D), Fraction(2004513, D)]
    w.append(Fraction(1, 1) - sum(w))
    return dict(
        h=3, K=5, S=Fraction(7, 5), eta=Fraction(1, 10), theta=Fraction(4, 1),
        c0=Fraction(-24, 10000),
        w=w,
        a=[
            Fraction(-1671227, D), Fraction(-11672686, D), Fraction(-13093585, D),
            Fraction(-12275825, D), Fraction(-2599304, D),
        ],
        b=[
            Fraction(3266702, D), Fraction(268013, D), Fraction(2462002, D),
            Fraction(748656, D), Fraction(4353315, D),
        ],
        beta=[Fraction(8157550, D), Fraction(9100072, D), Fraction(9315000, D), Fraction(7927252, D)],
        gamma=Fraction(4989850, D),
    )


def get_zeroreg_h4_K4():
    D = 10000000
    w = [Fraction(1947161, D), Fraction(3069998, D), Fraction(3047971, D)]
    w.append(Fraction(1, 1) - sum(w))
    return dict(
        h=4, K=4, S=Fraction(3, 2), eta=Fraction(1, 10), theta=Fraction(2, 1),
        c0=Fraction(-39850, 10000),
        w=w,
        a=[Fraction(31058435, D), Fraction(48938262, D), Fraction(48797524, D), Fraction(31180260, D)],
        b=[Fraction(-39172689, D), Fraction(-72017493, D), Fraction(-71645259, D), Fraction(-39140130, D)],
        d=[Fraction(15355042, D), Fraction(24890186, D), Fraction(24711579, D), Fraction(15288847, D)],
        beta=[Fraction(8402880, D), Fraction(10817635, D), Fraction(8437143, D)],
        gamma=Fraction(6578351, D),
    )


def get_zeroreg_h5_K4():
    D = 10000000
    w = [Fraction(1467228, D), Fraction(3493324, D), Fraction(3541712, D)]
    w.append(Fraction(1, 1) - sum(w))
    return dict(
        h=5, K=4, S=Fraction(9, 5), eta=Fraction(1, 20), theta=Fraction(2, 1),
        c0=Fraction(-180, 10000),
        w=w,
        a=[Fraction(-44630655, D), Fraction(-130631094, D), Fraction(-135640655, D), Fraction(-47893688, D)],
        b=[Fraction(98542250, D), Fraction(225612205, D), Fraction(232636720, D), Fraction(103773161, D)],
        d=[Fraction(-70279969, D), Fraction(-167188102, D), Fraction(-170678579, D), Fraction(-72841721, D)],
        e=[Fraction(17596653, D), Fraction(41908108, D), Fraction(42607654, D), Fraction(18078590, D)],
        beta=[Fraction(22701910, D), Fraction(29619260, D), Fraction(22721061, D)],
        gamma=Fraction(15609933, D),
    )


# ==============================================================================
# VERIFIERS (5/5 PILLARS EACH)
# ==============================================================================

def verify_zeroreg_h3(cert, R_int=6):
    t_all = time.time()
    K, S, eta, theta, c0 = cert["K"], cert["S"], cert["eta"], cert["theta"], cert["c0"]
    w, a, b, beta, gamma = cert["w"], cert["a"], cert["b"], cert["beta"], cert["gamma"]

    # Pillar 1: Exact SymPy QQ + Uniform Minkowski Window [kap_lo, kap_hi]
    w_qq = [sp.Rational(q.numerator, q.denominator) for q in w]
    assert sum(w_qq) == sp.Integer(1) and all(x > 0 for x in w_qq)
    assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in beta)
    assert sp.Rational(gamma.numerator, gamma.denominator) >= 0
    assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in b[1:-1])
    assert sp.Rational(theta.numerator, theta.denominator) > 0

    S_iv, eta_iv, th_iv, gam_iv = frac_to_iv(S), frac_to_iv(eta), frac_to_iv(theta), frac_to_iv(gamma)
    kap_lo = iv.exp((iv.mpf(2) / iv.mpf(3)) * (iv.mpf(1) - eta_iv) * S_iv)
    kap_hi = iv.exp((iv.mpf(2) / iv.mpf(3)) * (iv.mpf(1) + eta_iv) * S_iv)
    gap_b1 = (frac_to_iv(b[0]) - gam_iv * (iv.mpf(1) + th_iv) / (iv.mpf(4) * kap_lo)).a
    gap_bK = (frac_to_iv(b[-1]) - gam_iv * (iv.mpf(1) + iv.mpf(1) / th_iv) * kap_hi / iv.mpf(4)).a
    assert gap_b1 > 0 and gap_bK > 0

    # Pillar 2: Algebraic AM-GM Tail on max(z_k) >= R_int
    b_tilde = [b[k] for k in range(K)]
    for k in range(K - 1):
        b_tilde[k] += beta[k] / 2
        b_tilde[k + 1] += beta[k] / 2
    R_iv = iv.mpf(R_int)
    c0_iv = frac_to_iv(c0)
    m_list, fR_list = [], []
    for k in range(K):
        wk, bk, ak = frac_to_iv(w[k]), frac_to_iv(b_tilde[k]), frac_to_iv(a[k])
        assert (iv.mpf(3) * wk * R_iv**2 - iv.mpf(2) * bk * R_iv - ak).a > 0
        assert (iv.mpf(6) * wk * R_iv - iv.mpf(2) * bk).a > 0
        mk, _ = iv_g_min_h3(wk, bk, ak, iv.mpf(0))
        m_list.append(mk)
        fR_list.append(wk * R_iv**3 - bk * R_iv**2 - ak * R_iv)
    sum_m = sum(m_list)
    tail_margins = [(fR_list[k] + (sum_m - m_list[k]) - c0_iv).a for k in range(K)]
    assert all(m > 0 for m in tail_margins)
    min_tail = min(tail_margins)

    # Pillar 3: Exact Reduced 2D/3D Adaptive Interval Bisection on [0, R_int]^{K-2}
    w_iv = [frac_to_iv(q) for q in w]
    a_iv = [frac_to_iv(q) for q in a]
    b_iv = [frac_to_iv(q) for q in b]
    beta_iv = [frac_to_iv(q) for q in beta]
    TWO, THREE = iv.mpf(2), iv.mpf(3)

    t3 = time.time()
    certified = 0
    min_anchor = iv.mpf(1000)

    if K == 4:
        def eval_H4(z1, z3):
            g2, _ = iv_g_min_h3(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * z1 + beta_iv[1] * z3)
            g4, _ = iv_g_min_h3(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * z3 - gam_iv * z1)
            return (
                z1 * (w_iv[0] * z1 * z1 - b_iv[0] * z1 - a_iv[0])
                + z3 * (w_iv[2] * z3 * z3 - b_iv[2] * z3 - a_iv[2])
                + g2 + g4 - c0_iv
            )

        step = iv.mpf(R_int) / iv.mpf(6)
        stack = [
            ((iv.mpf(i) * step).a, (iv.mpf(i + 1) * step).b,
             (iv.mpf(j) * step).a, (iv.mpf(j + 1) * step).b)
            for i in range(6) for j in range(6)
        ]
        while stack:
            x1_lo, x1_hi, x3_lo, x3_hi = stack.pop()
            Z1, Z3 = iv.mpf([x1_lo, x1_hi]), iv.mpf([x3_lo, x3_hi])
            _, z2_e = iv_g_min_h3(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * Z1 + beta_iv[1] * Z3)
            _, z4_e = iv_g_min_h3(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * Z3 - gam_iv * Z1)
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
            assert Hp.b > 0
            if pen1 >= pen3:
                mid = ((x1_lo + x1_hi) / TWO).a
                stack.append((x1_lo, mid, x3_lo, x3_hi))
                stack.append((mid, x1_hi, x3_lo, x3_hi))
            else:
                mid = ((x3_lo + x3_hi) / TWO).a
                stack.append((x1_lo, x1_hi, x3_lo, mid))
                stack.append((x1_lo, x1_hi, mid, x3_hi))
    else:
        def eval_H5(z1, z3, z5):
            g2, _ = iv_g_min_h3(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * z1 + beta_iv[1] * z3)
            g4, _ = iv_g_min_h3(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * z3 + beta_iv[3] * z5)
            return (
                z1 * (w_iv[0] * z1 * z1 - b_iv[0] * z1 - a_iv[0])
                + z3 * (w_iv[2] * z3 * z3 - b_iv[2] * z3 - a_iv[2])
                + z5 * (w_iv[4] * z5 * z5 - b_iv[4] * z5 - a_iv[4])
                + gam_iv * z1 * z5 + g2 + g4 - c0_iv
            )

        step = iv.mpf(R_int) / iv.mpf(4)
        stack = [
            ((iv.mpf(i) * step).a, (iv.mpf(i + 1) * step).b,
             (iv.mpf(j) * step).a, (iv.mpf(j + 1) * step).b,
             (iv.mpf(k) * step).a, (iv.mpf(k + 1) * step).b)
            for i in range(4) for j in range(4) for k in range(4)
        ]
        while stack:
            x1_lo, x1_hi, x3_lo, x3_hi, x5_lo, x5_hi = stack.pop()
            Z1, Z3, Z5 = iv.mpf([x1_lo, x1_hi]), iv.mpf([x3_lo, x3_hi]), iv.mpf([x5_lo, x5_hi])
            _, z2_e = iv_g_min_h3(w_iv[1], b_iv[1], a_iv[1], beta_iv[0] * Z1 + beta_iv[1] * Z3)
            _, z4_e = iv_g_min_h3(w_iv[3], b_iv[3], a_iv[3], beta_iv[2] * Z3 + beta_iv[3] * Z5)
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
            assert Hp.b > 0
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

    # Pillars 4 & 5: Dual Value + Zero-Regularity Telescoping/Convexity & Self-Consistency
    step_iv = S_iv / iv.mpf(K - 1)
    G2_step = iv_pow_neg2h(iv_cosh(step_iv), 3)
    G2_tot = iv_pow_neg2h(iv_cosh(S_iv), 3)
    val_iv = c0_iv
    for k in range(K):
        val_iv += a_iv[k] + TWO * b_iv[k]
    for k in range(K - 1):
        val_iv += beta_iv[k] * (iv.mpf(1) + G2_step)
    val_iv -= gam_iv * (iv.mpf(1) + G2_tot)
    c3_iv = val_iv / iv.mpf(6)
    eps_iv = (val_iv - iv.mpf(4)) / iv.mpf(6)

    assert (eta_iv * eta_iv - eps_iv).a > 0
    M_X = (TWO / THREE) * S_iv * eta_iv
    phi2 = (iv.exp(M_X) - iv.mpf(1) - M_X) / (M_X * M_X)
    coeff_p = iv.mpf(1) - (iv.mpf(2) / iv.mpf(27)) * gam_iv * G2_tot * phi2 * (S_iv * S_iv)
    assert coeff_p.a > 0
    assert (iv.mpf(1) - iv.mpf(4) * eta_iv).a > 0

    print(f"=== ZERO-REG h=3, K={K} (S={S}, eta={eta}, theta={theta}, c0={c0}): ALL 5/5 PILLARS PASS ({time.time() - t_all:.2f}s) ===")
    print(f"  [P1] QQ sum(w)=1 + Uniform Minkowski PASS | b1_gap > +{gap_b1}, b{K}_gap > +{gap_bK}")
    print(f"  [P2] AM-GM tail max(z)>={R_int} PASS | min margin > +{min_tail}")
    print(f"  [P3] {K - 2}D reduced bisection on [0,{R_int}]^{K - 2} PASS | {certified} boxes ({time.time() - t3:.2f}s), min anchor > +{min_anchor}")
    print(f"  [P4] CERTIFIED ZERO-REG E[Z^3] >= {val_iv.a} (exc >= {(val_iv - 4).a})")
    print(f"       CERTIFIED ZERO-REG c_3    >= {c3_iv.a}")
    print(f"  [P5] Telescoping+Convexity PASS | coeff(bar{{psi^2}}) > +{coeff_p.a}, eta^2 - eps > +{(eta_iv**2 - eps_iv).a}\n")


def verify_zeroreg_h4_or_h5(cert, R_int, M_tab=160):
    t_all = time.time()
    h, K, S, eta, theta, c0 = cert["h"], cert["K"], cert["S"], cert["eta"], cert["theta"], cert["c0"]
    w, a, b, d, beta, gamma = cert["w"], cert["a"], cert["b"], cert["d"], cert["beta"], cert["gamma"]
    e = cert.get("e", None)

    # Pillar 1: Exact SymPy QQ + Disjoint-Kernel Cumulant Budgets + Uniform Minkowski
    w_qq = [sp.Rational(q.numerator, q.denominator) for q in w]
    assert sum(w_qq) == sp.Integer(1) and all(x > 0 for x in w_qq)
    assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in beta)
    assert sp.Rational(gamma.numerator, gamma.denominator) >= 0
    assert sp.Rational(theta.numerator, theta.denominator) > 0

    if h == 4:
        assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in d)
        D2_budget = [9 * d[k] + b[k] for k in range(K)]
        fact_h, lag_base = 24, 20
    else:
        assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in e)
        assert all(sp.Rational((16 * e[k] + d[k]).numerator, (16 * e[k] + d[k]).denominator) >= 0 for k in range(K))
        D2_budget = [72 * e[k] + 9 * d[k] + b[k] for k in range(K)]
        fact_h, lag_base = 120, 108

    assert all(sp.Rational(q.numerator, q.denominator) >= 0 for q in D2_budget[1:-1])
    S_iv, eta_iv, th_iv, gam_iv = frac_to_iv(S), frac_to_iv(eta), frac_to_iv(theta), frac_to_iv(gamma)
    kap_lo = iv.exp((iv.mpf(2) / iv.mpf(h)) * (iv.mpf(1) - eta_iv) * S_iv)
    kap_hi = iv.exp((iv.mpf(2) / iv.mpf(h)) * (iv.mpf(1) + eta_iv) * S_iv)
    gap_1 = (frac_to_iv(D2_budget[0]) - gam_iv * (iv.mpf(1) + th_iv) / (iv.mpf(4) * kap_lo)).a
    gap_4 = (frac_to_iv(D2_budget[-1]) - gam_iv * (iv.mpf(1) + iv.mpf(1) / th_iv) * kap_hi / iv.mpf(4)).a
    assert gap_1 > 0 and gap_4 > 0

    # Pillar 2: Algebraic AM-GM Tail on max(z_k) >= R_int
    b_tilde = [b[k] for k in range(K)]
    for k in range(K - 1):
        b_tilde[k] += beta[k] / 2
        b_tilde[k + 1] += beta[k] / 2

    R_iv, c0_iv = iv.mpf(R_int), frac_to_iv(c0)
    m_list, fR_list = [], []
    for k in range(K):
        if h == 4:
            cs = [iv.mpf(0), -frac_to_iv(a[k]), -frac_to_iv(b_tilde[k]), -frac_to_iv(d[k]), frac_to_iv(w[k])]
            assert (4 * cs[4] * R_iv**3 + 3 * cs[3] * R_iv**2 + 2 * cs[2] * R_iv + cs[1]).a > 0
            assert (12 * cs[4] * R_iv**2 + 6 * cs[3] * R_iv + 2 * cs[2]).a > 0
            assert (24 * cs[4] * R_iv + 6 * cs[3]).a > 0
        else:
            cs = [
                iv.mpf(0), -frac_to_iv(a[k]), -frac_to_iv(b_tilde[k]),
                -frac_to_iv(d[k]), -frac_to_iv(e[k]), frac_to_iv(w[k]),
            ]
            assert (5 * cs[5] * R_iv**4 + 4 * cs[4] * R_iv**3 + 3 * cs[3] * R_iv**2 + 2 * cs[2] * R_iv + cs[1]).a > 0
            assert (20 * cs[5] * R_iv**3 + 12 * cs[4] * R_iv**2 + 6 * cs[3] * R_iv + 2 * cs[2]).a > 0
            assert (60 * cs[5] * R_iv**2 + 24 * cs[4] * R_iv + 6 * cs[3]).a > 0
            assert (120 * cs[5] * R_iv + 24 * cs[4]).a > 0
        glo, _, _, _ = iv_1d_poly_min_on_box(cs, R_int, tol_num=1, tol_den=1000)
        m_list.append(glo)
        fR_list.append(eval_poly_and_deriv_iv(cs, R_iv)[0])
    sum_m = sum(m_list)
    tail_margins = [(fR_list[k] + (sum_m - m_list[k]) - c0_iv).a for k in range(K)]
    assert all(m > 0 for m in tail_margins)
    min_tail = min(tail_margins)

    # Pillar 3: Exact 2D Reduced Bisection via Concave Secant Tables
    t3 = time.time()

    def make_base_cs(k):
        if h == 4:
            return [iv.mpf(0), -frac_to_iv(a[k]), -frac_to_iv(b[k]), -frac_to_iv(d[k]), frac_to_iv(w[k])]
        return [
            iv.mpf(0), -frac_to_iv(a[k]), -frac_to_iv(b[k]),
            -frac_to_iv(d[k]), -frac_to_iv(e[k]), frac_to_iv(w[k]),
        ]

    cs_all = [make_base_cs(k) for k in range(4)]
    beta_iv = [frac_to_iv(q) for q in beta]
    pad = Fraction(1, 100)
    tab2 = build_concave_table(cs_all[1], -pad, (beta[0] + beta[1]) * R_int + pad, M_tab, R_int, tol_den=10000)
    tab4 = build_concave_table(cs_all[3], -gamma * R_int - pad, beta[2] * R_int + pad, M_tab, R_int, tol_den=10000)
    t_tab = time.time() - t3

    TWO = iv.mpf(2)

    def eval_H4_lb(z1, z3):
        f1, _ = eval_poly_and_deriv_iv(cs_all[0], z1)
        f3, _ = eval_poly_and_deriv_iv(cs_all[2], z3)
        g2 = lookup_g_secant(tab2, beta_iv[0] * z1 + beta_iv[1] * z3)
        g4 = lookup_g_secant(tab4, beta_iv[2] * z3 - gam_iv * z1)
        return f1 + f3 + g2 + g4 - c0_iv

    step = iv.mpf(R_int) / iv.mpf(8)
    stack = [
        ((iv.mpf(i) * step).a, (iv.mpf(i + 1) * step).b,
         (iv.mpf(j) * step).a, (iv.mpf(j + 1) * step).b)
        for i in range(8) for j in range(8)
    ]
    certified = 0
    min_anchor = iv.mpf(1000)
    while stack:
        x1_lo, x1_hi, x3_lo, x3_hi = stack.pop()
        Z1, Z3 = iv.mpf([x1_lo, x1_hi]), iv.mpf([x3_lo, x3_hi])
        z2_e = lookup_z_enc(tab2, beta_iv[0] * Z1 + beta_iv[1] * Z3)
        z4_e = lookup_z_enc(tab4, beta_iv[2] * Z3 - gam_iv * Z1)
        _, df1 = eval_poly_and_deriv_iv(cs_all[0], Z1)
        _, df3 = eval_poly_and_deriv_iv(cs_all[2], Z3)
        d1 = df1 - beta_iv[0] * z2_e + gam_iv * z4_e
        d3 = df3 - beta_iv[1] * z2_e - beta_iv[2] * z4_e
        p1, pen1 = anchor_and_pen(x1_lo, x1_hi, d1)
        p3, pen3 = anchor_and_pen(x3_lo, x3_hi, d3)
        Hp = eval_H4_lb(p1, p3)
        if Hp.b < min_anchor:
            min_anchor = Hp.b
        if (Hp.a - pen1 - pen3).a > 0:
            certified += 1
            continue
        assert Hp.b > 0
        if pen1 >= pen3:
            mid = ((x1_lo + x1_hi) / TWO).a
            stack.append((x1_lo, mid, x3_lo, x3_hi))
            stack.append((mid, x1_hi, x3_lo, x3_hi))
        else:
            mid = ((x3_lo + x3_hi) / TWO).a
            stack.append((x1_lo, x1_hi, x3_lo, mid))
            stack.append((x1_lo, x1_hi, mid, x3_hi))

    # Pillars 4 & 5: Dual Value + Zero-Regularity Telescoping/Convexity & Self-Consistency
    step_iv = S_iv / iv.mpf(K - 1)
    G2_step = iv_pow_neg2h(iv_cosh(step_iv), h)
    G2_tot = iv_pow_neg2h(iv_cosh(S_iv), h)
    val_iv = c0_iv
    for k in range(K):
        val_iv += frac_to_iv(a[k]) + iv.mpf(2) * frac_to_iv(b[k]) + iv.mpf(6) * frac_to_iv(d[k])
        if h == 5:
            val_iv += iv.mpf(24) * frac_to_iv(e[k])
    for k in range(K - 1):
        val_iv += beta_iv[k] * (iv.mpf(1) + G2_step)
    val_iv -= gam_iv * (iv.mpf(1) + G2_tot)
    ch_iv = val_iv / iv.mpf(fact_h)
    eps_iv = (val_iv - iv.mpf(lag_base)) / iv.mpf(fact_h)

    assert (eta_iv * eta_iv - eps_iv).a > 0
    M_X = (iv.mpf(2) / iv.mpf(h)) * S_iv * eta_iv
    phi2 = (iv.exp(M_X) - iv.mpf(1) - M_X) / (M_X * M_X)
    coeff_p = iv.mpf(1) - (iv.mpf(4) / iv.mpf(fact_h * h * h)) * gam_iv * G2_tot * phi2 * (S_iv * S_iv)
    assert coeff_p.a > 0
    assert (iv.mpf(1) - iv.mpf(2 * (h - 1)) * eta_iv).a > 0

    print(f"=== ZERO-REG h={h}, K=4 (S={S}, eta={eta}, theta={theta}, c0={c0}): ALL 5/5 PILLARS PASS ({time.time() - t_all:.2f}s) ===")
    print(f"  [P1] QQ sum(w)=1 + Disjoint Cumulants + Uniform Minkowski PASS | gap1 > +{gap_1}, gap4 > +{gap_4}")
    print(f"  [P2] AM-GM tail max(z)>={R_int} PASS | min margin > +{min_tail}")
    print(f"  [P3] 2D Concave-Secant bisection on [0,{R_int}]^2 PASS | tab {t_tab:.2f}s + {certified} boxes ({time.time() - t3 - t_tab:.2f}s), min anchor > +{min_anchor}")
    print(f"  [P4] CERTIFIED ZERO-REG E[Z^{h}] >= {val_iv.a} (exc >= {(val_iv - lag_base).a})")
    print(f"       CERTIFIED ZERO-REG c_{h}    >= {ch_iv.a} (Laguerre = {lag_base}/{fact_h})")
    print(f"  [P5] Telescoping+Convexity PASS | coeff(bar{{psi^2}}) > +{coeff_p.a}, eta^2 - eps > +{(eta_iv**2 - eps_iv).a}\n")


if __name__ == "__main__":
    verify_zeroreg_h3(get_zeroreg_h3_K4(), R_int=6)
    verify_zeroreg_h3(get_zeroreg_h3_K5(), R_int=6)
    verify_zeroreg_h4_or_h5(get_zeroreg_h4_K4(), R_int=8, M_tab=160)
    verify_zeroreg_h4_or_h5(get_zeroreg_h5_K4(), R_int=9, M_tab=200)
