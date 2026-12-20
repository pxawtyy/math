#!/usr/bin/env python3
"""
verify_tiling_c1_uncond.py
Self-contained interval-arithmetic verifier (mpmath.iv at 30 dps + exact Fraction)
for the unconditional, regularity-free K = 7 closure of all c = 1 asymptotic tilings
(Theorem 4-Uncond: r_A(2m+1) = 2 for m >= m_0 => bar_D_Abel(E_even) >= 55861199/12288000000 > 1/220).

Zero float64 arithmetic is used in any bound or assertion.
"""

import sys
import time
from math import comb
from fractions import Fraction
import mpmath as mp


def main() -> int:
    t_start = time.time()
    mp.mp.dps = 30
    iv = mp.iv

    def iv_cosh(z):
        return (iv.exp(z) + iv.exp(-z)) / 2

    print("=== Verification of Unconditional K=7 Closure for All c=1 Asymptotic Tilings ===")
    print("Precision: mpmath.iv at 30 decimal digits + exact fractions.Fraction (zero float64)\n")

    # ------------------------------------------------------------------
    # PILLAR 1: Exact rational constants, W0(s) > 0.995, and closed-form H_diag(w)
    # ------------------------------------------------------------------
    c2_frac = Fraction(17401, 16000)
    mu_star_frac = (8 - c2_frac) / 2
    V_min_frac = 12 - (8 - c2_frac) ** 2 / 4
    p0_thresh_frac = V_min_frac / 12
    assert V_min_frac == Fraction(55861199, 1024000000)
    assert p0_thresh_frac == Fraction(55861199, 12288000000)
    assert p0_thresh_frac > Fraction(1, 220)

    # Beta moments int_0^1 s^k / (pi sqrt(s(1-s))) ds = binom(2k, k) / 4^k
    beta_moments = [Fraction(1, 1), Fraction(1, 2), Fraction(3, 8), Fraction(5, 16)]
    w0_coeffs_frac = [Fraction(1, 1), Fraction(-3, 25), Fraction(383, 500), Fraction(-447, 1000)]
    c2_check = sum(w0_coeffs_frac[k] * beta_moments[k] for k in range(4))
    assert c2_check == c2_frac

    # Pointwise lower bound W0(s) > 995/1000 on [0, 1] via mpmath.iv bisection
    w0_iv_coeffs = [iv.mpf(c.numerator) / c.denominator for c in w0_coeffs_frac]

    def check_W0_iv(a, b, depth=0):
        s = iv.mpf([a, b])
        val = w0_iv_coeffs[0] + s * (w0_iv_coeffs[1] + s * (w0_iv_coeffs[2] + s * w0_iv_coeffs[3]))
        if mp.mpf(val.a.mid) > mp.mpf(995) / 1000:
            return 1
        if depth > 20:
            raise RuntimeError(f"W0 check failed on [{a}, {b}]")
        m = (a + b) / 2
        return check_W0_iv(a, m, depth + 1) + check_W0_iv(m, b, depth + 1)

    w0_cells = check_W0_iv(mp.mpf(0), mp.mpf(1))

    # Closed-form polynomial H_ratio(w) = H_diag(w) / (pi / cosh(pi*w))
    def poly_mul_frac(p, q):
        res = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    def I_m_poly_frac(m):
        fact = 1
        for k_f in range(1, 2 * m + 1):
            fact *= k_f
        res = [Fraction(4 ** m, fact)]
        for j in range(m):
            res = poly_mul_frac(res, [Fraction((2 * j + 1) ** 2, 4), Fraction(0), Fraction(1)])
        return res

    H_poly_frac = [Fraction(0)] * 7
    for k in range(4):
        Bk = [Fraction(0)] * (2 * k + 1)
        for m in range(k + 1):
            Im = I_m_poly_frac(m)
            sgn = (-1) ** m * comb(k, m)
            for idx, coeff in enumerate(Im):
                Bk[idx] += sgn * coeff
        for idx, coeff in enumerate(Bk):
            H_poly_frac[idx] += w0_coeffs_frac[k] * coeff

    expected_H = [
        Fraction(17401, 16000), Fraction(0),
        Fraction(-9143, 20000), Fraction(0),
        Fraction(-107, 3000), Fraction(0),
        Fraction(149, 3750),
    ]
    assert H_poly_frac == expected_H

    # Cross-check exact rational polynomial against numerical integral at w = 0, 1/2, 13/10
    def W0_mp(s):
        return 1 - mp.mpf(3) / 25 * s + mp.mpf(383) / 500 * s ** 2 - mp.mpf(447) / 1000 * s ** 3

    for w_num, w_den in [(0, 1), (1, 2), (13, 10)]:
        w_val = mp.mpf(w_num) / w_den
        poly_val = sum((mp.mpf(c.numerator) / c.denominator) * (w_val ** i) for i, c in enumerate(H_poly_frac))
        quad_val = mp.quad(
            lambda d: W0_mp(mp.tanh(d / 2) ** 2) / (2 * mp.cosh(d / 2)) * mp.cos(w_val * d),
            [-60, 0, 60]
        ) / (mp.pi / mp.cosh(mp.pi * w_val))
        assert abs(poly_val - quad_val) < mp.mpf('1e-11')

    H_iv_coeffs = [iv.mpf(c.numerator) / c.denominator for c in H_poly_frac]

    def check_H_pos_iv(a, b, depth=0):
        w = iv.mpf([a, b])
        val = H_iv_coeffs[0] + H_iv_coeffs[2] * w ** 2 + H_iv_coeffs[4] * w ** 4 + H_iv_coeffs[6] * w ** 6
        if mp.mpf(val.a.mid) > mp.mpf(3307) / 10000:
            return 1
        if depth > 22:
            raise RuntimeError(f"H_pos failed on [{a}, {b}]")
        m = (a + b) / 2
        return check_H_pos_iv(a, m, depth + 1) + check_H_pos_iv(m, b, depth + 1)

    h_cells = check_H_pos_iv(mp.mpf(0), mp.mpf(3))
    assert sum(c * (3 ** i) for i, c in enumerate(H_poly_frac)) > Fraction(23, 1)
    assert Fraction(149, 625) * 81 - Fraction(107, 750) * 9 - Fraction(9143, 10000) > 0

    print(f"[PILLAR 1 PASS] V_min = {V_min_frac}, p0_even >= {p0_thresh_frac} (> 1/220)")
    print(f"                W0(s) > 0.995 ({w0_cells} iv cells); H_ratio(w) > 0.3307 on R ({h_cells} iv cells)")

    # ------------------------------------------------------------------
    # PILLAR 2: Gaussian Envelope D_ratio(w) <= (487/500)*(1 - exp(-0.72 * w^2))
    # ------------------------------------------------------------------
    lam_frac = Fraction(487, 500)
    lam_iv = iv.mpf(487) / 500
    sig_frac = Fraction(6, 5)
    u_coef = Fraction(18, 25)  # 0.72 = sig^2 / 2
    A2 = lam_frac * u_coef - Fraction(9143, 20000)
    A4 = lam_frac * (u_coef ** 2) / 2 + Fraction(107, 3000)
    A6 = Fraction(149, 3750)
    assert A2 > 0 and A4 > 0 and A6 > 0
    assert A2 - A4 * Fraction(81, 100) > 0

    def check_D_iv(a, b, depth=0):
        w = iv.mpf([a, b])
        lhs = (iv.mpf(9143) / 20000) * w ** 2 + (iv.mpf(107) / 3000) * w ** 4 - (iv.mpf(149) / 3750) * w ** 6
        rhs = lam_iv * (1 - iv.exp(-iv.mpf(18) / 25 * w ** 2))
        if mp.mpf((rhs - lhs).a.mid) > 0:
            return 1
        if depth > 25:
            raise RuntimeError(f"D_iv failed on [{a}, {b}]")
        m = (a + b) / 2
        return check_D_iv(a, m, depth + 1) + check_D_iv(m, b, depth + 1)

    d_cells = check_D_iv(mp.mpf(9) / 10, mp.mpf(2))
    D_at_2 = Fraction(9143, 20000) * 4 + Fraction(107, 3000) * 16 - Fraction(149, 3750) * 64
    assert D_at_2 < 0
    assert (Fraction(149, 625) * 4 - Fraction(107, 750)) * 4 - Fraction(9143, 10000) > 0

    print(f"[PILLAR 2 PASS] D_ratio(w) <= 487/500 * (1 - exp(-0.72*w^2)) for all w in R")
    print(f"                ([0, 0.9] algebraic, [0.9, 2.0] {d_cells} iv cells, [2, inf) monotone < 0)")

    # ------------------------------------------------------------------
    # PILLAR 3: Positivity of F_lam(x, y) >= V_min on same-sign & |min| <= 0.23
    # ------------------------------------------------------------------
    c2_iv = iv.mpf(c2_frac.numerator) / c2_frac.denominator
    mu_star_iv = iv.mpf(mu_star_frac.numerator) / mu_star_frac.denominator
    c0_mp = mp.mpf(23) / 100
    gmax_up = mp.mpf(882) / 1000
    assert mp.log(mp.sqrt(2) + 1) < gmax_up

    def V_excess_iv(g):
        return (2 * iv_cosh(2 * g) - mu_star_iv) ** 2

    def F_excess_iv(x, y):
        return (V_excess_iv(x) + V_excess_iv(y)) / 2 - lam_iv / 2 * (
            (iv.exp(y) - iv.exp(x)) ** 2 + (iv.exp(-y) - iv.exp(-x)) ** 2
        )

    def Vpp_iv(g):
        return 32 * iv_cosh(4 * g) - 8 * (8 - c2_iv) * iv_cosh(2 * g)

    g_star_mp = mp.mpf('0.5') * mp.acosh((8 - mp.mpf(c2_frac.numerator) / c2_frac.denominator) / 4)
    lo_box, hi_box = mp.mpf(52) / 100, mp.mpf(62) / 100
    assert lo_box < g_star_mp < hi_box

    sub_n = 8
    min_Hxx = mp.inf
    min_det = mp.inf
    for i in range(sub_n):
        for j in range(sub_n):
            bx = iv.mpf([lo_box + (hi_box - lo_box) * i / sub_n, lo_box + (hi_box - lo_box) * (i + 1) / sub_n])
            by = iv.mpf([lo_box + (hi_box - lo_box) * j / sub_n, lo_box + (hi_box - lo_box) * (j + 1) / sub_n])
            H_xx = iv.mpf('0.5') * Vpp_iv(bx) - lam_iv * (4 * iv_cosh(2 * bx) - 2 * iv_cosh(bx + by))
            H_yy = iv.mpf('0.5') * Vpp_iv(by) - lam_iv * (4 * iv_cosh(2 * by) - 2 * iv_cosh(bx + by))
            H_xy = 2 * lam_iv * iv_cosh(bx + by)
            det_H = H_xx * H_yy - H_xy ** 2
            H_xx_lo = mp.mpf(H_xx.a.mid)
            det_lo = mp.mpf(det_H.a.mid)
            assert H_xx_lo > 0 and det_lo > 0
            if H_xx_lo < min_Hxx:
                min_Hxx = H_xx_lo
            if det_lo < min_det:
                min_det = det_lo

    def check_box_iv(x0, x1, y0, y1, skip_box=False, depth=0):
        if skip_box and x0 >= lo_box and x1 <= hi_box and y0 >= lo_box and y1 <= hi_box:
            return 0
        X_i = iv.mpf([x0, x1])
        Y_i = iv.mpf([y0, y1])
        gap = F_excess_iv(X_i, Y_i)
        if mp.mpf(gap.a.mid) > 0:
            return 1
        if depth > 14:
            raise RuntimeError(f"Box failed [{x0},{x1}] x [{y0},{y1}]: gap={gap}")
        xm = (x0 + x1) / 2
        ym = (y0 + y1) / 2
        return (
            check_box_iv(x0, xm, y0, ym, skip_box, depth + 1)
            + check_box_iv(xm, x1, y0, ym, skip_box, depth + 1)
            + check_box_iv(x0, xm, ym, y1, skip_box, depth + 1)
            + check_box_iv(xm, x1, ym, y1, skip_box, depth + 1)
        )

    cells_same = check_box_iv(mp.mpf(0), gmax_up, mp.mpf(0), gmax_up, skip_box=True)
    cells_c0 = check_box_iv(-gmax_up, gmax_up, -c0_mp, c0_mp, skip_box=False)

    print(f"[PILLAR 3 PASS] F_lam >= V_min on same-sign (Hessian PD: H_xx>={mp.nstr(min_Hxx,5)}, det>={mp.nstr(min_det,6)}; +{cells_same} iv cells)")
    print(f"                and on min(|x|, |y|) <= 0.23 ({cells_c0} iv cells; symmetry covers swapped args & <= 0)")

    # ------------------------------------------------------------------
    # PILLAR 4: Rigorous Crossing Bonus vs. Straddling Loss Surplus (> 0)
    # ------------------------------------------------------------------
    n_bon = 200
    c0_iv = iv.mpf(23) / 100
    dt_bon_iv = c0_iv / n_bon
    bonus_iv = iv.mpf(0)
    for k in range(n_bon):
        T_i = iv.mpf([(k * dt_bon_iv).a, ((k + 1) * dt_bon_iv).b])
        val_iv = V_excess_iv(T_i)
        assert val_iv.a > 0
        bonus_iv += 4 * iv.mpf(val_iv.a) * dt_bon_iv

    n_box = 24
    lo_x, hi_x = -gmax_up, -c0_mp
    lo_y, hi_y = c0_mp, gmax_up
    dx = (hi_x - lo_x) / n_box
    dy = (hi_y - lo_y) / n_box
    boxes = []
    for i in range(n_box):
        x0, x1 = lo_x + i * dx, lo_x + (i + 1) * dx
        X_i = iv.mpf([x0, x1])
        for j in range(n_box):
            y0, y1 = lo_y + j * dy, lo_y + (j + 1) * dy
            Y_i = iv.mpf([y0, y1])
            d_min = y0 - x1
            ex_lo = mp.mpf(F_excess_iv(X_i, Y_i).a.mid)
            boxes.append((d_min, ex_lo))

    def L_iv_ub(d_max):
        worst_ex = mp.mpf(0)
        for d_min, ex_lo in boxes:
            if d_min <= d_max and ex_lo < worst_ex:
                worst_ex = ex_lo
        return max(mp.mpf(0), -worst_ex)

    sig_iv = iv.mpf(sig_frac.numerator) / sig_frac.denominator
    n_v = 200
    v_lo_iv, v_hi_iv = 4 * c0_iv, iv.mpf(8)
    dv_iv = (v_hi_iv - v_lo_iv) / n_v
    loss_iv = iv.mpf(0)
    for k in range(n_v):
        va = v_lo_iv + k * dv_iv
        vb = va + dv_iv
        if vb.b <= sig_iv.a:
            v_exp_ub = vb * iv.exp(-vb ** 2 / (2 * sig_iv ** 2))
        elif va.a >= sig_iv.b:
            v_exp_ub = va * iv.exp(-va ** 2 / (2 * sig_iv ** 2))
        else:
            v_exp_ub = sig_iv * iv.exp(-iv.mpf(1) / 2)
        Bv_v_ub = v_exp_ub / (iv.sqrt(2 * iv.pi) * sig_iv)
        loss_iv += 2 * Bv_v_ub * iv.mpf(L_iv_ub(mp.mpf((vb / 2).b))) * dv_iv

    tail_iv = iv.mpf(L_iv_ub(mp.mpf(10))) * 2 * sig_iv / iv.sqrt(2 * iv.pi) * iv.exp(-64 / (2 * sig_iv ** 2))
    total_loss_iv = loss_iv + tail_iv
    net_margin_iv = bonus_iv - total_loss_iv
    assert net_margin_iv.a > (iv.mpf(6) / 5).b

    print(f"[PILLAR 4 PASS] Crossing bonus (iv lower bound): {mp.nstr(bonus_iv.a, 12)}")
    print(f"                Straddling loss (iv upper bound): {mp.nstr(total_loss_iv.b, 12)}")
    print(f"                NET MARGIN per crossing:         +{mp.nstr(net_margin_iv.a, 12)} > 0")
    print(f"\nALL 4 PILLARS PASSED in {time.time() - t_start:.2f}s.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
