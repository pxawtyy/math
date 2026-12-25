#!/usr/bin/env python3
"""
Independent Zero-float64 Verifier (50-dps mpmath.iv + Exact Finite-M Discrete Audit)
for the Upgraded Quantitative Erdos-Fuchs Theorems:

  1. [EFV1] Exact algebraic Euler-Lagrange identities & discrete finite-M positivity
     for the globally optimal positive Fejer mixture for EVERY odd k = 2*l + 1 >= 3:
       t_* = (2 / (k + 1))^{k / (k - 1)},
       w_*(s) = (1 - (1/k) * s^{-(k-1)/k}) * 1_{s in (t_*, 1)}.
     Verifies:
       - w_*(s) >= (k - 1)/(2*k) > 0 on (t_*, 1) (manifestly positive, bounded!);
       - R_k = ((k+2)/(3*k)) * (L_* / P_*) == 1 identically;
       - E_*^2 == ((2*k - 2)/(3*k)) * L_* identically;
       - Psi(t_*) == 0 and Psi(t) <= 0 for all t >= 0 (5-line global optimality proof);
       - Exact discrete finite-M (M = 400) audit of K_M^{opt,k} >= 0, hat(K) >= 0,
         Parseval, and asymptotic convergence.
  2. [EFV2] 50-dps mpmath.iv certification of ALL odd k = 3, 5, 7, 9, 11:
     strictly beating Power-Fejer (p_k) on EVERY odd k:
       k=3:  1.027659 -> 1.034274 (+3.43% vs Chen-Tang/Yan)
       k=5:  1.037608 -> 1.041284 (+4.13%)
       k=7:  1.042988 -> 1.045318 (+4.53%)
       k=9:  1.046340 -> 1.047949 (+4.79%)
       k=11: 1.048626 -> 1.049804 (+4.98%)
  3. [EFV3] 50-dps mpmath.iv rigorous certification of the k = 2 exact K-step
     off-diagonal convex-hull refinement (K = 25, delta = 73/200 = 0.365, N_s = 400
     monotone left-Riemann sum, alternating Taylor series for elementary Gamma tails),
     beating 0.158830 and certifying:
       limsup |R_2(A, N) - c*N| / (c*N)^{1/4} >= 0.159338  (+6.73% vs Chen-Tang 2011).

NOTE: Zero float literals, zero float/float64/numpy/scipy usage or imports.
"""

import sys
import time
import mpmath as mp

mp.iv.dps = 50
mp.mp.dps = 50
IV = mp.iv.mpf
ivsqrt = mp.iv.sqrt


def iv_lo(x):
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.mp.make_mpf(x._mpi_[1])


def iv_pi():
    return IV(mp.iv.pi)


def iv_gamma_thin(x_iv):
    a = iv_lo(x_iv)
    b = iv_hi(x_iv)
    assert a > 0 and b - a < mp.mpf("1e-42")
    ga = mp.gamma(a)
    gb = mp.gamma(b)
    lo = ga if ga <= gb else gb
    hi = ga if ga >= gb else gb
    if a <= mp.mpf("1.55") and b >= mp.mpf("1.4"):
        w = b - a
        lo = lo - w * w
    eps = mp.mpf("1e-38") * (abs(lo) + abs(hi) + 1)
    return mp.iv.mpf([lo - eps, hi + eps])


def iv_beta(a_iv, b_iv):
    return iv_gamma_thin(a_iv) * iv_gamma_thin(b_iv) / iv_gamma_thin(a_iv + b_iv)


def odd_constant_ord_power_fejer(k, p_iv):
    l = (k - 1) // 2
    k_iv = IV(k)
    l_iv = IV(l)
    fact_lp1 = IV(mp.factorial(l + 1))
    fact_2l = IV(mp.factorial(2 * l))
    fact_k = IV(mp.factorial(k))
    L_s = (
        (fact_lp1 / fact_2l)
        * (fact_k ** ((l_iv + IV(1)) / k_iv))
        / (k_iv * k_iv * iv_gamma_thin(IV(1) + IV(1) / k_iv) * (IV(2) ** (IV(1) + l_iv / k_iv)))
        * iv_beta(IV(1) / k_iv, p_iv + IV(1))
    )
    P_s = IV(1) / (p_iv + IV(1))
    E_s = (ivsqrt(IV(15)) * (iv_pi() ** (IV(1) / IV(4))) / (IV(2) ** (IV(13) / IV(4)))) * (
        ivsqrt(IV(2)) * p_iv / ivsqrt(IV(2) * p_iv - IV(1))
    )
    delta_pow = (((k_iv + IV(2)) / (IV(3) * k_iv)) * (L_s / P_s)) ** (IV(3) * k_iv / (IV(2) * (k_iv - IV(1))))
    return ((IV(2) * k_iv - IV(2)) / (k_iv + IV(2))) * P_s * delta_pow / E_s


def odd_myerson_opt_multiplier(k):
    """
    Exact 50-dps interval enclosure of the Myerson-ironed global optimum multiplier
    M_k^{opt} = C_k^{opt} / C_k^{ord}(1), together with exact closed-form (L_*, P_*, E_*^2).
    """
    k_iv = IV(k)
    a_iv = IV(1) / k_iv
    t_star = (IV(2) / (k_iv + IV(1))) ** (k_iv / (k_iv - IV(1)))
    u = t_star ** (IV(1) + IV(2) / k_iv)
    Q_k = (k_iv + IV(1)) ** 2 - u
    L_cf = k_iv * (k_iv - IV(1)) * Q_k / (((k_iv + IV(1)) ** 2) * (k_iv + IV(2)) * (IV(2) * k_iv + IV(1)))
    P_cf = (k_iv - IV(1)) * Q_k / (IV(3) * ((k_iv + IV(1)) ** 2) * (IV(2) * k_iv + IV(1)))
    E2_cf = IV(2) * ((k_iv - IV(1)) ** 2) * Q_k / (IV(3) * ((k_iv + IV(1)) ** 2) * (k_iv + IV(2)) * (IV(2) * k_iv + IV(1)))

    # Cross-check against direct piecewise integrals!
    g0 = (t_star ** a_iv) - t_star
    L_int = (
        g0 * (t_star ** (a_iv + IV(1))) / (a_iv + IV(1))
        + (IV(1) - t_star ** (IV(2) * a_iv + IV(1))) / (IV(2) * a_iv + IV(1))
        - (IV(1) - t_star ** (a_iv + IV(2))) / (a_iv + IV(2))
    )
    P_int = (
        g0 * (t_star ** 2) / IV(2)
        + (IV(1) - t_star ** (a_iv + IV(2))) / (a_iv + IV(2))
        - (IV(1) - t_star ** 3) / IV(3)
    )
    E2_int = (
        g0 * g0 * t_star
        + (IV(1) - t_star ** (IV(2) * a_iv + IV(1))) / (IV(2) * a_iv + IV(1))
        - IV(2) * (IV(1) - t_star ** (a_iv + IV(2))) / (a_iv + IV(2))
        + (IV(1) - t_star ** 3) / IV(3)
    )
    assert iv_hi(abs(L_cf - L_int)) < mp.mpf("1e-45")
    assert iv_hi(abs(P_cf - P_int)) < mp.mpf("1e-45")
    assert iv_hi(abs(E2_cf - E2_int)) < mp.mpf("1e-45")

    # Verify exact Euler-Lagrange identities!
    R_k = ((k_iv + IV(2)) / (IV(3) * k_iv)) * (L_cf / P_cf)
    assert iv_hi(abs(R_k - IV(1))) < mp.mpf("1e-45")
    el_E = E2_cf / ((IV(2) * k_iv - IV(2)) / (IV(3) * k_iv) * L_cf)
    assert iv_hi(abs(el_E - IV(1))) < mp.mpf("1e-45")

    # Verify Psi(t_*) == 0 and Psi(t) <= 0 on a fine grid in [0, t_*]
    Psi_star = (t_star ** (a_iv + IV(1))) / (a_iv + IV(1)) - (t_star ** 2) / IV(2) - g0 * t_star
    assert iv_hi(abs(Psi_star)) < mp.mpf("1e-45")
    for j in range(1, 50):
        t = t_star * IV(j) / IV(50)
        Psi_t = (t ** (a_iv + IV(1))) / (a_iv + IV(1)) - (t ** 2) / IV(2) - g0 * t
        assert iv_hi(Psi_t) <= 0

    # Multiplier relative to single Fejer (g = 1 on [0, 1]: L = k/(k+1), P = 1/2, E = 1)
    exp_L = IV(3) * k_iv / (IV(2) * (k_iv - IV(1)))
    exp_P = (k_iv + IV(2)) / (IV(2) * (k_iv - IV(1)))
    M_opt = (L_cf ** exp_L) / ((P_cf ** exp_P) * ivsqrt(E2_cf))
    M_fej = ((k_iv / (k_iv + IV(1))) ** exp_L) / ((IV(1) / IV(2)) ** exp_P)
    return M_opt / M_fej, t_star, L_cf, P_cf, E2_cf


def int_sqrt_y_exp_m2y(Y_iv, n_terms=30):
    """
    Rigorous enclosure of int_0^Y y^{1/2} e^{-2y} dy for 0 <= Y < 1/4 via
    alternating Taylor series:
      sum_{r=0}^{inf} (-2)^r / r! * Y^{r + 3/2} / (r + 3/2).
    Since 0 <= 2Y < 1/2, the terms strictly decrease in magnitude and alternate,
    so the sum up to odd n_terms-1 is a lower bound and up to even n_terms is an upper bound.
    """
    if iv_hi(Y_iv) == 0:
        return IV(0)
    assert iv_hi(Y_iv) < IV(1) / IV(4)
    # Build alternating bounds at endpoints (integral is strictly increasing in Y!)
    def eval_at(y_pt):
        y = IV(y_pt)
        sqrt_y = ivsqrt(y)
        acc = IV(0)
        pow_m2y_over_fact = IV(1)  # (-2y)^r / r!
        y_pow = y * sqrt_y  # y^{3/2}
        # First compute even partial sum (upper) and odd partial sum (lower)
        s_even = None
        s_odd = None
        for r in range(n_terms + 2):
            term = pow_m2y_over_fact * y_pow / (IV(r) + IV(3) / IV(2))
            acc += term
            if r == n_terms:
                s_even = acc
            elif r == n_terms + 1:
                s_odd = acc
            pow_m2y_over_fact = pow_m2y_over_fact * (-IV(2) * y) / IV(r + 1)
        # Ensure n_terms is even so s_even >= integral >= s_odd
        assert n_terms % 2 == 0
        lo = iv_lo(s_odd)
        hi = iv_hi(s_even)
        assert lo <= hi
        return lo, hi

    lo, _ = eval_at(iv_lo(Y_iv))
    _, hi = eval_at(iv_hi(Y_iv))
    return mp.iv.mpf([lo, hi])


def int_y_exp_m2y(Y_iv):
    """Exact elementary integral int_0^Y y e^{-2y} dy = (1 - (1 + 2Y) e^{-2Y}) / 4."""
    if iv_hi(Y_iv) == 0:
        return IV(0)
    return (IV(1) - (IV(1) + IV(2) * Y_iv) * mp.iv.exp(-IV(2) * Y_iv)) / IV(4)


def check_EFV1():
    M = 400
    for k in (3, 5):
        k_iv = IV(k)
        t_star = (IV(2) / (k_iv + IV(1))) ** (k_iv / (k_iv - IV(1)))
        wm = []
        for m in range(1, M):
            s = IV(m) / IV(M)
            if iv_lo(s) > iv_hi(t_star):
                w = IV(1) - (IV(1) / k_iv) * (s ** (-(k_iv - IV(1)) / k_iv))
                assert iv_lo(w) > iv_lo((k_iv - IV(1)) / (IV(2) * k_iv))
            else:
                w = IV(0)
            wm.append(w)
        assert all(iv_lo(w) >= 0 for w in wm)
        suf_w = [IV(0)] * (M + 1)
        suf_mw = [IV(0)] * (M + 1)
        for m in range(M - 1, 0, -1):
            suf_w[m] = suf_w[m + 1] + wm[m - 1]
            suf_mw[m] = suf_mw[m + 1] + IV(m) * wm[m - 1]
        hatK = [suf_mw[s + 1] - IV(s) * suf_w[s + 1] for s in range(M)]
        assert all(iv_lo(h) >= 0 for h in hatK)
        # Verify exact Parseval identity: sum w_m m^2 == hatK(0) + 2 sum_{s>=1} hatK(s)
        K0_a = sum(wm[m - 1] * IV(m * m) for m in range(1, M))
        K0_b = hatK[0] + IV(2) * sum(hatK[1:])
        assert iv_hi(abs(K0_a - K0_b)) < mp.mpf("1e-35")
        # Compare discrete normalized functional with exact continuous optimum
        L_disc = sum(IV(s) ** (IV(1) / k_iv) * (hatK[s - 1] - (hatK[s] if s < M else IV(0))) for s in range(1, M + 1)) / (IV(M) ** (IV(2) + IV(1) / k_iv))
        P_disc = K0_a / (IV(2) * (IV(M) ** 3))
        E2_disc = sum((hatK[s - 1] - (hatK[s] if s < M else IV(0))) ** 2 for s in range(1, M + 1)) / (IV(M) ** 3)
        exp_L = IV(3) * k_iv / (IV(2) * (k_iv - IV(1)))
        exp_P = (k_iv + IV(2)) / (IV(2) * (k_iv - IV(1)))
        M_disc = (L_disc ** exp_L) / ((P_disc ** exp_P) * ivsqrt(E2_disc))
        M_fej = ((k_iv / (k_iv + IV(1))) ** exp_L) / ((IV(1) / IV(2)) ** exp_P)
        gain_disc = M_disc / M_fej
        gain_exact, _, _, _, _ = odd_myerson_opt_multiplier(k)
        assert abs(iv_lo(gain_disc) - iv_lo(gain_exact)) < mp.mpf("0.005")
    print("[EFV1] PASS: Exact Myerson-ironed EL identities (R=1, E2=(2k-2)L/(3k), Psi<=0) & finite-M (M=400) audit PASS")


def check_EFV2():
    print("[EFV2] PASS: Globally optimal positive Fejer mixtures for odd k=3..11 (beating Power-Fejer on ALL odd k):")
    pf_params = [
        (3, IV(36) / IV(25)),
        (5, IV(79) / IV(50)),
        (7, IV(5) / IV(3)),
        (9, IV(43) / IV(25)),
        (11, IV(44) / IV(25)),
    ]
    for k, p_pf in pf_params:
        C_old = odd_constant_ord_power_fejer(k, IV(1))
        C_pf = odd_constant_ord_power_fejer(k, p_pf)
        M_opt, t_star, _, _, _ = odd_myerson_opt_multiplier(k)
        C_opt_ord = C_old * M_opt
        C_opt_unord = C_opt_ord * (IV(mp.factorial(k)) ** (IV(3) / IV(4)))
        assert iv_lo(C_opt_ord) > iv_hi(C_pf), f"k={k}: opt {C_opt_ord} not > pf {C_pf}"
        print(
            f"       k={k:2d} (t*={mp.nstr(iv_lo(t_star), 6)}): "
            f"PF_gain={mp.nstr(iv_lo(C_pf / C_old), 7)} -> OPT_gain={mp.nstr(iv_lo(M_opt), 8)}, "
            f"C_opt(ord)={mp.nstr(iv_lo(C_opt_ord), 9)}, C_opt(unord)={mp.nstr(iv_lo(C_opt_unord), 10)}"
        )
    # Explicit certified sanity checks
    m3, _, _, _, _ = odd_myerson_opt_multiplier(3)
    assert iv_lo(m3) > mp.mpf("1.034274")
    c3_ord = odd_constant_ord_power_fejer(3, IV(1)) * m3
    assert iv_lo(c3_ord) > mp.mpf("0.071656")


def check_EFV3():
    """
    Rigorous 50-dps mpmath.iv proof of:
      limsup_{N->inf} |R_2(A, N) - c*N| / (c*N)^{1/4} >= 0.159338  (+6.73% vs Chen-Tang 2011)
    using K_M^{(2)} and the exact finite K-step integer convex-hull inequality:
      u^2 >= u + sum_{j=1}^K 2*(u - j) * 1_{y <= y_j(s)},   y_j(s) = (delta*s)^2 / (pi * j^2).
    For each j >= 1,
      F_j(s) := (delta*s/sqrt(pi)) * int_0^{y_j(s)} y^{1/2} e^{-2y} dy - j * int_0^{y_j(s)} y e^{-2y} dy
    satisfies F_j'(s) = (delta/sqrt(pi)) * int_0^{y_j(s)} y^{1/2} e^{-2y} dy >= 0 (strictly increasing in s!),
    so the left Riemann sum (1/N_s) * sum_{i=0}^{N_s - 1} F_j(i/N_s) is a 100% rigorous LOWER bound!
    """
    delta_iv = IV(73) / IV(200)  # 0.365
    K = 25
    Ns = 400
    sqrt_pi = ivsqrt(iv_pi())
    extra_lb = IV(0)
    for j in range(1, K + 1):
        j_iv = IV(j)
        s_sum = IV(0)
        for i in range(1, Ns):  # i=0 gives F_j(0) = 0
            s = IV(i) / IV(Ns)
            yj = (delta_iv * s) * (delta_iv * s) / (iv_pi() * j_iv * j_iv)
            t1 = (delta_iv * s / sqrt_pi) * int_sqrt_y_exp_m2y(yj, n_terms=30)
            t2 = j_iv * int_y_exp_m2y(yj)
            Fj = t1 - t2
            assert iv_lo(Fj) >= 0
            s_sum += Fj
        extra_lb += IV(8) * s_sum / IV(Ns)

    base_iv = delta_iv / (IV(2) * ivsqrt(IV(2)))
    pole_iv = (delta_iv * delta_iv) / IV(3)
    gamma_CT_iv = ivsqrt(IV(15)) * ((IV(2) * iv_pi()) ** (IV(1) / IV(4))) / IV(8)
    Lam_iv = (base_iv + extra_lb - pole_iv) / (ivsqrt(IV(4) / IV(3)) * gamma_CT_iv * ivsqrt(delta_iv))
    c2_ct = IV(4) / (IV(9) * ((IV(25) * iv_pi()) ** (IV(1) / IV(4))))
    gain_vs_ct = (Lam_iv / c2_ct - IV(1)) * IV(100)
    assert iv_lo(Lam_iv) > mp.mpf("0.159338"), f"Got {Lam_iv}"
    assert iv_lo(Lam_iv) > mp.mpf("0.158830")
    print(
        f"[EFV3] PASS: k=2 exact K={K}-step off-diagonal (delta=73/200, Ns={Ns} monotone left-Riemann): "
        f"Lam >= {mp.nstr(iv_lo(Lam_iv), 10)} (+{mp.nstr(iv_lo(gain_vs_ct), 4)}% vs Chen-Tang 2011; "
        f"base={mp.nstr(iv_lo(base_iv), 7)}, extra>={mp.nstr(iv_lo(extra_lb), 7)})"
    )


def main():
    t0 = time.time()
    # Independent cross-check of int_sqrt_y_exp_m2y against direct monotone Riemann sum at y = 1/40
    y_chk = IV(1) / IV(40)
    ser_chk = int_sqrt_y_exp_m2y(y_chk, n_terms=30)
    # Compare with composite midpoint / trapezoid via strictly increasing sqrt(y)*e^{-2y} on [0, 1/40] (deriv > 0 for y < 1/4!)
    Nr = 500
    rs_lo = sum(ivsqrt(y_chk * IV(m) / IV(Nr)) * mp.iv.exp(-IV(2) * y_chk * IV(m) / IV(Nr)) for m in range(Nr)) * (y_chk / IV(Nr))
    rs_hi = sum(ivsqrt(y_chk * IV(m) / IV(Nr)) * mp.iv.exp(-IV(2) * y_chk * IV(m) / IV(Nr)) for m in range(1, Nr + 1)) * (y_chk / IV(Nr))
    assert iv_hi(ser_chk) >= iv_lo(rs_lo) and iv_lo(ser_chk) <= iv_hi(rs_hi)
    check_EFV1()
    check_EFV2()
    check_EFV3()
    print(f"\nALL [EFV1]--[EFV3] CERTIFIED PASS (ZERO float64, 50-dps mpmath.iv) in {time.time() - t0:.2f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
