#!/usr/bin/env python3
"""
Unified zero-float64 verifier for:
  - R_m <= 82 for EVERY integer m >= 1 ([U1]--[U6] from verify_upper_bound_82.py)
  - Explicit asymptotic threshold m_0 = 12 * 10^282 for R_m <= 80 ([U8] at 50 dps mpmath.iv)
(Michael Kuwahara, December 2026).
"""
import os
os.environ.setdefault("SYMPY_GROUND_TYPES", "python")

import time
import sympy as sp
import mpmath as mp

from verify_upper_bound_82 import (
    check_U1_symbolic,
    check_U2_to_U5,
    check_U6_no_float64,
)


def check_U8_explicit_m0_iv():
    print("=== [U8] 50-Digit mpmath.iv Explicit Threshold Certification for R_m <= 80 (Vaughan + van der Corput k=2,3) ===")
    mp.iv.dps = 50
    iv = mp.iv

    # [U8.1] Symbolic audit of trigonometric minorant and band c = 1059/1000
    u_s, s_s = sp.symbols("u s", positive=True)
    assert sp.expand(2 * u_s - (2 * u_s**2 - 1) - (1 + 2 * u_s * (1 - u_s))) == 0
    p_hi_s = sp.Rational(5303, 5000) * s_s / sp.sqrt(12)
    band_margin = sp.simplify(s_s**2 - (sp.Rational(32, 3) * p_hi_s**2 + sp.Rational(8, 3) * p_hi_s + 1))
    assert sp.N(band_margin.subs(s_s, 10000)) > 0
    assert sp.Rational(1, 1) - sp.Rational(32, 3) * sp.Rational(5303, 5000)**2 / 12 > 0
    print("  [U8.1] Symbolic minorant 2*cos(2pi f)-cos(4pi f) = 1+2u(1-u) >= 1 & band c=5303/5000 (m >= 10^8) PASS")

    # [U8.2] 50-digit mpmath.iv certification of err/main < 1 for ALL X >= X_0 = 10^141 (m >= 12 * 10^282)
    log10_X = 141
    c = iv.mpf(5303) / iv.mpf(5000)
    theta = iv.mpf(11) / iv.mpf(50)
    rho = iv.mpf(1001) / iv.mpf(1000)
    gH = iv.mpf(16384)
    delta_c = c - 1
    C_vdc = 4 * iv.sqrt(2 / iv.pi)
    gamma_e = iv.euler

    X0 = iv.mpf(10) ** log10_X
    lnX0 = iv.log(X0)
    ln_c = iv.log(c)
    ln_cX0 = lnX0 + ln_c
    U0 = X0 ** theta
    assert U0.a > 3600000 and ((rho - 1) * U0).a > 100

    delta_eff = delta_c + iv.sqrt(c / X0)
    main_lb = delta_c - iv.mpf("0.2") * (c + 1) / (lnX0 * lnX0)
    pp_ub = iv.mpf("1.4262") * iv.sqrt(c) * (X0 ** (-iv.mpf("0.5")))

    def bound_alpha_iv(kappa_int):
        kap = iv.mpf(kappa_int)
        delta_t1 = delta_c + (X0 ** (2 * theta - 1))
        A_k = 2 * kap * delta_t1
        B_k = C_vdc * (c ** iv.mpf("1.5")) / iv.sqrt(2 * kap)

        # Strict monotonicity checks for ALL X >= X0
        assert (ln_cX0 * (iv.mpf("0.5") - 2 * theta) - 1).a > 0
        assert (ln_cX0 * (1 - 4 * theta) - 1).a > 0
        assert ((ln_cX0 + 3) * (iv.mpf(1) / 24) - iv.mpf("1.5")).a > 0

        def t1_ub(th_e, w_log):
            return w_log * (
                A_k * B_k * (X0 ** (th_e - iv.mpf("0.5")))
                + iv.mpf("1.5") * A_k * (X0 ** (2 * th_e - 1)) * (1 + X0 ** (-th_e))
                + 2 * B_k * (th_e * lnX0 + 1) * (X0 ** (-iv.mpf("0.5")))
                + 6 * (X0 ** (th_e - 1))
            )

        S12_ub = t1_ub(theta, ln_cX0) + t1_ub(2 * theta, 2 * theta * lnX0)

        c_l3 = 6 * kap / ((rho**2) * (c**4))
        R3 = (c**4) * (rho**6)
        l3_hi_max = c_l3 * (rho - 1) * (c ** iv.mpf("1.5")) * (X0 ** (-iv.mpf("0.5")))
        eps_H = (l3_hi_max ** (iv.mpf(1) / 3)) / gH
        H_fac = gH * (1 + eps_H)
        assert (gH * (l3_hi_max ** (-iv.mpf(1) / 3))).a > 2

        c_pref = delta_eff * ((c_l3 * (rho - 1)) ** (iv.mpf(1) / 3)) / gH
        P_fac = c_pref + (X0 ** (-iv.mpf(1) / 3))
        K_AB = P_fac * delta_eff * (1 + (iv.mpf(8) / 15) * R3 * C_vdc * (H_fac ** iv.mpf("1.5")))
        K_C_abs = (
            P_fac * delta_eff * R3 * (H_fac**2)
            * ((c_l3 * (rho - 1)) ** (iv.mpf(1) / 3)) * iv.sqrt(c) * (X0 ** (-iv.mpf(1) / 6))
        )
        K_E_abs = 6 * H_fac * (
            (delta_eff / gH) * (X0 ** (-iv.mpf(1) / 3))
            + (c_l3 ** (-iv.mpf(1) / 3)) * (c ** (iv.mpf(1) / 6)) * (X0 ** (-iv.mpf(1) / 2))
        )
        K_main = K_AB + K_C_abs + K_E_abs
        tD_ratio = (gH / delta_eff) * (c_l3 ** (-iv.mpf(1) / 3)) * (c ** (iv.mpf(1) / 6)) * (X0 ** (-iv.mpf(1) / 6))
        K_D = (iv.mpf(16) / 3) * C_vdc * iv.sqrt(H_fac) * (delta_eff / gH) * (c_l3 ** (-iv.mpf(1) / 3)) * (1 + tD_ratio)
        C_k3_1 = iv.sqrt(K_main)
        C_k3_2 = iv.sqrt(K_D)

        lnL_max = (1 - theta) * lnX0 + ln_c
        lnL_min = iv.mpf("0.5") * lnX0 - iv.mpf("0.5") * ln_c - iv.log(rho)
        lnM_max = iv.mpf("0.5") * ln_cX0
        lnM_min = theta * lnX0

        S3_ub = iv.mpf(0)
        for half in (1, 2):
            if half == 1:
                psi_L = (c * rho - 1) + iv.mpf("0.2") * (c * rho + 1) / (lnL_min * lnL_min)
                c_sb2 = (psi_L / rho) * lnL_max
                c_sa1 = (rho - 1) * (lnM_max + 2 * gamma_e) + 5 * iv.sqrt(rho) / iv.sqrt(U0)
                c_sa2 = rho * ((lnM_max + 3) ** 3) / 6
            else:
                c_sb2 = c * ((lnL_max + 3) ** 3) / 6
                psi_M = (rho - 1) + iv.mpf("0.2") * (rho + 1) / (lnM_min * lnM_min)
                c_sa1 = psi_M
                c_sa2 = psi_M * lnM_max

            c_diag = iv.sqrt(c_sb2 * c_sa2 * delta_eff)
            diag_sum = c_diag * (U0 ** (-iv.mpf("0.5"))) / (1 - rho ** (-iv.mpf("0.5")))
            off1_sum = (
                iv.sqrt(c_sb2 * C_k3_1) * c_sa1 * (c ** (iv.mpf(1) / 8))
                * (X0 ** (-iv.mpf(1) / 24)) / (1 - rho ** (-iv.mpf(1) / 4))
            )
            off2_sum = (
                iv.sqrt(c_sb2 * C_k3_2) * c_sa1 * (c ** (iv.mpf(1) / 24))
                * (X0 ** (-iv.mpf(1) / 24)) / (1 - rho ** (-iv.mpf(1) / 12))
            )
            S3_ub += diag_sum + off1_sum + off2_sum

        return S12_ub + S3_ub

    ratio = (2 * bound_alpha_iv(3) + bound_alpha_iv(6) + pp_ub) / main_lb
    assert ratio.b < 1, f"Explicit ratio not < 1: {ratio}"
    print(f"  [U8.2] 50-dps mpmath.iv at X_0=10^{log10_X} (m_0=12*10^{2*log10_X}): err/main <= {mp.nstr(ratio.b, 12)} < 1 PASS")


def main():
    t0 = time.time()
    check_U1_symbolic()
    check_U2_to_U5()
    check_U6_no_float64()
    check_U8_explicit_m0_iv()
    print(f"\nALL [U1]--[U6] & [U8] CERTIFIED PASS in {time.time() - t0:.2f}s!")
    print("  >>> R_m <= 82 for EVERY m >= 1, and R_m <= 80 for EVERY m >= 12 * 10^282 <<<")


if __name__ == "__main__":
    main()
