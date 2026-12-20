#!/usr/bin/env python3
"""
verify_quartic_phase.py

Exact rational (SymPy QQ) and 30-dps interval-arithmetic (mpmath.iv) verifier for:
  1. Theorem Q1 (Quartic Platykurtic Phase Transition at h = 6):
       - Exact phase transition c_* = (15 + 3*sqrt(3)) / 22 = 0.9180069283...
       - Exact factorial-moment ceiling E[R^{underline 4}] / lam^4 <= 27/32 at c = 2/3
       - Exact kappa_4(R_h) <= -1.191452 < 0 for h = 6 (c_6 = 19/20)
  2. Theorem T1 (Analytic Closure of alpha_0 > 5.012403110363... for K = 9 in c = 1 1-tilings):
       - Exact 1-line weighted algebraic identity for 2 <= r0 + r1 <= 8, w1 >= 1
       - Exact quintic polynomial and root alpha_0^max = 5.012403110363...

Zero float64 arithmetic is used in any bound or assertion.
"""

import time
import sympy as sp
import mpmath as mp


def verify_theorem_q1():
    print("[1/2] Auditing Theorem Q1 (Quartic Phase Transition & 27/32 Ceiling) ...")
    mp.mp.dps = 30
    mp.iv.dps = 30
    iv = mp.iv

    # Exact phase transition: 2*lam0^2 - 10*lam0 + 11 = 0 => lam0* = (5 - sqrt(3))/2
    lam0_star = (5 - sp.sqrt(3)) / 2
    # Since lam0*(5 - c - lam0) = 4 => c = 5 - lam0 - 4/lam0
    c_star = sp.simplify(5 - lam0_star - 4 / lam0_star)
    assert sp.simplify(c_star - (15 + 3 * sp.sqrt(3)) / 22) == 0
    c_star_iv = (iv.mpf(15) + iv.mpf(3) * iv.sqrt(3)) / iv.mpf(22)
    assert c_star_iv.a > (iv.mpf(9180069) / iv.mpf(10000000)).b
    assert c_star_iv.b < (iv.mpf(9180070) / iv.mpf(10000000)).a

    # Check h = 6 (c_6 = 19/20): lam0(19/20) and kappa_{4,0}(lam0) < -1.19145
    c6 = sp.Rational(19, 20)
    lam0_6 = (5 - c6 - sp.sqrt((5 - c6) ** 2 - 16)) / 2
    kappa4_6 = sp.simplify(-3 * (lam0_6 - 4) * (lam0_6 - 1) * (2 * lam0_6**2 - 10 * lam0_6 + 11))
    c6_iv = iv.mpf(19) / iv.mpf(20)
    lam0_6_iv = (iv.mpf(5) - c6_iv - iv.sqrt((iv.mpf(5) - c6_iv) ** 2 - iv.mpf(16))) / iv.mpf(2)
    kappa4_6_iv = -iv.mpf(3) * (lam0_6_iv - iv.mpf(4)) * (lam0_6_iv - iv.mpf(1)) * (iv.mpf(2) * lam0_6_iv**2 - iv.mpf(10) * lam0_6_iv + iv.mpf(11))
    assert kappa4_6_iv.b < (iv.mpf(-119145) / iv.mpf(100000)).a

    # Check 27/32 factorial moment ceiling at c = 2/3 (lam0 = 4/3)
    lam0_3 = sp.Rational(4, 3)
    fac4_3 = 8 * (lam0_3 - 1) / lam0_3**4
    assert fac4_3 == sp.Rational(27, 32)
    print(f"  [PASS] c_* = (15+3*sqrt(3))/22 in [{mp.nstr(c_star_iv.a, 12)}, {mp.nstr(c_star_iv.b, 12)}], kappa4(h=6) <= {mp.nstr(kappa4_6_iv.b, 10)} < 0, fac4(c=2/3) = 27/32.")


def verify_theorem_t1():
    print("[2/2] Auditing Theorem T1 (c = 1 1-tiling weighted identity & quintic) ...")
    r0, r1, w1 = sp.symbols("r0 r1 w1")
    lhs = r0**2 + w1 * r1**2
    rhs = (
        10 * r0
        + (8 * w1 + 2) * r1
        - (w1 + 1) * r0 * r1
        - 16
        - (r0 + r1 - 2) * (8 - r0 - r1)
        - (w1 - 1) * r1 * (8 - r0 - r1)
    )
    assert sp.expand(lhs - rhs) == 0

    # Exact quintic from Gap(a0, s_*(a0)) = 0 with c_2B = 17401/16000
    a0, s = sp.symbols("a0 s", positive=True)
    c2B = sp.Rational(17401, 16000)
    A_s = (8 - c2B) / a0 - 1 - 1 / a0**2
    gap_base = -a0**2 + (10 - c2B) * a0 - 17 + 2 / a0
    # Minimizing gap_base - 2*s + A_s * s^2 over s gives gap_base - 1 / A_s
    num_expr = sp.together(gap_base * A_s - 1)
    num_poly = sp.Poly(sp.numer(num_expr), a0)
    expected = sp.Poly(
        256000000 * a0**5
        - 4051168000 * a0**4
        + 20123306801 * a0**3
        - 32876512000 * a0**2
        + 7891168000 * a0
        - 512000000,
        a0,
    )
    assert num_poly == expected or num_poly == -expected

    # Exact QQ sign-change enclosure of alpha_0^max in (5.012403110363, 5.012403110364)
    r_lo = sp.Rational(5012403110363, 10**12)
    r_hi = sp.Rational(5012403110364, 10**12)
    assert expected.eval(r_lo) > 0 and expected.eval(r_hi) < 0
    assert sp.count_roots(expected, r_lo, r_hi) == 1
    print("  [PASS] Weighted identity exact; quintic matches exactly; alpha_0^max in (5.012403110363, 5.012403110364) certified in QQ.")


if __name__ == "__main__":
    t0 = time.time()
    verify_theorem_q1()
    verify_theorem_t1()
    print(f"All quartic phase & 1-tiling audits PASSED in {time.time() - t0:.2f}s.")
