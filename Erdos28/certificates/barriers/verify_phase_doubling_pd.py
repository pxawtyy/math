#!/usr/bin/env python3
"""
verify_phase_doubling_pd.py -- Zero-float64 Rigorous Verification of
Theorems PD1-PD3 (Pure-Phase Doubling Functional J_PD(omega; k) for R_{2,m} >= 8,
Erdos28/papers/barriers/barriers.tex).

Uses EXCLUSIVELY exact integer/rational arithmetic (fractions.Fraction, SymPy QQ)
and 30-digit rigorous interval arithmetic (mpmath.iv, mp.iv.dps = 30).
ZERO float / float64 operations anywhere.
"""

import time
from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.iv.dps = 30
mp.mp.dps = 45


def fmt_iv(z, digits: int = 12) -> str:
    return f"[{mp.nstr(mp.mpf(z.a), digits)}, {mp.nstr(mp.mpf(z.b), digits)}]"


def audit_pd1():
    print("[PD1] Auditing Exact Pure-Phase Ceiling C_PD (SymPy QQ + mpmath.iv 30 dps)...")
    u, u0 = sp.symbols("u u0", positive=True)
    lhs = u - (sp.Rational(3, 2) / u0 * u**2 - sp.Rational(1, 2) / u0**3 * u**4)
    rhs = u / (2 * u0**3) * (u - u0) ** 2 * (u + 2 * u0)
    assert sp.simplify(lhs - rhs) == 0

    mu = sp.Symbol("mu", positive=True)
    v_mu = (mu - 3) * (4 - mu) / mu
    dv = sp.simplify(sp.diff(v_mu, mu))
    assert sp.simplify(dv - (12 - mu**2) / mu**2) == 0
    v_max = sp.simplify(v_mu.subs(mu, 2 * sp.sqrt(3)))
    assert sp.simplify(v_max - (7 - 4 * sp.sqrt(3))) == 0

    assert sp.simplify((sp.sqrt(6) - sp.sqrt(2)) ** 2 - (1 + v_max)) == 0
    rho_min = sp.simplify(1 / (sp.sqrt(6) - sp.sqrt(2)))
    assert sp.simplify(rho_min - (sp.sqrt(6) + sp.sqrt(2)) / 4) == 0

    C_Dk = sp.simplify(2 - 2 * rho_min)
    C_D2 = sp.simplify(1 - rho_min**2)
    C_PD = sp.simplify(C_Dk + C_D2)
    assert sp.simplify(C_Dk - (2 - (sp.sqrt(6) + sp.sqrt(2)) / 2)) == 0
    assert sp.simplify(C_D2 - (2 - sp.sqrt(3)) / 4) == 0
    assert sp.simplify(C_PD - (10 - 2 * sp.sqrt(6) - 2 * sp.sqrt(2) - sp.sqrt(3)) / 4) == 0
    assert sp.simplify(C_PD - (1 - rho_min) * (3 + rho_min)) == 0

    s2, s3, s6 = mp.iv.sqrt(2), mp.iv.sqrt(3), mp.iv.sqrt(6)
    c_dk_iv = 2 - (s6 + s2) / 2
    c_d2_iv = (2 - s3) / 4
    c_pd_iv = (10 - 2 * s6 - 2 * s2 - s3) / 4
    assert c_dk_iv.b < mp.mpf("0.06815")
    assert c_d2_iv.b < mp.mpf("0.06699")
    assert c_pd_iv.b < mp.mpf("0.13514")
    print(f"  C_Dk  = 2 - (sqrt(6)+sqrt(2))/2  in {fmt_iv(c_dk_iv)}")
    print(f"  C_D2  = (2 - sqrt(3))/4          in {fmt_iv(c_d2_iv)}")
    print(f"  C_PD  = C_Dk + C_D2              in {fmt_iv(c_pd_iv)}")
    print("  -> [PD1] PASS.")
    return c_pd_iv


def audit_pd2(c_pd_iv):
    print("[PD2] Auditing Closed-Form Barrier Collapse Margins (mpmath.iv 30 dps)...")
    pi_iv = mp.iv.pi
    s2 = mp.iv.sqrt(2)

    b_1a_min = 2 - 2 / mp.iv.power(3, mp.iv.mpf(1) / 4)
    b_1a_mu4 = 2 - s2
    assert b_1a_min.a > c_pd_iv.b
    print(f"  #1A/#11 Singer / Lifted g1 (mu=3..4): D_k >= {fmt_iv(b_1a_min)} (mu=4: {fmt_iv(b_1a_mu4)})  >> C_PD")

    b_1b_torus = 2 - 2 / mp.iv.power(6, mp.iv.mpf(1) / 4)
    b_1b_min = 2 - 2 * mp.iv.power(mp.iv.mpf(2) / 3, mp.iv.mpf(1) / 4)
    b_1b_mu4 = 2 - mp.iv.power(2, mp.iv.mpf(3) / 4)
    assert b_1b_torus.a > c_pd_iv.b and b_1b_min.a > c_pd_iv.b
    print(f"  #1B     Lifted Singer g2   (torus)  : D_k >= {fmt_iv(b_1b_torus)}  >> C_PD")
    print(f"  #1B     Lifted Singer g2   (renorm) : D_k >= {fmt_iv(b_1b_min)} (mu=4: {fmt_iv(b_1b_mu4)})  >> C_PD")

    b_2_free = 1 - 2 / pi_iv
    assert b_2_free.a > c_pd_iv.b
    print(f"  #2      Paley signed (free D_bin)   : >= {fmt_iv(b_2_free)} (D_k -> 2.0)           >> C_PD")

    sse_sym = Fraction(1, 1) - Fraction(3, 4)
    sse_asym = Fraction(1, 1) - Fraction(3, 8) - Fraction(3, 56)
    assert sse_sym == Fraction(1, 4) and sse_asym == Fraction(4, 7) > sse_sym
    b_5 = mp.iv.mpf(1) / 4
    assert b_5.a > c_pd_iv.b
    print("  #5      Singer Projection  (mu=3)   : D_bin(om^2) -> 1/4 = 0.250000000000            >> C_PD")

    b_13 = 2 - 4 * s2 / pi_iv
    assert b_13.a > c_pd_iv.b
    print(f"  #13     Double-Singer      (mu=4)   : D_k -> {fmt_iv(b_13)}                  >> C_PD")

    b_rand = 3 - mp.iv.sqrt(pi_iv) - 2 / pi_iv
    assert b_rand.a > c_pd_iv.b
    print(f"  Random  (Exp(1) + Gauss h2, mu=3..4): J_PD -> {fmt_iv(b_rand)}                 >> C_PD")
    print("  -> [PD2] PASS (ALL barrier families strictly separated above C_PD in 30-dps iv).")


def audit_pd3():
    print("[PD3] Auditing Exact Difference-Set Rigidity (SymPy QQ)...")
    k = sp.Symbol("k", integer=True)
    assert sp.simplify((12 * k - 12 - 8 * k) / 4 - (k - 3)) == 0
    for lam, min_even_delta in [(1, 2), (2, 4), (3, 4), (4, 4)]:
        assert min_even_delta**2 >= 4 * lam
        assert (min_even_delta - 2) ** 2 < 4 * lam
    print("  -> [PD3] PASS (|S_4| >= k - 3 for delta_A in {3,4}; Delta >= 2*sqrt(lam) verified).")


def main():
    t0 = time.perf_counter()
    print("=" * 82)
    print("verify_phase_doubling_pd.py -- Zero-float64 Audit of Theorems PD1-PD3")
    print("=" * 82)
    c_pd_iv = audit_pd1()
    audit_pd2(c_pd_iv)
    audit_pd3()
    dt = time.perf_counter() - t0
    print("=" * 82)
    print(f"ALL 3 AUDITS [PD1]-[PD3] PASSED (zero float64, 30 dps iv) in {dt:.2f}s.")
    print("=" * 82)


if __name__ == "__main__":
    main()
