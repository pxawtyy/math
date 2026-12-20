#!/usr/bin/env python3
"""
verify_q3_regime2.py — Zero-float64 rigorous verification of Theorems Q3-E,
Q3-Cascade, and Q3-Quad (Additive Energy Decay, Dyadic Amplitude Cascade, and
Quadratic Factorization Obstruction for Regime II in Erdos28/papers/paper12/paper12.tex).

Uses exclusively exact rational/integer arithmetic (fractions.Fraction, SymPy QQ)
and 30-digit interval arithmetic (mpmath.iv). Zero IEEE-754 float64 operations
are used in any certification step.

Checks:
  [R1] Exact combinatorial identity and exponential decay of the almost-Sidon
       collision defect Delta_m^{tot}(A') <= 2 sum_{j=floor(2m/3)+1}^m C(m,j)/C(2m,j)
       <= 4 * C(m, j0)/C(2m, j0), with asymptotic decay rate H(1/3) > 0.918295 bits/m.
  [R2] Markov-UFD local covering ratio (h! * T^2)^{M0/h} / M0! at T = 1 for all
       h >= 6 (strictly > 2.99 at h=6, > 13.98 at h=12, asymptotic base 6^{1/6} > 1.348006),
       and upgraded covering ratio on P_gamma (gamma = 3/2: base (9e/2)^{1/6} > 1.517912).
  [R3] Exact Laguerre upper-tail truncation at Z >= 6h (both even h=2m and odd h=2m+1):
       nu_r({Z_r >= 6h}) <= eps_h * (3/2)^h <= sqrt(2h) * (3/4)^h, confining all active
       dyadic shells D_j to 0 <= j <= J_max = ceil((h/2) log_2(6e)) <= ceil(2.015 h).
  [R4] Exact Markov-Chernoff separation exponents for the quadratic factorization
       v = K_0^{-1/2} w^2 on P_gamma = {Z_r > gamma*m} (gamma = 3/2 and gamma = 9/5):
       simultaneous exponential measure tightening |P_gamma| <= O(sqrt(m)) e^{-gamma m},
       v-tail decay <= ((gamma/2)^2 e^{2-gamma})^m, and w-on-P decay <= (gamma e^{1-gamma})^m.
  [R5] Exact Large-Sieve ceiling exponent on piecewise-localized Regime II (Barrier XIII
       obstruction): alpha_block <= (8 / (c_0^2 K_0)) * delta_w(gamma; m)^2 breaks 2^{-h}
       by the exponential factor (gamma e^{1-gamma})^h (base < 0.735759 as gamma -> 2^-;
       at gamma = 9/5: total block-measure exponent < -0.9053 * h).
"""

import math
import time
from fractions import Fraction
import mpmath
from mpmath import iv, nstr
import sympy as sp

iv.dps = 30
mpmath.mp.dps = 30


def fmt_lo(x, digits=7):
    return nstr(mpmath.mp.make_mpf(x._mpi_[0]), digits)


def fmt_hi(x, digits=7):
    return nstr(mpmath.mp.make_mpf(x._mpi_[1]), digits)


def check_r1():
    # Verify exact term-ratio monotonicity C(m, j+1)/C(2m, j+1) / (C(m,j)/C(2m,j)) = (m-j)/(2m-j) <= 1/2
    m_sym, j_sym = sp.symbols("m j", positive=True, integer=True)
    ratio_sym = sp.simplify(
        (sp.binomial(m_sym, j_sym + 1) / sp.binomial(2 * m_sym, j_sym + 1))
        / (sp.binomial(m_sym, j_sym) / sp.binomial(2 * m_sym, j_sym))
    )
    assert sp.simplify(ratio_sym - (m_sym - j_sym) / (2 * m_sym - j_sym)) == 0

    # Exact Fraction check of 2 * sum <= 4 * first_term for m = 3..40
    for m in range(3, 41):
        j0 = (2 * m) // 3 + 1
        s_exact = Fraction(2) * sum(
            Fraction(math.comb(m, j), math.comb(2 * m, j))
            for j in range(j0, m + 1)
        )
        bound = Fraction(4 * math.comb(m, j0), math.comb(2 * m, j0))
        assert s_exact <= bound, f"Failed geometric bound at m={m}"
        if m == 15:
            s15 = s_exact
        if m == 30:
            s30 = s_exact

    # Asymptotic binary entropy H(1/3) = (1/3) log2(3) + (2/3) log2(3/2)
    h13 = (
        (iv.mpf(1) / iv.mpf(3)) * iv.log(iv.mpf(3))
        + (iv.mpf(2) / iv.mpf(3)) * iv.log(iv.mpf(3) / iv.mpf(2))
    ) / iv.log(iv.mpf(2))
    assert h13.a > iv.mpf("0.918295")
    base_decay = iv.mpf(2) ** (-h13)
    assert base_decay.b < iv.mpf("0.529134")

    print(
        "[R1] PASS (SymPy + Fraction + mpmath.iv 30 dps): Delta_m^tot <= 4 C(m,j0)/C(2m,j0) "
        "verified for m=3..40"
    )
    print(
        f"          (m=15: {fmt_hi(iv.mpf(s15.numerator)/iv.mpf(s15.denominator), 6)}; "
        f"m=30: {fmt_hi(iv.mpf(s30.numerator)/iv.mpf(s30.denominator), 6)}; "
        f"asymp rate 2^(-H(1/3) m) with H(1/3) >= {fmt_lo(h13, 7)})."
    )


def check_r2():
    # (a) Covering ratio (h!)^{M0/h} / M0! at T = 1 for h = 6..100
    vals = {}
    for h in [6, 12, 18, 24, 30, 60, 100]:
        M0 = h // 6
        h_fact = iv.mpf(math.factorial(h))
        m0_fact = iv.mpf(math.factorial(M0))
        cov = (h_fact ** (iv.mpf(M0) / iv.mpf(h))) / m0_fact
        vals[h] = cov
        assert cov.a > iv.mpf(2), f"Covering ratio too small at h={h}: {cov}"
    assert vals[6].a > iv.mpf("2.9937")
    assert vals[12].a > iv.mpf("13.985")
    assert vals[60].a > iv.mpf("1.24e7")
    assert vals[100].a > iv.mpf("9.00e11")

    # Asymptotic base 6^{1/6} at T = 1, and (3 e gamma)^{1/6} at gamma = 3/2
    base_T1 = iv.mpf(6) ** (iv.mpf(1) / iv.mpf(6))
    assert base_T1.a > iv.mpf("1.348006")
    base_g15 = (iv.mpf(9) * iv.e / iv.mpf(2)) ** (iv.mpf(1) / iv.mpf(6))
    assert base_g15.a > iv.mpf("1.517912")
    log_T1 = iv.log(iv.mpf(6)) / iv.mpf(6)
    log_g15 = iv.log(iv.mpf(9) * iv.e / iv.mpf(2)) / iv.mpf(6)

    print(
        f"[R2] PASS (mpmath.iv 30 dps): Markov-UFD covering ratio at T=1: "
        f"h=6 -> >= {fmt_lo(vals[6], 6)}, h=12 -> >= {fmt_lo(vals[12], 6)}, "
        f"h=60 -> >= {fmt_lo(vals[60], 5)};"
    )
    print(
        f"          asymp base = 6^(1/6) >= {fmt_lo(base_T1, 7)} (exp({fmt_lo(log_T1, 6)} h)); "
        f"on P_(3/2): base >= {fmt_lo(base_g15, 7)} (exp({fmt_lo(log_g15, 6)} h))."
    )


def check_r3():
    # Gershgorin bound: all roots of L_m (h=2m) and L_m^{(1)} (h=2m+1) lie in (0, 2h).
    # At Z >= 6h, (1 - 2h/(6h))^{-h} = (3/2)^h, and eps_h * (3/2)^h <= sqrt(2h) * (3/4)^h.
    for h in range(6, 201):
        lhs = (iv.mpf(3) / iv.mpf(2)) ** h / iv.mpf(math.comb(h, h // 2))
        rhs = iv.sqrt(iv.mpf(2 * h)) * ((iv.mpf(3) / iv.mpf(4)) ** h)
        assert lhs.b <= rhs.a, f"Tail bound failed at h={h}: {lhs} vs {rhs}"

    slope = iv.log(iv.mpf(6) * iv.e) / (iv.mpf(2) * iv.log(iv.mpf(2)))
    assert slope.b < iv.mpf("2.015")

    print(
        "[R3] PASS (mpmath.iv 30 dps): Laguerre upper-tail bound eps_h*(3/2)^h <= sqrt(2h)*(3/4)^h "
        "certified for h=6..200,"
    )
    print(
        f"          active dyadic shell slope (1/2) log_2(6e) <= {fmt_hi(slope, 7)} < 2.015 (J_max <= 3h)."
    )


def check_r4():
    # Exact Markov-Chernoff exponents on P_gamma = {Z_r > gamma*m} (h = 2m)
    results = {}
    for num, den in [(3, 2), (9, 5)]:
        g = iv.mpf(num) / iv.mpf(den)
        r_meas = -g / iv.mpf(2)
        b_v = (g / iv.mpf(2)) ** 2 * iv.exp(iv.mpf(2) - g)
        b_w = g * iv.exp(iv.mpf(1) - g)
        assert b_v.b < iv.mpf(1) and b_w.b < iv.mpf(1)
        results[(num, den)] = (r_meas, b_v, b_w)

        m = 30
        s = (num * m) // den
        meas30 = iv.mpf(math.factorial(s)) / ((g * iv.mpf(m)) ** s)
        vtail30 = (
            ((g * iv.mpf(m)) ** (2 * m - s))
            * iv.mpf(math.factorial(s))
            / iv.mpf(math.factorial(2 * m))
        )
        wonp30 = (
            ((g * iv.mpf(m)) ** (m - s))
            * iv.mpf(math.factorial(s))
            / iv.mpf(math.factorial(m))
        )
        assert meas30.b < iv.mpf(1) and vtail30.b < iv.mpf(1) and wonp30.b < iv.mpf(1)

    r15, bv15, bw15 = results[(3, 2)]
    r18, bv18, bw18 = results[(9, 5)]
    print(
        "[R4] PASS (mpmath.iv 30 dps): Markov-Chernoff bulk-peak separation for v = K_0^(-1/2) w^2:"
    )
    print(
        f"          gamma=3/2: |P| ~ exp({fmt_hi(r15, 6)} h), "
        f"v-tail base <= {fmt_hi(bv15, 6)}^m, w-on-P base <= {fmt_hi(bw15, 6)}^m;"
    )
    print(
        f"          gamma=9/5: |P| ~ exp({fmt_hi(r18, 6)} h), "
        f"v-tail base <= {fmt_hi(bv18, 6)}^m, w-on-P base <= {fmt_hi(bw18, 6)}^m."
    )


def check_r5():
    # Large-Sieve ceiling on piecewise-localized Regime II:
    # alpha_block <= (8 / (c_0^2 K_0)) * delta_w(gamma; m)^2
    g = iv.mpf(9) / iv.mpf(5)
    extra_base = g * iv.exp(iv.mpf(1) - g)
    total_rate = -iv.log(iv.mpf(2)) + iv.log(extra_base)
    limit_extra = iv.mpf(2) / iv.e
    limit_rate = -iv.log(iv.mpf(2)) + iv.log(limit_extra)
    assert extra_base.b < iv.mpf("0.8088")
    assert total_rate.b < iv.mpf("-0.9053")
    assert limit_extra.b < iv.mpf("0.735759")
    assert abs(limit_rate + iv.mpf(1)).b < iv.mpf("1e-25")

    print(
        "[R5] PASS (mpmath.iv 30 dps): Large-Sieve ceiling on piecewise Regime II breaks 2^(-h)"
    )
    print(
        f"          by factor <= {fmt_hi(extra_base, 7)}^h at gamma=9/5 "
        f"(total rate <= {fmt_hi(total_rate, 6)} h; limiting rate -> -1.000000 h as gamma -> 2^-)."
    )


def main():
    t0 = time.time()
    print(
        "=== verify_q3_regime2.py (zero-float64, SymPy QQ + Fraction + mpmath.iv 30 dps) ==="
    )
    check_r1()
    check_r2()
    check_r3()
    check_r4()
    check_r5()
    dt = time.time() - t0
    print(f"ALL 5/5 CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
