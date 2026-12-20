#!/usr/bin/env python3
"""
Exact zero-float64 55-dps interval certificate verifier for
Proposition prop:kashin_gordon_shell_rigidity in Erdos28/papers/paper12/paper12.tex.
"""
import sys
import time
from fractions import Fraction
import mpmath as mp


def iv_frac(f: Fraction):
    return mp.iv.mpf(f.numerator) / mp.iv.mpf(f.denominator)


def psi_beta(delta_iv, rho_iv):
    return iv_frac(Fraction(1, 2)) * (
        delta_iv * mp.iv.log(delta_iv / rho_iv)
        + (mp.iv.mpf(1) - delta_iv)
        * mp.iv.log((mp.iv.mpf(1) - delta_iv) / (mp.iv.mpf(1) - rho_iv))
    )


def iv_exp_u2_erfc_neg(u_iv):
    """Rigorous enclosure of exp(u^2) * erfc(-u) = exp(u^2) + exp(u^2) * erf(u) (u >= 0)
    via Kummer's positive-term series."""
    assert u_iv.a >= 0
    N = 90
    s = mp.iv.mpf(0)
    term = u_iv
    for n in range(N):
        s += term
        term = term * (mp.iv.mpf(2) * u_iv * u_iv) / mp.iv.mpf(2 * n + 3)
    ratio = (mp.iv.mpf(2) * u_iv * u_iv) / mp.iv.mpf(2 * N + 3)
    assert ratio.b < iv_frac(Fraction(1, 2)).a
    tail = mp.iv.mpf([0, (term / (mp.iv.mpf(1) - ratio)).b])
    erf_part = (mp.iv.mpf(2) / mp.iv.sqrt(mp.iv.pi)) * (s + tail)
    return mp.iv.exp(u_iv * u_iv) + erf_part


def rate_l1_iv(gamma_iv, a_f: Fraction, b_f: Fraction):
    a = iv_frac(a_f)
    c = iv_frac(b_f) + iv_frac(Fraction(1, 2))
    u = a / (mp.iv.mpf(2) * mp.iv.sqrt(c))
    mgf = iv_exp_u2_erfc_neg(u) / mp.iv.sqrt(mp.iv.mpf(2) * c)
    return a * gamma_iv - iv_frac(b_f) - mp.iv.log(mgf)


def iv_int_unimodal(f_iv, z_star_iv, L_int: int, M_left: int = 1600, M_right: int = 2400):
    """Rigorous Riemann enclosure for unimodal f >= 0 on [0, L] peaking at z_star."""
    z_lo = mp.iv.mpf(z_star_iv.a)
    z_hi = mp.iv.mpf(z_star_iv.b)
    L = mp.iv.mpf(L_int)
    hL = z_lo / M_left
    vals_L = [f_iv(mp.iv.mpf(j) * hL) for j in range(M_left + 1)]
    lo_sum = sum(mp.iv.mpf(vals_L[j].a) * hL for j in range(M_left))
    hi_sum = sum(mp.iv.mpf(vals_L[j + 1].b) * hL for j in range(M_left))
    hi_sum += mp.iv.mpf(f_iv(z_star_iv).b) * (z_hi - z_lo)
    hR = (L - z_hi) / M_right
    vals_R = [f_iv(z_hi + mp.iv.mpf(j) * hR) for j in range(M_right + 1)]
    lo_sum += sum(mp.iv.mpf(vals_R[j + 1].a) * hR for j in range(M_right))
    hi_sum += sum(mp.iv.mpf(vals_R[j].b) * hR for j in range(M_right))
    return mp.iv.mpf([lo_sum.a, hi_sum.b])


def main() -> int:
    t0 = time.time()
    mp.iv.dps = 55

    # [K1] Boolean {-1, +2} Beta-Cramer projection ceiling
    H13 = mp.iv.log(3) - iv_frac(Fraction(2, 3)) * mp.iv.log(2)
    eps_0 = (mp.iv.mpf(2) ** iv_frac(Fraction(4, 3))) / mp.iv.mpf(9)
    rho_0 = mp.iv.mpf(1) - eps_0
    assert eps_0.a > iv_frac(Fraction(27998245, 100000000)).b
    assert eps_0.b < iv_frac(Fraction(27998246, 100000000)).a
    assert rho_0.a > iv_frac(Fraction(72001754, 100000000)).b
    assert rho_0.b < iv_frac(Fraction(72001755, 100000000)).a

    for d_f, r_hi in [
        (Fraction(1, 100), Fraction(7380, 10000)),
        (Fraction(5, 100), Fraction(7849, 10000)),
        (Fraction(1, 10), Fraction(8271, 10000)),
        (Fraction(2, 10), Fraction(8878, 10000)),
    ]:
        assert psi_beta(iv_frac(d_f), iv_frac(r_hi)).a > H13.b
    print("[K1] PASS: Beta-Cramer ceiling rho_0 = 1 - 2^(4/3)/9 & finite-delta bounds certified.")

    # [K2] Kashin l1/l2 Cramer rates & eps-net exclusion of near-Boolean {-1, +2}
    g_bool = iv_frac(Fraction(2, 3)) * mp.iv.sqrt(2)
    I1_bool = rate_l1_iv(g_bool, Fraction(827, 100), Fraction(390, 100))
    assert I1_bool.a > iv_frac(Fraction(407955, 1000000)).b

    eps_net = Fraction(1, 100)
    err_l2 = Fraction(1, 100)
    I1_net = rate_l1_iv(g_bool - iv_frac(err_l2 + eps_net), Fraction(571, 100), Fraction(264, 100))
    delta_kashin = I1_net / mp.iv.log(iv_frac(Fraction(1, 1) + Fraction(2, 1) / eps_net))
    assert delta_kashin.a > iv_frac(Fraction(5097231, 100000000)).b
    assert delta_kashin.a > mp.iv.exp(-3).b
    print("[K2] PASS: I_1(2*sqrt(2)/3) >= 0.407955 & Kashin eps-net delta_Bool >= 0.05097231 > e^(-3) certified.")

    # [K3] Universal L4/L2 > 3/2 floor via Holder + eps-net
    g_l4 = mp.iv.sqrt(iv_frac(Fraction(2, 3)))
    I1_l4 = rate_l1_iv(g_l4, Fraction(45, 100), Fraction(18, 100))
    assert I1_l4.a > iv_frac(Fraction(40389, 10000000)).b

    eps_l4 = Fraction(3, 1000)
    I1_l4_net = rate_l1_iv(g_l4 - iv_frac(eps_l4), Fraction(39, 100), Fraction(16, 100))
    delta_l4_net = I1_l4_net / mp.iv.log(iv_frac(Fraction(1, 1) + Fraction(2, 1) / eps_l4))
    assert delta_l4_net.a > iv_frac(Fraction(43307, 100000000)).b
    assert delta_l4_net.a > mp.iv.exp(-8).b
    print("[K3] PASS: I_1(sqrt(2/3)) >= 0.0040389 & universal L4/L2 > 3/2 threshold delta_L4 >= 0.00043307 > e^(-8) certified.")

    # [K4] Direct quartic kurtosis Cramer rate I_4(3/2) >= 0.276355
    a4, b4 = Fraction(21, 25), Fraction(253, 100)
    a4_iv = iv_frac(a4)
    bm_iv = iv_frac(b4) - iv_frac(Fraction(1, 2))
    z_star4 = mp.iv.sqrt(bm_iv / (mp.iv.mpf(2) * a4_iv))
    body4 = iv_int_unimodal(
        lambda z: mp.iv.exp(-a4_iv * (z**4) + bm_iv * (z**2)), z_star4, 4, 1600, 2400
    )
    beta4 = mp.iv.mpf(4) * (a4_iv * mp.iv.mpf(16) - bm_iv)
    assert beta4.a > 0
    tail4 = mp.iv.mpf([0, (mp.iv.exp(-beta4 * mp.iv.mpf(4)) / beta4).b])
    mgf4 = mp.iv.sqrt(mp.iv.mpf(2) / mp.iv.pi) * (body4 + tail4)
    I4_15 = -a4_iv * iv_frac(Fraction(3, 2)) + iv_frac(b4) - mp.iv.log(mgf4)
    assert I4_15.a > iv_frac(Fraction(276355, 1000000)).b
    print("[K4] PASS: Direct quartic rate I_4(3/2) >= 0.276355 certified.")

    print(f"\nALL [K1]--[K4] CERTIFIED PASS in {time.time() - t0:.2f} s (55 dps mpmath.iv, zero float64).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
