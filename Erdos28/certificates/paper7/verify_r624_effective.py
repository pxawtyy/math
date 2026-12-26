#!/usr/bin/env python3
"""
Rigorous interval-arithmetic (mpmath.iv, 30 dps) verification of Theorem XIII-C:
Explicit quantitative lower bounds on limsup_{r -> 1^-} (R_{624}(G_r) - 1)
via Poisson-Cauchy + quantitative Poisson-Jensen in the hyperbolic disk D(0, rho).
"""
import mpmath as mp
from mpmath import iv

iv.dps = 30


def fmt_mp(val, n: int = 8) -> str:
    return mp.nstr(val, n)


def r_iv(num: int, den: int) -> iv.mpf:
    return iv.mpf(num) / iv.mpf(den)


def integrate_poisson_weight_iv(alpha: iv.mpf, R: iv.mpf, n_sub: int = 512) -> iv.mpf:
    """
    Rigorous enclosure of I(alpha, R) = (1/(2*pi)) * int_0^{2*pi} (1 + R*sin(psi))^(-alpha) d psi.
    By symmetry of sin(psi), I(alpha, R) = (1/pi) * int_{-pi/2}^{pi/2} (1 + R*sin(psi))^(-alpha) d psi,
    and f(psi) = (1 + R*sin(psi))^(-alpha) is strictly decreasing on [-pi/2, pi/2].
    Using monotonicity on each subinterval [a, b], f([a, b]) = [f(b), f(a)] gives a
    rigorous, tight interval enclosure without any quadrature truncation error.
    """
    pi = iv.pi
    a0 = -pi / 2
    b0 = pi / 2
    h = (b0 - a0) / n_sub
    total = iv.mpf(0)
    for k in range(n_sub):
        x_lo = a0 + k * h
        x_hi = a0 + (k + 1) * h
        f_hi = (iv.mpf(1) + R * iv.sin(x_lo)) ** (-alpha)
        f_lo = (iv.mpf(1) + R * iv.sin(x_hi)) ** (-alpha)
        # Rigorous enclosure of f on [x_lo, x_hi] using monotonicity
        f_box = iv.mpf([f_lo.a, f_hi.b])
        total += f_box * h
    return total / pi


def m2_min_iv(v_lo: iv.mpf, v_hi: iv.mpf) -> iv.mpf:
    """
    Exact minimum of phi(v) = v * (1 - v)^2 on [v_lo, v_hi] subset (0, 1).
    phi'(v) = (1 - v)(1 - 3v) vanishes at v = 1/3 (local maximum) and v = 1 (local minimum).
    Hence on any closed interval [v_lo, v_hi] subset (0, 1), the minimum is achieved
    at one of the two endpoints v_lo or v_hi.
    """
    assert v_lo.a > 0 and v_hi.b < 1, f"Interval [{v_lo}, {v_hi}] not strictly inside (0, 1)"
    val_lo = v_lo * (iv.mpf(1) - v_lo) ** 2
    val_hi = v_hi * (iv.mpf(1) - v_hi) ** 2
    return iv.mpf([min(val_lo.a, val_hi.a), min(val_lo.b, val_hi.b)])


def certify_regime(name, alpha, kappa, rho, R, b, g_hi, p1, p3, p4, target_eps):
    p_sum = p1 + p3 + p4
    assert p_sum.b < 1, f"{name}: p_sum >= 1"
    g_lo = iv.sqrt(b)
    assert g_lo.b < g_hi.a < 1, f"{name}: invalid g_lo, g_hi"

    I_val = integrate_poisson_weight_iv(alpha, R, n_sub=512)
    C1 = kappa * (R ** 2 * (R ** 2 + rho ** 2)) / ((R ** 2 - rho ** 2) ** 3) * I_val
    L = iv.sqrt(C1 / p1)
    L_g = (iv.mpf(1) + rho) ** (alpha / 2) * L + (alpha * g_hi) / (2 * (iv.mpf(1) - rho))

    Delta = (alpha / 2) * iv.log(iv.mpf(2) / (iv.mpf(1) + iv.sqrt(iv.mpf(1) - rho ** 2)))
    c_b = (-iv.log(b)) / (iv.sqrt(b) * (iv.mpf(1) - b))
    r_b = (g_hi - g_lo) / (2 * L_g)

    v_lo = b / kappa
    v_hi = (g_hi ** 2) * kappa
    m2 = m2_min_iv(v_lo, v_hi)

    delta_E = ((iv.mpf(1) - iv.sqrt(p_sum)) * (iv.mpf(1) - g_hi ** 2)) ** 2
    num_B = 2 * Delta - iv.log(kappa)
    assert num_B.a > 0, f"{name}: 2*Delta - log(kappa) <= 0"
    delta_B = (p3 / kappa) * (num_B / (iv.mpf(1) + c_b)) ** 2
    delta_A = (p4 / kappa) * ((r_b / rho) ** 2) * m2

    eps_lo = min(delta_A.a, delta_B.a, delta_E.a)
    assert eps_lo >= target_eps.b, f"{name}: eps_lo={fmt_mp(eps_lo, 10)} < target={fmt_mp(target_eps.b, 10)}"

    print(
        f"[PASS] {name}\n"
        f"       delta_A >= {fmt_mp(delta_A.a, 7)}, delta_B >= {fmt_mp(delta_B.a, 7)}, "
        f"delta_E >= {fmt_mp(delta_E.a, 7)}\n"
        f"       eps_eff >= {fmt_mp(eps_lo, 8)} (target {fmt_mp(target_eps.b, 8)})"
    )
    return eps_lo


def main():
    print("=== Rigorous mpmath.iv (30 dps) Verification of Theorem XIII-C ===")

    # 1. h=3 (alpha=1/3, kappa=1)
    certify_regime(
        "h=3 (alpha=1/3, kappa=1)",
        alpha=r_iv(1, 3), kappa=r_iv(1, 1),
        rho=r_iv(3, 5), R=r_iv(99, 100), b=r_iv(7, 20), g_hi=r_iv(83, 100),
        p1=r_iv(38, 100), p3=r_iv(30, 100), p4=r_iv(28, 100),
        target_eps=r_iv(265955, 10**10),
    )

    # 2. h=3 (alpha=1/3, kappa=1.0001) + self-consistency check
    eps_h3 = certify_regime(
        "h=3 (alpha=1/3, kappa=1.0001)",
        alpha=r_iv(1, 3), kappa=r_iv(10001, 10000),
        rho=r_iv(3, 5), R=r_iv(99, 100), b=r_iv(7, 20), g_hi=r_iv(83, 100),
        p1=r_iv(38, 100), p3=r_iv(30, 100), p4=r_iv(28, 100),
        target_eps=r_iv(264416, 10**10),
    )
    eta3 = iv.mpf(2) / iv.mpf(3) * iv.mpf(eps_h3)
    kappa_req = iv.sqrt(iv.mpf(1) + iv.mpf(3) / iv.mpf(2) * eta3)
    assert kappa_req.b < r_iv(10001, 10000).a, "Self-consistency failed!"
    print(
        f"[PASS] h=3 self-consistency: eta_3 >= {fmt_mp(eta3.a, 8)}, "
        f"sqrt(1 + 3/2 * eta_3) <= {fmt_mp(kappa_req.b, 9)} < 1.0001"
    )

    # 3. h=2 (alpha=1/2, kappa=1)
    eps_h2 = certify_regime(
        "h=2 (alpha=1/2, kappa=1)",
        alpha=r_iv(1, 2), kappa=r_iv(1, 1),
        rho=r_iv(3, 5), R=r_iv(49, 50), b=r_iv(1, 4), g_hi=r_iv(4, 5),
        p1=r_iv(39, 100), p3=r_iv(29, 100), p4=r_iv(28, 100),
        target_eps=r_iv(364831, 10**10),
    )
    print(f"[PASS] h=2 GAP_2(1) >= {fmt_mp(2 * eps_h2, 8)}")

    # 4. alpha=1 (kappa=1)
    certify_regime(
        "alpha=1 (kappa=1)",
        alpha=r_iv(1, 1), kappa=r_iv(1, 1),
        rho=r_iv(43, 100), R=r_iv(9, 10), b=r_iv(1, 4), g_hi=r_iv(4, 5),
        p1=r_iv(24, 100), p3=r_iv(43, 100), p4=r_iv(29, 100),
        target_eps=r_iv(483528, 10**10),
    )

    print("ALL 4 REGIMES + SELF-CONSISTENCY CERTIFIED IN PURE MPMATH.IV (30 DPS).")


if __name__ == "__main__":
    main()
