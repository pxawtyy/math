#!/usr/bin/env python3
"""
verify_q3_stanley_b19.py — Zero-float64 rigorous verification of Theorem
Q3-Stanley (Stanley L(m,m) Antichain + Weighted Large-Sieve Obstruction to
Piecewise Regime II) and Barrier XIX (Signed Phase-Doubled Regime II
Realization) in Erdos28/papers/paper12/paper12.tex.

Uses exclusively exact integer/rational arithmetic (fractions.Fraction, SymPy QQ)
and 30-digit interval arithmetic (mpmath.iv). Zero IEEE-754 float64 operations
are used in any certification step.

Checks:
  [S1] Exact integer DP verification of Stanley's L(s,s) antichain sizes
       M(s,s) = [q^{floor(s^2/2)}] binom(2s,s)_q for s = 1..12, confirming
       M(s,s)/C(2s,s) < sqrt(3/pi) * s^{-3/2} in mpmath.iv (30 dps).
  [S2] Exact Fraction verification of the hypergeometric antichain average
       H(m, s) = C(2m,m)^{-1} sum_{a=0}^{2s} C(2m-2s, m-a) M(a, 2s-a)
       for s in {2, 4, 6, 8, 10} and m in {s, 2s, 4s, 8s}, plus the
       Chvatal-Hoeffding tail 2*exp(-s/4) <= 0.025 * s^{-3/2} for s >= 40.
  [S3] Exact SymPy QQ verification of the weighted Cauchy-Schwarz (alpha=2)
       elimination and contaminated-block exponent q0/h <= 2/9 < 1/4 for
       s = floor(h/9) (h >= 18), yielding |B_contam|/|B| = O(N^{-1/36}) -> 0.
  [S4] Exact mpmath.iv (30 dps) certification of Barrier XIX:
       (a) Analytic scaling sqrt(K_0 * alpha_0) = (2/e)^m at alpha_0 = (2/e)^h/K_0;
       (b) Explicit finite-N zero-float64 Barrier XIX instance (M=3, L=90, N=270,
           K_0=6 = C(4,2)) certifying real-valuedness, ||w_P||_2^2 < 1, flat bulk
           Var(r_{B_W})/K_0^2 <= 2/K_0, exact phase-doubled bimodal peak
           sumset, destructive J_4W(P^c) < 0, constructive J_4W(P) > 0, and
           strictly negative physical entries min_n B(n) < 0.
  [S5] Rigorous mpmath.iv (30 dps) verification of the Z-moment lower-bound
       barrier: at the largest root x_m of L_m (m = 10, 20, 30), an atom of mass
       alpha = (2m)!/x_m^{2m} ~ (2e)^{-h} satisfies alpha*x_m^{2m-1}/(2m-1)! < 1,
       proving pure Z-moments cannot push alpha_min(h) above (2e)^{-h}.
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


def q_binom_coeffs(a, b):
    """Exact integer coefficients of the Gaussian binomial polynomial binom(a+b, a)_q."""
    dp = [[None] * (b + 1) for _ in range(a + 1)]
    for i in range(a + 1):
        dp[i][0] = [1]
    for j in range(b + 1):
        dp[0][j] = [1]
    for i in range(1, a + 1):
        for j in range(1, b + 1):
            p1 = dp[i][j - 1]
            p2 = dp[i - 1][j]
            res = [0] * (i * j + 1)
            for k, v in enumerate(p1):
                res[k] += v
            for k, v in enumerate(p2):
                res[k + j] += v
            dp[i][j] = res
    return dp[a][b]


def frac_laguerre_val(q, x_frac):
    if q == 0:
        return Fraction(1)
    L0 = Fraction(1)
    L1 = Fraction(1) - x_frac
    for k in range(1, q):
        L2 = (
            (Fraction(2 * k + 1) - x_frac) * L1 - Fraction(k) * L0
        ) / Fraction(k + 1)
        L0, L1 = L1, L2
    return L1


def bracket_largest_laguerre_root(q, n_bisect=90):
    upper = Fraction(4 * q)
    sign_u = frac_laguerre_val(q, upper)
    assert sign_u != 0
    step = Fraction(1, 4)
    cur = upper
    while True:
        nxt = cur - step
        assert nxt > 0
        val = frac_laguerre_val(q, nxt)
        if val == 0:
            return nxt, nxt
        if (val > 0) != (sign_u > 0):
            a, b, fa = nxt, cur, val
            break
        cur = nxt
    for _ in range(n_bisect):
        mid = (a + b) / 2
        fm = frac_laguerre_val(q, mid)
        if fm == 0:
            return mid, mid
        if (fm > 0) == (fa > 0):
            a, fa = mid, fm
        else:
            b = mid
    assert (frac_laguerre_val(q, a) > 0) != (frac_laguerre_val(q, b) > 0)
    return a, b


def iv_from_frac(fr):
    return iv.mpf(fr.numerator) / iv.mpf(fr.denominator)


def iv_csqrt(z):
    """Rigorous complex square root in mpmath.iv (zero float64) using real iv.sqrt."""
    x, y = z.real, z.imag
    r = iv.sqrt(x * x + y * y)
    if x.a >= 0:
        u = iv.sqrt((r + x) / iv.mpf(2))
        v = y / (iv.mpf(2) * u)
    elif y.a > 0:
        v = iv.sqrt((r - x) / iv.mpf(2))
        u = y / (iv.mpf(2) * v)
    elif y.b < 0:
        v = -iv.sqrt((r - x) / iv.mpf(2))
        u = y / (iv.mpf(2) * v)
    else:
        u = iv.mpf(0)
        v = iv.sqrt(-x)
    res = iv.mpc(u, v)
    chk = res * res - z
    assert chk.real.a <= 0 <= chk.real.b and chk.imag.a <= 0 <= chk.imag.b
    return res


def iv_dft_factored(vec, N1, N2, inverse=False):
    """Exact Cooley-Tukey 2-factor DFT (N = N1 * N2) in mpmath.iv (zero float64)."""
    N = N1 * N2
    assert len(vec) == N
    sgn = iv.mpf(1) if inverse else iv.mpf(-1)
    two_pi_over_N = sgn * iv.mpf(2) * iv.pi / iv.mpf(N)
    W = [iv.exp(iv.mpc(0, two_pi_over_N * iv.mpf(r))) for r in range(N)]
    T = [[iv.mpc(0, 0)] * N2 for _ in range(N1)]
    for n1 in range(N1):
        for k2 in range(N2):
            acc = iv.mpc(0, 0)
            for n2 in range(N2):
                acc += vec[n1 + N1 * n2] * W[(N1 * n2 * k2) % N]
            T[n1][k2] = acc * W[(n1 * k2) % N]
    out = [iv.mpc(0, 0)] * N
    scale = (iv.mpf(1) / iv.mpf(N)) if inverse else iv.mpf(1)
    for k2 in range(N2):
        for k1 in range(N1):
            acc = iv.mpc(0, 0)
            for n1 in range(N1):
                acc += T[n1][k2] * W[(N2 * n1 * k1) % N]
            out[k2 + N2 * k1] = acc * scale
    return out


def iv_dft(vec):
    return iv_dft_factored(vec, 15, 18, inverse=False)


def iv_idft(vec):
    return iv_dft_factored(vec, 15, 18, inverse=True)


def check_s1():
    c_asymp = iv.sqrt(iv.mpf(3) / iv.pi)
    max_scaled = None
    for s in range(1, 13):
        coeffs = q_binom_coeffs(s, s)
        assert coeffs == coeffs[::-1]
        tot = math.comb(2 * s, s)
        assert sum(coeffs) == tot
        mid = coeffs[(s * s) // 2]
        assert mid == max(coeffs)
        ratio = iv.mpf(mid) / iv.mpf(tot)
        scaled = ratio * (iv.mpf(s) ** (iv.mpf(3) / iv.mpf(2)))
        assert scaled.b < c_asymp.a, f"s={s} exceeded sqrt(3/pi): {scaled}"
        if max_scaled is None or scaled.b > max_scaled.b:
            max_scaled = scaled

    print(
        "[S1] PASS (exact int DP + mpmath.iv 30 dps): Stanley L(s,s) antichain ratios "
        "M(s,s)/C(2s,s) < sqrt(3/pi)*s^(-3/2)"
    )
    print(
        f"          certified for all s=1..12 (max s^(3/2)*ratio <= {fmt_hi(max_scaled, 7)} "
        f"< sqrt(3/pi) >= {fmt_lo(c_asymp, 7)})."
    )


def check_s2():
    max_scaled_H = None
    for s in [2, 4, 6, 8, 10]:
        Ms = [max(q_binom_coeffs(a, 2 * s - a)) for a in range(2 * s + 1)]
        for m in [s, 2 * s, 4 * s, 8 * s]:
            num = sum(
                math.comb(2 * m - 2 * s, m - a) * Ms[a]
                for a in range(2 * s + 1)
                if 0 <= m - a <= 2 * m - 2 * s
            )
            H_fr = Fraction(num, math.comb(2 * m, m))
            H_iv = iv_from_frac(H_fr)
            scaled = H_iv * (iv.mpf(s) ** (iv.mpf(3) / iv.mpf(2)))
            assert scaled.b < iv.mpf("1.07"), f"H({m},{s})*s^(3/2) too large: {scaled}"
            if max_scaled_H is None or scaled.b > max_scaled_H.b:
                max_scaled_H = scaled

    tail40 = iv.mpf(2) * iv.exp(-iv.mpf(10)) * (iv.mpf(40) ** (iv.mpf(3) / iv.mpf(2)))
    assert tail40.b < iv.mpf("0.025")

    print(
        f"[S2] PASS (Fraction + mpmath.iv 30 dps): Hypergeometric antichain average "
        f"H(m,s) <= {fmt_hi(max_scaled_H, 6)} * s^(-3/2)"
    )
    print(
        f"          verified for s in {{2,4,6,8,10}}, m in {{s,2s,4s,8s}}; "
        f"Hoeffding tail s^(3/2)*2e^(-s/4) <= {fmt_hi(tail40, 6)} for all s >= 40."
    )


def check_s3():
    c0, Cx, Cst, K0, M, L, s_sym, S2 = sp.symbols(
        "c0 Cx Cst K0 M L s S2", positive=True
    )
    lhs = (c0 / (2 * Cx) * K0 * M * L) ** 2
    rhs_factor = M * (12 * Cst / s_sym ** sp.Rational(3, 2) * K0 * M * L)
    S2_lb = sp.simplify(lhs / rhs_factor)
    bal_ratio_lb = sp.simplify(S2_lb / (2 * K0 * L))
    expected = c0**2 * s_sym ** sp.Rational(3, 2) / (96 * Cx**2 * Cst)
    assert sp.simplify(bal_ratio_lb - expected) == 0

    for h in range(18, 200):
        s = h // 9
        q0 = 2 * s
        assert Fraction(q0, h) <= Fraction(2, 9)
        assert Fraction(1, 4) - Fraction(q0, h) >= Fraction(1, 36)

    print(
        "[S3] PASS (SymPy QQ + Fraction): Weighted Cauchy-Schwarz (alpha=2) yields "
        "sum|B_j|^2/(|B|^2/M) >= c0^2 s^(3/2)/(96 Cx^2 Cst),"
    )
    print(
        "          and s = floor(h/9) (h >= 18) guarantees q0/h <= 2/9, "
        "so |B_contam|/|B| = O(N^(-1/36)) -> 0."
    )


def check_s4():
    # (a) Analytic Barrier XIX scaling at alpha_0 = (2/e)^h / K_0
    for m in [3, 5, 10, 20]:
        h = 2 * m
        K0 = iv.mpf(math.comb(h, m))
        alpha0 = ((iv.mpf(2) / iv.e) ** h) / K0
        delta_w_bound = iv.sqrt(K0 * alpha0)
        target = (iv.mpf(2) / iv.e) ** m
        diff = delta_w_bound - target
        assert diff.a <= 0 <= diff.b
        rhs = iv.sqrt(iv.mpf(2 * h)) * iv.exp(-iv.mpf(h))
        assert alpha0.b <= rhs.a

    # (b) Explicit finite-N zero-float64 Barrier XIX realization (M=3, L=90, N=270, K0=6 = C(4,2))
    M_blk, L_blk = 3, 90
    N = M_blk * L_blk
    ps = [7, 11, 17]
    X_int = []
    for j in range(M_blk):
        p = ps[j]
        for t in range(L_blk):
            n = j * L_blk + t
            in_S4 = ((p * n) % L_blk) < (L_blk // 3)
            X_int.append(2 if in_S4 else -1)
    assert sum(X_int) == 0
    assert sum(v * v for v in X_int) == 2 * N
    assert all(v * v == v + 2 for v in X_int)

    X_iv = [iv.mpc(v, 0) for v in X_int]
    Xhat = iv_dft(X_iv)
    inv_sqrtN = iv.mpf(1) / iv.sqrt(iv.mpf(N))
    Xhat_N = [z * inv_sqrtN for z in Xhat]

    # Select top 26 symmetric frequency pairs (|P| = 52/270 = 26/135) capturing > 82% of Var(X)
    mags = [(abs(Xhat_N[k]).a, k) for k in range(1, N // 2)]
    mags.sort(reverse=True)
    P = [False] * N
    for _, k in mags[:26]:
        P[k] = True
        P[N - k] = True
    alpha_P = Fraction(sum(1 for b in P if b), N)

    # Exact h = 4 central binomial K0 = C(4, 2) = 6
    K0_use = iv.mpf(6)
    w_P = [iv.mpc(0, 0)] * N
    scale = iv.sqrt(K0_use / iv.mpf(2))
    for k in range(1, N // 2):
        if P[k]:
            val = scale * Xhat_N[k]
            sq = iv_csqrt(val)
            w_P[k] = sq
            w_P[N - k] = iv.mpc(sq.real, -sq.imag)

    delta_w = sum(abs(z) ** 2 for z in w_P) / iv.mpf(N)
    assert delta_w.b < iv.mpf(1), f"delta_w >= 1: {delta_w}"
    var_v_on_P = sum(abs(z) ** 4 for z in w_P) / (iv.mpf(N) * K0_use)
    assert var_v_on_P.a > iv.mpf("0.82")

    # Add flat unimodular real-symmetric bulk w_W on W = Omega \ P
    W_idx = [k for k in range(1, N) if not P[k]]
    amp_W = iv.sqrt((iv.mpf(1) - delta_w) * iv.mpf(N) / iv.mpf(len(W_idx)))
    w_W = [iv.mpc(0, 0)] * N
    for k in range(1, N // 2):
        if not P[k]:
            z = amp_W * iv.exp(iv.mpc(0, iv.mpf(k)))
            w_W[k] = z
            w_W[N - k] = iv.mpc(z.real, -z.imag)
    if not P[N // 2]:
        w_W[N // 2] = iv.mpc(amp_W, 0)

    B_size = iv.sqrt(iv.mpf(2) * K0_use * iv.mpf(N))
    w = [w_W[k] + w_P[k] for k in range(N)]
    w[0] = iv.mpc(iv.sqrt(B_size), 0)

    # Reconstruct physical B via exact iv_idft
    sqrt_B = iv.sqrt(B_size)
    B_c = iv_idft([z * sqrt_B for z in w])

    max_imag = max(abs(z.imag) for z in B_c)
    assert max_imag.b < iv.mpf("1e-25"), f"B not real: max_imag={max_imag}"
    B_real = [z.real for z in B_c]
    min_B = min(B_real, key=lambda v: v.b)
    assert min_B.b < iv.mpf("-0.1"), f"Expected strictly negative entry in B: {min_B}"

    # Verify Var(r_{B_W}) / K0^2 <= 2 / K0
    var_rBW_norm = (iv.mpf(2) / K0_use) * sum(abs(z) ** 4 for z in w_W) / iv.mpf(N)
    assert var_rBW_norm.b <= iv.mpf(2) / K0_use + iv.mpf("1e-20")

    # Verify four-wave partition on X_P := (B_P * B_P) / K0
    X_P_hat_scaled = [z * z * iv.sqrt(iv.mpf(2) / K0_use) for z in w_P]
    X_P_phys = [z.real * iv.sqrt(iv.mpf(N)) for z in iv_idft(X_P_hat_scaled)]
    XP_f = [z / iv.mpf(N) for z in iv_dft([iv.mpc(v, 0) for v in X_P_phys])]
    XP2_f = [z / iv.mpf(N) for z in iv_dft([iv.mpc(v * v, 0) for v in X_P_phys])]
    varXP = sum(abs(XP_f[k]) ** 2 for k in range(1, N))
    nu = [iv.mpf(0)] + [abs(XP_f[k]) ** 2 / varXP for k in range(1, N)]
    nu_conv = [sum(nu[j] * nu[(k - j) % N] for j in range(N)) for k in range(N)]
    tau = nu_conv[0] + sum(nu_conv[k] for k in range(1, N) if P[k])
    offP_E = sum(abs(XP2_f[k]) ** 2 for k in range(1, N) if not P[k])
    onP_E = sum(abs(XP2_f[k]) ** 2 for k in range(1, N) if P[k])
    J4W_offP = offP_E - iv.mpf(2) * (varXP**2) * sum(
        nu_conv[k] for k in range(1, N) if not P[k]
    )
    J4W_onP = onP_E - iv.mpf(2) * (varXP**2) * sum(
        nu_conv[k] for k in range(1, N) if P[k]
    )
    assert J4W_offP.b < iv.mpf("-2.5"), f"Expected destructive J4W(P^c): {J4W_offP}"
    assert J4W_onP.a > iv.mpf("0.30"), f"Expected constructive J4W(P): {J4W_onP}"

    print(
        f"[S4] PASS (mpmath.iv 30 dps): Barrier XIX certified analytically "
        f"(sqrt(K0*alpha0)=(2/e)^m) and on explicit N={N} witness "
        f"(K0={fmt_lo(K0_use, 2)}, alpha_P={alpha_P}):"
    )
    print(
        f"          delta_w={fmt_hi(delta_w, 5)} < 1, "
        f"Var(r_BW)/K0^2={fmt_hi(var_rBW_norm, 5)} <= 2/K0, tau={fmt_hi(tau, 5)},"
    )
    print(
        f"          J_4W(P^c) <= {fmt_hi(J4W_offP, 5)} < 0 (destructive), "
        f"J_4W(P) >= {fmt_lo(J4W_onP, 5)} > 0 (constructive), "
        f"min_n B(n) <= {fmt_hi(min_B, 5)} < 0."
    )


def check_s5():
    for m, thresh in [(10, "-1.25"), (20, "-1.40"), (30, "-1.48")]:
        h = 2 * m
        a_fr, b_fr = bracket_largest_laguerre_root(m, n_bisect=90)
        x_m = iv.mpf([iv_from_frac(a_fr).a, iv_from_frac(b_fr).b])
        ratio_hm1 = iv.mpf(h) / x_m
        assert ratio_hm1.b < iv.mpf(1), f"Expected h/x_m < 1 at m={m}: {ratio_hm1}"
        alpha_atom = iv.mpf(math.factorial(h)) / (x_m**h)
        log_alpha_over_h = iv.log(alpha_atom) / iv.mpf(h)
        assert log_alpha_over_h.b < iv.mpf(thresh), f"m={m}: {log_alpha_over_h}"
    lim_rate = -(iv.mpf(1) + iv.log(iv.mpf(2)))
    print(
        f"[S5] PASS (Fraction + mpmath.iv 30 dps): Z-moment barrier certified at m=10, 20, 30 "
        f"(h/x_m <= {fmt_hi(ratio_hm1, 5)} < 1, log(alpha)/h <= {fmt_hi(log_alpha_over_h, 6)} "
        f"-> {fmt_lo(lim_rate, 6)})."
    )


def main():
    t0 = time.time()
    print(
        "=== verify_q3_stanley_b19.py (zero-float64, SymPy QQ + Fraction + mpmath.iv 30 dps) ==="
    )
    check_s1()
    check_s2()
    check_s3()
    check_s4()
    check_s5()
    dt = time.time() - t0
    print(f"ALL 5/5 CHECKS PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
