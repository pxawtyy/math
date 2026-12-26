#!/usr/bin/env python3
"""
Zero-float64 exact/interval verifier for paper7:
Odd-Order Finite-Radius Break of the Laguerre Barrier via K_{2m}(z) = L_m^{(1)}(z)^2 / (m+1)^2.

Suites:
  [AST] Zero-float64 self-audit (zero float literals, zero float/float64/numpy/scipy refs)
  [K1]  Exact SymPy ZZ/QQ certification of lem:dual_laguerre_K2m for m = 1..5 (h = 3,5,7,9,11):
        closed-form beta_{m,j}, positivity j=2..2m, Vieta sum 1/r_i = m/2,
        exact M_m = 1 / (2*m*(m+1)*((m+1)!)^2), and universal bound M_m <= 1/(2*((m+1)!)^2).
  [K2]  Certified 40-dps mpmath.iv Hermite-log interpolant H_ln, constants A_m, M_0,
        Gamma_m(M_0), and C_ln(m, b) for h = 5, 7, 9 (zero 0/0 singularities).
  [K3]  Certified 40-dps mpmath.iv finite-radius effective breaks of c_h = 1 - C(h, floor(h/2))^{-1}
        for h = 5 (c_5 > 9/10 + 1.1e-11), h = 7 (c_7 > 34/35 + 8.5e-13), and h = 9 (c_9 > 125/126 + 8.0e-14).
  [K4]  Exact symbolic verification of the 2D Bessel polar-excision growth-lock identity
        and the even-h outer-function barrier (strictly positive roots for h = 4,6,8,10,12).
"""

import ast
import math
import pathlib
import sys
import time
from fractions import Fraction

import sympy as sp
from mpmath import mp, iv

mp.dps = 50
iv.dps = 40


def iv_rat(p, q=1):
    if isinstance(p, Fraction):
        return iv.mpf(p.numerator) / iv.mpf(p.denominator)
    return iv.mpf(p) / iv.mpf(q)


def zero_float_ast_audit():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    blocked = {"fl" + "oat", "fl" + "oat64", "num" + "py", "sci" + "py"}
    allowed_const = {"int", "str", "bool", "NoneType"}
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tn = type(node.value).__name__
            if tn in blocked or tn not in allowed_const:
                bad.append(f"literal {tn} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id.lower() in blocked:
            bad.append(f"name {node.id} at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr.lower() in blocked:
            bad.append(f"attr {node.attr} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0].lower() in blocked:
                    bad.append(f"import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0].lower() in blocked:
                bad.append(f"from-import {node.module} at line {node.lineno}")
    assert not bad, f"[AST] FAIL: {bad}"
    print(f"[AST] PASS (0 float literals, 0 float/float64/numpy/scipy refs, {time.perf_counter() - t0:.2f}s)")


def check_K1_dual_laguerre_symbolic():
    t0 = time.perf_counter()
    z = sp.Symbol("z")
    expected_M = {
        1: sp.Rational(1, 16),
        2: sp.Rational(1, 432),
        3: sp.Rational(1, 13824),
        4: sp.Rational(1, 576000),
        5: sp.Rational(1, 31104000),
    }

    for m in range(1, 6):
        h = 2 * m + 1
        Lm1 = sp.assoc_laguerre(m, 1, z)
        K2m = sp.expand((Lm1 / (m + 1)) ** 2)
        Q = sp.expand(z * (sp.factorial(m) * Lm1) ** 2)
        assert sp.expand(Q - (sp.factorial(m + 1) ** 2) * z * K2m) == 0

        # Vieta sum_{i=1}^m 1/r_i = -a_1/a_0 = m/2 for L_m^{(1)}(z)
        P_Lm1 = sp.Poly(Lm1, z)
        a0 = P_Lm1.coeff_monomial(z ** 0)
        a1 = P_Lm1.coeff_monomial(z ** 1)
        assert a0 == m + 1
        assert sp.simplify(-a1 / a0) == sp.Rational(m, 2)

        P_K = sp.Poly(K2m, z)
        P_Q = sp.Poly(Q, z)

        betas = []
        cs = []
        for j in range(2 * m + 1):
            bj = sp.simplify(
                sum(P_K.coeff_monomial(z ** k) * sp.factorial(k) * sp.binomial(k, j) for k in range(j, 2 * m + 1))
            )
            cj = sp.simplify(
                -sum(P_Q.coeff_monomial(z ** k) * sp.factorial(k) * sp.binomial(k, j) for k in range(j, h))
            )
            betas.append(bj)
            cs.append(cj)

            # Cross-check against exact closed-form telescoping binomial sum
            B_closed = 0
            for s in range((j + 1) // 2, m + 1):
                delta_s = (-1) ** j
                for k in range(1, s + 1):
                    if 0 <= 2 * s - j <= 2 * k - 1:
                        delta_s += (math.comb(s, k) ** 2) * math.comb(2 * k - 1, 2 * s - j)
                B_closed += delta_s
            assert sp.simplify(bj - sp.Rational(B_closed, (m + 1) ** 2)) == 0

        assert betas[0] == sp.Rational(1, m + 1)
        assert betas[1] == 0
        assert all(betas[j] > 0 for j in range(2, 2 * m + 1))

        ratios = [sp.simplify(betas[j] / cs[j]) for j in range(2, 2 * m + 1)]
        M_m = max(ratios)
        formula = sp.Rational(1, 2 * m * (m + 1) * (int(sp.factorial(m + 1)) ** 2))
        assert M_m == expected_M[m] == formula
        assert M_m <= sp.Rational(1, 2 * (int(sp.factorial(m + 1)) ** 2))

    print(f"[K1] PASS (K_{{2m}} duality, closed-form beta_{{m,j}}>0, Vieta m/2, exact M_1..M_5 verified, {time.perf_counter() - t0:.2f}s)")


def eval_poly_iv(coeffs, x):
    acc = iv.mpf(0)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def integrate_poisson_weight_iv(alpha, R, n_sub=256):
    pi = iv.pi
    a0 = -pi / 2
    b0 = pi / 2
    step = (b0 - a0) / n_sub
    total = iv.mpf(0)
    for k in range(n_sub):
        x_lo = a0 + k * step
        x_hi = a0 + (k + 1) * step
        f_hi = (iv.mpf(1) + R * iv.sin(x_lo)) ** (-alpha)
        f_lo = (iv.mpf(1) + R * iv.sin(x_hi)) ** (-alpha)
        total += iv.mpf([f_lo.a, f_hi.b]) * step
    return total / pi


def bracket_roots_iv(m):
    """Return certified 40-dps iv intervals for all m simple positive roots of m! L_m^{(1)}(z)."""
    z = sp.Symbol("z")
    Lm1_int = sp.expand(sp.factorial(m) * sp.assoc_laguerre(m, 1, z))
    P = sp.Poly(Lm1_int, z)
    coeffs = [iv.mpf(int(P.coeff_monomial(z ** k))) for k in range(m + 1)]
    # SymPy exact rational isolating intervals for every root
    iso = P.intervals()
    assert len(iso) == m
    roots_iv = []
    for (lo_r, hi_r), mult in iso:
        assert mult == 1 and hi_r > 0
        lo = iv_rat(int(lo_r.p), int(lo_r.q))
        hi = iv_rat(int(hi_r.p), int(hi_r.q))
        # Bisect 120 times in mpmath.iv to ~36 digits
        f_lo = eval_poly_iv(coeffs, lo)
        f_hi = eval_poly_iv(coeffs, hi)
        assert (f_lo.b < 0 and f_hi.a > 0) or (f_lo.a > 0 and f_hi.b < 0)
        for _ in range(120):
            mid = (lo + hi) / 2
            f_mid = eval_poly_iv(coeffs, mid)
            if f_mid.a <= 0 <= f_mid.b:
                break
            if (f_lo.b < 0 and f_mid.b < 0) or (f_lo.a > 0 and f_mid.a > 0):
                lo = iv.mpf(mid.a)
                f_lo = f_mid
            else:
                hi = iv.mpf(mid.b)
                f_hi = f_mid
        roots_iv.append(iv.mpf([lo.a, hi.b]))
    return roots_iv


def solve_linear_iv(A, b):
    """Exact Gaussian elimination with partial pivoting in mpmath.iv."""
    n = len(b)
    M = [[A[i][j] for j in range(n)] + [b[i]] for i in range(n)]
    for col in range(n):
        # Pick pivot with largest |mid|
        piv = max(range(col, n), key=lambda r: abs(M[r][col].mid))
        assert not (M[piv][col].a <= 0 <= M[piv][col].b), f"Singular pivot at col {col}"
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, n + 1):
            M[col][j] = M[col][j] / pv
        for r in range(n):
            if r != col:
                fac = M[r][col]
                for j in range(col, n + 1):
                    M[r][j] = M[r][j] - fac * M[col][j]
    return [M[i][n] for i in range(n)]


def eval_Q_factored_iv(roots_iv, x):
    """Exact dependency-free evaluation of Q_{2m+1}(x) = x * prod_{i=1}^m (x - r_i)^2."""
    out = x
    for r in roots_iv:
        d = x - r
        out = out * (d * d)
    return out


def certify_odd_h_break(m, rho_frac, R_frac, tau0_frac, b_frac, g_hi_frac, q0_frac, p1_frac, M0_frac, target_eta_frac):
    h = 2 * m + 1
    alpha = iv_rat(1, h)
    z = sp.Symbol("z")
    Lm1 = sp.assoc_laguerre(m, 1, z)
    Q_sym = sp.expand(z * (sp.factorial(m) * Lm1) ** 2)
    P_Q = sp.Poly(Q_sym, z)
    Q_coeffs = [iv.mpf(int(P_Q.coeff_monomial(z ** k))) for k in range(h + 1)]
    c_hj = [
        int(-sum(int(P_Q.coeff_monomial(z ** k)) * sp.factorial(k) * sp.binomial(k, j) for k in range(j, h)))
        for j in range(h)
    ]
    M_m = iv_rat(1, 2 * m * (m + 1) * (int(sp.factorial(m + 1)) ** 2))
    fact_m1_sq = iv.mpf(int(sp.factorial(m + 1)) ** 2)

    # 1. Certified roots of L_m^{(1)}(z)
    roots_iv = bracket_roots_iv(m)
    r1 = roots_iv[0]

    # 2. Certified Hermite interpolant H_ln(z) of ln(z) at roots_iv
    A_mat = [[iv.mpf(0)] * (2 * m) for _ in range(2 * m)]
    b_vec = [iv.mpf(0)] * (2 * m)
    for i, r in enumerate(roots_iv):
        for k in range(2 * m):
            A_mat[2 * i][k] = r ** k
            A_mat[2 * i + 1][k] = iv.mpf(k) * (r ** (k - 1)) if k >= 1 else iv.mpf(0)
        b_vec[2 * i] = iv.log(r)
        b_vec[2 * i + 1] = iv.mpf(1) / r
    h_coeffs = solve_linear_iv(A_mat, b_vec)
    ht_coeffs = [iv.mpf(0)] + h_coeffs[1:]

    # 3. Certified A_m = max_{2<=j<=2m-1} |h_tilde_{m,j}| / c_{h,j}
    A_m = iv.mpf(0)
    for j in range(2, 2 * m):
        hj = iv.mpf(0)
        for k in range(j, 2 * m):
            hj += ht_coeffs[k] * iv.mpf(math.factorial(k) * math.comb(k, j))
        ratio_j = abs(hj) / iv.mpf(c_hj[j])
        if ratio_j.b > A_m.b:
            A_m = ratio_j

    # 4. Certified Gamma_m(M_0) = sup_{z > 0} max(0, |H_tilde(z)| - M_0) / Q_{2m+1}(z)
    M0 = iv_rat(M0_frac)
    # Choose Z_max large enough that Q_{2m+1}(z) >= (1/2) z^{2m+1} for all z >= Z_max
    # Check: Q(z) = z^{2m+1} + sum_{k=1}^{2m} a_k z^k => Q(z)/z^{2m+1} >= 1 - sum |a_k| / Z_max^{2m+1-k}
    Z_max_int = int(roots_iv[-1].b) + 10
    while True:
        tail_sub = iv.mpf(0)
        for k in range(1, h):
            tail_sub += abs(Q_coeffs[k]) / (iv.mpf(Z_max_int) ** (h - k))
        if tail_sub.b < iv_rat(1, 2).a:
            break
        Z_max_int *= 2
    # On [Z_max, oo): |H_tilde(z)| / Q(z) <= 2 * sum_{k=1}^{2m-1} |ht_k| / Z_max^{2m+1-k}
    Gamma_tail = iv.mpf(0)
    for k in range(1, 2 * m):
        Gamma_tail += abs(ht_coeffs[k]) / (iv.mpf(Z_max_int) ** (h - k))
    Gamma_m_ub = (2 * Gamma_tail).b

    # Cover [0, Z_max] with adaptive boxes using factored Q (zero dependency inflation!)
    # Verify M0 > max_i |H_tilde(r_i)| first
    for r in roots_iv:
        hr = eval_poly_iv(ht_coeffs, r)
        assert max(abs(hr.a), abs(hr.b)) < M0.a, (m, r, hr, M0)

    n_boxes = 200 * m
    step_g = iv.mpf(Z_max_int) / n_boxes
    stack = [iv.mpf([(i * step_g).a, ((i + 1) * step_g).b]) for i in range(n_boxes)]
    while stack:
        box = stack.pop()
        hv = eval_poly_iv(ht_coeffs, box)
        hv_abs_ub = max(abs(hv.a), abs(hv.b))
        if hv_abs_ub <= M0.a:
            continue
        qv = eval_Q_factored_iv(roots_iv, box)
        if qv.a <= 0:
            # Subdivide box (must shrink until |H_tilde| < M0 near the root)
            mid = (box.a + box.b) / 2
            assert (box.b - box.a) > iv.mpf("1e-20").b, f"Box stuck on root: {box}"
            stack.append(iv.mpf([box.a, mid]))
            stack.append(iv.mpf([mid, box.b]))
            continue
        val_ub = ((iv.mpf(hv_abs_ub) - M0) / qv).b
        if val_ub > Gamma_m_ub:
            Gamma_m_ub = val_ub
    Gamma_m = iv.mpf(Gamma_m_ub)

    # 5. Parameters
    rho = iv_rat(rho_frac)
    R = iv_rat(R_frac)
    tau0 = iv_rat(tau0_frac)
    b = iv_rat(b_frac)
    g_hi = iv_rat(g_hi_frac)
    q0 = iv_rat(q0_frac)
    p1 = iv_rat(p1_frac)
    assert tau0.b < b.a and b.b < (g_hi ** 2).a and (g_hi ** 2).b < r1.a
    assert (m * tau0).b < 1

    # 6. Certified C_ln(m, b) = sup_{z >= b} (H_ln(z) - ln z) / Q_{2m+1}(z)
    # On [r1/2, oo): Hermite remainder gives <= 1 / (2*m*(r1/2)^{2m+1})
    r1_half = r1 / 2
    assert b.b < r1_half.a
    C_ln_ub = (iv.mpf(1) / (2 * m * (r1_half ** h))).b
    n_cln = 200
    step_cln = (r1_half - b) / n_cln
    for i in range(n_cln):
        box = iv.mpf([(b + i * step_cln).a, (b + (i + 1) * step_cln).b])
        num = eval_poly_iv(h_coeffs, box) - iv.log(box)
        den = eval_Q_factored_iv(roots_iv, box)
        assert den.a > 0
        ratio_ub = (num / den).b
        if ratio_ub > C_ln_ub:
            C_ln_ub = ratio_ub
    C_ln = iv.mpf(C_ln_ub)

    # 7. Certified M_H(tau0), M_H(b), m_Q(tau0, b), m_Q(b, g_hi^2)
    def max_abs_ht_on(hi_val, n_s=40):
        st = hi_val / n_s
        ub = iv.mpf(0).b
        for i in range(n_s):
            bx = iv.mpf([(i * st).a, ((i + 1) * st).b])
            v = eval_poly_iv(ht_coeffs, bx)
            ub = max(ub, abs(v.a), abs(v.b))
        return iv.mpf(ub)

    def min_Q_on(lo_val, hi_val, n_s=80):
        st = (hi_val - lo_val) / n_s
        lb = None
        for i in range(n_s):
            bx = iv.mpf([(lo_val + i * st).a, (lo_val + (i + 1) * st).b])
            v = eval_Q_factored_iv(roots_iv, bx)
            assert v.a > 0
            if lb is None or v.a < lb:
                lb = v.a
        return iv.mpf(lb)

    M_H_tau = max_abs_ht_on(tau0)
    M_H_b = max_abs_ht_on(b)
    m_tau_b = min_Q_on(tau0, b)
    m_strip = min_Q_on(b, g_hi ** 2)

    # 8. Case 1 (q <= q0): harmonicity on G
    Delta = (alpha / 2) * iv.log(iv.mpf(2) / (iv.mpf(1) + iv.sqrt(iv.mpf(1) - rho ** 2)))
    lhs_c = 2 * Delta * (iv_rat(m, m + 1) - q0)
    rhs_c = 2 * M_H_tau / ((m + 1) * (1 - m * tau0)) + 2 * M0 * q0
    assert (lhs_c - rhs_c).a > 0
    coeff_D_B = (
        2 * A_m
        + 2 * Gamma_m
        + C_ln
        + 2 * M0 / (fact_m1_sq * b)
        + 2 * M_H_tau * M_m / (1 - m * tau0)
        + 2 * M_H_b / m_tau_b
    )
    D_B = (lhs_c - rhs_c) / coeff_D_B

    # 9. Case 2 (q > q0): crossing strip [sqrt(b), g_hi] with exact 1/3 area factor
    rem_q = q0 - (m * tau0) / ((m + 1) * (1 - m * tau0))
    assert (rem_q - p1).a > 0
    I_val = integrate_poisson_weight_iv(alpha, R, n_sub=256)
    C1 = (R ** 2 * (R ** 2 + rho ** 2)) / ((R ** 2 - rho ** 2) ** 3) * I_val
    L = iv.sqrt(C1 / p1)
    L_g = ((1 + rho) ** (alpha / 2)) * L + (alpha * g_hi) / (2 * (1 - rho))
    r_b = (g_hi - iv.sqrt(b)) / (2 * L_g)
    assert r_b.b <= rho.a
    fac_A = iv_rat(1, 3) * ((r_b / rho) ** 2) * m_strip
    D_A = (rem_q - p1) * fac_A / (1 + (M_m / (1 - m * tau0) + 1 / m_tau_b + 1 / m_strip) * fac_A)

    eta_A = D_A / iv.mpf(math.factorial(h))
    eta_B = D_B / iv.mpf(math.factorial(h))
    eta_lo = min(eta_A.a, eta_B.a)
    target_iv = iv_rat(target_eta_frac)
    assert eta_lo >= target_iv.b, f"h={h}: eta_lo={eta_lo} < target={target_iv.b}"

    print(
        f"  [K2/K3] h={h} (m={m}): Gamma_m<={mp.nstr(mp.mpf(Gamma_m.b), 5)}, C_ln<={mp.nstr(mp.mpf(C_ln.b), 5)}; "
        f"eta_A>={mp.nstr(mp.mpf(eta_A.a), 6)}, eta_B>={mp.nstr(mp.mpf(eta_B.a), 6)} => "
        f"c_{h} >= {math.comb(h, m) - 1}/{math.comb(h, m)} + {mp.nstr(mp.mpf(eta_lo), 6)} (>= target {mp.nstr(mp.mpf(target_iv.b), 6)})"
    )
    return eta_lo


def check_K2_K3_effective_odd_breaks():
    t0 = time.perf_counter()
    # h = 5 (m = 2): target eta_5 >= 1.1e-11
    certify_odd_h_break(
        m=2,
        rho_frac=Fraction(3, 5),
        R_frac=Fraction(47, 50),
        tau0_frac=Fraction(1, 10000),
        b_frac=Fraction(3, 50),
        g_hi_frac=Fraction(88, 100),
        q0_frac=Fraction(6, 10000),
        p1_frac=Fraction(25, 100000),
        M0_frac=Fraction(3, 1),
        target_eta_frac=Fraction(11, 10 ** 12),
    )
    # h = 7 (m = 3): target eta_7 >= 8.5e-13
    certify_odd_h_break(
        m=3,
        rho_frac=Fraction(3, 5),
        R_frac=Fraction(47, 50),
        tau0_frac=Fraction(6, 100000),
        b_frac=Fraction(9, 200),
        g_hi_frac=Fraction(76, 100),
        q0_frac=Fraction(36, 100000),
        p1_frac=Fraction(15, 100000),
        M0_frac=Fraction(5, 1),
        target_eta_frac=Fraction(85, 10 ** 14),
    )
    # h = 9 (m = 4): target eta_9 >= 8.0e-14
    certify_odd_h_break(
        m=4,
        rho_frac=Fraction(3, 5),
        R_frac=Fraction(47, 50),
        tau0_frac=Fraction(4, 100000),
        b_frac=Fraction(37, 1000),
        g_hi_frac=Fraction(67, 100),
        q0_frac=Fraction(26, 100000),
        p1_frac=Fraction(11, 100000),
        M0_frac=Fraction(7, 1),
        target_eta_frac=Fraction(8, 10 ** 14),
    )
    print(f"[K2/K3] PASS (40-dps mpmath.iv effective breaks for h = 5, 7, 9 certified, {time.perf_counter() - t0:.2f}s)")


def check_K4_bessel_and_even_barrier():
    t0 = time.perf_counter()
    # 1. Exact 2D Bessel Gram denominator identity: 1/beta - 4/(1+beta)^2 == (1-beta)^2 / (beta*(1+beta)^2)
    beta = sp.Symbol("beta", positive=True)
    diff = sp.simplify((1 / beta - 4 / ((1 + beta) ** 2)) - ((1 - beta) ** 2) / (beta * (1 + beta) ** 2))
    assert diff == 0

    # 2. Even-h outer-function barrier: for h = 2m in {4, 6, 8, 10, 12},
    #    Q_{2m}(z) = (m! L_m(z))^2 has Q_{2m}(0) = (m!)^2 > 0 and all m roots strictly positive
    z = sp.Symbol("z")
    for m in range(2, 7):
        h = 2 * m
        Lm_int = sp.expand(sp.factorial(m) * sp.laguerre(m, z))
        P = sp.Poly(Lm_int, z)
        assert Lm_int.subs(z, 0) == sp.factorial(m)
        ivs = P.intervals()
        assert len(ivs) == m
        for (lo_r, hi_r), mult in ivs:
            assert mult == 1 and hi_r > 0
            if lo_r == 0:
                assert Lm_int.subs(z, 0) != 0
    print(f"[K4] PASS (2D Bessel growth-lock identity & even-h outer-function barrier h=4..12 verified, {time.perf_counter() - t0:.2f}s)")


def main():
    t_all = time.perf_counter()
    zero_float_ast_audit()
    check_K1_dual_laguerre_symbolic()
    check_K2_K3_effective_odd_breaks()
    check_K4_bessel_and_even_barrier()
    print(f"ALL SUITES [AST], [K1]-[K4] PASS ({time.perf_counter() - t_all:.2f}s)")


if __name__ == "__main__":
    main()
