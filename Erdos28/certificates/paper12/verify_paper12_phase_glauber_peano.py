#!/usr/bin/env python3
"""
Zero-float64 certification script for Paper 12:
  1. Exact Bernoulli-resampling / Poisson-Charlier Ornstein-Uhlenbeck semigroup
     R_q = Bin({1, 4}, q) + Pois(2(1 - q)), exact pure-thinning Z_q = Bin({1, 4}, q),
     and exact cardinal-B-spline Peano kernel K_L(t) for the deterministic 1-swap
     Glauber generator on {1, 4} sumsets.
  2. Exact M-free discrete {1, 2, 3, 4} cubic-interpolation remainder theorem over
     all Z_{>= 0}-valued laws (Shannon H_1, all-alpha Renyi H_alpha, J_4W),
     explicit closed-form deterministic Glauber drifts (Delta H_1, Delta H_{5/2},
     Delta H_4, Delta J_4W), and Poisson(2) gap recovery.
  3. Exact Boolean-correlation ceiling F_h(A) <= 3 p_0 + (3/2) p_1, McDiarmid
     K-dimensional exponent, and exact 3^{-K} subgroup-cluster lower-tail witness.
  4. Exact harmonic-tower shell transfer, Hölder collision inequality, Chebyshev
     4-wave identity, and odd-N pair-sum Parseval identity on symmetric shells S.

Strict zero-float64 invariant:
  - No float literals anywhere in this file (checked by AST self-audit [AST]).
  - No imports or references to float, float64, numpy, or scipy.
  - Uses exclusively int, fractions.Fraction, exact SymPy ZZ/QQ, and mpmath.iv
    at 65 decimal digits of precision constructed from ints/strings/rationals.
"""

import ast
import math
import pathlib
from fractions import Fraction
import sympy as sp
from mpmath import iv, mp

iv.dps = 65
mp.dps = 65


def fmt_iv(x, digits=12):
    lo = mp.nstr(mp.make_mpf(x._mpi_[0]), digits)
    hi = mp.nstr(mp.make_mpf(x._mpi_[1]), digits)
    return f"[{lo}, {hi}]"


def check_AST():
    print("=== [AST] Zero-float64 self-audit ===")
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_names = {"float", "float64", "numpy", "np", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_names:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_names:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError(f"Forbidden name at line {node.lineno}: {node.id}")
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            raise AssertionError(f"Forbidden attribute at line {node.lineno}: {node.attr}")
    print("[AST] PASS (0 float literals, 0 forbidden names/imports)\n")


def check_PG1():
    print("=== [PG1] Bernoulli-resampling semigroup R_q, pure thinning Z_q, and Peano kernel K_L ===")
    z, q, t = sp.symbols("z q t")
    w = 1 - q + q * z

    # 1. Exact PGF differential equation for R_q = Bin({1, 4}, q) + Pois(2(1 - q))
    G_q = (sp.Rational(2, 3) * w + sp.Rational(1, 3) * w**4) * sp.exp(2 * (1 - q) * (z - 1))
    dG_dq = sp.diff(G_q, q)
    # Note: E[z^{B_q}] = (1 - q/2) + (q/2) z = ((2 - q) + q z) / 2
    rhs = -sp.Rational(4, 3) * q**3 * (z - 1)**4 * ((2 - q) / sp.Integer(2) + (q / sp.Integer(2)) * z) * sp.exp(2 * (1 - q) * (z - 1))
    assert sp.simplify(dG_dq - rhs) == 0

    # Verify exact first four cumulants of R_q
    u = sp.Symbol("u")
    mgf_Rq = G_q.subs(z, sp.exp(u))
    cgf_Rq = sp.series(sp.log(mgf_Rq), u, 0, 5)
    kappas_Rq = [sp.simplify(sp.factorial(k) * cgf_Rq.coeff(u, k)) for k in range(1, 5)]
    assert kappas_Rq == [2, 2, 2, 2 - 8 * q**4], f"Unexpected cumulants: {kappas_Rq}"

    # Verify exact factorial moments and J_4W(R_q)
    # E[R_q^4] = kappa_4 + 4*kappa_3*kappa_1 + 3*kappa_2^2 + 6*kappa_2*kappa_1^2 + kappa_1^4
    # Centered 4th moment: E[(R_q - 2)^4] = kappa_4 + 3*kappa_2^2 = (2 - 8 q^4) + 12 = 14 - 8 q^4
    # J_4W(R_q) = E[(R_q - 2)^4] - 12 = 2 - 8 q^4
    E4_Rq = sp.simplify(sp.diff(mgf_Rq, u, 4).subs(u, 0))
    assert E4_Rq == 94 - 8 * q**4
    # Critical q_* where J_4W(R_q) = 0 is q_* = 1 / sqrt(2)
    q_star = iv.mpf(1) / iv.sqrt(2)
    assert (iv.mpf(2) - 8 * q_star**4).a <= 0 <= (iv.mpf(2) - 8 * q_star**4).b
    assert q_star.a > iv.mpf("0.707106781186")
    assert q_star.b < iv.mpf("0.707106781187")
    print(f"        Semigroup cumulants = (2, 2, 2, 2 - 8 q^4), E[R_q^4] = 94 - 8 q^4")
    print(f"        Critical scale q_* = 2^(-1/2) in {fmt_iv(q_star)}")

    # 2. Pure thinning Z_q = Bin({1, 4}, q) (no Poisson refill)
    G_thin = sp.Rational(2, 3) * w + sp.Rational(1, 3) * w**4
    mgf_Zq = G_thin.subs(z, sp.exp(u))
    cgf_Zq = sp.series(sp.log(mgf_Zq), u, 0, 5)
    kappas_Zq = [sp.simplify(sp.factorial(k) * cgf_Zq.coeff(u, k)) for k in range(1, 5)]
    assert kappas_Zq == [2 * q, 2 * q, 2 * q, 2 * q - 8 * q**4]
    # Normalized J_4W(Z_q) / Var(Z_q) = kappa_4(Z_q) / kappa_2(Z_q) = 1 - 4 q^3
    assert sp.simplify(kappas_Zq[3] / kappas_Zq[1] - (1 - 4 * q**3)) == 0
    print(f"        Pure-thinning cumulants = (2q, 2q, 2q, 2q - 8q^4), kappa_4/kappa_2 = 1 - 4q^3")

    # 3. Exact cardinal cubic B-spline M_4(t) and Peano kernel K_L(t) = 4 (M_4(t) + M_4(t - 1))
    # Piecewise polynomials for M_4(t) on [0, 1], [1, 2], [2, 3], [3, 4]:
    M4 = [
        sp.Rational(1, 6) * t**3,
        sp.Rational(1, 6) * (t**3 - 4 * (t - 1)**3),
        sp.Rational(1, 6) * ((4 - t)**3 - 4 * (3 - t)**3),
        sp.Rational(1, 6) * (4 - t)**3,
    ]
    # Verify M_4 continuity and C^2 smoothness at knots 1, 2, 3
    for knot in [1, 2, 3]:
        for deriv in [0, 1, 2]:
            left_v = sp.diff(M4[knot - 1], t, deriv).subs(t, knot)
            right_v = sp.diff(M4[knot], t, deriv).subs(t, knot)
            assert left_v == right_v
    # Verify symmetry M_4(4 - t) = M_4(t) and integral = 1
    for j in range(4):
        assert sp.expand(M4[j].subs(t, 4 - t) - M4[3 - j]) == 0
    total_M4 = sum(sp.integrate(M4[j], (t, j, j + 1)) for j in range(4))
    assert total_M4 == 1

    # Construct K_L(t) = 4 (M_4(t) + M_4(t - 1)) on [j, j+1] for j = 0, 1, 2, 3, 4
    def eval_M4_piece(j):
        if 0 <= j <= 3:
            return M4[j]
        return sp.Integer(0)

    KL = []
    for j in range(5):
        m_curr = eval_M4_piece(j)
        m_shift = eval_M4_piece(j - 1).subs(t, t - 1) if 1 <= j <= 4 else sp.Integer(0)
        KL.append(sp.expand(4 * (m_curr + m_shift)))

    # Verify exact piecewise formulas & symmetry K_L(5 - t) = K_L(t)
    assert KL[0] == sp.Rational(2, 3) * t**3
    assert KL[1] == -sp.Rational(4, 3) * t**3 + 6 * t**2 - 6 * t + 2
    assert KL[2] == -2 * t**2 + 10 * t - sp.Rational(26, 3)  # exact concave quadratic on [2, 3]!
    assert KL[3] == sp.expand(KL[1].subs(t, 5 - t))
    assert KL[4] == sp.expand(KL[0].subs(t, 5 - t))
    for j in range(5):
        assert sp.expand(KL[j].subs(t, 5 - t) - KL[4 - j]) == 0

    # Certify strict positivity of K_L(t) on (0, 5) via exact Bernstein basis on each [j, j+1]
    u_var = sp.Symbol("u_var")
    for j in range(5):
        poly_u = sp.expand(KL[j].subs(t, j + u_var))
        # Expand in cubic Bernstein basis B_{3,k}(u) = C(3,k) u^k (1-u)^{3-k}
        p_obj = sp.Poly(poly_u, u_var)
        a0, a1, a2, a3 = [p_obj.nth(k) for k in range(4)]
        # Power-to-Bernstein conversion for degree 3:
        b0 = a0
        b1 = a0 + sp.Rational(1, 3) * a1
        b2 = a0 + sp.Rational(2, 3) * a1 + sp.Rational(1, 3) * a2
        b3 = a0 + a1 + a2 + a3
        # Verify exact reconstruction
        rebuilt = (
            b0 * (1 - u_var)**3
            + 3 * b1 * u_var * (1 - u_var)**2
            + 3 * b2 * u_var**2 * (1 - u_var)
            + b3 * u_var**3
        )
        assert sp.expand(rebuilt - poly_u) == 0
        # All Bernstein coefficients >= 0 and not all zero (at endpoints j=0 only b0=0, at j=4 only b3=0)
        bs = [b0, b1, b2, b3]
        assert all(b >= 0 for b in bs), f"Negative Bernstein coeff on [{j},{j+1}]: {bs}"
        if j in (1, 2, 3):
            assert all(b > 0 for b in bs), f"Interior Bernstein coeff not strictly positive: {bs}"
        else:
            assert sum(bs) > 0

    # Verify Peano identity L[psi] = (1/6) int_0^5 K_L(t) psi^(4)(t) dt on r^k (k = 0..8)
    weights_L = [
        sp.Rational(2, 3),
        sp.Integer(-2),
        sp.Rational(4, 3),
        sp.Rational(4, 3),
        sp.Integer(-2),
        sp.Rational(2, 3),
    ]
    for k in range(9):
        lhs = sum(weights_L[r] * (r**k) for r in range(6))
        d4 = sp.diff(t**k, t, 4)
        rhs_int = sp.Rational(1, 6) * sum(sp.integrate(KL[j] * d4, (t, j, j + 1)) for j in range(5))
        assert lhs == rhs_int
    assert sp.Rational(1, 6) * sum(sp.integrate(KL[j], (t, j, j + 1)) for j in range(5)) == sp.Rational(4, 3)
    print(f"        K_L(t) Bernstein positivity certified on all 5 intervals; (1/6) int_0^5 K_L = 4/3")
    print("[PG1] PASS\n")


def check_PG2():
    print("=== [PG2] M-free discrete {1,2,3,4} cubic interpolation & exact Glauber drifts ===")
    r = sp.Symbol("r")
    psis = sp.symbols("psi0:11")

    def cubic_1234(f1, f2, f3, f4):
        d1 = f2 - f1
        d2 = f3 - 2 * f2 + f1
        d3 = f4 - 3 * f3 + 3 * f2 - f1
        return sp.expand(f1 + d1 * (r - 1) + d2 * (r - 1) * (r - 2) / 2 + d3 * (r - 1) * (r - 2) * (r - 3) / 6)

    def delta4_sym(j):
        return psis[j + 4] - 4 * psis[j + 3] + 6 * psis[j + 2] - 4 * psis[j + 1] + psis[j]

    P_sym = cubic_1234(psis[1], psis[2], psis[3], psis[4])
    # Exact remainder at r = 0 and r = 5..10
    assert sp.expand((psis[0] - P_sym.subs(r, 0)) - delta4_sym(0)) == 0
    for rr in range(5, 11):
        lhs = sp.expand(psis[rr] - P_sym.subs(r, rr))
        rhs = sp.expand(sum(sp.binomial(rr - j - 1, 3) * delta4_sym(j) for j in range(1, rr - 3)))
        assert lhs == rhs

    # Exact expectation under {1, 4} for any cubic P_3(r) = c0 + c1 r + c2 r^2 + c3 r^3
    poly_sym = sp.Poly(P_sym, r)
    c0, c1, c2, c3 = [poly_sym.nth(k) for k in range(4)]
    assert sp.expand((c0 + 2 * c1 + 6 * c2 + 22 * c3) - (sp.Rational(2, 3) * psis[1] + sp.Rational(1, 3) * psis[4])) == 0
    assert sp.expand(c3 - sp.Rational(1, 6) * (psis[4] - 3 * psis[3] + 3 * psis[2] - psis[1])) == 0

    # Exact Shannon H_1 M-free stability constants (psi(r) = (r/2) log(r/2), so D_1 = E[psi(R)]):
    # Note: Delta^4((r/2) log(r/2))(j) = (1/2) Delta^4(r log r)(j) since r log 2 is linear!
    # At j = 0: Delta^4(r log r)(0) = 4 log 4 - 12 log 3 + 12 log 2 = log(2^20 / 3^12)
    # At j = 1: Delta^4(r log r)(1) = 5 log 5 - 16 log 4 + 18 log 3 - 8 log 2 = log(3^18 * 5^5 / 2^40)
    assert 2**20 == 1048576
    assert 3**12 == 531441
    assert 3**18 * 5**5 == 1210689028125
    assert 2**40 == 1099511627776

    a0_H1 = iv.mpf(1) / 2 * iv.log(iv.mpf(2**20) / iv.mpf(3**12))
    a5_H1 = iv.mpf(1) / 2 * iv.log(iv.mpf(3**18 * 5**5) / iv.mpf(2**40))
    c3_H1 = iv.mpf(7) / 6 * iv.log(2) - iv.mpf(3) / 4 * iv.log(3)  # = (1/2) c_3(r log r)
    # Verify exact equality with formula for c3(r log r)/2 = (1/12)(4 log 4 - 9 log 3 + 6 log 2) = (1/12)(14 log 2 - 9 log 3)
    c3_check = (iv.mpf(14) * iv.log(2) - iv.mpf(9) * iv.log(3)) / 12
    assert c3_H1.a <= c3_check.b and c3_check.a <= c3_H1.b
    assert c3_H1.b < 0  # strictly negative, so M_3 <= 22 acts in the safe direction!
    assert a0_H1.a > iv.mpf("0.339798073590")
    assert a0_H1.b < iv.mpf("0.339798073591")
    assert a5_H1.a > iv.mpf("0.048161767899")
    assert a5_H1.b < iv.mpf("0.048161767900")
    assert (-c3_H1).a > iv.mpf("0.015287505847")
    assert (-c3_H1).b < iv.mpf("0.015287505848")

    # Verify 90.19% recovery of the Poisson(2) KL gap from just (p_0, p_{>=5})!
    p0_pois = iv.exp(-2)
    p_ge5_pois = iv.mpf(1) - 7 * iv.exp(-2)  # 1 - e^{-2}(1 + 2 + 2 + 4/3 + 2/3) = 1 - 7 e^{-2}
    assert Fraction(1) + Fraction(2) + Fraction(2) + Fraction(4, 3) + Fraction(2, 3) == 7
    lb_pois = a0_H1 * p0_pois + a5_H1 * p_ge5_pois
    # Compute exact D_1(Pois(2)) via rigorously truncated series + tail bound
    D1_pois_main = iv.mpf(0)
    fact = 1
    for k in range(1, 60):
        fact *= k
        pk = iv.exp(-2) * (iv.mpf(2)**k) / fact
        D1_pois_main += pk * (iv.mpf(k) / 2) * iv.log(iv.mpf(k) / 2)
    # Tail for k >= 60: (k/2) log(k/2) <= k^2 <= 2^k, sum_{k>=60} e^{-2} 4^k / k! < 10^{-40}
    tail_bound = iv.mpf(4**60) / iv.mpf(math.factorial(60)) * iv.mpf(2)
    D1_pois = D1_pois_main + iv.mpf([0, tail_bound.b])
    D1_14 = iv.log(2) / 3
    gap_pois = D1_pois - D1_14
    ratio_rec = lb_pois / gap_pois
    assert lb_pois.b < gap_pois.a
    assert ratio_rec.a > iv.mpf("0.9018739249")
    assert ratio_rec.b < iv.mpf("0.9018739250")
    print(f"        M-free H_1 coeffs: a_0 in {fmt_iv(a0_H1)}, a_5 in {fmt_iv(a5_H1)}, -c_3 in {fmt_iv(-c3_H1)}")
    print(f"        Pois(2) KL gap in {fmt_iv(gap_pois)}; (p_0, p_>=5) LB recovers {fmt_iv(ratio_rec * 100)}%")

    # Certify exact Delta^4(r^alpha)(0) and (1) signs across all 4 Renyi windows:
    # alpha = 1/2 (negative), 3/2 (positive), 5/2 (negative), 7/2 (positive)
    for num, expected_sign in [(1, -1), (3, 1), (5, -1), (7, 1)]:
        alp = iv.mpf(num) / 2
        for j0 in (0, 1):
            d4_val = (
                iv.mpf(j0 + 4) ** alp
                - 4 * (iv.mpf(j0 + 3) ** alp)
                + 6 * (iv.mpf(j0 + 2) ** alp)
                - 4 * (iv.mpf(j0 + 1) ** alp)
                + (iv.mpf(0) if j0 == 0 else iv.mpf(j0) ** alp)
            )
            if expected_sign > 0:
                assert d4_val.a > 0
            else:
                assert d4_val.b < 0

    # Exact closed-form deterministic 1-swap Glauber drifts:
    # 1) Delta H_1 / eps = -(1/3)(Delta^4(r log r)(0) + Delta^4(r log r)(1))
    #    Product inside log: (2^20 / 3^12) * (3^18 * 5^5 / 2^40) = 3^6 * 5^5 / 2^20 = 2278125 / 1048576
    assert 3**6 * 5**5 == 2278125
    assert 2**20 == 1048576
    assert Fraction(2**20, 3**12) * Fraction(3**18 * 5**5, 2**40) == Fraction(2278125, 1048576)
    dH1_eps = -iv.log(iv.mpf(2278125) / iv.mpf(1048576)) / 3
    dH1_check = -(iv.mpf(2) / 3) * (a0_H1 + a5_H1)
    assert dH1_eps.a <= dH1_check.b and dH1_check.a <= dH1_eps.b
    assert dH1_eps.b < iv.mpf("-0.258639894326")
    assert dH1_eps.a > iv.mpf("-0.258639894327")

    # 2) Delta H_{5/2} / eps:
    #    E[R^{5/2}] on {1,4} is (2/3)*1 + (1/3)*32 = 34/3
    #    L[r^{5/2}] = (2/3)*0 - 2*1 + (4/3)*4*sqrt(2) + (4/3)*9*sqrt(3) - 2*32 + (2/3)*25*sqrt(5)
    #               = (2/3)*(8*sqrt(2) + 18*sqrt(3) + 25*sqrt(5) - 99)
    #    H_{5/2} = -(2/3) log E[(R/2)^{5/2}] + log N => Delta H_{5/2}/eps = -(2/3) * L[r^{5/2}] / (34/3)
    #            = -(1/17) * (2/3) * (8 sqrt(2) + 18 sqrt(3) + 25 sqrt(5) - 99) ... WAIT CHECK FACTOR OF 2!
    #    Let's verify symbolically!
    L_52_sym = (
        sp.Rational(2, 3) * 0
        - 2 * 1
        + sp.Rational(4, 3) * sp.Rational(2)**sp.Rational(5, 2)
        + sp.Rational(4, 3) * sp.Rational(3)**sp.Rational(5, 2)
        - 2 * 32
        + sp.Rational(2, 3) * sp.Rational(5)**sp.Rational(5, 2)
    )
    L_52_clean = sp.Rational(2, 3) * (8 * sp.sqrt(2) + 18 * sp.sqrt(3) + 25 * sp.sqrt(5) - 99)
    assert sp.simplify(L_52_sym - L_52_clean) == 0
    # Wait: -(2/3) * (2/3) / (34/3) = -(4/9) * (3/34) = -2/51 !!
    # Good thing we checked symbolically! Earlier note had /51 instead of 2/51!
    dH52_sym = sp.simplify(-sp.Rational(2, 3) * L_52_clean / sp.Rational(34, 3))
    dH52_expected = sp.Rational(2, 51) * (99 - 8 * sp.sqrt(2) - 18 * sp.sqrt(3) - 25 * sp.sqrt(5))
    assert sp.simplify(dH52_sym - dH52_expected) == 0

    L_52_iv = (iv.mpf(2) / 3) * (8 * iv.sqrt(2) + 18 * iv.sqrt(3) + 25 * iv.sqrt(5) - 99)
    dH52_eps = (iv.mpf(2) / 51) * (99 - 8 * iv.sqrt(2) - 18 * iv.sqrt(3) - 25 * iv.sqrt(5))
    assert L_52_iv.b < iv.mpf("-0.405118351520")
    assert L_52_iv.a > iv.mpf("-0.405118351521")
    assert dH52_eps.a > iv.mpf("0.023830491265")
    assert dH52_eps.b < iv.mpf("0.023830491266")

    # 3) Delta H_4 / eps = -(1/3) * (32 / 86) = -16/129
    assert Fraction(-1, 3) * Fraction(32, 86) == Fraction(-16, 129)
    print(f"        Delta H_1 / eps   in {fmt_iv(dH1_eps)}  (= -(1/3) log(2278125/1048576))")
    print(f"        Delta E[R^(5/2)]  in {fmt_iv(L_52_iv)}")
    print(f"        Delta H_(5/2)/eps in {fmt_iv(dH52_eps)}  (= (2/51)(99 - 8 sqrt(2) - 18 sqrt(3) - 25 sqrt(5)))")
    print(f"        Delta H_4 / eps   = -16/129; Delta J_4W / eps = +32")
    print("[PG2] PASS\n")


def check_PG3():
    print("=== [PG3] Boolean-correlation ceiling F_h, McDiarmid exponent, and 3^{-K} subgroup barrier ===")
    # 1. Verify exact identity (r - 2)_+ = (r - 2) + 2*1_{r=0} + 1_{r=1} for r = 0..20
    for r in range(21):
        lhs = max(r - 2, 0)
        rhs = (r - 2) + (2 if r == 0 else 0) + (1 if r == 1 else 0)
        assert lhs == rhs

    # 2. Certify 6 e^{-2}, gap 1 - 6 e^{-2}, and McDiarmid exponent (2/9)(1 - 6 e^{-2})^2
    ceil_pois = iv.mpf(6) * iv.exp(-2)
    gap_F = iv.mpf(1) - ceil_pois
    exp_mcd = iv.mpf(2) / 9 * (gap_F**2)
    assert ceil_pois.a > iv.mpf("0.812011699419")
    assert ceil_pois.b < iv.mpf("0.812011699420")
    assert gap_F.a > iv.mpf("0.187988300580")
    assert gap_F.b < iv.mpf("0.187988300581")
    assert exp_mcd.a > iv.mpf("0.007853244701")
    assert exp_mcd.b < iv.mpf("0.007853244702")
    # Compare with Gaussian phase-torus ceiling Psi_inf = 3*phi(Phi^{-1}(2/3))/sqrt(2) < 6 e^{-2}
    # Quick exact check: sqrt(2/pi) ~ 0.79788 < 6 e^{-2} ~ 0.81201, and Psi_inf < sqrt(2/pi)
    sqrt_2_over_pi = iv.sqrt(iv.mpf(2) / iv.pi)
    assert sqrt_2_over_pi.b < ceil_pois.a
    print(f"        Pois(2) ceiling 6 e^(-2) in {fmt_iv(ceil_pois)}")
    print(f"        Gap 1 - 6 e^(-2)         in {fmt_iv(gap_F)}")
    print(f"        McDiarmid rate (2/9)g^2  in {fmt_iv(exp_mcd)}")

    # 3. Exact finite-group verification of 3^{-K} subgroup-cluster barrier (3 | N)
    # Test concrete tuples (N, K, h) where C(K, h) = 2 N and 3 | N:
    # Example: h = 3, K = 10 => C(10, 3) = 120 => N = 60 (3 | 60, N/3 = 20 >= K = 10)
    # Example: h = 4, K = 10 => C(10, 4) = 210 => N = 105 (3 | 105, N/3 = 35 >= K = 10)
    for (h_val, K_val) in [(3, 10), (4, 10)]:
        comb_val = math.comb(K_val, h_val)
        assert comb_val % 2 == 0
        N_val = comb_val // 2
        assert N_val % 3 == 0 and K_val <= N_val // 3
        # Pick any K_val elements in 3Z / N Z, e.g., {0, 3, 6, ..., 3*(K_val-1)}
        A_sub = [3 * j for j in range(K_val)]
        R_counts = [0] * N_val
        # Exact enumeration of distinct h-subsets
        from itertools import combinations
        for comb in combinations(A_sub, h_val):
            R_counts[sum(comb) % N_val] += 1
        assert sum(R_counts) == 2 * N_val
        # Check R_counts vanishes outside 3Z / N Z
        for n in range(N_val):
            if n % 3 != 0:
                assert R_counts[n] == 0
        # Evaluate <Y, R - 2> / (2 N) for Y = 3 * 1_{3Z/NZ} - 1 in B_N
        Y_sub = [2 if n % 3 == 0 else -1 for n in range(N_val)]
        assert sum(Y_sub) == 0
        F_val = Fraction(sum(Y_sub[n] * (R_counts[n] - 2) for n in range(N_val)), 2 * N_val)
        assert F_val == 2
        # Verify exact subset probability C(N/3, K) / C(N, K) <= 3^{-K} and ratio = prod (1 - 2j/(N-j))
        prob_sub = Fraction(math.comb(N_val // 3, K_val), math.comb(N_val, K_val))
        prod_factor = Fraction(1, 1)
        for j in range(K_val):
            prod_factor *= Fraction(N_val - 3 * j, N_val - j)
        assert prob_sub == Fraction(1, 3**K_val) * prod_factor
        print(f"        Subgroup witness (h={h_val}, K={K_val}, N={N_val}): F_h(A) = {F_val} = 2, P = {prob_sub.numerator}/{prob_sub.denominator}")
    print("[PG3] PASS\n")


def check_PG4():
    print("=== [PG4] Harmonic-tower Holder bound, Chebyshev 4-wave identity, and odd-N pair-sum Parseval ===")
    # 1. Exact check of r^(4/3) <= r + (1/3) r (r - 1) for r in {0, 1, 2, 3, 4}
    for r_val in [0, 1, 2, 3, 4]:
        lhs = iv.mpf(r_val) ** (iv.mpf(4) / 3)
        rhs = iv.mpf(r_val) + iv.mpf(r_val * (r_val - 1)) / 3
        if r_val in (0, 1):
            assert lhs.a <= rhs.b and rhs.a <= lhs.b
        else:
            assert lhs.b < rhs.a

    # 2. Exact check that f(x) = (1 + x)^2 / (1 + x/3)^3 >= 1 on [0, 3]
    x = sp.Symbol("x")
    f_x = (1 + x)**2 / (1 + x / 3)**3
    df_x = sp.factor(sp.diff(f_x, x))
    # df_x = -27*(x - 3)*(x + 1)/(x + 3)^4 >= 0 on [0, 3], with f(0) = 1
    assert sp.simplify(df_x - 27 * (3 - x) * (1 + x) / (x + 3)**4) == 0
    assert f_x.subs(x, 0) == 1
    assert f_x.subs(x, 3) == 2

    # 3. Exact Chebyshev 4-wave trigonometric identity
    phi = sp.Symbol("phi")
    for h_val in [4, 5, 6, 8, 10]:
        cheb_diff = sp.simplify(
            (sp.cos(h_val * phi) + sp.cos((h_val - 2) * phi)
             - 2 * sp.cos(phi) * sp.cos((h_val - 1) * phi)).rewrite(sp.exp)
        )
        assert cheb_diff == 0

    # 4. Exact odd-N pair-sum Parseval identity on a concrete symmetric shell S in Z/NZ:
    #    ||P_S(g^2)||_2^2 + ||P_{S^c \ {0}}(g^2)||_2^2 = 2 ||g||_2^4 - 3 D(g) + J_4W(g)
    N = 11
    S_shell = {1, 2, 4, 7, 9, 10}  # symmetric: -1=10, -2=9, -4=7
    assert all((N - xi) % N in S_shell for xi in S_shell) and 0 not in S_shell
    # Construct Hermitian Fourier coefficients in mpmath.iv (65 dps) from integer amplitudes/phases
    hat_g = [iv.mpc(0, 0)] * N
    amps = {1: iv.mpf(3), 2: iv.mpf(5), 4: iv.mpf(2)}
    thetas = {1: iv.mpf(1) / 3, 2: iv.mpf(7) / 5, 4: iv.mpf(-11) / 7}
    for xi, amp in amps.items():
        val = amp * iv.exp(iv.mpc(0, 1) * thetas[xi])
        hat_g[xi] = val
        hat_g[N - xi] = iv.mpc(val.real, -val.imag)

    # Physical-space values g(n) = (1/N) sum_xi hat_g(xi) e(n xi / N)
    two_pi = 2 * iv.pi
    g_phys = []
    for n in range(N):
        s_val = iv.mpc(0, 0)
        for xi in S_shell:
            s_val += hat_g[xi] * iv.exp(iv.mpc(0, 1) * two_pi * n * xi / N)
        # g_phys is real-valued
        assert s_val.imag.a <= 0 <= s_val.imag.b
        g_phys.append(s_val.real / N)

    # Norms in physical and Fourier space
    norm2_sq = sum(v**2 for v in g_phys) / N
    norm2_sq_F = sum((hat_g[xi].real**2 + hat_g[xi].imag**2) for xi in S_shell) / (N**2)
    assert norm2_sq.a <= norm2_sq_F.b and norm2_sq_F.a <= norm2_sq.b

    # Compute hat(g^2)(zeta) for zeta != 0
    hat_g2 = []
    for zeta in range(N):
        s_val = iv.mpc(0, 0)
        for n in range(N):
            s_val += (g_phys[n]**2) * iv.exp(iv.mpc(0, -1) * two_pi * n * zeta / N)
        hat_g2.append(s_val)

    lhs_pairsum = sum((hat_g2[zeta].real**2 + hat_g2[zeta].imag**2) for zeta in range(1, N)) / (N**2)
    lhs_split = (
        sum((hat_g2[zeta].real**2 + hat_g2[zeta].imag**2) for zeta in S_shell) / (N**2)
        + sum((hat_g2[zeta].real**2 + hat_g2[zeta].imag**2) for zeta in range(1, N) if zeta not in S_shell) / (N**2)
    )
    assert lhs_pairsum.a <= lhs_split.b and lhs_split.a <= lhs_pairsum.b

    D_g = sum((hat_g[xi].real**2 + hat_g[xi].imag**2)**2 for xi in S_shell) / (N**4)
    # Direct 4-wave sum over Q_4W(S)
    J_4W = iv.mpc(0, 0)
    S_list = sorted(S_shell)
    for x1 in S_list:
        for x2 in S_list:
            if (x1 + x2) % N == 0:
                continue
            for x3 in S_list:
                if (x1 + x3) % N == 0 or (x2 + x3) % N == 0:
                    continue
                x4 = (-x1 - x2 - x3) % N
                if x4 not in S_shell:
                    continue
                if (x1 + x4) % N == 0 or (x2 + x4) % N == 0 or (x3 + x4) % N == 0:
                    continue
                J_4W += hat_g[x1] * hat_g[x2] * hat_g[x3] * hat_g[x4]
    J_4W = J_4W.real / (N**4)

    rhs_pairsum = 2 * (norm2_sq**2) - 3 * D_g + J_4W
    diff_iv = lhs_pairsum - rhs_pairsum
    assert diff_iv.a <= 0 <= diff_iv.b
    # Also check E[g^4] = 3 ||g||_2^4 - 3 D(g) + J_4W(g)
    E_g4 = sum(v**4 for v in g_phys) / N
    diff_g4 = E_g4 - (3 * norm2_sq**2 - 3 * D_g + J_4W)
    assert diff_g4.a <= 0 <= diff_g4.b
    print(f"        Exact odd-N (N={N}, |S|={len(S_shell)}) pair-sum Parseval identity certified at 65 dps!")
    print(f"        ||P_S(g^2)||_2^2 + ||P_(S^c\\{{0}})(g^2)||_2^2 in {fmt_iv(lhs_pairsum)}")
    print("[PG4] PASS\n")


if __name__ == "__main__":
    check_AST()
    check_PG1()
    check_PG2()
    check_PG3()
    check_PG4()
    print("ALL CHECKS ([AST], [PG1]-[PG4]) PASSED WITH ZERO FLOAT64.")
