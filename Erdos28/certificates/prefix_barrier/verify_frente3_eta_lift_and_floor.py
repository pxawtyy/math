#!/usr/bin/env python3
"""
Exact zero-float64 verifier for Frente Viva 3 — Round 3:
  [AST]  Zero float64 literals / float() calls.
  [F3-7] Exact eta-lift transfer formula v_intra(eta, v_c) for 0 < eta <= 1/2,
         threshold v_c < 2, and spike-free 5-parabola / RP2 complete basis (mu < 12415).
  [F3-8] Exact Reflected-Singer formula v_intra^RS(eta) < 2 for all eta in (0, 1]
         (including both Singer-Sidon mutual-exclusion negative covariances) and
         exact Geometric-Ladder Floor min_{gamma > 1} pi*alpha^2*gamma/(1-gamma^{-1/2})^2 = 16*pi*alpha^2.
"""
import ast
import sympy as sp
from mpmath import iv

iv.dps = 50


def check_ast_zero_float(src_text):
    tree = ast.parse(src_text)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal: {node.value}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            raise AssertionError("Forbidden float() call")
    return True


def verify_f3_7_eta_lift_transfer():
    eta, vc, u = sp.symbols("eta vc u", positive=True)

    def var_from_probs(p0, p2, p4):
        mY = 2 * p2 + 4 * p4
        EY2 = 4 * p2 + 16 * p4
        return sp.Rational(1, 2) * (EY2 - mY**2) + sp.Rational(1, 4) * vc * mY**2

    I1 = sp.integrate(var_from_probs(1 - u, u, 0), (u, 0, 1))
    I2 = sp.integrate(var_from_probs(0, 1 - u, u), (u, 0, eta))
    I3a = sp.integrate(var_from_probs(0, 1 + u - 2 * eta, 2 * eta - u), (u, eta, 2 * eta))
    I3b = sp.integrate(var_from_probs(u - 2 * eta, 1 - u + 2 * eta, 0), (u, 2 * eta, 1))
    I4a = sp.integrate(var_from_probs(1 + u - 2 * eta, 2 * eta - u, 0), (u, 0, eta))
    I4b = sp.integrate(var_from_probs(1 - 2 * eta + u, 2 * eta - u, 0), (u, eta, 2 * eta))

    V_tot = sp.simplify(I1 + I2 + I3a + I3b + I4a + I4b)
    v_in = sp.simplify(V_tot / (1 + eta)**2)
    closed = 2 * (1 + 3 * eta**2 - 2 * eta**3) / (3 * (1 + eta)**2) + 2 * (1 + eta) * vc / 3
    assert sp.simplify(v_in - closed) == 0
    assert sp.simplify(sp.limit(closed, eta, 0) - sp.Rational(2, 3) * (1 + vc)) == 0
    assert sp.simplify(closed.subs(eta, sp.Rational(1, 2)) - (vc + sp.Rational(4, 9))) == 0
    assert closed.subs({eta: sp.Rational(1, 5), vc: sp.Rational(9, 5)}) == sp.Rational(439, 225)
    assert sp.Rational(439, 225) < 2
    assert closed.subs({eta: sp.Rational(1, 3), vc: sp.Rational(5, 3)}) == sp.Rational(211, 108)
    assert sp.Rational(211, 108) < 2

    gam = sp.Rational(6, 5)
    mu_5p = sp.simplify(sp.pi * 25 * gam / (1 - gam**(-sp.Rational(1, 2)))**2)
    assert sp.simplify(mu_5p - 180 * sp.pi * (11 + 2 * sp.sqrt(30))) == 0
    assert (180 * iv.pi * (11 + 2 * iv.sqrt(30))).b < iv.mpf(12415)
    print("[F3-7] PASS")


def verify_f3_8_reflected_singer_and_floor():
    eta = sp.Symbol("eta", positive=True)
    V1 = sp.Rational(4, 3)
    V2 = sp.Rational(4, 3)
    V3 = 2 * eta**2 - sp.Rational(2, 3) * eta**3
    V_mirror = (
        4 + 4 * eta**2 + sp.Rational(2, 3)
        + 4 * ((1 - eta)**2 / 2 - (1 - eta)**3 / 3)
        + (2 * eta**2 - sp.Rational(4, 3) * eta**3)
    )
    V_13 = (4 * eta + 4 * eta**2) - (4 * eta**2 - sp.Rational(4, 3) * eta**3)
    s = sp.Symbol("s", positive=True)
    cov_11_13 = -(sp.integrate((1 - s) * 2 * s, (s, 0, eta)) + sp.integrate((1 - s) * 2 * eta, (s, eta, 1)))
    assert sp.simplify(cov_11_13 + (eta - eta**2 + eta**3 / 3)) == 0
    cov_33_13 = -sp.integrate(s * 2 * (eta - s), (s, 0, eta))
    assert sp.simplify(cov_33_13 + eta**3 / 3) == 0

    V_exact = sp.simplify(V1 + V2 + V3 + V_mirror + V_13 + 2 * cov_11_13 + 2 * cov_33_13)
    v_RS = sp.simplify(V_exact / (eta + 2)**2)
    closed_RS = 2 * (-eta**3 + 12 * eta**2 + 3 * eta + 12) / (3 * (eta + 2)**2)
    assert sp.simplify(v_RS - closed_RS) == 0
    assert closed_RS.subs(eta, sp.Rational(1, 2)) == sp.Rational(131, 75)
    assert closed_RS.subs(eta, 1) == sp.Rational(52, 27)
    gap_RS = sp.simplify(2 - closed_RS)
    pos_num = 2 * eta * ((1 - eta) * (8 - eta) + 1)
    assert sp.simplify(gap_RS - pos_num / (3 * (eta + 2)**2)) == 0

    gam_s = sp.Symbol("gam_s", positive=True)
    C_RS = sp.sqrt(gam_s) * (sp.sqrt(gam_s) + 1) / (sp.sqrt(gam_s) - 1)
    mu_RS_1 = sp.simplify(sp.pi * (C_RS.subs(gam_s, 2))**2)
    assert sp.simplify(mu_RS_1 - 2 * sp.pi * (17 + 12 * sp.sqrt(2))) == 0
    assert (2 * iv.pi * (17 + 12 * iv.sqrt(2))).b < iv.mpf(214)

    t = sp.Symbol("t", positive=True)
    f_lad = t**4 / (t - 1)**2
    assert [c for c in sp.solve(sp.diff(f_lad, t), t) if c > 1] == [2]
    assert f_lad.subs(t, 2) == 16
    print("[F3-8] PASS")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_zero_float(fh.read())
    print("[AST]  PASS")
    verify_f3_7_eta_lift_transfer()
    verify_f3_8_reflected_singer_and_floor()
    print("ALL ROUND-3 CHECKS [AST], [F3-7]..[F3-8] PASSED.")
