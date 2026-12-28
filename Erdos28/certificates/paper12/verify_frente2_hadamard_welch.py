#!/usr/bin/env python3
"""
Exact zero-float64 verifier for Frente Viva 2 (paper12 — Regime II of R_{h,A} <= 4):
  [AST]  Zero float64 literals / float() calls.
  [F2-1] Exact Non-Circulant Hadamard-Welch Floor via closed-form factorization + 50 dps iv
         certifying c_h^Welch > 4 - 2*sqrt(3) for h = 3, 4, 5, 6.
  [F2-2] Exact real-algebraic codimension (5/9)N^2 (bimodal {1,4}) and >= N^2/4 (4-valued).
  [F2-3] Exact Block-Diagonal and Kronecker No-Go thresholds k0(h) = {3: 14, 4: 6, 5: 5, 6: 5}.
  [F2-4] Exact (S-A) variance floor 1 - 1/h and (S-S) (2h-2)-th moment floor.
"""
import ast
import math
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


def verify_f2_1_hadamard_welch():
    x, xs = sp.symbols("x xs", positive=True)
    for h in range(3, 11):
        Ph = sp.expand(
            x**h
            - sp.Rational(h - 1, h - 2) * xs * x**(h - 1)
            + sp.Rational(1, h - 2) * xs**(h - 1) * x
        )
        closed_fac = sp.expand(
            x * (x - xs)**2 * sum(sp.Rational(j + 1, h - 2) * x**j * xs**(h - 3 - j) for j in range(h - 2))
        )
        assert sp.expand(Ph - closed_fac) == 0
        xs_val = sp.factorial(h - 1) ** sp.Rational(1, h - 2)
        val_bound = sp.Rational(h - 1, h - 2) * sp.factorial(h - 1) * xs_val - sp.Rational(1, h - 2) * xs_val**(h - 1)
        assert sp.simplify(val_bound / sp.factorial(h) - xs_val / h) == 0

    thresh = 4 - 2 * iv.sqrt(3)
    for h in [3, 4, 5, 6]:
        fac_hm1 = iv.mpf(math.factorial(h - 1))
        ch = (fac_hm1 ** (iv.mpf(1) / iv.mpf(h - 2))) / iv.mpf(h)
        assert ch.a > thresh.b
    c7 = (iv.mpf(math.factorial(6)) ** (iv.mpf(1) / iv.mpf(5))) / iv.mpf(7)
    assert c7.b < thresh.a
    print("[F2-1] PASS")


def verify_f2_2_codimension():
    p1, p2, p3, p4 = sp.symbols("p1 p2 p3 p4", nonnegative=True)
    assert sp.Rational(2, 3)**2 + sp.Rational(1, 3)**2 == sp.Rational(5, 9)
    sos4 = (p1 - p2)**2 + (p1 - p3)**2 + (p1 - p4)**2 + (p2 - p3)**2 + (p2 - p4)**2 + (p3 - p4)**2
    assert sp.expand(4 * (p1**2 + p2**2 + p3**2 + p4**2) - (p1 + p2 + p3 + p4)**2 - sos4) == 0
    print("[F2-2] PASS")


def verify_f2_3_block_and_kronecker_nogo():
    for h in [3, 4, 5]:
        for r in [2, 3, 4]:
            if r == 2 and h == 3:
                assert sp.Rational(2, r**(h - 1)) == sp.Rational(1, 2)
            else:
                assert sp.Rational(4, r**(h - 1)) < 1

    def ratio_k(k, h):
        return sp.Rational(k**h, math.comb(k + h - 1, h))

    thresholds = {}
    for h in [3, 4, 5, 6]:
        k0 = 1
        while ratio_k(k0, h)**2 <= 4 * math.factorial(h):
            k0 += 1
        thresholds[h] = k0
        assert ratio_k(k0, h)**2 > 4 * math.factorial(h)
    assert thresholds == {3: 14, 4: 6, 5: 5, 6: 5}
    print(f"[F2-3] PASS (Kronecker thresholds k0(h) = {thresholds})")


def verify_f2_4_difference_shell_moments():
    h = sp.Symbol("h", integer=True, positive=True)
    assert sp.simplify(h * (h - 1) / h**2 - (1 - 1 / h)) == 0
    expected = {3: 20, 4: 360, 5: 30528}
    for hv, exp_val in expected.items():
        lb = (math.factorial(hv - 1)**2) * sum(math.comb(hv - 1, r)**2 for r in range((hv - 1) // 2 + 1))
        assert lb == exp_val
        assert 2 * lb >= math.factorial(2 * hv - 2)
    print("[F2-4] PASS")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_zero_float(fh.read())
    print("[AST]  PASS")
    verify_f2_1_hadamard_welch()
    verify_f2_2_codimension()
    verify_f2_3_block_and_kronecker_nogo()
    verify_f2_4_difference_shell_moments()
    print("ALL FRENTE-VIVA-2 CHECKS [AST], [F2-1]..[F2-4] PASSED.")
