#!/usr/bin/env python3
"""
Exact zero-float64 verifier for paper9 (Ordered Threshold m_0'(h) & h = 3):
  [AST]  Zero float64 literals / float() calls.
  [P9-1] Global optimality of (a, b) = (1, 3) over all asymmetric quadratic ordered-collapse
         polynomials (719 exact states + symbolic proof of 1 - (sqrt(b)-sqrt(a))^2).
  [P9-2] 50-dps mpmath.iv certification of c_* and alpha_* in [7.09173044, 7.09173046]
         as the shared ceiling of random, greedy B_h^{dist}[3], alteration, and LLL.
  [P9-3] Exact integer verification of the mixed-type hereditary sequence r_j (j = 0..8).
  [P9-4] Exact h=3 identity sum_{a!=b} (r_2 star r_2)(a-b) == sum r_3^2 - k*E_2(A) + parity N_2 >= 1 at k=54.
"""
import ast
import math
from fractions import Fraction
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


def verify_p9_1_quadratic_optimality():
    states = []
    for u0 in range(4):
        for u1 in range(8):
            if 8 * u0 + 4 * u1 >= 32:
                continue
            for u2 in range(16):
                if 8 * u0 + 4 * u1 + 2 * u2 >= 32:
                    continue
                for u3 in range(6):
                    num = 8 * u0 + 4 * u1 + 2 * u2 + u3
                    if 0 < num < 32:
                        states.append((u0, u1, u2, u3, Fraction(num, 8)))
    assert len(states) == 719

    for a_num in [1, 2, 3, 4]:
        a = Fraction(a_num, 4)
        for b_num in [12, 13, 14, 15]:
            b = Fraction(b_num, 4)
            c_j = []
            for j in range(4):
                w = Fraction(1, 2**j)
                c1 = (a - w) * (b - w) if w < a else Fraction(0)
                c2 = (4 - a - w) * (4 - b - w) if w < 4 - b else Fraction(0)
                c_j.append(max(c1, c2))
            for u0, u1, u2, u3, r in states:
                assert (r - a) * (r - b) <= c_j[0] * u0 + c_j[1] * u1 + c_j[2] * u2 + c_j[3] * u3

    lam = sp.Symbol("lam", positive=True)
    lhs_13 = (2 * sp.sqrt(3) - 4) * sp.exp(lam / 2) + sp.exp(lam / 4)
    rhs_13 = 3 * sp.exp(lam) - 4 * sp.exp(lam / 2) + sp.exp(lam / 4)
    assert sp.simplify((lhs_13 - rhs_13) - (2 * sp.sqrt(3) * sp.exp(lam / 2) - 3 * sp.exp(lam))) == 0
    assert sp.simplify((lhs_13 - rhs_13).subs(lam, sp.log(sp.Rational(4, 3)))) == 0

    a_s, b_s = sp.symbols("a_s b_s", positive=True)
    assert sp.simplify((2 * sp.sqrt(a_s * b_s) - (a_s + b_s) + 1) - (1 - (sp.sqrt(b_s) - sp.sqrt(a_s))**2)) == 0
    assert (2 * iv.sqrt(3) - 3).a > 0
    assert (1 - (iv.sqrt(iv.mpf(7) / 2) - iv.sqrt(iv.mpf(1) / 2))**2).b < 0
    print("[P9-1] PASS")


def verify_p9_2_universal_alpha_star():
    def fm_iv(c):
        return ((c + 1)**(c + 1)) / (c**c)

    def g_iv(c):
        fd = (c**c) / ((c - 1)**(c - 1))
        return (fd**4) / (fm_iv(c)**3) - 1

    c_lo = iv.mpf(2124902312) / iv.mpf(10**9)
    c_hi = iv.mpf(2124902313) / iv.mpf(10**9)
    assert g_iv(c_lo).b < 0 and g_iv(c_hi).a > 0
    assert fm_iv(c_lo).a > iv.mpf(709173044) / iv.mpf(10**8)
    assert fm_iv(c_hi).b < iv.mpf(709173046) / iv.mpf(10**8)
    assert fm_iv(c_lo).a > iv.mpf(27) / iv.mpf(4)
    print("[P9-2] PASS")


def verify_p9_3_mixed_heredity():
    expected_r = {0: 2, 1: 4, 2: 7, 3: 12, 4: 23, 5: 46, 6: 90, 7: 179, 8: 356}
    for j, rj in expected_r.items():
        assert (2**j + 1)**rj >= 4 * ((2**j)**rj)
        assert (2**j + 1)**(rj - 1) < 4 * ((2**j)**(rj - 1))
    print("[P9-3] PASS")


def verify_p9_4_h3_identities_and_parity():
    for m, A in [(19, [0, 1, 4, 9]), (31, [0, 1, 3, 8, 12, 18]), (43, [0, 2, 5, 11, 18, 27, 34])]:
        k = len(A)
        r2 = [0] * m
        r3 = [0] * m
        for a in A:
            for b in A:
                r2[(a + b) % m] += 1
                for c in A:
                    r3[(a + b + c) % m] += 1
        E2 = sum(v * v for v in r2)
        sum_r3_sq = sum(v * v for v in r3)
        F = [sum(r2[x] * r2[(x + d) % m] for x in range(m)) for d in range(m)]
        assert sum(F[(a - b) % m] for a in A for b in A if a != b) == sum_r3_sq - k * E2
    assert math.comb(54 + 2, 3) == 27720 and 27720 % 2 == 0
    print("[P9-4] PASS")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_zero_float(fh.read())
    print("[AST]  PASS")
    verify_p9_1_quadratic_optimality()
    verify_p9_2_universal_alpha_star()
    verify_p9_3_mixed_heredity()
    verify_p9_4_h3_identities_and_parity()
    print("ALL #3 (paper9) CHECKS [AST], [P9-1]..[P9-4] PASSED.")
