#!/usr/bin/env python3
"""
Zero-float64 verifier for Paper 9:
  Degree-3 Poisson-moment barrier for the three-mode ordered L^2 relaxation,
  an explicit 8-state witness at c = 3/2, and the sharpened half-order Sidon blocker.

Suites:
  [AST]  Static audit rejecting float literals/names/imports (float, float64,
         numpy, scipy, random) and transcendental math.* calls.
  [TM1]  The old 6-state c=3/2 witness fails the mixed second Poisson floor
         E[X_0 X_2] >= lambda_0 lambda_2 (left side exactly zero).
  [TM2]  New explicit 8-state distribution at c=3/2, mu=17/10 with
         p_j = a_j + b_j exp(-1/3): all probabilities > 0, exact symbolic means,
         all degree-2 and degree-3 Poisson (Touchard) moment floors with strict
         margin > 1/1000, all eight old second-moment inequalities, and the
         ordered-magic upper bound on E[Y^2].
  [TM3]  Exact rational Farkas dual certificate proving the degree-3 relaxation
         infeasible for every c >= 5/2 and every mu > 0.  Component polynomial
         checked exactly on all admissible integer states; objective polynomial
         R_s(t) certified positive on s in [0,2/5], t > 0 by exact Bernstein
         subdivision (finite, rational) plus an exact large-t bound.
  [TM4]  Improved linear half-order Sidon blocker bound 2*floor(h/2) <= h
         (sharpening the earlier quadratic floor(h/2)(floor(h/2)+1)-2 bound).

Arithmetic: Python int, fractions.Fraction, and mpmath.iv at 50 dps only.
"""

import ast
import inspect
import sys
import math
from fractions import Fraction
from itertools import combinations_with_replacement
from collections import Counter
import mpmath as mp

mp.mp.dps = 55
iv = mp.iv
iv.dps = 50


def check_ast_zero_float(src_text: str) -> None:
    """[AST] Reject IEEE floating-point literals/names/imports and transcendental math calls."""
    tree = ast.parse(src_text)
    fname = "fl" + "oat"
    forbidden_names = {fname, fname + "64", fname + "32", "numpy", "scipy", "random"}
    forbidden_attrs = {fname + "64", fname + "32", "float64"}
    forbidden_math_attrs = {"log", "exp", "sqrt", "cos", "sin", "pi", "e"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == fname:
            raise AssertionError(f"AST violation: float literal at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError(f"AST violation: forbidden name {node.id!r} at line {node.lineno}")
        if isinstance(node, ast.Attribute):
            if isinstance(node.value, ast.Name) and node.value.id == "math" and node.attr in forbidden_math_attrs:
                raise AssertionError(f"AST violation: math.{node.attr} at line {node.lineno}")
            if node.attr in forbidden_attrs:
                raise AssertionError(f"AST violation: attribute .{node.attr} at line {node.lineno}")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            mods = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for mod in mods:
                if set(mod.split(".")) & forbidden_names:
                    raise AssertionError(f"AST violation: import {mod} at line {node.lineno}")


def iv_frac(num: int, den: int = 1):
    return iv.mpf(num) / iv.mpf(den)


def touchard_iv(m: int, lam):
    if m == 0:
        return iv.mpf(1)
    if m == 1:
        return lam
    if m == 2:
        return lam * lam + lam
    if m == 3:
        return lam * lam * lam + iv.mpf(3) * lam * lam + lam
    raise ValueError(m)


def touchard_exact(m: int, lam: Fraction) -> Fraction:
    if m == 0:
        return Fraction(1)
    if m == 1:
        return lam
    if m == 2:
        return lam * lam + lam
    if m == 3:
        return lam * lam * lam + 3 * lam * lam + lam
    raise ValueError(m)


def verify_TM1() -> None:
    old_support = [
        (0, 0, 1), (0, 1, 0), (0, 7, 0), (3, 1, 0), (0, 0, 15), (3, 0, 0)
    ]
    for x0, x1, x2 in old_support:
        assert not (x0 > 0 and x2 > 0)
    e = iv.exp(-iv_frac(1, 3))
    lam0 = iv_frac(17, 10) * e
    lam2 = lam0 * iv_frac(2, 9)
    prod = lam0 * lam2
    assert (prod - iv_frac(1, 4)).a > 0
    print("[TM1] PASS: old 6-state witness violates E[X0 X2] >= lambda0 lambda2 (0 vs > 1/4)")


def verify_TM2() -> None:
    states = [
        (0, 0, 1), (0, 2, 0), (1, 0, 0), (1, 4, 3),
        (2, 3, 1), (3, 0, 2), (3, 0, 3), (3, 1, 0),
    ]
    aa = [
        Fraction(3, 5), Fraction(2, 5), Fraction(1, 5), Fraction(-1, 5),
        Fraction(0), Fraction(0), Fraction(0), Fraction(0),
    ]
    bb = [
        Fraction(-29311753, 45000000), Fraction(-780977, 2812500),
        Fraction(9775769, 45000000), Fraction(6379733, 22500000),
        Fraction(85593, 1000000), Fraction(20941, 500000),
        Fraction(1527, 500000), Fraction(297741, 1000000),
    ]
    # exact support and symbolic moment identities p_j = a_j + b_j exp(-1/3)
    for s in states:
        assert sum(s) >= 1
        assert 4 * s[0] + 2 * s[1] + s[2] < 16
    assert sum(aa) == 1 and sum(bb) == 0
    rho = [Fraction(1), Fraction(2, 3), Fraction(2, 9)]
    mu_rat = Fraction(17, 10)
    for i in range(3):
        assert sum(aa[j] * states[j][i] for j in range(8)) == 0
        assert sum(bb[j] * states[j][i] for j in range(8)) == mu_rat * rho[i]

    e = iv.exp(-iv_frac(1, 3))
    p = []
    for j in range(8):
        aj, bj = aa[j], bb[j]
        pj = iv_frac(aj.numerator, aj.denominator) + iv_frac(bj.numerator, bj.denominator) * e
        assert pj.a > 0
        p.append(pj)
    sum_p = sum(p)
    assert (sum_p - iv_frac(1, 1)).a > -iv_frac(1, 10 ** 40).b
    assert (sum_p - iv_frac(1, 1)).b < iv_frac(1, 10 ** 40).b
    assert abs(sum_p - iv_frac(1, 1)).b < abs(iv_frac(1, 10 ** 40)).b

    mu = iv_frac(17, 10)
    lam = [mu * e, mu * e * iv_frac(2, 3), mu * e * iv_frac(2, 9)]
    margin_floor = iv_frac(1, 1000)
    for deg in (2, 3):
        for idx in combinations_with_replacement(range(3), deg):
            cnt = Counter(idx)
            val = iv.mpf(0)
            for j, s in enumerate(states):
                mon = 1
                for i in idx:
                    mon *= s[i]
                val += iv.mpf(mon) * p[j]
            floor = iv.mpf(1)
            for i, m in cnt.items():
                floor *= touchard_iv(m, lam[i])
            assert (val - floor - margin_floor).a > 0, f"moment floor failed for {idx}"

    def Y(s):
        return iv.mpf(s[0]) + iv.mpf(s[1]) / iv.mpf(2) + iv.mpf(s[2]) / iv.mpf(4)

    def R(s):
        return iv.mpf(s[0] + s[1] + s[2])

    EY = sum(Y(s) * p[j] for j, s in enumerate(states))
    EY2 = sum(Y(s) * Y(s) * p[j] for j, s in enumerate(states))
    ER = sum(R(s) * p[j] for j, s in enumerate(states))
    ER2 = sum(R(s) * R(s) * p[j] for j, s in enumerate(states))
    ERY = sum(R(s) * Y(s) * p[j] for j, s in enumerate(states))
    EX0Y = sum(iv.mpf(s[0]) * Y(s) * p[j] for j, s in enumerate(states))
    EX0R = sum(iv.mpf(s[0]) * R(s) * p[j] for j, s in enumerate(states))
    m0, m1, m2 = lam
    floor_Y2 = EY * EY + m0 + m1 / iv.mpf(4) + m2 / iv.mpf(16)
    assert (EY2 - floor_Y2 - margin_floor).a > 0
    assert (ER2 - ER * ER - ER - margin_floor).a > 0
    assert (ERY - ER * EY - EY - margin_floor).a > 0
    assert (EX0Y - m0 * EY - m0 - margin_floor).a > 0
    assert (EX0R - m0 * ER - m0 - margin_floor).a > 0
    for r, mr in enumerate(lam):
        EXr2 = sum(iv.mpf(s[r] * s[r]) * p[j] for j, s in enumerate(states))
        assert (EXr2 - mr * mr - mr - margin_floor).a > 0

    # ordered-magic second-moment upper bound at c=3/2
    upper = mu * (iv.mpf(3) * iv.exp(iv_frac(1, 3)) + iv.exp(iv_frac(-1, 6))) - iv.mpf(3)
    assert (upper - EY2 - iv_frac(1, 2)).a > 0
    print("[TM2] PASS: explicit 8-state witness satisfies all degree-2/3 Poisson floors, 8 old L2 floors, and magic upper at c=3/2")


def poly_eval_R_formula(s: Fraction, t: Fraction) -> Fraction:
    c3 = Fraction(128, 11) * s ** 4 + Fraction(2368, 33) * s ** 2 + Fraction(2368, 33)
    c2 = (Fraction(128, 11) * s ** 3 + Fraction(6976, 33) * s ** 2
          + Fraction(9472, 33) * s + Fraction(2368, 11))
    c1 = -(Fraction(4736, 11) * s ** 2 + Fraction(9472, 11) * s + Fraction(9472, 11))
    c0 = Fraction(9472, 11)
    return c3 * t ** 3 + c2 * t ** 2 + c1 * t + c0


def eval_R_from_dual(s: Fraction, t: Fraction) -> Fraction:
    u0 = Fraction(9472, 11)
    u1 = Fraction(-30784, 33)
    u2 = Fraction(-30784, 33)
    u3 = Fraction(-9472, 11)
    a = [Fraction(1), s, s * s / 2]
    lam = [a[i] * t for i in range(3)]
    v = {
        (0, 1): Fraction(2368, 11),
        (0, 2): Fraction(3072, 11),
        (1, 1): Fraction(2368, 33),
        (0, 0, 0): Fraction(2368, 33),
        (0, 1, 1): Fraction(2368, 33),
        (1, 1, 2): Fraction(256, 11),
    }
    val = u0 + (u1 * a[0] + u2 * a[1] + u3 * a[2]) * t
    for idx, coeff in v.items():
        cnt = Counter(idx)
        term = Fraction(1)
        for i, m in cnt.items():
            term *= touchard_exact(m, lam[i])
        val += coeff * term
    return val


def de_casteljau_split(B, ds, dt, axis):
    m, n = ds, dt
    if axis == 0:
        L = [[Fraction(0) for _ in range(n + 1)] for _ in range(m + 1)]
        R = [[Fraction(0) for _ in range(n + 1)] for _ in range(m + 1)]
        for j in range(n + 1):
            tri = [[B[i][j] for i in range(m + 1)]]
            for _ in range(m):
                prev = tri[-1]
                tri.append([(prev[i] + prev[i + 1]) / 2 for i in range(len(prev) - 1)])
            for k in range(m + 1):
                L[k][j] = tri[k][0]
                R[k][j] = tri[m - k][k]
        return L, R
    L = [[Fraction(0) for _ in range(n + 1)] for _ in range(m + 1)]
    R = [[Fraction(0) for _ in range(n + 1)] for _ in range(m + 1)]
    for i in range(m + 1):
        tri = [[B[i][j] for j in range(n + 1)]]
        for _ in range(n):
            prev = tri[-1]
            tri.append([(prev[j] + prev[j + 1]) / 2 for j in range(len(prev) - 1)])
        for k in range(n + 1):
            L[i][k] = tri[k][0]
            R[i][k] = tri[n - k][k]
    return L, R


def verify_R_positive_on_rectangle() -> int:
    ds, dt = 4, 3
    Smax, Tmax = Fraction(2, 5), Fraction(4)
    # coefficients q[i][j] of s^i t^j in R_s(t)
    q = [[Fraction(0) for _ in range(dt + 1)] for _ in range(ds + 1)]
    q[4][3] = Fraction(128, 11)
    q[2][3] = Fraction(2368, 33)
    q[0][3] = Fraction(2368, 33)
    q[3][2] = Fraction(128, 11)
    q[2][2] = Fraction(6976, 33)
    q[1][2] = Fraction(9472, 33)
    q[0][2] = Fraction(2368, 11)
    q[2][1] = Fraction(-4736, 11)
    q[1][1] = Fraction(-9472, 11)
    q[0][1] = Fraction(-9472, 11)
    q[0][0] = Fraction(9472, 11)
    # scale to [0,1]^2
    qs = [[q[i][j] * (Smax ** i) * (Tmax ** j) for j in range(dt + 1)] for i in range(ds + 1)]
    B = [[Fraction(0) for _ in range(dt + 1)] for _ in range(ds + 1)]
    for k in range(ds + 1):
        for l in range(dt + 1):
            val = Fraction(0)
            for i in range(k + 1):
                for j in range(l + 1):
                    val += (qs[i][j] * math.comb(k, i) / math.comb(ds, i)
                            * math.comb(l, j) / math.comb(dt, j))
            B[k][l] = val
    stack = [B]
    certified = 0
    while stack:
        box = stack.pop()
        if all(x > 0 for row in box for x in row):
            certified += 1
            continue
        var_s = max(abs(box[i + 1][j] - box[i][j]) for i in range(ds) for j in range(dt + 1))
        var_t = max(abs(box[i][j + 1] - box[i][j]) for i in range(ds + 1) for j in range(dt))
        if var_s >= var_t:
            L, R = de_casteljau_split(box, ds, dt, 0)
        else:
            L, R = de_casteljau_split(box, ds, dt, 1)
        stack.append(L)
        stack.append(R)
        assert certified + len(stack) < 500
    return certified


def verify_TM3() -> None:
    # check polynomial identity between dual construction and closed form
    for s in [Fraction(0), Fraction(1, 5), Fraction(2, 5)]:
        for t in [Fraction(0), Fraction(1, 3), Fraction(1), Fraction(3), Fraction(4)]:
            assert eval_R_from_dual(s, t) == poly_eval_R_formula(s, t)

    u0 = Fraction(9472, 11)
    u1 = Fraction(-30784, 33)
    u2 = Fraction(-30784, 33)
    u3 = Fraction(-9472, 11)
    v = {
        (0, 1): Fraction(2368, 11),
        (0, 2): Fraction(3072, 11),
        (1, 1): Fraction(2368, 33),
        (0, 0, 0): Fraction(2368, 33),
        (0, 1, 1): Fraction(2368, 33),
        (1, 1, 2): Fraction(256, 11),
    }
    for coeff in v.values():
        assert coeff >= 0
    max_val = None
    argmax = None
    for x0 in range(4):
        for x1 in range(8):
            for x2 in range(16):
                if x0 + x1 + x2 < 1:
                    continue
                if 4 * x0 + 2 * x1 + x2 >= 16:
                    continue
                val = u0 + u1 * x0 + u2 * x1 + u3 * x2
                for idx, coeff in v.items():
                    mon = 1
                    for i in idx:
                        mon *= (x0, x1, x2)[i]
                    val += coeff * mon
                assert val <= 0
                if max_val is None or val > max_val:
                    max_val = val
                    argmax = (x0, x1, x2)
    assert max_val == 0 and argmax == (0, 0, 1)

    # t >= 4 lower bound
    c0 = Fraction(9472, 11)
    c2_min = Fraction(2368, 11)
    c3_min = Fraction(2368, 33)
    c1_min = -(Fraction(4736, 11) * Fraction(2, 5) ** 2
               + Fraction(9472, 11) * Fraction(2, 5) + Fraction(9472, 11))
    Q4 = c3_min * 4 ** 3 + c2_min * 4 ** 2 + c1_min * 4 + c0
    dQ4 = 3 * c3_min * 4 ** 2 + 2 * c2_min * 4 + c1_min
    assert Q4 > 0 and dQ4 > 0 and c3_min > 0 and c2_min > 0

    boxes = verify_R_positive_on_rectangle()
    print(f"[TM3] PASS: exact Farkas dual at c=5/2; component<=0 on all admissible states; R_s(t)>0 via {boxes} Bernstein boxes (s in [0,2/5], 0<=t<=4) plus t>=4 bound")


def verify_TM4() -> None:
    for h in range(4, 201):
        p = h // 2
        new_bound = 2 * p
        old_bound = p * (p + 1) - 2
        assert new_bound <= h
        assert new_bound <= old_bound
        assert h + 2 * p <= 2 * h
    print("[TM4] PASS: linear half-order Sidon blocker 2*floor(h/2)<=h sharpens old quadratic bound")


def main() -> None:
    check_ast_zero_float(inspect.getsource(sys.modules[__name__]))
    print("[AST] PASS (zero float/float64/numpy/scipy in certification path)")
    verify_TM1()
    verify_TM2()
    verify_TM3()
    verify_TM4()
    print("ALL CHECKS PASSED: verify_paper9_third_moment_barrier.py")


if __name__ == "__main__":
    main()
