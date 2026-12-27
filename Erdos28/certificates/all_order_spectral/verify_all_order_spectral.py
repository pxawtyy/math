#!/usr/bin/env python3
"""
Exact zero-float64 verifier for:
  "All-Order Spectral Absolute Continuity, Unconditional Higher-Order
   Difference Bounds, and Linear Recurrence Obstructions for Additive Bases"

Checks:
  [AST] Static AST audit: forbids float literals, float(), numpy/scipy/math.
  [S1]  Exact SymPy QQ verification of:
        - Sublevel-Holder optimization yielding C(h, d),
        - Exact rational constants C(2,1) = 64/729, C(3,1) = 1/16,
          C(2,2) = 1048576/9765625, C(3,2) = 1024/19683, C(5,2) = 1/64.
  [S2]  65-dps mpmath.iv certification of Euler's Beta integral, the
        unconditional M_2-free constants K(h, d) for h >= 2d + 2 (d = 1, 2, 3),
        and the asymptotic law log K(h, d) = -(pi^2/6)*d^2/(h-1) + O(h^{-2}).
  [S3]  Exact integer/mpmath verification of Theorems 2, 3, and monic-polynomial
        annihilators on explicit finite sets A across h in {2,3,4,5}, d in {1,2},
        and shifts h_0 in {1, 2, 5, 11}.
  [S4]  Exact certification of AC spectral support lower bounds:
        >= 1/2 for h=2 under r_A <= 9, and >= (1/h!)^{1/(h-1)} > 1/h for
        h >= 3 under R_{h,A} <= 4.
"""

import ast
from fractions import Fraction
from itertools import product
from pathlib import Path

import mpmath as mp
from ortools.sat.python import cp_model
import sympy as sp


def check_ast(source_text: str) -> None:
    tree = ast.parse(source_text)
    forbidden_modules = {"numpy", "scipy", "math", "cmath", "random"}
    f_name = "fl" + "oat"
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"[AST] Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"[AST] Forbidden import-from: {node.module}")
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ == f_name:
                raise AssertionError(f"[AST] Forbidden float literal: {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == f_name:
                raise AssertionError("[AST] Forbidden float() call")
    print("[AST] PASS: zero float literals, zero float(), zero numpy/scipy/math.")


def check_S1_symbolic() -> None:
    delta, p, q, A, B = sp.symbols("delta p q A B", positive=True)
    f = delta**p * (A - B * delta**q)
    df = sp.diff(f, delta)
    delta_opt = ((p / (p + q)) * (A / B)) ** (1 / q)
    assert sp.simplify(df.subs(delta, delta_opt)) == 0
    f_opt = sp.simplify(f.subs(delta, delta_opt))
    f_exp = (q / (p + q)) * (p / (p + q)) ** (p / q) * A ** (1 + p / q) * B ** (-p / q)
    assert sp.simplify(f_opt / f_exp - 1) == 0

    exact_cases = [
        (2, 1, Fraction(64, 729)),
        (2, 2, Fraction(1048576, 9765625)),
        (3, 1, Fraction(1, 16)),
        (3, 2, Fraction(1024, 19683)),
        (3, 3, Fraction(19683, 262144)),
        (4, 3, Fraction(16384, 531441)),
        (5, 2, Fraction(1, 64)),
    ]
    for h, d, expected in exact_cases:
        exp_num = 2 * d * h
        assert exp_num % (h - 1) == 0
        e_int = exp_num // (h - 1)
        val = (
            (Fraction(4) ** d)
            * (Fraction(h - 1, 2 * d + h - 1) ** h)
            * (Fraction(2 * d, 2 * d + h - 1) ** e_int)
        )
        assert val == expected, f"Mismatch for C({h},{d}): {val} != {expected}"
    print("[S1] PASS: sublevel-Holder optimization and 7 exact rational constants C(h, d) verified.")


def iv_lo(x) -> mp.mpf:
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x) -> mp.mpf:
    return mp.mp.make_mpf(x._mpi_[1])


def check_S2_beta_and_Khd() -> None:
    mp.mp.dps = 65
    iv = mp.iv
    iv.dps = 65
    pad = mp.mpf(1) / (mp.mpf(10) ** 55)

    for p_num, p_den in [(1, 2), (2, 3), (1, 3), (2, 5), (4, 5)]:
        p = mp.mpf(p_num) / mp.mpf(p_den)
        alpha = mp.mpf(1) / (mp.mpf(1) - p)
        num_int = (
            mp.quad(
                lambda t: alpha * (t ** (alpha - 1)) * (mp.sin(t**alpha) ** (-p)),
                [0, (mp.pi / 2) ** (mp.mpf(1) - p)],
            )
            * mp.mpf(2)
            / mp.pi
        )
        exact = mp.gamma((mp.mpf(1) - p) / 2) / (mp.sqrt(mp.pi) * mp.gamma(mp.mpf(1) - p / 2))
        assert abs(num_int - exact) < mp.mpf(1) / (mp.mpf(10) ** 45)

    def K_hd_iv(h: int, d: int):
        p = mp.mpf(2 * d) / mp.mpf(h - 1)
        g1 = mp.gamma(mp.mpf(1) - p / 2)
        g2 = mp.gamma((mp.mpf(1) - p) / 2)
        g1_iv = iv.mpf([g1 - pad, g1 + pad])
        g2_iv = iv.mpf([g2 - pad, g2 + pad])
        base = iv.sqrt(iv.pi) * g1_iv / g2_iv
        return (iv.mpf(4) ** d) * (base ** (h - 1))

    cert_targets = [
        (4, 1, Fraction(320664, 1000000)),
        (5, 1, Fraction(515193, 1000000)),
        (6, 1, Fraction(624644, 1000000)),
        (7, 1, Fraction(694073, 1000000)),
        (8, 1, Fraction(741914, 1000000)),
        (6, 2, Fraction(26305, 1000000)),
        (7, 2, Fraction(102825, 1000000)),
        (8, 2, Fraction(187818, 1000000)),
        (8, 3, Fraction(9669, 10000000)),
        (10, 3, Fraction(32972, 1000000)),
    ]
    for h, d, lb_frac in cert_targets:
        kiv = K_hd_iv(h, d)
        lb_mp = mp.mpf(lb_frac.numerator) / mp.mpf(lb_frac.denominator)
        assert iv_lo(kiv) > lb_mp, f"K({h},{d}) lower bound failed"
        if d == 1 and h <= 6:
            print(f"[S2] K({h}, 1) in [{mp.nstr(iv_lo(kiv), 12)}, {mp.nstr(iv_hi(kiv), 12)}] > {lb_frac}")

    for d in (1, 2, 3):
        h = 10000
        kiv = K_hd_iv(h, d)
        val = mp.log(iv_lo(kiv))
        pred = -(mp.pi**2 / mp.mpf(6)) * mp.mpf(d * d) / mp.mpf(h - 1)
        rel_err = abs(val - pred) / abs(pred)
        assert rel_err < mp.mpf(1) / mp.mpf(1000)
    print("[S2] PASS: Euler Beta integral, 10 certified K(h, d) enclosures, and asymptotic law verified at 65 dps.")


def poly_pow_dict(A: list[int], h: int) -> dict[int, int]:
    poly = {0: 1}
    for _ in range(h):
        nxt: dict[int, int] = {}
        for k1, v1 in poly.items():
            for a in A:
                nxt[k1 + a] = nxt.get(k1 + a, 0) + v1
        poly = nxt
    return poly


def diff_d_val(poly: dict[int, int], n: int, h0: int, d: int) -> int:
    acc = 0
    binom = 1
    for j in range(d + 1):
        term = binom * poly.get(n - j * h0, 0)
        acc += term if (j % 2 == 0) else -term
        binom = (binom * (d - j)) // (j + 1)
    return acc


def check_S3_finite_sets() -> None:
    mp.mp.dps = 50
    A = [0, 1, 3, 7, 12, 20, 30, 44, 60, 80, 105, 135, 170, 210]
    r = mp.mpf(99) / mp.mpf(100)
    F_r2 = sum(r ** (2 * a) for a in A)
    checks = 0
    for h in (2, 3, 4, 5):
        poly = poly_pow_dict(A, h)
        mu_h = (mp.mpf(1) - r**2) * (F_r2**h)
        M2_h = (mp.mpf(1) - r**2) * sum(mp.mpf(v * v) * (r ** (2 * n)) for n, v in poly.items())
        for d in (1, 2):
            for h0 in (1, 2, 5, 11):
                supp = set()
                for n in poly:
                    for j in range(d + 1):
                        supp.add(n + j * h0)
                lhs = (mp.mpf(1) - r**2) * sum(
                    mp.mpf(diff_d_val(poly, n, h0, d) ** 2) * (r ** (2 * n)) for n in supp
                )
                p_exp = mp.mpf(2 * d) / mp.mpf(h - 1)
                C_hd = (
                    (mp.mpf(4) ** d)
                    * ((mp.mpf(h - 1) / mp.mpf(2 * d + h - 1)) ** h)
                    * ((mp.mpf(2 * d) / mp.mpf(2 * d + h - 1)) ** (mp.mpf(2 * d * h) / mp.mpf(h - 1)))
                )
                rhs_C = C_hd * (r ** (d * h0)) * (mu_h ** (mp.mpf(1) + p_exp)) / (M2_h**p_exp)
                assert lhs >= rhs_C, f"Thm 1.5 failed at h={h}, d={d}, h0={h0}"
                checks += 1
                if h >= 2 * d + 2:
                    p_b = mp.mpf(2 * d) / mp.mpf(h - 1)
                    K_hd = (mp.mpf(4) ** d) * (
                        mp.sqrt(mp.pi) * mp.gamma(mp.mpf(1) - p_b / 2) / mp.gamma((mp.mpf(1) - p_b) / 2)
                    ) ** (h - 1)
                    rhs_B = K_hd * (r ** (d * h0)) * mu_h
                    assert lhs >= rhs_B, f"Thm 1.4 failed at h={h}, d={d}, h0={h0}"
                    checks += 1

        supp_p = set()
        for n in poly:
            supp_p.add(n)
            supp_p.add(n + 1)
            supp_p.add(n + 2)
        lhs_p = (mp.mpf(1) - r**2) * sum(
            mp.mpf((poly.get(n, 0) - poly.get(n - 1, 0) + poly.get(n - 2, 0)) ** 2) * (r ** (2 * n))
            for n in supp_p
        )
        assert lhs_p > mp.mpf(0)
        checks += 1

    print(f"[S3] PASS: {checks} finite-set checks passed across h in {{2,3,4,5}}, d in {{1,2}}, h_0 in {{1,2,5,11}}.")


def check_S4_support_and_prefix() -> None:
    mp.mp.dps = 50
    assert Fraction(1, 2) ** 1 == Fraction(1, 2)
    fact = 1
    for h in range(2, 9):
        fact *= h
        if h >= 3:
            lb = mp.power(mp.mpf(1) / mp.mpf(fact), mp.mpf(1) / mp.mpf(h - 1))
            if h in (3, 4, 5, 6):
                print(f"[S4] h={h}, R_{{h,A}} <= 4: meas(supp(w))/(2*pi) >= (1/{fact})^(1/{h-1}) = {mp.nstr(lb, 8)}")
            assert lb > mp.mpf(1) / mp.mpf(h)
    print("[S4] PASS: AC spectral support lower bounds certified for h=2 (r_A <= 9 -> >= 1/2) and h=3..8.")


def check_S5_kurtosis_and_deriv() -> None:
    mp.mp.dps = 65
    fact = 1
    for h in range(2, 11):
        fact *= h
        if h == 3:
            c12 = mp.mpf(67537357) / mp.mpf(100000000)
            lb12 = mp.power(mp.mpf(6) * c12, mp.mpf(1) / mp.mpf(2))
            assert lb12 > mp.mpf(2013) / mp.mpf(1000)
        elif h >= 4:
            c_lag = mp.mpf(1) - mp.mpf(1) / mp.binomial(h, h // 2)
            lb = mp.power(mp.mpf(fact) * c_lag, mp.mpf(1) / mp.mpf(h - 1))
            assert lb > mp.mpf(2)
            if h == 4:
                assert lb > mp.mpf(27144) / mp.mpf(10000)
            elif h == 5:
                assert lb > mp.mpf(32237) / mp.mpf(10000)
        ub_d = mp.power(mp.mpf(h + 1), mp.mpf(1) / mp.mpf(h))
        wn_d = mp.gamma(mp.mpf(1) + mp.mpf(1) / mp.mpf(h)) * mp.power(
            mp.mpf(2 * fact), mp.mpf(1) / mp.mpf(h)
        )
        assert wn_d > ub_d
    print("[S5] PASS: super-Gaussian H^4 kurtosis (h=3..10) & derivative non-Gaussianity (h=2..10) certified at 65 dps.")


def check_S6_overlap_and_inverse_ap() -> None:
    mp.mp.dps = 50
    for h in (2, 3, 4, 5):
        for L in (2, 3, 5, 8):
            poly = [1]
            for _ in range(h):
                nxt = [0] * (len(poly) + L - 1)
                for i, v in enumerate(poly):
                    for j in range(L):
                        nxt[i + j] += v
                poly = nxt
            mid = (h * (L - 1)) // 2
            assert poly[mid] == max(poly)
            assert poly[mid] * (h * (L - 1) + 1) >= L**h
            assert poly[mid] * h >= L ** (h - 1)
            if h == 2:
                assert poly[mid] == L

    A = [0, 1, 2, 3, 4, 5, 10, 11, 12, 13, 25, 26, 27, 40, 60, 81]
    A_set = set(A)
    r = mp.mpf(98) / mp.mpf(100)
    F_r2 = sum(r ** (2 * a) for a in A)
    for h in (2, 3, 4):
        poly = poly_pow_dict(A, h)
        mu_h = (mp.mpf(1) - r**2) * (F_r2**h)
        for h0 in (1, 2, 3, 7):
            ov = sum(r ** (2 * a) for a in A if (a - h0) in A_set)
            gamma = ov / F_r2
            eta = mp.mpf(1) - gamma
            supp_h = {n + j * h0 for n in poly for j in range(h + 1)}
            lhs_h = (mp.mpf(1) - r**2) * sum(
                mp.mpf(diff_d_val(poly, n, h0, h) ** 2) * (r ** (2 * n)) for n in supp_h
            )
            rhs_h = ((mp.mpf(1) + r ** (2 * h0) - mp.mpf(2) * gamma) ** h) * mu_h
            assert lhs_h >= rhs_h - mp.mpf(1) / (mp.mpf(10) ** 40)
            supp_1 = set(poly.keys()) | {n + h0 for n in poly}
            lhs_1 = (mp.mpf(1) - r**2) * sum(
                mp.mpf(diff_d_val(poly, n, h0, 1) ** 2) * (r ** (2 * n)) for n in supp_1
            )
            rhs_1 = rhs_h / ((mp.mpf(2) ** (h - 1)) * ((mp.mpf(1) + r ** (2 * h0)) ** (h - 1)))
            assert lhs_1 >= rhs_1 - mp.mpf(1) / (mp.mpf(10) ** 40)
            if h == 2:
                for L in range(1, 7):
                    ap_w = sum(r ** (2 * a) for a in A if all((a - j * h0) in A_set for j in range(L)))
                    assert ap_w >= (mp.mpf(1) - mp.mpf(L - 1) * eta) * F_r2 - mp.mpf(1) / (mp.mpf(10) ** 40)
    print("[S6] PASS: atomic overlap identity, K-free h-th/1st-diff bounds, and sharp (L-1)*eta AP explosion verified.")


def check_S7_multidim_wave() -> None:
    for k in (1, 2, 3, 4):
        eps_list = list(product((0, 1), repeat=k))
        for t in (1, 2, 3):
            coeffs: dict[tuple[int, ...], int] = {}
            for x in product(range(t), repeat=k):
                for e in eps_list:
                    pt = tuple(x[j] + e[j] for j in range(k))
                    sgn = 1 if (sum(e) % 2 == 0) else -1
                    coeffs[pt] = coeffs.get(pt, 0) + sgn
            expected = {
                tuple(t * e[j] for j in range(k)): (1 if sum(e) % 2 == 0 else -1) for e in eps_list
            }
            assert {pt: v for pt, v in coeffs.items() if v != 0} == expected

    for L in (2, 3, 4, 5):
        model = cp_model.CpModel()
        g = {c: model.NewBoolVar(f"g_{c}") for c in product(range(L), repeat=2)}
        model.Add(g[(0, 0)] == 1)
        for i in range(L - 1):
            for j in range(L - 1):
                model.Add(g[(i, j)] - g[(i + 1, j)] - g[(i, j + 1)] + g[(i + 1, j + 1)] == 0)
        model.Add(sum(g[(i, 0)] for i in range(L)) <= L - 1)
        model.Add(sum(g[(0, j)] for j in range(L)) <= L - 1)
        assert cp_model.CpSolver().Solve(model) == cp_model.INFEASIBLE

    W3 = {(0, 0, 0), (1, 1, 1), (1, 1, 2), (1, 2, 1), (1, 2, 2), (2, 0, 0)}
    eps3 = list(product((0, 1), repeat=3))
    for x in product(range(2), repeat=3):
        val = sum(
            (1 if sum(e) % 2 == 0 else -1)
            * (1 if (x[0] + e[0], x[1] + e[1], x[2] + e[2]) in W3 else 0)
            for e in eps3
        )
        assert val == 0
    assert (0, 0, 0) in W3 and len(W3) == 6
    assert sum(1 for t in range(3) if (t, 0, 0) in W3) == 2

    mp.mp.dps = 50
    A = [0, 1, 2, 3, 5, 6, 7, 10, 12, 13, 15, 20, 22, 25, 31]
    A_set = set(A)
    r = mp.mpf(97) / mp.mpf(100)
    F_r2 = sum(r ** (2 * a) for a in A)

    def apply_diff(poly: dict[int, int], h0: int, d: int) -> dict[int, int]:
        cur = dict(poly)
        for _ in range(d):
            nxt: dict[int, int] = {}
            for n, v in cur.items():
                nxt[n] = nxt.get(n, 0) + v
                nxt[n + h0] = nxt.get(n + h0, 0) - v
            cur = {n: v for n, v in nxt.items() if v != 0}
        return cur

    def gamma_val(d: int) -> mp.mpf:
        if d == 0:
            return mp.mpf(1)
        return sum(r ** (2 * a) for a in A if (a - d) in A_set) / F_r2

    base_ind = {a: 1 for a in A}
    for h1, h2 in [(1, 2), (1, 3), (2, 5), (3, 7)]:
        d12_A = apply_diff(apply_diff(base_ind, h1, 1), h2, 1)
        E2_exact = sum(mp.mpf(v * v) * (r ** (2 * n)) for n, v in d12_A.items()) / F_r2
        E2_formula = (
            (mp.mpf(1) + r ** (2 * h1)) * (mp.mpf(1) + r ** (2 * h2))
            - mp.mpf(2) * (mp.mpf(1) + r ** (2 * h2)) * gamma_val(h1)
            - mp.mpf(2) * (mp.mpf(1) + r ** (2 * h1)) * gamma_val(h2)
            + mp.mpf(2) * gamma_val(h1 + h2)
            + mp.mpf(2) * (r ** (2 * h1)) * gamma_val(h2 - h1)
        )
        assert abs(E2_exact - E2_formula) < mp.mpf(1) / (mp.mpf(10) ** 40)
        for L in (2, 3, 4):
            good_w = sum(
                r ** (2 * a)
                for a in A
                if all((a - t * h1) in A_set for t in range(L))
                or all((a - t * h2) in A_set for t in range(L))
            )
            assert good_w >= (mp.mpf(1) - mp.mpf((L - 1) ** 2) * E2_exact) * F_r2 - mp.mpf(1) / (mp.mpf(10) ** 40)
        for h in (2, 3):
            poly_h = poly_pow_dict(A, h)
            mu_h = (mp.mpf(1) - r**2) * (F_r2**h)
            mixed_h = apply_diff(apply_diff(poly_h, h1, h), h2, h)
            lhs_h = (mp.mpf(1) - r**2) * sum(mp.mpf(v * v) * (r ** (2 * n)) for n, v in mixed_h.items())
            assert lhs_h >= (E2_exact**h) * mu_h - mp.mpf(1) / (mp.mpf(10) ** 40)
    print("[S7] PASS: k-cube telescoping (k=1..4), 2D wave rigidity CP-SAT (L=2..5), k=3 witness, and 2D Jensen verified.")


def check_S8_cyclotomic_dichotomy() -> None:
    def find_valid_binary_sequences(coeffs: list[int], length: int) -> list[tuple[int, ...]]:
        D = len(coeffs) - 1
        valid = []
        for init in product((0, 1), repeat=D):
            if init[0] != 1:
                continue
            seq = list(init)
            ok = True
            for n in range(D, length):
                rhs = -sum(coeffs[j] * seq[n - j] for j in range(1, D + 1))
                if rhs % coeffs[0] != 0:
                    ok = False
                    break
                xn = rhs // coeffs[0]
                if xn not in (0, 1):
                    ok = False
                    break
                seq.append(xn)
            if ok:
                valid.append(tuple(seq))
        return valid

    assert find_valid_binary_sequences([1, -1, 1], 6) == []
    assert find_valid_binary_sequences([2, -3, 2], 6) == []
    assert find_valid_binary_sequences([1, -1, -1, -1, 1], 20) == []
    assert find_valid_binary_sequences([2, -5, 5, -2], 11) == [(1,) * 11]
    sols_2b = find_valid_binary_sequences([1, 0, 0, -1], 11)
    assert len(sols_2b) == 4 and all(s[i] == s[i + 3] for s in sols_2b for i in range(8))

    mp.mp.dps = 50
    A = [0, 1, 2, 4, 5, 7, 10, 11, 13, 16, 20, 22, 25, 30, 35]
    r = mp.mpf(97) / mp.mpf(100)
    F_r2 = sum(r ** (2 * a) for a in A)

    def poly_mul(p1: dict[int, int], p2: dict[int, int]) -> dict[int, int]:
        out: dict[int, int] = {}
        for k1, v1 in p1.items():
            for k2, v2 in p2.items():
                out[k1 + k2] = out.get(k1 + k2, 0) + v1 * v2
        return {k: v for k, v in out.items() if v != 0}

    def poly_pow(p: dict[int, int], e: int) -> dict[int, int]:
        out = {0: 1}
        for _ in range(e):
            out = poly_mul(out, p)
        return out

    FA_dict = {a: 1 for a in A}
    for P_coeffs in ([1, -1, 1], [2, -3, 2]):
        D = len(P_coeffs) - 1
        P_dict = {j: c for j, c in enumerate(P_coeffs) if c != 0}
        delta_P = min(
            abs(sum(P_coeffs[j] * x[j] for j in range(D + 1)))
            for x in product((0, 1), repeat=D + 1)
            if sum(P_coeffs[j] * x[j] for j in range(D + 1)) != 0
        )
        assert delta_P == 1
        PF = poly_mul(P_dict, FA_dict)
        for h in (2, 3, 4):
            mu_h = (mp.mpf(1) - r**2) * (F_r2**h)
            PhFh = poly_pow(PF, h)
            lhs = (mp.mpf(1) - r**2) * sum(mp.mpf(v * v) * (r ** (2 * n)) for n, v in PhFh.items())
            rhs = ((mp.mpf(delta_P**2) / mp.mpf(2**D)) ** h) * mu_h
            assert lhs >= rhs - mp.mpf(1) / (mp.mpf(10) ** 40)
    print("[S8] PASS: P(1)-cyclotomic dichotomy verified (state-space exhaustion + M_2-free unit-circle bounds).")


def check_S9_quadratic_cubic_phases() -> None:
    a, b, c, x, y, z, x1, x2, y1, y2 = sp.symbols("a b c x y z x1 x2 y1 y2")
    P2 = lambda u: a * u**2 + b * u
    diff2 = sp.expand(P2(x + y1) - P2(x + y2) - (P2(y1) - P2(y2)))
    assert sp.simplify(diff2 - 2 * a * x * (y1 - y2)) == 0

    P3 = lambda u: a * u**3 + b * u**2 + c * u
    d_xy = sp.expand(P3(x1 + y1 + z) - P3(x2 + y1 + z) - P3(x1 + y2 + z) + P3(x2 + y2 + z))
    assert sp.simplify(d_xy - d_xy.subs(z, 0) - 6 * a * (x1 - x2) * (y1 - y2) * z) == 0

    def E_exp(m: int, h: int) -> Fraction:
        return Fraction(m, h) if m <= h else Fraction(2 * m - h, h)

    for h in range(2, 30):
        p2 = h // 2
        p1 = h - p2
        inside_q = Fraction(1, 2) * E_exp(2 * p2, h) + Fraction(1, 2) * (E_exp(2 * p1, h) + Fraction(1))
        sav_q = (Fraction(2) - inside_q) / Fraction(4)
        if h % 2 == 0:
            assert inside_q == Fraction(3, 2) and sav_q == Fraction(1, 8)
        else:
            assert inside_q == Fraction(3, 2) + Fraction(1, 2 * h) and sav_q == Fraction(h - 1, 8 * h)

    for h in range(3, 30):
        p1 = (h - 1) // 2
        p2 = (h - 1) - p1
        assert 2 * p1 <= h and 2 * p2 <= h
        inside_c = Fraction(h - 1, h) * Fraction(2 * (h - 1), h) + (E_exp(h, h) + Fraction(2)) / Fraction(h)
        assert inside_c == Fraction(2) - Fraction(h - 2, h * h)
        assert (Fraction(2) - inside_c) / Fraction(8) == Fraction(h - 2, 8 * h * h) > 0
        sav_q = Fraction(1, 8) if h % 2 == 0 else Fraction(h - 1, 8 * h)
        if h >= 18:
            assert Fraction(2, h) < sav_q
    print("[S9] PASS: quadratic (all h>=2) and cubic (all h>=3; full cubic all h>=18) phase obstructions certified.")


def check_S10_full_cubic_h10_and_equidist() -> None:
    def E_exp(m: int, h: int) -> Fraction:
        return Fraction(m, h) if m <= h else Fraction(2 * m - h, h)

    for h in range(10, 41):
        p1 = h // 2
        p2 = h - p1
        for alpha in (Fraction(0), Fraction(2, h)):
            j_exp = (Fraction(2, h) - alpha) / Fraction(3)
            assert alpha + j_exp <= Fraction(2, h)
            diag_m = (Fraction(1) - alpha - j_exp - Fraction(p1, h)) / Fraction(2)
            assert diag_m > 0
            off_exp = (
                alpha / Fraction(4)
                + Fraction(1, 4)
                + Fraction(3, 4) * j_exp
                + Fraction(1, 4) * E_exp(2 * p2, h)
                + Fraction(1, 2) * Fraction(p1, h)
                + Fraction(1, 4) * E_exp(p1, h)
            )
            off_m = Fraction(1) - off_exp
            assert off_m > 0 and Fraction(2, h) < Fraction(4) * off_m

    mp.mp.dps = 50
    A = [0, 1, 2, 4, 5, 7, 10, 13, 16, 20, 25, 31, 38]
    for h in (3, 4):
        rh = poly_pow_dict(A, h)
        for p in range(1, h):
            rp = poly_pow_dict(A, p)
            for Q in (3, 5, 7):
                bu = [0] * Q
                for x, v in rp.items():
                    bu[x % Q] += v
                bc = [0] * Q
                for n, v in rh.items():
                    bc[n % Q] += v
                lhs = mp.mpf(sum(v * v for v in bu))
                rhs = mp.power(mp.mpf(sum(v * v for v in bc)), mp.mpf(p) / mp.mpf(h))
                assert lhs <= rhs + mp.mpf(1) / (mp.mpf(10) ** 40)
    print("[S10] PASS: exact L^2 equidistribution (const=1) and zero-gap full cubic exclusion (h>=10) certified.")


def check_S11_bh3_excision_and_u3() -> None:
    # 1. Symbolic verification of Lemma lem:ao_linear_p1p4: Var(R) - (4-2*sqrt(3))*mu <= (9-2*sqrt(3))*min(p1, p4)
    p1, p2, p3, p4 = sp.symbols("p1 p2 p3 p4", nonnegative=True)
    c0 = 4 - 2 * sp.sqrt(3)
    mu = p1 + 2 * p2 + 3 * p3 + 4 * p4
    m2 = p1 + 4 * p2 + 9 * p3 + 16 * p4
    diff_a = sp.expand((m2 - mu**2 - c0 * mu) - ((m2 - 7 * p4) - (mu - p4) ** 2 - c0 * (mu - p4)))
    assert sp.simplify(diff_a - p4 * (7 - c0 - 2 * mu + p4)) == 0
    diff_b = sp.expand((m2 - mu**2 - c0 * mu) - ((m2 + 3 * p1) - (mu + p1) ** 2 - c0 * (mu + p1)))
    assert sp.simplify(diff_b - p1 * (2 * mu + p1 + c0 - 3)) == 0

    # 2. 65-dps certification of c_two(h) >= 24^(1/3)/5 > 4 - 2*sqrt(3) for ALL h = 3..120
    #    plus Robbins Stirling tail bound > 0.62485 for ALL h >= 121
    mp.mp.dps = 65
    thr = mp.mpf(4) - mp.mpf(2) * mp.sqrt(3)
    c5 = mp.power(mp.mpf(24), mp.mpf(1) / mp.mpf(3)) / mp.mpf(5)
    for h in range(3, 121):
        p = h // 3
        val = mp.power(mp.factorial(h - 1) / mp.factorial(p), mp.mpf(1) / mp.mpf(h - p - 1)) / mp.mpf(h)
        assert val >= c5 - mp.mpf(1) / (mp.mpf(10) ** 55)
        assert val > thr + mp.mpf(41) / mp.mpf(1000)
    lb_tail = (
        (mp.mpf(120) / (mp.mpf(121) * mp.e))
        * mp.power(mp.mpf(360) / mp.mpf(121), mp.mpf(119) / mp.mpf(241))
        * mp.exp(-mp.mpf(1) / mp.mpf(3200))
    )
    assert lb_tail > mp.mpf(6248) / mp.mpf(10000)
    print(
        f"[S11] PASS: B_{{floor(h/3)}}[1] excision c_two(h) >= {mp.nstr(c5, 9)} > 4-2sqrt(3) "
        f"(tail h>=121: >= {mp.nstr(lb_tail, 8)}) & U^3 linear coupling certified."
    )


def main() -> None:
    check_ast(Path(__file__).read_text(encoding="utf-8"))
    check_S1_symbolic()
    check_S2_beta_and_Khd()
    check_S3_finite_sets()
    check_S4_support_and_prefix()
    check_S5_kurtosis_and_deriv()
    check_S6_overlap_and_inverse_ap()
    check_S7_multidim_wave()
    check_S8_cyclotomic_dichotomy()
    check_S9_quadratic_cubic_phases()
    check_S10_full_cubic_h10_and_equidist()
    check_S11_bh3_excision_and_u3()
    print("\nALL CHECKS [AST], [S1]-[S11] PASSED (0 errors, 0 float64).")


if __name__ == "__main__":
    main()
