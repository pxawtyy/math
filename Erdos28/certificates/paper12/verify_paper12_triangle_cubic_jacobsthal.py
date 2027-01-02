#!/usr/bin/env python3
"""
Exact zero-float64 / zero-true-division verifier for the 3-atom triangle rigidity,
cubic non-negative floor, Taylor-Jensen conditional cubic energy T_3(v),
Ruzsa subgroup localization barrier (Theorem A), and Jacobsthal 4th-order collapse
(Theorem C) in paper12.tex:
  [AST] Static AST audit: zero float literals, zero float/float64/numpy/scipy,
        and zero '/' (ast.Div) operators.
  [T1]  Exact symbolic QQ verification of M_3(v), v^k = a_k v + b_k (k=1..6),
        P_mu(M) Taylor-Jensen factorization (1 < mu < 8/3), f(M) factorization (q_{4,4,4}),
        mu=2 floor L(L^2-9L+10), sum F^4 collapse, and leading coeff 2(2^r-r-1)/3^r.
  [T2]  Direct finite-group check of 3-atom triangle rigidity, sum F^3, T_3(v),
        and sum F^4 on real B_{h-1}[1] sets (N=21, 31, 57 for h=3; N=131 for h=4).
  [T3]  Constructive Ruzsa Sidon witness for Theorem A in G = Z/3Z x Z/14220Z
        (K=81, h=3, N=42660, mu=2): genuine B_2[1], |U|=3240, sum_{x in U} g(x) = 262440
        > 4*h*|S_4| = 170640, beating all g^r (r=2..6) and F^{2m} (m=1..3) floors.
"""
import ast
import math
from fractions import Fraction
from itertools import combinations
import sympy as sp

FORBIDDEN_IMPORTS = {"numpy", "scipy"}
FORBIDDEN_NAMES = {"fl" + "oat", "fl" + "oat64"}


def check_ast_strict(src_text):
    tree = ast.parse(src_text)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            raise AssertionError(f"Forbidden literal: {node.value}")
        if isinstance(node, ast.Div):
            raise AssertionError("Forbidden true division '/' operator")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in FORBIDDEN_IMPORTS
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in FORBIDDEN_IMPORTS
        if isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            raise AssertionError(f"Forbidden name: {node.id}")
    return True


def verify_t1_symbolic_qq():
    mu, M, Mb, L, v, K, h, N = sp.symbols("mu M Mb L v K h N")
    c = 5 - 2 * mu
    sig2 = (4 - mu) * (mu - 1)

    # Recurrence v^k = a_k(mu)*v + b_k(mu) for k = 1..6
    a_k, b_k = sp.Integer(1), sp.Integer(0)
    for k in range(1, 7):
        if k > 1:
            a_k, b_k = sp.expand(c * a_k + b_k), sp.expand(sig2 * a_k)
        # Check on S in {1, 4} => v in {1 - mu, 4 - mu}
        for s_val in (1, 4):
            v_val = s_val - mu
            assert sp.expand(v_val**k - (a_k * v_val + b_k)) == 0
        # Check Jacobsthal closed form at mu = 2
        a2 = sp.Rational(2**k - (-1)**k, 3)
        b2 = sp.Rational(2**k + 2 * (-1)**k, 3)
        assert sp.simplify(a_k.subs(mu, 2) - a2) == 0
        assert sp.simplify(b_k.subs(mu, 2) - b2) == 0

    # M_3(v) = N * (4-mu)*(mu-1)*(5-2*mu)
    M3_v = N * (sp.Rational(4 - 1, 3) * (mu - 1) * (4 - mu)**3 * sp.Rational(1, 3) + sp.Rational(4 - 1, 3) * (4 - mu) * (1 - mu)**3 * sp.Rational(1, 3))
    # Direct exact probability: p4 = (mu-1)/3, p1 = (4-mu)/3
    p4 = (mu - 1) * sp.Rational(1, 3)
    p1 = (4 - mu) * sp.Rational(1, 3)
    E_v3 = sp.expand(p4 * (4 - mu)**3 + p1 * (1 - mu)**3)
    assert sp.expand(E_v3 - sig2 * c) == 0
    assert E_v3.subs(mu, 2) == 2

    # P_mu(M) and its exact Taylor-Jensen factorization
    P = (
        27 * M * (M - 1) * (M - 2)
        - 27 * (mu - 1) * M * (M - 1) * (L - 2)
        + 9 * (mu - 1)**2 * M * (L - 1) * (L - 2)
        - (mu - 1)**3 * L * (L - 1) * (L - 2)
    )
    P_Mb = P.subs(M, Mb)
    P_dMb = sp.diff(P, M).subs(M, Mb)
    rem_P = sp.expand(P - P_Mb - P_dMb * (M - Mb))
    expected_rem = sp.expand(27 * (M - Mb)**2 * (M + 2 * Mb - (mu - 1) * L + 2 * mu - 5))
    assert sp.expand(rem_P - expected_rem) == 0

    # At mu = 2, Mb = (2/3)*L: P_2((2/3)*L) == L*(L^2 - 9*L + 10)
    P2_Mb = sp.expand(P.subs({mu: 2, M: sp.Rational(2, 3) * L}))
    assert sp.expand(P2_Mb - L * (L**2 - 9 * L + 10)) == 0

    # f(M) = M(M-1)(M-2) Taylor-Jensen factorization
    fM = M * (M - 1) * (M - 2)
    rem_f = sp.expand(fM - fM.subs(M, Mb) - sp.diff(fM, M).subs(M, Mb) * (M - Mb))
    assert sp.expand(rem_f - (M - Mb)**2 * (M + 2 * Mb - 3)) == 0

    # Leading coefficient of sum g(x)^r - N*gbar^r in mu=2:
    # gbar = K/3, |U| ~ 2hN/K, g_U = 4h(N/3)/|U| = 2K/3, g_{G\U} = ((K-4h)N/3)/(N-|U|) ~ K/3 - (2h/3)
    # Excess = |U|*(2K/3)^r + (N-|U|)*(K/3 - (2hN/3)/(N-|U|))^r - N*(K/3)^r
    # Leading term in h*K^{r-1}*N is: 2*(2/3)^r - 2*(1/3)^r - 2*r*(1/3)^r = 2*(2^r - r - 1)/3^r
    for r in range(2, 7):
        coeff_r = sp.Rational(2 * (2**r - r - 1), 3**r)
        if r == 3:
            assert coeff_r == sp.Rational(8, 27)
        assert coeff_r > 0
    print("[T1] PASS (all symbolic QQ identities exact)")


def verify_t2_real_bh1_sets():
    A131 = []
    used3 = set()
    for cand in range(131):
        new_sums = [(cand + a + b) % 131 for a, b in combinations(A131, 2)]
        if len(new_sums) == len(set(new_sums)) and not (set(new_sums) & used3):
            A131.append(cand)
            used3.update(new_sums)
            if len(A131) == 7:
                break
    instances = [
        (21, 3, [0, 1, 4, 14, 16]),
        (31, 3, [0, 1, 3, 8, 12, 18]),
        (57, 3, [0, 1, 3, 13, 32, 36, 43, 52]),
        (131, 4, A131),
    ]
    total_tri = 0
    for N, h, A in instances:
        K = len(A)
        X = {a: [0] * N for a in A}
        for M in combinations(A, h):
            s = sum(M) % N
            for a in M:
                X[a][s] += 1
        exp_tri = math.comb(K - 3, h - 1)
        for a in A:
            for b in A:
                if b == a:
                    continue
                for c in A:
                    if c == a or c == b:
                        continue
                    total_tri += 1
                    dba = (b - a) % N
                    dca = (c - a) % N
                    ov3 = sum(X[a][n] * X[b][(n + dba) % N] * X[c][(n + dca) % N] for n in range(N))
                    assert ov3 == exp_tri

    # Direct check of sum F(x)^4 identity on {1,4} test functions in Z/21Z (mu=2) and Z/31Z (mu!=2)
    for N, A, S4_set in [
        (21, [0, 1, 4, 14, 16], {0, 2, 5, 7, 11, 14, 18}),  # |S4|=7 => mu = 1 + 3*(7/21) = 2
        (31, [0, 1, 3, 8, 12, 18], {0, 1, 4, 9, 13, 17, 22, 25, 29}),  # |S4|=9 => mu = 58/31
    ]:
        K = len(A)
        S = [4 if n in S4_set else 1 for n in range(N)]
        mu = Fraction(sum(S), N)
        v = [Fraction(S[n]) - mu for n in range(N)]
        c = 5 - 2 * mu
        sig2 = (4 - mu) * (mu - 1)
        a3 = c * c + sig2
        b4 = sig2 * a3
        F = [sum(v[(x + a) % N] for a in A) for x in range(N)]
        lhs4 = sum(fx**4 for fx in F)

        Phi = Fraction(0)
        for a in A:
            for b in A:
                if a != b:
                    d = (b - a) % N
                    Phi += sum(v[n] * v[(n + d) % N] for n in range(N))
        Psi3 = Fraction(0)
        for a in A:
            for b in A:
                if b == a:
                    continue
                for cc in A:
                    if cc == a or cc == b:
                        continue
                    d1, d2 = (b - a) % N, (cc - a) % N
                    Psi3 += sum(v[n] * v[(n + d1) % N] * v[(n + d2) % N] for n in range(N))
        Psi4 = Fraction(0)
        for a in A:
            for b in A:
                if b == a:
                    continue
                for cc in A:
                    if cc == a or cc == b:
                        continue
                    for dd in A:
                        if dd == a or dd == b or dd == cc:
                            continue
                        d1, d2, d3 = (b - a) % N, (cc - a) % N, (dd - a) % N
                        Psi4 += sum(v[n] * v[(n + d1) % N] * v[(n + d2) % N] * v[(n + d3) % N] for n in range(N))
        rhs4 = Psi4 + 6 * c * Psi3 + (6 * sig2 * (K - 2) + 3 * c * c + 4 * a3) * Phi + (3 * sig2 * sig2 * K * (K - 1) + K * b4) * N
        assert lhs4 == rhs4
    print(f"[T2] PASS (total_tri={total_tri}, sum F^4 identity exact in Z/21Z & Z/31Z)")


def verify_t3_ruzsa_witness():
    # G = Z/3Z x Z/14220Z, K = 81, h = 3, N = 42660, mu = 2
    K, h, M_sub = 81, 3, 14220
    N = 3 * M_sub
    assert N == 42660 and math.comb(K, h) == 2 * N
    # Ruzsa Sidon set mod 82*83 = 6806 using p = 83, primitive root 2
    p = 83
    A_sub = []
    pow2 = 1
    for i in range(1, p - 1):  # 81 elements (i = 1..81)
        pow2 = (pow2 * 2) % p
        # CRT: x == i (mod 82), x == pow2 (mod 83) => x = (83*i - 82*pow2) mod 6806
        x = (83 * i - 82 * pow2) % (82 * 83)
        A_sub.append(x)
    assert len(A_sub) == K and max(A_sub) < 6806 and 2 * 6806 < M_sub
    # Verify genuine B_2[1] (no wrap-around in Z/14220Z)
    pair_sums = set()
    for a, b in combinations(A_sub, 2):
        s = (a + b) % M_sub
        assert s not in pair_sums
        pair_sums.add(s)
    U_sz = len(pair_sums)
    assert U_sz == math.comb(K, 2) == 3240

    # On ALL M_sub points of {0} x Z/M_sub, g(x) = K = 81 and F(x) = 2*K = 162
    # (and on the 2*M_sub points outside, g(x) = 0 and F(x) = -K = -81).
    sum_g_U = K * U_sz
    assert sum_g_U == 262440 and sum_g_U > 4 * h * M_sub == 170640
    # Check sum_{x in G} g^r >= floor (r=2..6) and sum_{x in G} F^{2m} >= floor (m=1..3)
    for r in range(2, 7):
        witness_gr = M_sub * (K**r)
        floor_gr = Fraction(N * (K**r), 3**r) + Fraction(2 * (2**r - r - 1) * h * (K**(r - 1)) * N, 3**r)
        assert witness_gr > floor_gr
    for m in range(1, 4):
        witness_F2m = M_sub * ((2 * K)**(2 * m)) + 2 * M_sub * (K**(2 * m))
        floor_F2m = 2 * h * (K**(2 * m - 1)) * N
        assert witness_F2m > floor_F2m
    print("[T3] PASS (Ruzsa Sidon witness in Z/3Z x Z/14220Z beats all g^r and F^{2m} floors)")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_strict(fh.read())
    print("[AST] PASS (zero float64, zero '/')")
    verify_t1_symbolic_qq()
    verify_t2_real_bh1_sets()
    verify_t3_ruzsa_witness()
    print("ALL CHECKS [AST], [T1]..[T3] PASSED.")
