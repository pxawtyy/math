#!/usr/bin/env python3
"""
Exact zero-float64 verifier for the break of the univariate L^2 ordered barrier
in paper9 (c_ord^* = 1/ln(4/3) -> c_new^* = 3.376391765225... via gamma = 7/72):
  [AST] Static zero-float64 audit (no float literals, no float/float64/numpy/scipy).
  [B1]  Exact Fraction check of q_mu <= 1 and q_mu^2 / w_mu <= 6 for all partitions
        of h = 2..16, induction base cases, and direct 2-torsion check of W_1 on Z/4Z x Z/2Z.
  [B2]  Exact Fraction verification of the coupled pointwise inequality Phi_lb >= 0
        at gamma = 7/72 for all (u0, N') with u0 in {0..3}, 1 <= N' <= 25, plus
        analytical slope 2/3 > 0 for N' >= 25.
  [B3]  Brute-force vs generating-function identity for E_{j,2}^{free}(k) and
        coefficient-wise bounds on I(z) and B(z).
  [B4]  50-dps mpmath.iv certification of c_new^* in [3.3763917652254011, 3.3763917652254013]
        < c_ord^* = 1/ln(4/3) and strict concavity h''(x) = 7/27 - e^x < 0.
"""
import ast
import math
from fractions import Fraction
from collections import Counter
from itertools import combinations_with_replacement, product
import mpmath as mp
from mpmath import iv

iv.dps = 50

FORBIDDEN_IMPORTS = {"numpy", "scipy"}
FORBIDDEN_NAMES = {"fl" + "oat", "fl" + "oat64"}


def check_ast_zero_float(src_text):
    tree = ast.parse(src_text)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "fl" + "oat":
            raise AssertionError(f"Forbidden literal: {node.value}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert alias.name.split(".")[0] not in FORBIDDEN_IMPORTS
        if isinstance(node, ast.ImportFrom) and node.module:
            assert node.module.split(".")[0] not in FORBIDDEN_IMPORTS
        if isinstance(node, ast.Name) and node.id in FORBIDDEN_NAMES:
            raise AssertionError(f"Forbidden name: {node.id}")
    return True


def partitions(n, max_part=None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for p in range(min(n, max_part), 0, -1):
        for rest in partitions(n - p, p):
            yield (p,) + rest


def verify_b1_weights_and_2torsion():
    max_ratio = Fraction(0)
    for h in range(2, 17):
        for mu in partitions(h):
            P = 1
            S = 0
            for m_i in mu:
                P *= math.factorial(m_i)
                S += m_i * (m_i - 1)
            q_mu = Fraction(S, P)
            w_mu = Fraction(1, P)
            assert q_mu <= 1, f"q_mu > 1 for {mu}: {q_mu}"
            ratio = (q_mu * q_mu) / w_mu
            assert ratio <= 6, f"q_mu^2/w_mu > 6 for {mu}: {ratio}"
            if ratio > max_ratio:
                max_ratio = ratio
    assert max_ratio == 6

    # Induction step checks: for m >= 3, (m(m-1))/((m-2)!) <= 6 and strictly decreasing for m >= 4
    h1 = [Fraction(m * (m - 1), math.factorial(m - 2)) for m in range(2, 12)]
    assert max(h1) == 6 and h1[1] == 6 and h1[2] == 6
    for i in range(2, len(h1) - 1):
        assert h1[i + 1] < h1[i]

    # Direct check of W_1 identity on G = Z/4Z x Z/2Z (with 2-torsion), h = 4
    def gadd(x, y):
        return ((x[0] + y[0]) % 4, (x[1] + y[1]) % 2)

    A = [(0, 0), (1, 0), (0, 1), (2, 1)]
    h = 4
    r_2 = Counter(gadd(a, a) for a in A)
    r_h_2 = Counter()
    for t in product(A, repeat=h - 2):
        s = (0, 0)
        for a in t:
            s = gadd(s, a)
        r_h_2[s] += 1
    W1_conv = Counter()
    for x, cx in r_h_2.items():
        for y, cy in r_2.items():
            W1_conv[gadd(x, y)] += cx * cy
    W1_part = Counter()
    for ms in combinations_with_replacement(A, h):
        cnts = Counter(ms)
        mu = tuple(sorted(cnts.values(), reverse=True))
        P = 1
        S = 0
        for mi in mu:
            P *= math.factorial(mi)
            S += mi * (mi - 1)
        s = (0, 0)
        for a in ms:
            s = gadd(s, a)
        W1_part[s] += Fraction(S, P)
    for g in product(range(4), range(2)):
        assert Fraction(W1_conv[g], math.factorial(h - 2)) == W1_part[g]
    print("[B1] PASS (q_mu <= 1, max q_mu^2/w_mu = 6, 2-torsion identity exact)")


def verify_b2_pointwise_gamma_7_72():
    gamma = Fraction(7, 72)
    min_phi = None
    min_case = None
    for u0 in range(4):
        M = 4 - u0
        # N' = 0
        if u0 >= 1:
            phi0 = -3 + 4 * u0 - u0 * u0
            assert phi0 >= 0
        for Np in range(1, 26):
            if Np < 2 * M:
                Rmax = Fraction(Np, 2)
            elif Np == 2 * M:
                Rmax = Fraction(M) - Fraction(1, 4)
            else:
                Rmax = Fraction(M)
            q2_bound = min(Fraction(Np * Np), 6 * Rmax * Np)
            phi_lb = (
                -3 + 4 * u0 - u0 * u0
                + 3 * Np
                - 2 * u0 * Rmax
                - Fraction(Np - 1, Np) * Rmax * Rmax
                - gamma * Fraction(Np - 1, Np) * q2_bound
            )
            assert phi_lb >= 0, f"FAIL at (u0={u0}, N'={Np}, Rmax={Rmax}): {phi_lb}"
            if min_phi is None or phi_lb < min_phi:
                min_phi = phi_lb
                min_case = (u0, Np, Rmax)
    assert min_phi == 0 and min_case == (0, 1, Fraction(1, 2))
    # N' >= 25 slope check: 3 - 24*gamma = 2/3, -19 + 24*gamma = -50/3, (2/3)*25 - 50/3 == 0
    assert 3 - 24 * gamma == Fraction(2, 3)
    assert -19 + 24 * gamma == Fraction(-50, 3)
    assert Fraction(2, 3) * 25 - Fraction(50, 3) == 0
    print(f"[B2] PASS (gamma = 7/72, min Phi_lb = {min_phi} at {min_case}, slope 2/3)")


def poly_mul_trunc(a, b, deg):
    out = [Fraction(0)] * (deg + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(min(len(b), deg + 1 - i)):
            out[i + j] += ai * b[j]
    return out


def poly_pow_trunc(a, n, deg):
    res = [Fraction(0)] * (deg + 1)
    res[0] = Fraction(1)
    base = a[:deg + 1]
    e = n
    while e > 0:
        if e & 1:
            res = poly_mul_trunc(res, base, deg)
        base = poly_mul_trunc(base, base, deg)
        e >>= 1
    return res


def verify_b3_free_energy_gf():
    deg = 12
    I_c = [Fraction(1, math.factorial(m) ** 2) for m in range(deg + 1)]
    B_c = [Fraction(0), Fraction(0)] + [
        Fraction(1, math.factorial(m) * math.factorial(m - 2)) for m in range(2, deg + 1)
    ]
    # Coefficient-wise bounds on I(z) and B(z)
    for m in range(deg):
        assert (m + 1) * I_c[m + 1] <= I_c[m]  # I'(z) <= I(z)
        assert I_c[m] <= Fraction(1, math.factorial(m))  # I(z) <= e^z
        half_zI = Fraction(0) if m == 0 else Fraction(1, 2) * I_c[m - 1]
        assert I_c[m] <= (m + 1) * I_c[m + 1] + half_zI  # I(z) <= I'(z) + (z/2)I(z)
        zI = Fraction(0) if m == 0 else I_c[m - 1]
        assert (m + 1) * B_c[m + 1] <= zI  # B'(z) <= z I(z)
    for m in range(2, deg + 1):
        assert B_c[m] <= Fraction(1, 2) * I_c[m - 2]  # B(z) <= (z^2/2) I(z)

    # Brute force vs GF for E_{j,2}^{free}(k) / (j!)^2
    for k in [2, 3, 4]:
        Ik = poly_pow_trunc(I_c, k, 6)
        B2Ik2 = poly_mul_trunc(poly_mul_trunc(B_c, B_c, 6), poly_pow_trunc(I_c, k - 2, 6), 6)
        for j in [0, 1, 2]:
            gf_val = k * Ik[j] + k * (k - 1) * B2Ik2[j + 2]
            # Brute force over tuples in Z^k
            cnt = Counter()
            for t in product(range(k), repeat=j):
                base = [0] * k
                for x in t:
                    base[x] += 1
                for b in range(k):
                    vec = base[:]
                    vec[b] += 2
                    cnt[tuple(vec)] += 1
            bf_val = Fraction(sum(v * v for v in cnt.values()), math.factorial(j) ** 2)
            assert bf_val == gf_val, f"Mismatch at k={k}, j={j}: {bf_val} vs {gf_val}"
    print("[B3] PASS (GF identities & coefficient-wise bounds exact)")


def verify_b4_interval_constant():
    gamma = iv.mpf(7) / iv.mpf(72)

    def h_iv(x):
        return iv.mpf(4) / iv.mpf(3) + (iv.mpf(4) * gamma / iv.mpf(3)) * x * x - iv.exp(x)

    x_lo = iv.mpf(1) / (iv.mpf(33763917652254013) / iv.mpf(10**16))
    x_hi = iv.mpf(1) / (iv.mpf(33763917652254011) / iv.mpf(10**16))
    assert h_iv(x_lo).a > 0, f"h(x_lo) not > 0: {h_iv(x_lo)}"
    assert h_iv(x_hi).b < 0, f"h(x_hi) not < 0: {h_iv(x_hi)}"
    # Strict concavity: h''(x) = 8*gamma/3 - e^x = 7/27 - e^x <= 7/27 - 1 < 0 for all x >= 0
    assert (iv.mpf(7) / iv.mpf(27) - iv.mpf(1)).b < 0
    c_ord = iv.mpf(1) / iv.log(iv.mpf(4) / iv.mpf(3))
    c_new_hi = iv.mpf(33763917652254013) / iv.mpf(10**16)
    c_new_lo = iv.mpf(33763917652254011) / iv.mpf(10**16)
    assert c_new_hi.b < c_ord.a
    gain = c_ord / c_new_hi
    assert gain.a > iv.mpf(1029519) / iv.mpf(10**6)
    print(f"[B4] PASS (c_new* in [{mp.nstr(c_new_lo.a, 17)}, {mp.nstr(c_new_hi.b, 17)}], gain > 1.029519^h)")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_zero_float(fh.read())
    print("[AST] PASS (zero float64)")
    verify_b1_weights_and_2torsion()
    verify_b2_pointwise_gamma_7_72()
    verify_b3_free_energy_gf()
    verify_b4_interval_constant()
    print("ALL CHECKS [AST], [B1]..[B4] PASSED.")
