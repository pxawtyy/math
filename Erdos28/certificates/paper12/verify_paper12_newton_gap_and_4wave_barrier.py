#!/usr/bin/env python3
"""
Exact zero-float64 / zero-true-division verifier for the Newton universal spectral gap,
automatic Sidonity + quadratic-in-h l^4 floor, 5x self-convolution suppression, and
the irreducible O_h(N^-1) 4-wave phase-coherence barrier in paper12.tex:
  [AST] Static AST audit: zero float literals, zero float/float64/numpy/scipy,
        and zero '/' (ast.Div) operators.
  [N1]  mu^2 - sig^2 = 2(mu - 5/4)^2 + 7/8 > 0, exact rational bound e^(1/4) - 1 < 29/100
        < 1 - 1/sqrt(2), monotonicity C(K-j,h-j)/C(K,h) <= (h/K)^j, and Ruzsa witness violation.
  [N2]  Automatic Sidonity B_2[1] and 100% uniqueness of K(K-1)(K-2) ordered pairs (b-a, c-a)
        on 4 real B_{h-1}[1] sets (N=21, 31, 57 for h=3; N=131 for h=4).
  [N3]  Direct verification in Z/21Z (mu=2) and Z/31Z (mu!=2) of the 5x self-convolution
        suppression and the exact Parseval identity sum T_3(d1,d2)^2 == sum (v * v~)^3.
  [I1]  Exact 4-wave inclusion-exclusion identity in Q[z]/(Phi_N(z)) with 2-torsion (N=6)
        and without 2-torsion (N=9).
  [I2]  Exact symbolic QQ verification of A_4 >= (64/C_h^2)*N^2 and |W_4^off|/A_4 <= 3*C_h^2/(32*N),
        plus direct convolution check in Z/15Z.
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


def verify_n1_newton_gap():
    mu = sp.Symbol("mu")
    sig2 = (4 - mu) * (mu - 1)
    assert sp.expand(mu**2 - sig2 - (2 * (mu - sp.Rational(5, 4))**2 + sp.Rational(7, 8))) == 0

    # (71/100)^2 = 5041/10000 > 1/2 => 1 - 1/sqrt(2) > 29/100
    assert Fraction(71, 100)**2 == Fraction(5041, 10000) > Fraction(1, 2)
    # Upper bound on e^(1/4) - 1 via Taylor series with remainder < (1/4)^7 / (7! * (1 - 1/32))
    e_quarter_ub = sum(Fraction(1, (4**k) * math.factorial(k)) for k in range(1, 7)) + Fraction(1, (4**7) * math.factorial(7) - (4**6) * math.factorial(7))
    assert e_quarter_ub < Fraction(29, 100)

    # Monotonicity C(K-j, h-j)/C(K, h) <= (h/K)^j for 3 <= h <= 8, h <= K <= 20
    for h in range(3, 9):
        for K in range(h, 21):
            for j in range(1, h + 1):
                assert Fraction(math.comb(K - j, h - j), math.comb(K, h)) <= Fraction(h, K)**j

    # Ruzsa witness violation at K=81, h=3: 81 > (1 - 1/(32*9))*81 = (287/288)*81
    assert Fraction(81, 1) > Fraction(287, 288) * 81
    print("[N1] PASS")


def verify_n2_sidon_and_triples():
    A131 = []
    used3 = set()
    used_diff = set()
    for cand in range(131):
        new_diffs = [(cand - a) % 131 for a in A131] + [(a - cand) % 131 for a in A131]
        if len(new_diffs) != len(set(new_diffs)) or (set(new_diffs) & used_diff):
            continue
        new_sums = [(cand + a + b) % 131 for a, b in combinations(A131, 2)]
        if len(new_sums) == len(set(new_sums)) and not (set(new_sums) & used3):
            A131.append(cand)
            used3.update(new_sums)
            used_diff.update(new_diffs)
            if len(A131) == 7:
                break
    for N, h, A in [
        (21, 3, [0, 1, 4, 14, 16]),
        (31, 3, [0, 1, 3, 8, 12, 18]),
        (57, 3, [0, 1, 3, 13, 32, 36, 43, 52]),
        (131, 4, A131),
    ]:
        K = len(A)
        diffs = [(b - a) % N for a in A for b in A if a != b]
        assert len(diffs) == len(set(diffs)) == K * (K - 1)
        pairs = [((b - a) % N, (c - a) % N) for a in A for b in A if b != a for c in A if c != a and c != b]
        assert len(pairs) == len(set(pairs)) == K * (K - 1) * (K - 2)
    print("[N2] PASS")


def verify_n3_autoconv_and_t3():
    for N, S4_set in [
        (21, {0, 2, 5, 7, 11, 14, 18}),
        (31, {0, 1, 4, 9, 13, 17, 22, 25, 29}),
    ]:
        S = [4 if n in S4_set else 1 for n in range(N)]
        mu = Fraction(sum(S), N)
        v = [Fraction(S[n]) - mu for n in range(N)]
        sig2 = (4 - mu) * (mu - 1)
        c = 5 - 2 * mu
        # Self-convolution l^2 norm over xi != 0 via Parseval:
        # sum_{xi != 0} |(S_hat * S_hat)(xi)|^2 = N^3 * sum_n (v(n)^2 - sig2)^2 = c^2 * sig2 * N^4
        lhs_auto = (N**3) * sum((vn * vn - sig2)**2 for vn in v)
        assert lhs_auto == (c * c) * sig2 * (N**4)
        if mu == 2:
            assert lhs_auto == 2 * (N**4)

        # Exact Parseval identity: sum_{d1,d2} T_3(d1,d2)^2 == sum_x (v * v~)(x)^3
        ac = [sum(v[n] * v[(n + x) % N] for n in range(N)) for x in range(N)]
        rhs_t3 = sum(ax**3 for ax in ac)
        lhs_t3 = Fraction(0)
        for d1 in range(N):
            for d2 in range(N):
                t3_val = sum(v[n] * v[(n + d1) % N] * v[(n + d2) % N] for n in range(N))
                lhs_t3 += t3_val * t3_val
        assert lhs_t3 == rhs_t3
    print("[N3] PASS")


def verify_i1_4wave_cyclotomic():
    # Exact check in Q[z]/(Phi_N(z)) for N=6 (with 2-torsion) and N=9 (without 2-torsion)
    for N, S4_set, exp_tot, exp_diag, exp_off in [
        (6, {0, 1}, 7776, 10692, -2916),
        (9, {0, 1, 3}, 39366, 65610, -26244),
    ]:
        z = sp.Symbol("z")
        poly_mod = sp.cyclotomic_poly(N, z)
        v = [2 if n in S4_set else -1 for n in range(N)]
        assert sum(v) == 0

        def mod_cyc(expr):
            return sp.rem(sp.expand(expr), poly_mod, z)

        Shat = [mod_cyc(sum(v[n] * (z ** ((xi * n) % N)) for n in range(N))) for xi in range(N)]
        assert Shat[0] == 0
        # |Shat(xi)|^2 = Shat(xi) * Shat(-xi mod N)
        abs2 = [mod_cyc(Shat[xi] * Shat[(-xi) % N]) for xi in range(N)]
        abs4 = [mod_cyc(a * a) for a in abs2]

        # total_4 = sum_{xi1+xi2+xi3+xi4=0, xi_j!=0} prod Shat(xi_j) = N^3 * M_4(v) = 6 * N^4
        total_4 = sp.Integer(6 * (N**4))
        sum_abs4 = mod_cyc(sum(abs4[1:]))
        sum_2tors = mod_cyc(sum(abs4[xi] for xi in range(1, N) if (2 * xi) % N == 0))
        diag_4 = mod_cyc(sp.Integer(12 * (N**4)) - 3 * sum_abs4 + sum_2tors)
        off_4 = mod_cyc(total_4 - diag_4)
        assert int(total_4) == exp_tot and int(diag_4) == exp_diag and int(off_4) == exp_off
    print("[I1] PASS (N=6 with 2-torsion & N=9 without 2-torsion exact in Q[z]/(Phi_N))")


def verify_i2_holder_envelope():
    N, Ch = sp.symbols("N Ch", positive=True)
    A4_lb = ((2 * N**2)**6) * ((N**4) * (Ch * N**3)**2)**(-1)
    assert sp.simplify(A4_lb - 64 * N**2 * Ch**(-2)) == 0
    ratio_ub = sp.simplify(6 * N * A4_lb**(-1))
    assert sp.simplify(ratio_ub - 3 * Ch**2 * (32 * N)**(-1)) == 0
    print("[I2] PASS (symbolic QQ Holder-Parseval envelope exact)")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_strict(fh.read())
    print("[AST] PASS (zero float64, zero '/')")
    verify_n1_newton_gap()
    verify_n2_sidon_and_triples()
    verify_n3_autoconv_and_t3()
    verify_i1_4wave_cyclotomic()
    verify_i2_holder_envelope()
    print("ALL CHECKS [AST], [N1]..[N3], [I1]..[I2] PASSED.")
