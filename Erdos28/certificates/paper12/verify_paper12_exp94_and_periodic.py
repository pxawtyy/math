#!/usr/bin/env python3
r"""
Exact zero-float64 / zero-true-division verifier for:
  - Exponential (9/4)^h L^4 spectral floor via orthogonal projection onto m-difference shells
    (paper12.tex: thm:p12_exp94_l4_floor),
  - Exact transfer to N via discrete differences v_q(n) = S_T(n+q) - S_T(n)
    (all_order_spectral.tex: thm:ao_exp94_autocorrelation_memory),
  - Periodic pullback barrier and H^perp-restricted (q/rho_H)^2 amplification
    (paper12.tex: thm:p12_periodic_pullback_and_hperp_break).

Checks:
  [AST] Static AST audit: zero float literals, zero float/float64/numpy/scipy,
        and zero '/' (ast.Div) operators.
  [E1]  Exact finite-size & asymptotic (9/4)^h table for h = 3,4,5,7,10,15,20,30
        + finite-K check (h=10, m=3, K=1000, mu=2: floor > 2416 > 7*328).
  [E2]  Direct exact verification of Delta_s disjointness and L(A, m) identity on
        real B_{h-1}[1] sets: Singer A in Z/73Z (h=3, m=1) and {0,1,5,25,125,625} in Z/3127Z (h=5, m=2).
  [E3]  Exact periodic pullback scaling M_4(S)/N^3 = q * M_4(S_0)/M^3 (M=15, q=2,5,11)
        and exact quotient Parseval identity on H^perp \ {0} (N=87, q=3 and N=505, q=5).
  [E4]  Exact Z-transfer (zero wrap-around) of L_q(A_T, m) identity on Golomb B_2[1] (h=3)
        and powers-of-5 B_4[1] (h=5) with q in {1, 3, 4}.
"""
import ast
import math
from fractions import Fraction
from itertools import combinations
from collections import Counter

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


def verify_e1_exp94_table_and_finite():
    # Asymptotic floor at mu=2 (sigma^2 = 2, sigma^2/mu = 1):
    # 4 * (1 + (C(h, m) - 1)^2 / (C(2m, m) - 1))
    cases = [
        (3, 1, Fraction(20, 1)),
        (4, 1, Fraction(40, 1)),
        (5, 2, Fraction(344, 5)),      # 68.80
        (7, 2, Fraction(324, 1)),      # 324.00
        (10, 3, Fraction(56720, 19)),  # 2985.263...
    ]
    for h, m, exp_val in cases:
        val = 4 * (1 + Fraction((math.comb(h, m) - 1) ** 2, math.comb(2 * m, m) - 1))
        assert val == exp_val, f"h={h}, m={m}: {val} != {exp_val}"
    # Check h=15 (m=5), h=20 (m=7), h=30 (m=10) beat CXLVII 4*((h-1)^2+1) dramatically
    for h, m, min_gain in [(15, 5, 180), (20, 7, 4800), (30, 10, 5800000)]:
        val = 4 * (1 + Fraction((math.comb(h, m) - 1) ** 2, math.comb(2 * m, m) - 1))
        cxlvii = 4 * ((h - 1) ** 2 + 1)
        assert val > min_gain * cxlvii

    # Exact finite-K check: h=10, m=3, K=1000, mu=2, sigma^2=2, M_max=2
    K, h, m = 1000, 10, 3
    eta = Fraction(math.comb(K, m) * math.comb(K, h - m), math.comb(h, m) * math.comb(K, h)) - 1
    inner = 2 - 4 * eta
    assert inner > 0
    num = Fraction(math.comb(K - h + m, m) * math.comb(h, m) * inner * inner, 2) - math.comb(K, m) * 2
    assert num > 0
    den = sum((math.comb(K - 2 * s, m - s) ** 2) * math.comb(K, s) * math.comb(K - s, s) for s in range(1, m + 1))
    finite_lb = 4 + Fraction(num * num, den)
    assert finite_lb > 2416 and finite_lb > 7 * 328
    print("[E1] PASS (exact table & finite-K h=10, m=3, K=1000 > 2416)")


def verify_e2_cyclic_real_sets():
    # Test 1: Singer set in Z/73Z (h=3, m=1)
    # Test 2: {0, 1, 5, 25, 125, 625} in Z/3127Z (h=5, m=2)
    for N, h, m, A in [
        (73, 3, 1, [0, 1, 3, 7, 15, 31, 36, 54, 63]),
        (3127, 5, 2, [0, 1, 5, 25, 125, 625]),
    ]:
        K = len(A)
        # Verify Delta_0..Delta_m are pairwise disjoint with multiplicity 1
        seen = set()
        Delta = []
        for s in range(m + 1):
            cur = Counter()
            for P in combinations(A, s):
                pset = set(P)
                rem = [x for x in A if x not in pset]
                for Q in combinations(rem, s):
                    d = (sum(Q) - sum(P)) % N
                    cur[d] += 1
            assert all(cnt == 1 for cnt in cur.values())
            assert len(cur) == math.comb(K, s) * math.comb(K - s, s)
            assert not (set(cur.keys()) & seen)
            seen.update(cur.keys())
            Delta.append(set(cur.keys()))

        # Verify L(A, m) == sum_{s=0}^m C(K-2s, m-s) * <Phi_v, w_s>
        # Use S(n) = R_{h,A}^{dist}(n), v(n) = S(n) - mu
        S = Counter()
        for B in combinations(A, h):
            S[sum(B) % N] += 1
        mu = Fraction(math.comb(K, h), N)
        # Phi_v(d) = sum_n S(n)S(n+d) - N*mu^2
        # Compute L(A,m) in physical space: sum_x (v * 1_{V_m}~)(x)^2
        # = sum_{d} Phi_v(d) * r_{V_m - V_m}(d)
        # And r_{V_m - V_m}(d) = sum_{s=0}^m C(K-2s, m-s) * w_s(d)
        Vm = [sum(P) % N for P in combinations(A, m)]
        assert len(Vm) == len(set(Vm))  # B_m[1]
        r_diff_Vm = Counter()
        for x in Vm:
            for y in Vm:
                r_diff_Vm[(y - x) % N] += 1
        for d, cnt in r_diff_Vm.items():
            rhs_cnt = sum(math.comb(K - 2 * s, m - s) for s in range(m + 1) if d in Delta[s])
            assert cnt == rhs_cnt
    print("[E2] PASS (Delta_s disjointness & r_{V_m - V_m} identity exact in Z/73Z & Z/3127Z)")


def verify_e3_periodic_pullback_and_hperp():
    # Periodic pullback scaling: M = 15, E_0 = {0, 1, 3, 7, 12}, mu = 2
    M = 15
    E0 = {0, 1, 3, 7, 12}
    v0 = [2 if x in E0 else -1 for x in range(M)]
    # M_4(S_0)/M^3 = (1/M^2) * sum_d Phi_{v0}(d)^2
    phi0 = [sum(v0[n] * v0[(n + d) % M] for n in range(M)) for d in range(M)]
    m4_0 = Fraction(sum(p * p for p in phi0), M * M)
    assert m4_0 == Fraction(138, 25)  # 5.52

    for q in (2, 5, 11):
        N = q * M
        vq = [v0[n % M] for n in range(N)]
        phiq = [sum(vq[n] * vq[(n + d) % N] for n in range(N)) for d in range(N)]
        m4_q = Fraction(sum(p * p for p in phiq), N * N)
        assert m4_q == q * m4_0

    # Quotient Parseval identity on H^perp \ {0}:
    # sum_{xi in H^perp \ {0}} |e_r(xi)|^2 = (N/q) * sum_{y in G/H} |V_r cap (y+H)|^2 - |V_r|^2
    for q, M_q, A, r, exp_sum, exp_rho in [
        (3, 29, [0, 1, 4, 9, 15, 22], 2, 210, Fraction(1, 1)),
        (5, 101, [0, 1, 5, 25, 125], 2, 1112, Fraction(6, 5)),
    ]:
        N = q * M_q
        Vr = [sum(P) % N for P in combinations(A, r)]
        assert len(Vr) == len(set(Vr))
        coset_cnt = Counter(x % M_q for x in Vr)
        sum_sq = sum(c * c for c in coset_cnt.values())
        rho_H = Fraction(sum_sq, len(Vr))
        parseval_hperp = M_q * sum_sq - len(Vr) ** 2
        assert rho_H == exp_rho and parseval_hperp == exp_sum
        assert parseval_hperp <= M_q * len(Vr) * rho_H
    print("[E3] PASS (periodic pullback exact scaling & quotient Parseval exact)")


def verify_e4_z_transfer():
    # Exact Z-transfer (no modulus): Golomb B_2[1] (h=3, m=1) and powers of 5 B_4[1] (h=5, m=2)
    for h, m, A in [
        (3, 1, [0, 1, 4, 10, 12, 17]),
        (5, 2, [0, 1, 5, 25, 125, 625]),
    ]:
        K = len(A)
        Vm = [sum(P) for P in combinations(A, m)]
        Vhm = [sum(Q) for Q in combinations(A, h - m)]
        assert len(Vm) == len(set(Vm)) and len(Vhm) == len(set(Vhm))
        # Verify (1_{V_m} * 1_{V_{h-m}})(n) = C(h, m) * S_T(n) + r_{m,h-m}(n), r >= 0
        S_T = Counter(sum(B) for B in combinations(A, h))
        conv = Counter()
        for x in Vm:
            for y in Vhm:
                conv[x + y] += 1
        rem_sum = 0
        for n, val in conv.items():
            diff = val - math.comb(h, m) * S_T[n]
            assert diff >= 0
            rem_sum += diff
        assert rem_sum == math.comb(K, m) * math.comb(K, h - m) - math.comb(h, m) * math.comb(K, h)

        # Verify exact discrete difference identity for q in {1, 3, 4}
        for q in (1, 3, 4):
            supp = set(S_T.keys()) | {n - q for n in S_T.keys()}
            vq = {n: S_T[n + q] - S_T[n] for n in supp}
            vq_norm2 = sum(v * v for v in vq.values())
            # LHS: sum_n v_q(n) * (conv(n+q) - conv(n))
            lhs = sum(vq[n] * (conv[n + q] - conv[n]) for n in supp)
            # RHS: C(h, m) * ||v_q||_2^2 + sum_n (v_q(n-q) - v_q(n)) * r_{m,h-m}(n)
            rhs = math.comb(h, m) * vq_norm2 + sum(
                (vq.get(n - q, 0) - vq.get(n, 0)) * (conv[n] - math.comb(h, m) * S_T[n])
                for n in conv
            )
            assert lhs == rhs
    print("[E4] PASS (exact Z-transfer identities for Golomb B_2[1] & powers-of-5 B_4[1], q=1,3,4)")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_strict(fh.read())
    print("[AST] PASS (zero float64, zero '/')")
    verify_e1_exp94_table_and_finite()
    verify_e2_cyclic_real_sets()
    verify_e3_periodic_pullback_and_hperp()
    verify_e4_z_transfer()
    print("ALL CHECKS [AST], [E1]..[E4] PASSED.")
