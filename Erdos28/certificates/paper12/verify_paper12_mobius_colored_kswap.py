#!/usr/bin/env python3
"""
Zero-float64 exact/interval verifier for paper12:
  - Theorem 1 (thm:atomic_mobius_colored_kernel):
      (a) Order-r finite differences over atoms S subseteq A and U_2 + A subseteq S_1^c;
      (b) Mobius inversion identity Psi_m(a_1,...,a_m; n) on Pi_m for m in {2,3,4,5};
      (c) Colored Hermitian kernel H_xi(n): phase-shift identity, distinct-pair representation,
          annihilation on S_1, exact zero-mode formula hat(H_xi)(0), and exact sums over xi.
  - Proposition 2 (prop:kswap_pinning_and_moment_barrier):
      Exact 1-swap / 2-swap Parseval & variance pinning identities (L_1, L_2),
      edge identity E(S_4, S_4) = sum R_{h-1,A}(m) k_4(m)(k_4(m)-1),
      3-level identity 2h(h-1) + 8h + 4 = 2(h+1)(h+2), and size-biased {1,4} vs Pois(2) moments.

Suites:
  [AST] Zero-float64 self-audit
  [MC1] Order-r finite differences (r=1,2,3) and U_2 + A subseteq S_1^c
  [MC2] Mobius inversion Psi_m on Pi_m for m=2,3,4,5, h=3,4 on Z/19Z
  [MC3] Colored Hermitian kernel H_xi(n) in 50-dps mpmath.iv on Z/29Z
  [MC4] Exact L_1, L_2 Parseval & variance pinning and E(S_4, S_4) edge identity
  [MC5] Exact Fraction size-biased moments {1,4} vs Pois(2) & symbolic 3-level identity
"""

import ast
import itertools
import math
import pathlib
import sys
import time
from fractions import Fraction

import sympy as sp
from mpmath import iv

iv.dps = 50


def ast_audit():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    blocked = {"fl" + "oat", "fl" + "oat64", "num" + "py", "sci" + "py"}
    allowed_const = {"int", "str", "bool", "NoneType"}
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tn = type(node.value).__name__
            if tn in blocked or tn not in allowed_const:
                bad.append(f"literal {tn} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id.lower() in blocked:
            bad.append(f"name {node.id} at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr.lower() in blocked:
            bad.append(f"attr {node.attr} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0].lower() in blocked:
                    bad.append(f"import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            if (node.module or "").split(".")[0].lower() in blocked:
                bad.append(f"from-import {node.module} at line {node.lineno}")
    assert not bad, f"[AST] FAIL: {bad}"
    print(f"[AST] PASS (0 float literals, 0 float/float64/numpy/scipy refs, {time.perf_counter() - t0:.2f}s)")


def multiset_reps(N, A, h):
    """Return list R[n] = number of unordered h-multisets from A summing to n mod N."""
    if h < 0:
        return [0] * N
    if h == 0:
        out = [0] * N
        out[0] = 1
        return out
    R = [0] * N
    for tup in itertools.combinations_with_replacement(A, h):
        R[sum(tup) % N] += 1
    return R


def multiset_list_by_sum(N, A, h):
    """Return dict n -> list of unordered h-multisets (as sorted tuples) summing to n mod N."""
    out = [[] for _ in range(N)]
    for tup in itertools.combinations_with_replacement(A, h):
        out[sum(tup) % N].append(tup)
    return out


def set_partitions(seq):
    """Yield all partitions of list seq as lists of blocks."""
    if not seq:
        yield []
        return
    first = seq[0]
    for part in set_partitions(seq[1:]):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def check_MC1_finite_differences_and_U2():
    t0 = time.perf_counter()
    N = 19
    A = [0, 1, 2, 4, 7, 12]
    for h in (3, 4):
        R_h = multiset_reps(N, A, h)
        # Order-r finite differences for r = 1, 2, 3
        for r in (1, 2, 3):
            R_hr = multiset_reps(N, A, h - r)
            for S in itertools.combinations(A, r):
                sum_S = sum(S) % N
                # Compute sum_{T subseteq S} (-1)^{|T|} R_{h, A \ T}(n)
                lhs = [0] * N
                for k_t in range(r + 1):
                    sign = -1 if (k_t % 2 == 1) else 1
                    for T in itertools.combinations(S, k_t):
                        A_rem = [x for x in A if x not in T]
                        R_rem = multiset_reps(N, A_rem, h)
                        for n in range(N):
                            lhs[n] += sign * R_rem[n]
                for n in range(N):
                    assert lhs[n] == R_hr[(n - sum_S) % N], (h, r, S, n)
        # Inclusion U_2 + A subseteq S_1^c
        R_hm1 = multiset_reps(N, A, h - 1)
        U2 = {m for m in range(N) if R_hm1[m] >= 2}
        S1 = {n for n in range(N) if R_h[n] == 1}
        U2_plus_A = {(m + a) % N for m in U2 for a in A}
        assert U2_plus_A.isdisjoint(S1)
        assert Fraction(len(U2_plus_A), N) <= Fraction(N - len(S1), N)
    print(f"[MC1] PASS (order-r finite differences r=1,2,3 & U_2+A subseteq S_1^c exact on Z/19Z, {time.perf_counter() - t0:.2f}s)")


def check_MC2_mobius_psi():
    t0 = time.perf_counter()
    N = 19
    A = [0, 1, 2, 4, 7, 12]
    for h in (3, 4):
        M_by_n = multiset_list_by_sum(N, A, h)
        R_table = {r: multiset_reps(N, A, r) for r in range(-5, h + 1)}
        for m in (2, 3, 4, 5):
            parts = list(set_partitions(list(range(m))))
            # Test all m-subsets of A (at most C(6,3)=20 subsets)
            for atoms in itertools.combinations(A, m):
                for n in range(N):
                    # Direct count: ordered m-tuples (M_1,...,M_m) of pairwise distinct multisets with atoms[j] in M_j
                    cands = [[M for M in M_by_n[n] if atoms[j] in M] for j in range(m)]
                    direct = 0
                    for prod_tup in itertools.product(*cands):
                        if len(set(prod_tup)) == m:
                            direct += 1
                    # Mobius formula on Pi_m
                    mob = 0
                    for pi in parts:
                        term = 1
                        for B in pi:
                            sz = len(B)
                            mu_B = ((-1) ** (sz - 1)) * math.factorial(sz - 1)
                            sB = sum(atoms[j] for j in B) % N
                            term *= mu_B * R_table[h - sz][(n - sB) % N]
                        mob += term
                    assert direct == mob, (h, m, atoms, n, direct, mob)
                    if m == 2 and len(M_by_n[n]) == 1:
                        assert mob == 0
    print(f"[MC2] PASS (Mobius identity Psi_m exact for all m=2,3,4,5, h=3,4 on Z/19Z, {time.perf_counter() - t0:.2f}s)")


def check_MC3_colored_kernel_iv():
    t0 = time.perf_counter()
    N = 29
    A = [0, 1, 2, 4, 9, 15]
    K = len(A)
    h = 3
    R_h = multiset_reps(N, A, h)
    R_hm1 = multiset_reps(N, A, h - 1)
    R_hm2 = multiset_reps(N, A, h - 2)
    M_by_n = multiset_list_by_sum(N, A, h)

    # Precompute e(-k / N) = cos(2*pi*k/N) - i*sin(2*pi*k/N) in 50-dps mpmath.iv
    two_pi_N = (2 * iv.pi) / iv.mpf(N)
    cos_t = [iv.cos(two_pi_N * k) for k in range(N)]
    sin_t = [iv.sin(two_pi_N * k) for k in range(N)]

    def exp_neg(k):
        k %= N
        return iv.mpc(cos_t[k], -sin_t[k])

    def dft(vec):
        # hat(v)(zeta) = (1/N) sum_n v(n) e(-zeta*n / N)
        out = []
        for zeta in range(N):
            s = iv.mpc(0, 0)
            for n in range(N):
                s += vec[n] * exp_neg(zeta * n)
            out.append(s / iv.mpf(N))
        return out

    ind_A = [iv.mpf(1 if n in A else 0) for n in range(N)]
    hat_1A = dft(ind_A)
    hat_Rhm1 = dft([iv.mpf(x) for x in R_hm1])
    Z_A = [((abs(hat_1A[xi]) ** 2) * iv.mpf(N * N)) / iv.mpf(K) for xi in range(N)]

    # Precompute H_xi(n) for all xi, n
    H_mat = [[None] * N for _ in range(N)]
    tol = iv.mpf("1e-35").b

    for xi in range(N):
        # P_1(n; xi) and P_{1,-1}(n; xi)
        P1 = []
        P1_0 = []
        P1m1 = []
        for n in range(N):
            s1 = iv.mpc(0, 0)
            s0 = iv.mpf(0)
            for a in A:
                rm = iv.mpf(R_hm1[(n - a) % N])
                s1 += exp_neg(xi * a) * rm
                s0 += rm
            P1.append(s1)
            P1_0.append(s0)
            s11 = iv.mpc(0, 0)
            for a in A:
                for b in A:
                    if a != b:
                        s11 += exp_neg(xi * (a - b)) * iv.mpf(R_hm2[(n - a - b) % N])
            P1m1.append(s11)

        # (i) Phase-shift identity: hat(P_1(.; xi))(zeta) == N * hat_1A(xi + zeta) * hat_Rhm1(zeta)
        hat_P1 = dft(P1)
        for zeta in range(N):
            rhs = iv.mpf(N) * hat_1A[(xi + zeta) % N] * hat_Rhm1[zeta]
            diff = hat_P1[zeta] - rhs
            assert abs(diff.real).b < tol and abs(diff.imag).b < tol

        # (ii) Distinct-pair representation & annihilation on R_h <= 1
        for n in range(N):
            h_val = (abs(P1[n]) ** 2) - P1_0[n] - P1m1[n]
            assert abs(h_val.imag).b < tol
            h_re = h_val.real
            H_mat[xi][n] = h_re

            # Direct sum over M_1 != M_2
            M_list = M_by_n[n]
            w_list = [sum((exp_neg(xi * a) for a in set(M)), iv.mpc(0, 0)) for M in M_list]
            direct = iv.mpc(0, 0)
            for i in range(len(M_list)):
                for j in range(len(M_list)):
                    if i != j:
                        direct += w_list[i] * iv.mpc(w_list[j].real, -w_list[j].imag)
            assert abs(direct.imag).b < tol
            assert abs(h_re - direct.real).b < tol
            if R_h[n] <= 1:
                assert abs(h_re).b < tol

        # (iii) Exact zero-mode formula hat(H_xi)(0)
        hat_H0 = sum(H_mat[xi], iv.mpf(0)) / iv.mpf(N)
        term1 = iv.mpf(K) * sum(
            ((Z_A[(xi + zeta) % N] - 1) * (abs(hat_Rhm1[zeta]) ** 2) for zeta in range(1, N)),
            iv.mpf(0),
        )
        term2 = (iv.mpf(2 * K) / iv.mpf(N)) * iv.mpf(sum(math.comb(r, 2) for r in R_hm1))
        c_hm1 = math.comb(K + h - 2, h - 1)
        c_hm2 = math.comb(K + h - 3, h - 2)
        term3 = (iv.mpf(K * c_hm1 * c_hm1) / iv.mpf(N * N) - iv.mpf(K * c_hm2) / iv.mpf(N)) * (Z_A[xi] - 1)
        assert abs(hat_H0 - (term1 + term2 + term3)).b < tol

    # (iv) Exact sums (1/N) sum_xi H_xi(n) and (1/N) sum_xi H_xi(n)^2 >= sum_{M1 != M2} |supp(M1)| |supp(M2)|
    for n in range(N):
        M_list = M_by_n[n]
        supps = [set(M) for M in M_list]
        avg1 = sum((H_mat[xi][n] for xi in range(N)), iv.mpf(0)) / iv.mpf(N)
        exp1 = sum(len(supps[i] & supps[j]) for i in range(len(M_list)) for j in range(len(M_list)) if i != j)
        assert abs(avg1 - iv.mpf(exp1)).b < tol

        avg2 = sum((H_mat[xi][n] ** 2 for xi in range(N)), iv.mpf(0)) / iv.mpf(N)
        lb2 = sum(len(supps[i]) * len(supps[j]) for i in range(len(M_list)) for j in range(len(M_list)) if i != j)
        assert avg2.a >= iv.mpf(lb2).a - tol

    print(f"[MC3] PASS (H_xi phase shift, distinct-pair, zero-mode, and xi-sums certified in 50-dps iv on Z/29Z, {time.perf_counter() - t0:.2f}s)")


def check_MC4_kswap_pinning_and_edges():
    t0 = time.perf_counter()
    N = 29
    A = [0, 1, 2, 4, 9, 15]
    K = len(A)
    h = 3
    R_h = multiset_reps(N, A, h)
    R_hm1 = multiset_reps(N, A, h - 1)
    # Center Y so E[Y] = 0: Y(n) = R_h(n) - mu
    mu = Fraction(sum(R_h), N)
    Y = [Fraction(R_h[n]) - mu for n in range(N)]
    assert sum(Y) == 0

    L1 = [sum(Y[(m + a) % N] for a in A) for m in range(N)]
    L2 = [sum(Y[(m + a1 + a2) % N] for a1 in A for a2 in A) for m in range(N)]
    assert sum(L1) == 0 and sum(L2) == 0

    # Variance pinning decomposition of L_1 over S_{h-1}
    S_hm1 = [m for m in range(N) if R_hm1[m] > 0]
    S_hm1_c = [m for m in range(N) if R_hm1[m] == 0]
    theta = Fraction(len(S_hm1), N)
    M1 = sum(L1[m] for m in S_hm1) / len(S_hm1)
    lhs = sum(x * x for x in L1) / N
    rhs = (
        sum((L1[m] - M1) ** 2 for m in S_hm1) / N
        + sum((L1[m] + (theta / (1 - theta)) * M1) ** 2 for m in S_hm1_c) / N
        + (theta / (1 - theta)) * M1 * M1
    )
    assert lhs == rhs

    # Cross-check Parseval in 50-dps mpmath.iv: (1/N) sum L_1^2 == K sum_{xi!=0} Z_A(xi) |v(xi)|^2
    # and (1/N) sum L_2^2 == K^2 sum_{xi!=0} Z_A(xi)^2 |v(xi)|^2
    two_pi_N = (2 * iv.pi) / iv.mpf(N)
    exp_neg = [iv.mpc(iv.cos(two_pi_N * k), -iv.sin(two_pi_N * k)) for k in range(N)]

    def dft_frac(vec):
        out = []
        for xi in range(N):
            s = iv.mpc(0, 0)
            for n in range(N):
                v_iv = iv.mpf(vec[n].numerator) / iv.mpf(vec[n].denominator)
                s += v_iv * exp_neg[(xi * n) % N]
            out.append(s / iv.mpf(N))
        return out

    v_hat = dft_frac(Y)
    hat_1A = dft_frac([Fraction(1 if n in A else 0) for n in range(N)])
    Z_A = [((abs(hat_1A[xi]) ** 2) * iv.mpf(N * N)) / iv.mpf(K) for xi in range(N)]

    p1_spec = iv.mpf(K) * sum((Z_A[xi] * (abs(v_hat[xi]) ** 2) for xi in range(1, N)), iv.mpf(0))
    p2_spec = iv.mpf(K * K) * sum(((Z_A[xi] ** 2) * (abs(v_hat[xi]) ** 2) for xi in range(1, N)), iv.mpf(0))
    lhs1_iv = iv.mpf(lhs.numerator) / iv.mpf(lhs.denominator)
    lhs2 = sum(x * x for x in L2) / N
    lhs2_iv = iv.mpf(lhs2.numerator) / iv.mpf(lhs2.denominator)
    tol = iv.mpf("1e-35").b
    assert abs(p1_spec - lhs1_iv).b < tol
    assert abs(p2_spec - lhs2_iv).b < tol

    # Edge identity E(S, S) = sum_m R_{h-1,A}(m) k_S(m)(k_S(m) - 1) on S = {n : R_h(n) >= 3}
    S_hi = {n for n in range(N) if R_h[n] >= 3}
    E_direct = 0
    for n in S_hi:
        for np in S_hi:
            for a in A:
                for b in A:
                    if a != b and (b - a) % N == (np - n) % N:
                        E_direct += R_hm1[(n - a) % N]
    E_formula = 0
    for m in range(N):
        km = sum(1 for a in A if (m + a) % N in S_hi)
        E_formula += R_hm1[m] * km * (km - 1)
    assert E_direct == E_formula

    print(f"[MC4] PASS (L_1/L_2 Parseval, variance pinning & E(S_4,S_4) edge identity exact, {time.perf_counter() - t0:.2f}s)")


def check_MC5_size_biased_barrier():
    t0 = time.perf_counter()
    # Size-biased {1, 4} law: P*(R=1) = 1/3 (Y=-1), P*(R=4) = 2/3 (Y=+2)
    p1s, p4s = Fraction(1, 3), Fraction(2, 3)
    assert p1s * (-1) + p4s * 2 == 1
    assert p1s * 1 + p4s * 4 - 1 == 2
    assert p1s * (-1) + p4s * 8 == 5
    # Unbiased {1, 4}: P(R=1) = 2/3, P(R=4) = 1/3 => E[Y^4] = 6
    assert Fraction(2, 3) * 1 + Fraction(1, 3) * 16 == 6

    # Size-biased Pois(2): Y* = X - 1 where X ~ Pois(2)
    # Exact raw moments of Pois(2): E[X^0..4] = [1, 2, 6, 22, 94]
    m_pois = [Fraction(1), Fraction(2), Fraction(6), Fraction(22), Fraction(94)]
    E_Ys = m_pois[1] - 1
    E_Ys2 = m_pois[2] - 2 * m_pois[1] + 1
    Var_Ys = E_Ys2 - E_Ys * E_Ys
    E_Ys3 = m_pois[3] - 3 * m_pois[2] + 3 * m_pois[1] - 1
    E_Y4 = m_pois[4] - 8 * m_pois[3] + 24 * m_pois[2] - 32 * m_pois[1] + 16
    assert E_Ys == 1 and Var_Ys == 2 and E_Ys3 == 9 and E_Y4 == 14

    # Symbolic 3-level identity: 2h(h-1) + 8h + 4 == 2(h+1)(h+2)
    h_sym = sp.Symbol("h")
    assert sp.expand(2 * h_sym * (h_sym - 1) + 8 * h_sym + 4 - 2 * (h_sym + 1) * (h_sym + 2)) == 0
    print(f"[MC5] PASS (size-biased moments {{1,4}} vs Pois(2) & 3-level identity exact, {time.perf_counter() - t0:.2f}s)")


def main():
    t_all = time.perf_counter()
    ast_audit()
    check_MC1_finite_differences_and_U2()
    check_MC2_mobius_psi()
    check_MC3_colored_kernel_iv()
    check_MC4_kswap_pinning_and_edges()
    check_MC5_size_biased_barrier()
    print(f"ALL SUITES [AST], [MC1]-[MC5] PASS ({time.perf_counter() - t_all:.2f}s)")


if __name__ == "__main__":
    main()
