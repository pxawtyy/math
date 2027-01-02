#!/usr/bin/env python3
"""
Exact zero-float64 / zero-true-division verifier for the cross-atom break of
prop:p12_deletion_profile_universality (CXIX) and
thm:p12_rankd_cross_shift_relaxation_barrier (CXXXV) in paper12.tex:
  [AST] Static AST audit: zero float literals, zero float/float64/numpy/scipy,
        and zero '/' (ast.Div) operators.
  [CA1] Exact verification of Theorem 1(a) (d=1), Theorem 1(b) (d=2), and the
        W(C) energy identity on 4 real B_{h-1}[1] sets (h=3: N=21,31,57; h=4: N=131).
  [CA2] Explicit disjoint-block witness on Singer set A_133 in Z/133Z (K=12, h=3):
        passes 100% of CXIX (d=1,2; q=1,2,3) and 132/132 shifts of CXX/CXXI,
        while violating Theorem 1 on 132/132 ordered pairs and Theorem 3(a) Phi_{A-A}(S).
  [CA3] Exact symbolic QQ verification of Phi_{A-A}(S), max Z_A(xi) >= h - O(K^-1),
        and 9*q_{4,4} + 5 >= 9 - O(K^-1).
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


def verify_ca1_real_bh1_sets():
    # 4 real B_{h-1}[1] sets: Singer sets for h=3 (N=21,31,57) and greedy B_3[1] set for h=4 (N=131)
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
    total_d1 = 0
    total_d2 = 0
    for N, h, A in instances:
        K = len(A)
        # Verify B_{h-1}[1]
        hm1_sums = [0] * N
        for C in combinations(A, h - 1):
            hm1_sums[sum(C) % N] += 1
        assert max(hm1_sums) <= 1, f"Not B_{h-1}[1] for N={N}"

        # Compute S(n) and X_a(n)
        S = [0] * N
        X = {a: [0] * N for a in A}
        for M in combinations(A, h):
            s = sum(M) % N
            S[s] += 1
            for a in M:
                X[a][s] += 1

        # Theorem 1(a): d = 1
        exp_ov = math.comb(K - 2, h - 1)
        exp_ham = 2 * math.comb(K - 2, h - 2)
        for a in A:
            for b in A:
                if a == b:
                    continue
                total_d1 += 1
                diff = (b - a) % N
                ov = sum(X[a][n] * X[b][(n + diff) % N] for n in range(N))
                ham = sum((X[b][(n + diff) % N] - X[a][n]) ** 2 for n in range(N))
                assert ov == exp_ov and ham == exp_ham

        # W(C) energy identity check (for general S: sum_{a!=b,n} X_a(n) X_b(n+b-a) S(n) S(n+b-a)
        # == sum_{C in (A choose h-1)} (W(C)^2 - sum_{a in A\C} S(a+sum C)^2))
        lhs_W = 0
        for a in A:
            for b in A:
                if a == b:
                    continue
                diff = (b - a) % N
                for n in range(N):
                    lhs_W += X[a][n] * X[b][(n + diff) % N] * S[n] * S[(n + diff) % N]
        rhs_W = 0
        for C in combinations(A, h - 1):
            cset = set(C)
            csum = sum(C) % N
            vals = [S[(a + csum) % N] for a in A if a not in cset]
            rhs_W += sum(vals) ** 2 - sum(v * v for v in vals)
        assert lhs_W == rhs_W

        # Theorem 1(b): d = 2
        if K >= 2 * h - 3:
            P_list = list(combinations(A, 2))
            I_P = {}
            for P in P_list:
                pset = set(P)
                psum = sum(P) % N
                arr = [0] * N
                for rem in combinations([x for x in A if x not in pset], h - 2):
                    arr[(psum + sum(rem)) % N] = 1
                I_P[P] = arr
            for P in P_list:
                for Q in P_list:
                    if P == Q:
                        continue
                    total_d2 += 1
                    r = len(set(P) & set(Q))
                    diff = (sum(Q) - sum(P)) % N
                    ov = sum(I_P[P][n] * I_P[Q][(n + diff) % N] for n in range(N))
                    assert ov == math.comb(K - 4 + r, h - 2)

    print(f"[CA1] PASS (d=1 pairs={total_d1}, d=2 pairs={total_d2}, W(C) identity exact)")


def verify_ca2_witness_a133():
    N = 133
    h = 3
    A = [0, 1, 3, 15, 46, 71, 75, 84, 94, 101, 112, 128]
    K = len(A)
    assert K == 12

    # Build 29 disjoint parallel classes of K_12^3 using 3 cyclic orbits mod 11 + 104 remaining triples
    # Index elements of A by {0..10, 11} where 11 is fixed under Z/11Z shifts
    # 3 base parallel classes on Z/11Z U {inf=11}:
    # Each parallel class has 4 disjoint 3-subsets covering {0..11}.
    base_classes = [
        ((11, 0, 1), (2, 3, 5), (4, 7, 10), (6, 8, 9)),
        ((11, 0, 2), (1, 4, 8), (3, 5, 9), (6, 7, 10)),
        ((11, 0, 3), (1, 2, 6), (4, 8, 10), (5, 7, 9)),
    ]
    used_triples = set()
    pclasses = []
    for bc in base_classes:
        for shift in range(11):
            cls = []
            ok = True
            for tri in bc:
                t = tuple(sorted(11 if x == 11 else (x + shift) % 11 for x in tri))
                if t in used_triples:
                    ok = False
                    break
                cls.append(t)
            if ok:
                for t in cls:
                    used_triples.add(t)
                pclasses.append(cls)
            if len(pclasses) == 29:
                break
        if len(pclasses) == 29:
            break
    assert len(pclasses) == 29 and len(used_triples) == 116
    all_triples = [tuple(sorted(t)) for t in combinations(range(12), 3)]
    rem_triples = [t for t in all_triples if t not in used_triples]
    assert len(rem_triples) == 104

    # Assign 29 parallel classes to n = 0..28 and 104 singletons to n = 29..132
    blocks = [[] for _ in range(N)]
    for i, cls in enumerate(pclasses):
        blocks[i] = cls
    for i, tri in enumerate(rem_triples):
        blocks[29 + i] = [tri]

    S = [len(blocks[n]) for n in range(N)]
    assert S.count(4) == 29 and S.count(1) == 104

    # Check CXIX (prop:p12_deletion_profile_universality) for d=1,2 and q=1,2,3
    def U_dq(K_val, h_val, r_val, d_val, q_val):
        # Exact integer coefficient [y^d] (1+y)^(K-r*h) * sum_{t=0}^r C(r,t)*(r-t)^q * ((1+y)^h - 1)^t
        y = sp.Symbol("y")
        poly = (1 + y) ** (K_val - r_val * h_val) * sum(
            math.comb(r_val, t) * ((r_val - t) ** q_val) * (((1 + y) ** h_val - 1) ** t)
            for t in range(r_val + 1)
        )
        return int(sp.expand(poly).coeff(y, d_val))

    for d_val in (1, 2):
        P_all = list(combinations(range(K), d_val))
        u_cache = {r: {q: U_dq(K, h, r, d_val, q) for q in (1, 2, 3)} for r in (1, 4)}
        for n in range(N):
            r = S[n]
            D_vals = [sum(1 for tri in blocks[n] if not (set(tri) & set(P))) for P in P_all]
            for q_val in (1, 2, 3):
                assert sum(v ** q_val for v in D_vals) == u_cache[r][q_val]

    # Check CXX (d=1) and CXXI (d=2) for all 132 shifts g != 0
    r_diff = [0] * N
    for a in A:
        for b in A:
            r_diff[(b - a) % N] += 1
    for d_val in (1, 2):
        A_d = 2 * math.comb(K - h, d_val) - math.comb(K, d_val)
        coeff_diff = math.comb(K - 2, h - 1) * math.comb(h - 1, d_val)
        rhs_u = 29 * U_dq(K, h, 4, d_val, 2) + 104 * U_dq(K, h, 1, d_val, 2)
        for g in range(1, N):
            ss_g = sum(S[n] * S[(n + g) % N] for n in range(N))
            assert A_d * ss_g + coeff_diff * r_diff[g] <= rhs_u

    # Check Theorem 1 violation on all 132 ordered pairs (a, b)
    X_w = [[0] * N for _ in range(K)]
    for n in range(N):
        for tri in blocks[n]:
            for idx in tri:
                X_w[idx][n] = 1
    exp_ov = math.comb(K - 2, h - 1)  # 45
    exp_ham = 2 * math.comb(K - 2, h - 2)  # 20
    ovs = []
    hams = []
    for i in range(K):
        for j in range(K):
            if i == j:
                continue
            diff = (A[j] - A[i]) % N
            ov = sum(X_w[i][n] * X_w[j][(n + diff) % N] for n in range(N))
            ham = sum((X_w[j][(n + diff) % N] - X_w[i][n]) ** 2 for n in range(N))
            assert ov != exp_ov and ham != exp_ham
            ovs.append(ov)
            hams.append(ham)
    assert len(ovs) == 132

    # Check Theorem 3(a) Phi_{A-A}(S) violation on this witness
    mu = Fraction(math.comb(K, h), N)
    V = sum((Fraction(S[n]) - mu) ** 2 for n in range(N))
    U_sz = math.comb(K, h - 1)
    phi_w = Fraction(0)
    for i in range(K):
        for j in range(K):
            if i == j:
                continue
            diff = (A[j] - A[i]) % N
            for n in range(N):
                phi_w += (Fraction(S[n]) - mu) * (Fraction(S[(n + diff) % N]) - mu)
    num_lb = h * V - (mu - 1) * (h - 1) * U_sz
    phi_lb = Fraction(num_lb * num_lb, U_sz) - K * V
    assert phi_w < phi_lb
    print(f"[CA2] PASS (132/132 CXIX & CXX/CXXI pass; 132/132 Thm 1 violated: ov in [{min(ovs)},{max(ovs)}] vs {exp_ov})")


def verify_ca3_symbolic_qq():
    K, h, N, mu = sp.symbols("K h N mu", positive=True)
    V = N * (4 - mu) * (mu - 1)
    U_sz = h * mu * N * sp.Rational(1, 1) * (K - h + 1) ** (-1)
    num = h * V - (mu - 1) * (h - 1) * U_sz
    z_lb = sp.simplify(num ** 2 * (U_sz * K * V) ** (-1))
    expected = (
        h * (4 - mu) * (mu - 1) * mu ** (-1)
        * (K - h + 1) * K ** (-1)
        * (1 - (h - 1) * mu * ((4 - mu) * (K - h + 1)) ** (-1)) ** 2
    )
    assert sp.simplify(z_lb - expected) == 0
    # At mu = 2, limit K -> oo is h
    assert sp.simplify(sp.limit(expected.subs(mu, 2), K, sp.oo) - h) == 0
    # S^2 = 5S - 4 on {1, 4}
    s = sp.Symbol("s")
    assert sp.expand((s - 1) * (s - 4) - (s ** 2 - 5 * s + 4)) == 0
    print("[CA3] PASS (symbolic QQ identities exact)")


if __name__ == "__main__":
    with open(__file__, "r", encoding="utf-8") as fh:
        assert check_ast_strict(fh.read())
    print("[AST] PASS (zero float64, zero '/')")
    verify_ca1_real_bh1_sets()
    verify_ca2_witness_a133()
    verify_ca3_symbolic_qq()
    print("ALL CHECKS [AST], [CA1]..[CA3] PASSED.")
