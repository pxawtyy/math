#!/usr/bin/env python3
"""
Zero-float64 exact/interval verifier for Paper #11:
Combinatorial Rigidity, Absence of Collisions, and Post-K=11-Barrier Diagnosis.

Suites:
  [AST] Zero-float64 self-audit (zero float literals, zero float/float64/numpy/scipy refs)
  [TR1] Exhaustive verification of lem:disjoint_diff_2coloring for L = 2..16
  [TR2] Exhaustive DFS certification of all 949 colliding seed pairs for m_0 in {3..7},
        plus ([0,2],[0,2]) UNSAT for m_0 in {5,6,7,8,9,10,12} and positive control
  [TR3] Non-de Bruijn factorization Q_0 = 1+w^5, Q_1 = 1+w^2, M = 4 (to degree 256)
        and exhaustive search for U(w) = 1+(1-w)P(w) over b_0 = prod(1+w^{4^k})
  [TR4] Same-radius shift inequality & exact identity g^2 - 4*w*h^2 = q^2 in Fraction / mpmath.iv
  [TR5] Exact Fraction verification of Poisson model contrast K = 9 vs K = 11
"""

import ast
import sys
import time
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 50
iv = mp.iv
iv.dps = 50


def iv_rat(p, q=1):
    if isinstance(p, Fraction):
        return iv.mpf(p.numerator) / iv.mpf(p.denominator)
    return iv.mpf(p) / iv.mpf(q)


def ast_audit():
    t0 = time.perf_counter()
    blocked = {"fl" + "oat", "float" + "64", "num" + "py", "sci" + "py"}
    allowed_constants = {"int", "str", "bool", "NoneType"}
    source = open(__file__, "r", encoding="utf-8").read()
    tree = ast.parse(source, filename=__file__)
    bad = []

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname in blocked or tname not in allowed_constants:
                bad.append(f"literal type {tname} at line {node.lineno}")
        if isinstance(node, ast.Name):
            if node.id.lower() in blocked:
                bad.append(f"name {node.id} at line {node.lineno}")
        if isinstance(node, ast.Attribute):
            if node.attr.lower() in blocked:
                bad.append(f"attribute {node.attr} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0].lower() in blocked:
                    bad.append(f"import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0].lower()
            if root in blocked:
                bad.append(f"from-import {node.module} at line {node.lineno}")

    if bad:
        print("[AST] FAIL:", bad)
        sys.exit(1)
    print(f"[AST] PASS (0 float literals, 0 float/float64/numpy/scipy refs, {time.perf_counter() - t0:.2f}s)")


def check_tr1_disjoint_diff_2coloring():
    t0 = time.perf_counter()
    # Exhaustive check of lem:disjoint_diff_2coloring for L = 2..16 using bitmasks
    for L in range(2, 17):
        valid_nontrivial = []
        # By symmetry fix 0 in C_0 (bit 0 = 0 in C_1 mask)
        for mask in range(1 << (L - 1)):
            c1 = mask << 1  # bit 0 is 0 -> 0 in C_0
            c0 = ((1 << L) - 1) ^ c1
            # Compute positive differences of C_0 and C_1 using bit shifts
            # d in (C_0 - C_0) iff (c0 & (c0 >> d)) != 0
            ok = True
            for d in range(1, L):
                if (c0 & (c0 >> d)) and (c1 & (c1 >> d)):
                    ok = False
                    break
            if not ok:
                continue
            k0 = c0.bit_count()
            k1 = c1.bit_count()
            if min(k0, k1) >= 2:
                valid_nontrivial.append((c0, c1))
        if L == 5:
            # Unique partition (up to swap) with min(|C_0|,|C_1|) >= 2 is {0,4} U {1,2,3}
            assert len(valid_nontrivial) == 1, (L, valid_nontrivial)
            assert valid_nontrivial[0] == ((1 << 0) | (1 << 4), (1 << 1) | (1 << 2) | (1 << 3))
        elif L >= 6:
            assert len(valid_nontrivial) == 1, (L, valid_nontrivial)
            # Only C_1 = {1,2,...,L-2}, C_0 = {0, L-1}
            assert valid_nontrivial[0][0] == ((1 << 0) | (1 << (L - 1)))
    print(f"[TR1] PASS (lem:disjoint_diff_2coloring exhaustively verified for L=2..16, {time.perf_counter() - t0:.2f}s)")


def dfs_extends(A0_init, A1_init, m0, N_max=100, min_each_in=50, need_each=2):
    """Return True if (A0_init, A1_init) with elements in [0, m0) extends to a valid
    1-tiling on [m0, N_max] having >= need_each elements of each set in [m0, min_each_in].
    Uses bitmasks for fast exact integer backtracking."""
    # Check initial seeds have no collision >= m0
    a0_bits = 0
    for x in A0_init:
        a0_bits |= 1 << x
    a1_bits = 0
    for y in A1_init:
        a1_bits |= 1 << y

    cov_bits = 0
    for x in A0_init:
        for y in A1_init:
            s = x + y
            if s >= m0:
                bit = 1 << s
                if cov_bits & bit:
                    return False
                cov_bits |= bit

    full_mask = (1 << (N_max + 1)) - 1
    target_mask = full_mask ^ ((1 << m0) - 1)

    def backtrack(pos, A0, A1, cov, c0_new, c1_new):
        # Advance pos to the first uncovered sum in [m0, N_max]
        while pos <= N_max and (cov & (1 << pos)):
            pos += 1
        if pos > N_max:
            return c0_new >= need_each and c1_new >= need_each

        # If we already passed min_each_in and still lack elements, prune immediately
        if pos > min_each_in and (c0_new < need_each or c1_new < need_each):
            return False

        # Branch 1: put pos into A0 (since 0 in A1, this covers pos + A1)
        new_cov = A1 << pos
        # Collision check in [m0, N_max]
        if not ((new_cov & cov) & target_mask):
            nc = (cov | new_cov) & full_mask
            nc0 = c0_new + (1 if pos <= min_each_in else 0)
            if backtrack(pos + 1, A0 | (1 << pos), A1, nc, nc0, c1_new):
                return True

        # Branch 2: put pos into A1 (since 0 in A0, this covers pos + A0)
        new_cov = A0 << pos
        if not ((new_cov & cov) & target_mask):
            nc = (cov | new_cov) & full_mask
            nc1 = c1_new + (1 if pos <= min_each_in else 0)
            if backtrack(pos + 1, A0, A1 | (1 << pos), nc, c0_new, nc1):
                return True

        return False

    return backtrack(m0, a0_bits, a1_bits, cov_bits & full_mask, 0, 0)


def check_tr2_dfs_collisions():
    t0 = time.perf_counter()
    # Enumerate ALL unordered pairs {A0, A1} in [0, m0) (up to swap symmetry) with
    # 0 in A0 intersect A1, at least one collision below m0, and no collision >= m0:
    # counts are 4 + 17 + 60 + 208 + 660 = 949.
    counts = {}
    total_pairs = 0
    survivors = 0
    for m0 in (3, 4, 5, 6, 7):
        cnt = 0
        # Elements in [1, m0-1]
        for mA0 in range(1 << (m0 - 1)):
            A0 = [0] + [i + 1 for i in range(m0 - 1) if (mA0 >> i) & 1]
            # Symmetry breaking: only check ordered pairs? Let's check whether 4,17,60,208,660 is unordered!
            for mA1 in range(mA0, 1 << (m0 - 1)):
                A1 = [0] + [i + 1 for i in range(m0 - 1) if (mA1 >> i) & 1]
                # Count representations of sums < m0 and >= m0
                seen_below = set()
                seen_above = set()
                coll_below = False
                coll_above = False
                ok_cover = True
                for x in A0:
                    for y in A1:
                        s = x + y
                        if s < m0:
                            if s in seen_below:
                                coll_below = True
                            else:
                                seen_below.add(s)
                        else:
                            if s in seen_above:
                                coll_above = True
                                break
                            seen_above.add(s)
                    if coll_above:
                        break
                if coll_above or not coll_below:
                    continue
                cnt += 1
                total_pairs += 1
                if dfs_extends(A0, A1, m0, N_max=100, min_each_in=50, need_each=2):
                    survivors += 1
                    raise AssertionError(f"Unexpected survivor at m0={m0}: A0={A0}, A1={A1}")
        counts[m0] = cnt
    assert counts == {3: 4, 4: 17, 5: 60, 6: 208, 7: 660}, f"Counts mismatch: {counts}"
    assert total_pairs == 949 and survivors == 0

    # Check ([0,2], [0,2]) UNSAT for m0 in {5, 6, 7, 8, 9, 10, 12}
    for m0 in (5, 6, 7, 8, 9, 10, 12):
        assert not dfs_extends([0, 2], [0, 2], m0, N_max=100, min_each_in=50, need_each=2), m0

    # Positive control without collision: ([0, 5], [0, 2], m0 = 4) -> SOL
    assert dfs_extends([0, 5], [0, 2], 4, N_max=100, min_each_in=50, need_each=2)

    print(f"[TR2] PASS (0/{total_pairs} colliding seed pairs survive m0=3..7; counts={counts}; ([0,2],[0,2]) UNSAT; control SOL, {time.perf_counter() - t0:.2f}s)")


def check_tr3_debruijn_and_multipliers():
    t0 = time.perf_counter()
    # 1. Exact polynomial check up to degree 256 of the non-de Bruijn example:
    #    Q_0(w) = 1 + w^5, Q_1(w) = 1 + w^2, M = 4, f_0 f_1 = (1-w)^{-1} - w - w^3
    deg = 256
    # f_tilde_0 = prod_{k>=0} (1 + w^{4*16^k})? No, for M=4, any exact factorization of (1-w^4)^{-1}:
    # Take f_tilde_0(w) = prod_{k>=0} (1 + w^{4 * 2^{2k}}), f_tilde_1(w) = prod_{k>=0} (1 + w^{4 * 2^{2k+1}})
    # Actually simplest: Q_0 Q_1 / (1 - w^4) == (1 - w)^{-1} - w - w^3!
    Q0 = [0] * 6
    Q0[0] = 1
    Q0[5] = 1
    Q1 = [0] * 3
    Q1[0] = 1
    Q1[2] = 1
    Q01 = [0] * (deg + 1)
    for i, c0 in enumerate(Q0):
        for j, c1 in enumerate(Q1):
            if c0 and c1 and i + j <= deg:
                Q01[i + j] += c0 * c1
    # Divide by (1 - w^4) = sum_{t>=0} w^{4t}
    prod = [0] * (deg + 1)
    for n in range(deg + 1):
        prod[n] = Q01[n] + (prod[n - 4] if n >= 4 else 0)
    expected = [1] * (deg + 1)
    expected[1] = 0
    expected[3] = 0
    assert prod == expected
    # Also verify Q_0 Q_1 mod (1 - w^4) == 1 + w + w^2 + w^3
    mod4 = [0, 0, 0, 0]
    for i in range(deg + 1):
        mod4[i % 4] += Q01[i]
    assert mod4 == [1, 1, 1, 1]

    # 2. Exhaustive search for U(w) = 1 + (1-w)P(w) with deg P <= 5, P in {-1, 0, 1}[w]
    #    having at least one +1 coefficient, such that U(w) b_0(w) in {0, 1}[[w]]
    #    where b_0(w) = prod_{k>=0} (1 + w^{4^k}) (checked up to degree 128).
    check_deg = 128
    b0 = [0] * (check_deg + 1)
    b0[0] = 1
    p4 = 1
    while p4 <= check_deg:
        for n in range(check_deg, p4 - 1, -1):
            b0[n] += b0[n - p4]
        p4 *= 4
    # Precompute nonzero indices of b0 up to check_deg
    b0_idx = [n for n, v in enumerate(b0) if v]
    assert all(v == 1 for v in b0 if v)

    hits = 0
    # Encode P(w) = sum_{i=0}^5 c_i w^i with c_i in {-1, 0, 1} (3^6 = 729 polynomials)
    for code in range(729):
        tmp = code
        P = []
        has_pos = False
        for _ in range(6):
            d = tmp % 3
            tmp //= 3
            c = d - 1  # in {-1, 0, 1}
            if c == 1:
                has_pos = True
            P.append(c)
        if not has_pos:
            continue
        # U(w) = 1 + (1-w)P(w) has degree <= 7
        U = [0] * 8
        U[0] = 1
        for i, c in enumerate(P):
            U[i] += c
            U[i + 1] -= c
        # Check coeffs of U(w) * b0(w) up to check_deg
        ok = True
        for n in range(check_deg + 1):
            s = 0
            for j, uj in enumerate(U):
                if uj and j <= n and b0[n - j]:
                    s += uj
            if s != 0 and s != 1:
                ok = False
                break
        if ok:
            hits += 1
    assert hits == 0
    print(f"[TR3] PASS (Q0=1+w^5, Q1=1+w^2, M=4 verified to deg {deg}; 0 hits for U=1+(1-w)P on b0, {time.perf_counter() - t0:.2f}s)")


def check_tr4_shift_and_algebraic_identity():
    t0 = time.perf_counter()

    def build_debruijn_pair(base0, base1, N):
        # Product tiling with factors base0 at even steps, base1 at odd steps:
        # b0(w) = prod_{k>=0} (1 + w^{M_k} + ... + w^{(base0-1)M_k})
        # b1(w) = prod_{k>=0} (1 + w^{base0*M_k} + ... + w^{(base1-1)*base0*M_k})
        # where M_k = (base0*base1)^k
        A0 = [0]
        A1 = [0]
        M = 1
        while M <= N:
            A0 = [x + d * M for x in A0 for d in range(base0) if x + d * M <= N]
            M0 = M * base0
            if M0 <= N:
                A1 = [y + d * M0 for y in A1 for d in range(base1) if y + d * M0 <= N]
            M *= base0 * base1
        return sorted(set(A0)), sorted(set(A1))

    # Test on (2, 2) and (3, 2) de Bruijn tilings at N = 120 and exact rationals r in {1/2, 2/3, 4/5}
    for (b0, b1) in ((2, 2), (3, 2)):
        N = 120
        A0, A1 = build_debruijn_pair(b0, b1, N)
        # Verify exact tiling property on [0, N]
        cov = [0] * (N + 1)
        for x in A0:
            for y in A1:
                if x + y <= N:
                    cov[x + y] += 1
        assert all(c == 1 for c in cov)

        # Verify exact polynomial identity g(w)^2 - 4*w*h(w)^2 == q(w)^2 up to degree N
        f0 = [0] * (N + 1)
        for x in A0:
            f0[x] = 1
        f1 = [0] * (N + 1)
        for y in A1:
            f1[y] = 1
        f0_sq = [0] * (N + 1)
        f1_sq = [0] * (N + 1)
        h = [0] * (N + 1)
        for i in range(N + 1):
            if f0[i]:
                for j in range(N + 1 - i):
                    if f0[j]:
                        f0_sq[i + j] += 1
                    if f1[j]:
                        h[i + j] += 1
            if f1[i]:
                for j in range(N + 1 - i):
                    if f1[j]:
                        f1_sq[i + j] += 1
        g = [f0_sq[n] + (f1_sq[n - 1] if n >= 1 else 0) for n in range(N + 1)]
        q = [f0_sq[n] - (f1_sq[n - 1] if n >= 1 else 0) for n in range(N + 1)]
        for n in range(N + 1):
            g2 = sum(g[i] * g[n - i] for i in range(n + 1))
            q2 = sum(q[i] * q[n - i] for i in range(n + 1))
            wh2 = 4 * sum(h[i] * h[n - 1 - i] for i in range(n)) if n >= 1 else 0
            assert g2 - wh2 == q2

        # Verify same-radius shift inequality in exact Fraction arithmetic:
        #   M_j(r) >= mu_j(r) + (mu_j(r) - (1-r) f_j(r^2))^2 / (2 theta_j(r))
        #   and theta_0(r) + theta_1(r) <= 1
        for r in (Fraction(1, 2), Fraction(2, 3), Fraction(4, 5)):
            S = []
            for Aj in (A0, A1):
                Aj_set = set(Aj)
                Sj = sorted({a2 - a1 for a1 in Aj for a2 in Aj if a2 > a1})
                S.append(Sj)
                # Compute exact truncated sums on A_j
                f_r = sum((r ** a) for a in Aj)
                f_r2 = sum((r ** (2 * a)) for a in Aj)
                mu_j = (1 - r) * f_r * f_r
                theta_j = (1 - r) * sum((r ** d) for d in Sj)
                # M_j(r) = (1-r) * sum_m r_{Aj}(m)^2 r^m
                rA = {}
                for x in Aj:
                    for y in Aj:
                        rA[x + y] = rA.get(x + y, 0) + 1
                M_j = (1 - r) * sum(Fraction(c * c) * (r ** m) for m, c in rA.items())
                if theta_j > 0:
                    num = mu_j - (1 - r) * f_r2
                    rhs = mu_j + (num * num) / (2 * theta_j)
                    assert M_j >= rhs, (b0, b1, r, M_j, rhs)
            # Check disjointness of S_0 and S_1 (exact tiling => m_0 = 0!)
            assert not (set(S[0]) & set(S[1]))
            theta_sum = (1 - r) * (sum((r ** d) for d in S[0]) + sum((r ** d) for d in S[1]))
            assert theta_sum < 1

    print(f"[TR4] PASS (same-radius shift inequality & g^2-4wh^2=q^2 exact in Fraction on (2,2) & (3,2) de Bruijn, {time.perf_counter() - t0:.2f}s)")


def check_tr5_poisson_k9_vs_k11():
    t0 = time.perf_counter()
    # Independent Poisson model: c_m = 2 Pois(alpha/2), d_m = 2 Pois(alpha^{-1}/2)
    # r_A(2m) = 2 Pois(mu/2) with mu = alpha + alpha^{-1} >= 2, M = E[r_A^2] = mu^2 + 2*mu.
    # Under r_A in {2, 4, ..., 2L} (E_even = empty): M <= (2L + 2)*mu - 4*L.
    # K = 9 (2L = 8): (mu^2 + 2*mu) - (10*mu - 16) = (mu - 4)^2 >= 0 (tangent at mu = 4)
    for mu in (Fraction(2), Fraction(3), Fraction(4), Fraction(5), Fraction(6)):
        M = mu * mu + 2 * mu
        gap_k9 = M - (10 * mu - 16)
        assert gap_k9 == (mu - 4) * (mu - 4) >= 0
    # K = 11 (2L = 10): at mu = 5, M - (12*mu - 20) = 35 - 40 = -5 < 0
    mu5 = Fraction(5)
    assert (mu5 * mu5 + 2 * mu5) - (12 * mu5 - 20) == -5
    # Exact alpha at mu = 5: alpha = (5 + sqrt(21))/2, 1/(2*alpha) = (5 - sqrt(21))/4
    sqrt21 = iv.sqrt(21)
    alpha5 = (5 + sqrt21) / 2
    p0_A0 = iv.mpf(1) / (2 * alpha5)
    assert alpha5.a > iv.mpf("4.79128") and alpha5.b < iv.mpf("4.79129")
    assert p0_A0.a > iv.mpf("0.10435") and p0_A0.b < iv.mpf("0.10436")
    print(f"[TR5] PASS (Poisson contrast K=9: (mu-4)^2 >= 0 vs K=11: -5 < 0 at mu=5, 1/(2*alpha) < 10.44%, {time.perf_counter() - t0:.2f}s)")


def main():
    t_all = time.perf_counter()
    ast_audit()
    check_tr1_disjoint_diff_2coloring()
    check_tr2_dfs_collisions()
    check_tr3_debruijn_and_multipliers()
    check_tr4_shift_and_algebraic_identity()
    check_tr5_poisson_k9_vs_k11()
    print(f"ALL SUITES [AST], [TR1]-[TR5] PASS ({time.perf_counter() - t_all:.2f}s)")


if __name__ == "__main__":
    main()
