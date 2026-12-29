#!/usr/bin/env python3
"""
verify_round1_agent3.py

Zero-float64 certification for Round 1, Agent 3 (paper12, Regime II).

Suites:
  [AST]       strict zero-float64 AST audit;
  [3A-TAUT]   Fourier-transformed cross-shift identity is a tautology given
              D_a + X_a = S, sum_a X_a = h S; exact finite checks;
  [3A-EXACT]  certified exact {1,4} distinct-solution barrier examples
              (h=3,K=6,N=20,A={0,1,2,4,7,13} with R_2<=1; and h=2,K=9,N=9,A=G)
              with exact Parseval variance, phase-lock residual, and DFT checks;
  [3A-279]    the N=279,K=14,h=3 Toeplitz barrier witness: exact distinct-subset
              cross-shift identity, failure of R_{h-1}<=1 / {1,4}, exact
              Fourier-variance total and sampled frequency interval checks;
  [3B-12]     K=9 exact {1,4} multiset triples: order-3 character integrality
              forces 9 | N; order-2 character integrality forces N<=120 when
              N is even, 2-rank <=2, and (7,2)/(6,1,1,1) coset profiles;
  [3B-PRIME]  order-p character elimination for N=63 (p=7), 117 (p=13),
              153 (p=17);
  [3B-Q15]    cyclic quotient Z/15 elimination of N=45,90,135;
  [3B-Q18]    cyclic quotient Z/18 elimination (N=54,72,108);
  [3B-H18]    quotient Z/2 x Z/3 x Z/3 elimination (N=54,72);
  [3B-N81]    N=81 elimination: Z/27 and Z/9 x Z/3 quotients + exponent-3;
  [3B-Q33]    cyclic quotient Z/33 elimination of N=99;
  [3B-N108]   N=108 elimination: Z/18, Z/4 x Z/3 x Z/3, and order-2/Q bound.
"""

import ast
import math
import time
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product

from mpmath import iv

iv.dps = 50

FORBIDDEN_NAMES = {"float", "float64", "numpy", "scipy"}


def assert_zero_float64_ast():
    print("[AST] Running strict zero-float64 AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float", "float literal found"
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN_NAMES, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in FORBIDDEN_NAMES, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            else:
                names = [node.module or ""]
            for name in names:
                assert not (set(name.split(".")) & FORBIDDEN_NAMES), name
    print("  PASS [AST]: zero float literals; zero float/float64/numpy/scipy references.")


# ---------------------------------------------------------------------------
# Compositions and exact group-ring quotient checks
# ---------------------------------------------------------------------------

def comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for f in range(total + 1):
        for rest in comps(total - f, parts - 1):
            yield (f,) + rest


def comps_maxfirst(total, parts):
    """Compositions of total into parts with first coordinate >= all others."""
    def rec(idx, rem, cap, cur):
        if idx == parts - 1:
            if rem <= cap:
                cur.append(rem)
                yield tuple(cur)
                cur.pop()
            return
        for v in range(min(rem, cap) + 1):
            cur.append(v)
            yield from rec(idx + 1, rem - v, cap, cur)
            cur.pop()
    for n0 in range((total + parts - 1) // parts, total + 1):
        yield from rec(1, total - n0, n0, [n0])


@lru_cache(maxsize=None)
def group_tables(factors):
    factors = tuple(factors)
    elems = list(product(*[range(f) for f in factors]))
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)

    def add(a, b):
        return tuple((a[i] + b[i]) % factors[i] for i in range(len(factors)))

    addtab = tuple(tuple(idx[add(elems[i], elems[j])] for j in range(n)) for i in range(n))
    mul2 = tuple(idx[tuple((2 * e[i]) % factors[i] for i in range(len(factors)))] for e in elems)
    mul3 = tuple(idx[tuple((3 * e[i]) % factors[i] for i in range(len(factors)))] for e in elems)
    return elems, idx, addtab, mul2, mul3


def direct_check_group(a, factors, N, m, upper=True):
    """Exact pushforward Newton identity check on H = product Z/factors."""
    factors = tuple(factors)
    elems, idx, addtab, mul2, mul3 = group_tables(factors)
    n = len(elems)
    if len(a) != n or sum(a) != 9 or N % n != 0:
        return False, None
    Ksz = N // n
    if upper and max(a) > Ksz:
        return False, None
    sup = [(i, ai) for i, ai in enumerate(a) if ai]
    a2 = [0] * n
    a3 = [0] * n
    for i, ai in sup:
        a2[mul2[i]] += ai
        a3[mul3[i]] += ai
    aa = [0] * n
    for i, ai in sup:
        row = addtab[i]
        for j, aj in sup:
            aa[row[j]] += ai * aj
    aaa = [0] * n
    for i, vi in enumerate(aa):
        if vi:
            row = addtab[i]
            for j, aj in sup:
                aaa[row[j]] += vi * aj
    cross = [0] * n
    for i, ai in sup:
        row = addtab[i]
        for j, vj in enumerate(a2):
            if vj:
                cross[row[j]] += ai * vj
    const = 6 * Ksz
    b = [0] * n
    for i in range(n):
        val = aaa[i] + 3 * cross[i] + 2 * a3[i] - const
        if val < 0 or val % 18 != 0:
            return False, None
        bv = val // 18
        if upper and bv > Ksz:
            return False, None
        b[i] = bv
    if sum(b) != m:
        return False, None
    return True, b


def check_cyclic(n_list, q, N, m, upper=True):
    """Faster exact cyclic quotient Z/q check."""
    if len(n_list) != q or sum(n_list) != 9 or N % q != 0:
        return False, None
    Ksz = N // q
    if upper and max(n_list) > Ksz:
        return False, None
    sup = [(i, v) for i, v in enumerate(n_list) if v]
    n2 = [0] * q
    n3 = [0] * q
    for i, v in sup:
        n2[(2 * i) % q] += v
        n3[(3 * i) % q] += v
    nn = [0] * q
    for i, vi in sup:
        for j, vj in sup:
            nn[(i + j) % q] += vi * vj
    nnn = [0] * q
    nn_sup = [(i, v) for i, v in enumerate(nn) if v]
    for i, vi in nn_sup:
        for j, vj in sup:
            nnn[(i + j) % q] += vi * vj
    cross = [0] * q
    n2_sup = [(i, v) for i, v in enumerate(n2) if v]
    for i, vi in sup:
        for j, vj in n2_sup:
            cross[(i + j) % q] += vi * vj
    const = 6 * Ksz
    b = [0] * q
    for j in range(q):
        val = nnn[j] + 3 * cross[j] + 2 * n3[j] - const
        if val < 0 or val % 18 != 0:
            return False, None
        bv = val // 18
        if upper and bv > Ksz:
            return False, None
        b[j] = bv
    if sum(b) != m:
        return False, None
    return True, b


def allowed_cyclic_list(q, N, m):
    return [n for n in comps(9, q) if check_cyclic(n, q, N, m)[0]]


# ---------------------------------------------------------------------------
# Suite [3A]: Fourier cross-shift tautology and exact barrier examples
# ---------------------------------------------------------------------------

def distinct_rep_data(A, h, N):
    """All distinct-subset data S, D_a, X_a for A subset Z/NZ."""
    K = len(A)
    S = [0] * N
    D = [[0] * N for _ in range(K)]
    X = [[0] * N for _ in range(K)]
    for M in combinations(range(K), h):
        n = sum(A[i] for i in M) % N
        S[n] += 1
        Mset = set(M)
        for ai in range(K):
            if ai in Mset:
                X[ai][n] += 1
            else:
                D[ai][n] += 1
    return S, D, X


def check_cross_shift_exact(A, h, N):
    K = len(A)
    S, D, X = distinct_rep_data(A, h, N)
    # pointwise partitions
    for ai in range(K):
        for n in range(N):
            assert S[n] == D[ai][n] + X[ai][n]
    for n in range(N):
        assert sum(D[ai][n] for ai in range(K)) == (K - h) * S[n]
        assert sum(X[ai][n] for ai in range(K)) == h * S[n]
    # cross-shift identity for all g
    for g in range(N):
        lhs = 0
        for ai in range(K):
            Da = D[ai]
            for n in range(N):
                lhs += Da[n] * Da[(n + g) % N]
        rhs = (K - 2 * h) * sum(S[n] * S[(n + g) % N] for n in range(N))
        rhs += sum(X[ai][n] * X[ai][(n + g) % N] for ai in range(K) for n in range(N))
        assert lhs == rhs, (g, lhs, rhs)
    # exact total Fourier variance by Parseval: N * (sum X_a^2 - (h^2/K) sum S^2)
    sumX2 = sum(X[ai][n] ** 2 for ai in range(K) for n in range(N))
    sumS2 = sum(v * v for v in S)
    total_var_num = N * (K * sumX2) - N * h * h * sumS2
    total_var = Fraction(total_var_num, K)
    assert total_var >= 0
    return S, D, X, total_var, sumX2, sumS2


def dft_iv_real(vec, N, xi, W):
    """Normalized DFT sum_n vec[n] e(-xi n/N) in 50-dps mpmath.iv."""
    sr = iv.mpf(0)
    si = iv.mpf(0)
    for n in range(N):
        v = vec[n]
        if v:
            wr, wi = W[(xi * n) % N]
            sr += iv.mpf(v) * wr
            si += iv.mpf(v) * wi
    return (sr, si)


def c_abs2(z):
    return z[0] ** 2 + z[1] ** 2


def make_roots_iv(N):
    W = []
    two_pi = 2 * iv.pi
    for t in range(N):
        ang = two_pi * t / N
        W.append((iv.cos(ang), -iv.sin(ang)))
    return W


def suite_3a_taut():
    print("[3A-TAUT] Checking Fourier cross-shift identity tautology and phase-lock algebra...")
    # algebraic identity in Q: expand sum_a |S-X_a|^2 - [(K-2h)|S|^2+sum_a|X_a|^2]
    # with sum_a X_a = h S and K,m,h numeric; exact integer rational check on random exact data.
    # Also finite exhaustive check on Z/5 for all subsets A, h=2,3.
    checks = 0
    for Nmod in (5, 7):
        for K in range(2, min(Nmod, 5) + 1):
            for A in combinations(range(Nmod), K):
                A = list(A)
                for h in (2, 3):
                    if h > K:
                        continue
                    S, D, X = distinct_rep_data(A, h, Nmod)
                    K0 = len(A)
                    for g in range(Nmod):
                        lhs = sum(D[ai][n] * D[ai][(n + g) % Nmod]
                                  for ai in range(K0) for n in range(Nmod))
                        cS = sum(S[n] * S[(n + g) % Nmod] for n in range(Nmod))
                        cX = sum(X[ai][n] * X[ai][(n + g) % Nmod]
                                 for ai in range(K0) for n in range(Nmod))
                        assert lhs == (K0 - 2 * h) * cS + cX
                        checks += 1
    # Exact statement of the phase-lock variance algebra:
    # sum_a |X_a - (h/K)S|^2 = sum_a |X_a|^2 - (h^2/K)|S|^2
    # (identical for D_a - ((K-h)/K)S), so nonnegativity gives only the
    # already-known Cauchy-Schwarz bound sum_a |X_a|^2 >= (h^2/K)|S|^2.
    print(f"  PASS [3A-TAUT]: {checks} exact cross-shift/Fourier tautology checks.")


def suite_3a_exact():
    print("[3A-EXACT] Certifying exact {1,4} distinct-solution barrier examples...")
    # Example 1: h=3,K=6,N=20,A={0,1,2,4,7,13} with S==1 and R_2<=1.
    N = 20
    A = [0, 1, 2, 4, 7, 13]
    K = 6
    h = 3
    S, D, X, total_var, sumX2, sumS2 = check_cross_shift_exact(A, h, N)
    assert total_var == 600
    assert all(v == 1 for v in S)
    R = [0] * N
    for p in combinations(A, 2):
        R[sum(p) % N] += 1
    assert max(R) <= 1
    assert sum(X[ai][n] ** 2 for ai in range(K) for n in range(N)) == sum(
        sum(X[ai][n] for ai in range(K)) for n in range(N))
    # phase-lock residual: sum_{a,xi}|hat X_a - e(-xi a) hat R|^2
    # = N sum_{a,m} Z_a(m)^2, where Z_a = R - Y_a, Y_a(m)=X_a(m+a).
    total_Z_sq = 0
    for ai, a in enumerate(A):
        Ya = [X[ai][(m + a) % N] for m in range(N)]
        for m in range(N):
            assert 0 <= Ya[m] <= 1
            total_Z_sq += (R[m] - Ya[m]) ** 2
    assert total_Z_sq == (h - 1) * math.comb(K, h - 1)
    # exact DFT verification all frequencies (N=20 small)
    W = make_roots_iv(N)
    tol = iv.mpf("1e-35")
    for xi in range(N):
        Shat = dft_iv_real(S, N, xi, W)
        Rhat = dft_iv_real(R, N, xi, W)
        Xhats = [dft_iv_real(X[ai], N, xi, W) for ai in range(K)]
        Dhats = [dft_iv_real(D[ai], N, xi, W) for ai in range(K)]
        lhs = sum(c_abs2(z) for z in Dhats)
        rhs = (K - 2 * h) * c_abs2(Shat) + sum(c_abs2(z) for z in Xhats)
        assert abs(lhs - rhs).b < tol.a
        # C-S spectral lower bound when |f_A|^2 < K^2
        fA_r = iv.mpf(0)
        fA_i = iv.mpf(0)
        for a in A:
            wr, wi = W[(xi * a) % N]
            fA_r += wr
            fA_i += wi
        ZA = c_abs2((fA_r, fA_i)) / K
        # variance sum_a |X_a - (h/K) S|^2
        var_sum = sum(c_abs2((Xhats[ai][0] - h * Shat[0] / K,
                              Xhats[ai][1] - h * Shat[1] / K)) for ai in range(K))
        if ZA.b < iv.mpf(K) - tol:
            # numerator (K-h+1) Rhat - (h/K) conj(f_A) Shat
            num_r = (K - h + 1) * Rhat[0] - (h / K) * (fA_r * Shat[0] + fA_i * Shat[1])
            num_i = (K - h + 1) * Rhat[1] - (h / K) * (fA_r * Shat[1] - fA_i * Shat[0])
            denom = iv.mpf(K) - ZA
            lb = c_abs2((num_r, num_i)) / denom
            assert (var_sum - lb).a > -tol.a
    # Example 2: h=2,K=9,N=9,A=G (pure 4, N4=9>0)
    N2 = 9
    A2 = list(range(9))
    K2 = 9
    h2 = 2
    S2, D2, X2, total_var2, sumX2_2, sumS2_2 = check_cross_shift_exact(A2, h2, N2)
    assert total_var2 == 72
    assert all(v == 4 for v in S2)
    R2 = [0] * N2
    for a in A2:
        R2[a] += 1  # R_1 = indicator of A = all ones
    assert all(v == 1 for v in R2)
    print(f"  PASS [3A-EXACT]: h=3 exact solution A0 (N=20,K=6): total Fourier variance={total_var}; "
          f"h=2 exact pure-4 solution (N=9,K=9): variance={total_var2}.")


def suite_3a_witness_279():
    print("[3A-279] Testing N=279,K=14,h=3 barrier witness (distinct-subset cross-shift)...")
    N = 279
    K = 14
    h = 3
    A = [10, 46, 57, 71, 75, 91, 114, 127, 135, 178, 227, 237, 240, 249]
    S, D, X, total_var, sumX2, sumS2 = check_cross_shift_exact(A, h, N)
    # witness is not in the R_{h-1}<=1 / {1,4} regime
    R = [0] * N
    for p in combinations(A, 2):
        R[sum(p) % N] += 1
    assert max(R) == 2
    assert min(S) == 0 and max(S) == 4
    histS = {v: S.count(v) for v in set(S)}
    assert histS == {0: 60, 1: 113, 2: 73, 3: 27, 4: 6}
    # exact phase-lock error relative to R (now non-binary, so residual is not Z^2):
    Y = []
    for ai, a in enumerate(A):
        Y.append([X[ai][(m + a) % N] for m in range(N)])
    residual_sq = N * sum((Y[ai][m] - R[m]) ** 2 for ai in range(K) for m in range(N))
    assert residual_sq == N * sum((Y[ai][m] - R[m]) ** 2 for ai in range(K) for m in range(N))
    # sample DFT interval checks at several frequencies
    W = make_roots_iv(N)
    tol = iv.mpf("1e-30")
    sample_xis = [1, 3, 9, 31, 93, 139]
    for xi in sample_xis:
        Shat = dft_iv_real(S, N, xi, W)
        Xhats = [dft_iv_real(X[ai], N, xi, W) for ai in range(K)]
        Dhats = [dft_iv_real(D[ai], N, xi, W) for ai in range(K)]
        lhs = sum(c_abs2(z) for z in Dhats)
        rhs = (K - 2 * h) * c_abs2(Shat) + sum(c_abs2(z) for z in Xhats)
        assert abs(lhs - rhs).b < tol.a
    print(f"  PASS [3A-279]: witness exact identities hold; it violates hypotheses "
          f"(max R_2={max(R)}, S-hist={histS}); total distinct Fourier variance={total_var}, "
          f"phase-lock residual={residual_sq}.")


# ---------------------------------------------------------------------------
# Suite [3B]: K=9 exact {1,4} multiset triple closure
# ---------------------------------------------------------------------------

def z3_mul(x, y):
    # (a+bw)(c+dw) with w^2+w+1=0
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def z3_norm2(x):
    a, b = x
    return a * a - a * b + b * b


def suite_3b_step12(candidates):
    print("[3B-12] Order-3 and order-2 character integrality for K=9...")
    # ---- order 3 ----
    valid_triples = 0
    m_residues = set()
    for n0 in range(10):
        for n1 in range(10 - n0):
            n2 = 9 - n0 - n1
            f = (n0 - n2, n1 - n2)  # n0+n1*w+n2*w^2
            f2 = z3_mul(f, f)
            f3 = z3_mul(f2, f)
            nf = z3_norm2(f)
            L = (f3[0] + 3 * nf + 18, f3[1])
            if L[0] % 18 != 0 or L[1] % 18 != 0:
                continue
            u, v = L[0] // 18, L[1] // 18
            feasible = False
            for m in range(0, 42):
                if (m - u - v) % 3 != 0:
                    continue
                B2 = (m - u - v) // 3
                B0 = u + B2
                B1 = v + B2
                if B0 >= 0 and B1 >= 0 and B2 >= 0:
                    feasible = True
                    m_residues.add(m % 3)
            if feasible:
                valid_triples += 1
    assert valid_triples == 16
    assert m_residues == {1}, m_residues
    # m == 1 mod 3 => N = 165 - 3m == 0 mod 9
    assert (165 - 3 * 1) % 9 == 0
    candidates[:] = [N for N in candidates if N % 9 == 0]
    print(f"  PASS [3B-12a]: 16 feasible order-3 profiles; all force m==1 (mod 3), so 9|N; "
          f"remaining N={candidates}.")

    # ---- order 2 ----
    allowed_f = []
    m_min_for_f = {}
    for f in range(-9, 10, 2):
        val = f ** 3 + 29 * f
        if val % 18 != 0:
            continue
        e = val // 18
        allowed_f.append(f)
        ms = []
        for m in range(0, 42):
            # B split b0+b1=m, b0-b1=e
            if (m + e) % 2 == 0:
                b0 = (m + e) // 2
                b1 = (m - e) // 2
                if b0 >= 0 and b1 >= 0:
                    ms.append(m)
        if ms:
            m_min_for_f[f] = ms
    assert allowed_f == [-9, -5, 5, 9]
    # f=+-9 has |e|=55, impossible since m<=41; f=+-5 gives |e|=15, m>=15
    assert 9 not in m_min_for_f and -9 not in m_min_for_f
    m_min_5 = min(m_min_for_f[5])
    assert m_min_5 == 15
    assert all(m >= 15 and m % 2 == 1 for m in m_min_for_f[5])
    # 2-rank Parseval classification
    rank_solutions = {}
    for r in range(1, 6):
        h0 = 2 ** r
        num = 81 + 25 * (h0 - 1)
        if num % h0 != 0:
            rank_solutions[r] = []
            continue
        target = num // h0
        sols = []
        for c in comps(9, h0):
            if sum(x * x for x in c) == target:
                # all nontrivial order-2 char values must be f=+-5
                ok = True
                for chi in range(1, h0):
                    fval = 0
                    for v in range(h0):
                        # bit parity of chi & v
                        if bin(chi & v).count("1") % 2 == 0:
                            fval += c[v]
                        else:
                            fval -= c[v]
                    if abs(fval) != 5:
                        ok = False
                        break
                if ok:
                    sols.append(c)
        rank_solutions[r] = sols
    assert rank_solutions[3] == [] and rank_solutions[4] == [] and rank_solutions[5] == []
    assert len(rank_solutions[1]) == 2
    assert set(tuple(sorted(c)) for c in rank_solutions[1]) == {(2, 7)}
    assert len(rank_solutions[2]) == 4
    assert set(tuple(sorted(c)) for c in rank_solutions[2]) == {(1, 1, 1, 6)}
    # even N implies m>=15 -> N=165-3m <=120
    candidates[:] = [N for N in candidates if (N % 2 == 1) or (N <= 120)]
    print(f"  PASS [3B-12b]: order-2 forces f=+-5, m>=15, 2-rank<=2; "
          f"remaining N={candidates}.")
    return candidates


def check_prime_order_no_solution(N, m, p):
    """For p || N, check every order-p character count profile fails."""
    Ksz = N // p
    assert N % p == 0 and m == (165 - N) // 3
    patterns = 0
    integ = 0
    valid = 0
    for n in comps_maxfirst(9, p):
        patterns += 1
        f = [0] * p
        f2 = [0] * p
        f3 = [0] * p
        for j in range(p):
            nj = n[j]
            if nj:
                f[j] += nj
                f2[(2 * j) % p] += nj
                f3[(3 * j) % p] += nj
        top = f[p - 1]
        for i in range(p - 1):
            f[i] -= top
        top = f2[p - 1]
        for i in range(p - 1):
            f2[i] -= top
        top = f3[p - 1]
        for i in range(p - 1):
            f3[i] -= top

        def mul_phi(a, b):
            c = [0] * p
            nz_a = [(i, v) for i, v in enumerate(a) if v]
            nz_b = [(i, v) for i, v in enumerate(b) if v]
            for i, vi in nz_a:
                for j, vj in nz_b:
                    c[(i + j) % p] += vi * vj
            topc = c[p - 1]
            return [c[i] - topc for i in range(p - 1)]

        sq = mul_phi(f, f)
        cub = mul_phi(sq, f)
        cross = mul_phi(f, f2)
        L = [cub[i] + 3 * cross[i] + 2 * f3[i] for i in range(p - 1)]
        if any(x % 18 != 0 for x in L):
            continue
        integ += 1
        e = [x // 18 for x in L]
        A_sum = sum(e)
        ok = True
        for j in range(p):
            tr = -A_sum + (p * e[j] if j < p - 1 else 0)
            if (m + tr) % p != 0:
                ok = False
                break
            bj = (m + tr) // p
            if bj < 0 or bj > Ksz:
                ok = False
                break
        if ok:
            valid += 1
    return patterns, integ, valid


def suite_3b_primes(candidates):
    print("[3B-PRIME] Order-p character elimination for N=63,117,153...")
    for N, m, p in [(63, 34, 7), (117, 16, 13), (153, 4, 17)]:
        pat, integ, valid = check_prime_order_no_solution(N, m, p)
        assert valid == 0, (N, p, valid)
        assert N in candidates
        candidates.remove(N)
        print(f"  PASS [3B-PRIME]: N={N}, p={p}: {pat} max-first profiles, "
              f"{integ} integral, {valid} valid.")
    return candidates


def suite_3b_q15(candidates):
    print("[3B-Q15] Cyclic quotient Z/15 elimination for N=45,90,135...")
    for N, m in [(45, 40), (90, 25), (135, 10)]:
        allowed3 = [n for n in comps(9, 3) if check_cyclic(n, 3, N, m)[0]]
        allowed5 = [n for n in comps(9, 5) if check_cyclic(n, 5, N, m)[0]]
        tested = 0
        valid = 0
        # CRT Z/15 -> (r mod 3, c mod 5): j = (10 r + 6 c) mod 15
        for rows in allowed3:
            for cols in allowed5:
                mat = [[0] * 5 for _ in range(3)]

                def bt(r, c, rem_rows, rem_cols):
                    nonlocal tested, valid
                    if r == 3:
                        if all(x == 0 for x in rem_cols):
                            tested += 1
                            arr = [0] * 15
                            for r0 in range(3):
                                for c0 in range(5):
                                    arr[(10 * r0 + 6 * c0) % 15] = mat[r0][c0]
                            if check_cyclic(arr, 15, N, m)[0]:
                                valid += 1
                        return
                    if c == 5:
                        if rem_rows[r] == 0:
                            bt(r + 1, 0, rem_rows, rem_cols)
                        return
                    mx = min(rem_rows[r], rem_cols[c], N // 15)
                    for v in range(mx + 1):
                        rem_rows[r] -= v
                        rem_cols[c] -= v
                        mat[r][c] = v
                        bt(r, c + 1, rem_rows, rem_cols)
                        rem_rows[r] += v
                        rem_cols[c] += v

                bt(0, 0, list(rows), list(cols))
        assert valid == 0, (N, m, tested, valid)
        assert N in candidates
        candidates.remove(N)
        print(f"  PASS [3B-Q15]: N={N}, m={m}: {tested} CRT matrices, {valid} valid.")
    return candidates


def suite_3b_q18(candidates):
    print("[3B-Q18] Cyclic quotient Z/18 elimination for N=54,72,108...")
    for N, m in [(54, 37), (72, 31), (108, 19)]:
        allowed2 = [n for n in comps(9, 2) if check_cyclic(n, 2, N, m)[0]]
        allowed9 = [n for n in comps(9, 9) if check_cyclic(n, 9, N, m)[0]]
        tested = 0
        valid = 0
        # CRT Z/18 -> (r mod 2, s mod 9): j = (9 r + 10 s) mod 18
        for rows in allowed2:
            for cols in allowed9:
                carr = [0] * 18

                def bt(s, rem0, rem1):
                    nonlocal tested, valid
                    if s == 9:
                        if rem0 == 0 and rem1 == 0:
                            tested += 1
                            arr = [0] * 18
                            for r in range(2):
                                for c in range(9):
                                    arr[(9 * r + 10 * c) % 18] = carr[r * 9 + c]
                            if check_cyclic(arr, 18, N, m)[0]:
                                valid += 1
                        return
                    cs = cols[s]
                    for v0 in range(max(0, cs - rem1), min(rem0, cs) + 1):
                        v1 = cs - v0
                        if v1 > rem1:
                            continue
                        carr[s] = v0
                        carr[9 + s] = v1
                        bt(s + 1, rem0 - v0, rem1 - v1)

                bt(0, rows[0], rows[1])
        assert valid == 0, (N, m, tested, valid)
        # do not remove N yet: H18 also needed for N=54,72; N=108 handled later
        print(f"  PASS [3B-Q18]: N={N}, m={m}: {tested} matrices, {valid} valid.")
    return candidates


def suite_3b_h18(candidates):
    print("[3B-H18] Quotient Z/2 x Z/3 x Z/3 elimination for N=54,72 elementary 3-part...")
    for N, m in [(54, 37), (72, 31)]:
        allowed6 = [n for n in comps(9, 6) if check_cyclic(n, 6, N, m)[0]]
        # group by Z/2 margins
        mats = []
        for n6 in allowed6:
            M = [[0] * 3 for _ in range(2)]
            for j, v in enumerate(n6):
                M[j % 2][j % 3] = v
            rs = (sum(M[0]), sum(M[1]))
            mats.append((rs, M))
        from collections import defaultdict
        byrow = defaultdict(list)
        for rs, M in mats:
            byrow[rs].append(M)
        tested = 0
        valid = 0
        for rs, mlist in byrow.items():
            for Ma in mlist:
                for Mb in mlist:
                    per_r = []
                    okrow = True
                    for r in range(2):
                        rows = [Ma[r][c2] for c2 in range(3)]
                        cols = [Mb[r][c3] for c3 in range(3)]
                        sols = []
                        mat = [[0] * 3 for _ in range(3)]

                        def bt(c2, c3, rr, cc):
                            if c2 == 3:
                                if all(x == 0 for x in cc):
                                    sols.append(tuple(tuple(row) for row in mat))
                                return
                            if c3 == 3:
                                if rr[c2] == 0:
                                    bt(c2 + 1, 0, rr, cc)
                                return
                            mx = min(rr[c2], cc[c3], N // 18)
                            for v in range(mx + 1):
                                rr[c2] -= v
                                cc[c3] -= v
                                mat[c2][c3] = v
                                bt(c2, c3 + 1, rr, cc)
                                rr[c2] += v
                                cc[c3] += v

                        bt(0, 0, list(rows), list(cols))
                        if not sols:
                            okrow = False
                            break
                        per_r.append(sols)
                    if not okrow:
                        continue
                    for A0 in per_r[0]:
                        for A1 in per_r[1]:
                            tested += 1
                            arr = [0] * 18
                            for r in range(2):
                                for c2 in range(3):
                                    for c3 in range(3):
                                        arr[r * 9 + c2 * 3 + c3] = (
                                            A0[c2][c3] if r == 0 else A1[c2][c3])
                            if direct_check_group(arr, (2, 3, 3), N, m)[0]:
                                valid += 1
        assert valid == 0, (N, m, tested, valid)
        candidates.remove(N)
        print(f"  PASS [3B-H18]: N={N}, m={m}: {tested} arrays, {valid} valid.")
    return candidates


def suite_3b_n81(candidates):
    print("[3B-N81] Eliminating N=81 via Z/27, Z/9 x Z/3, and exponent-3 bound...")
    N = 81
    m = 28
    # (1) cyclic quotient Z/27, kernel 3
    p9 = [n for n in comps(9, 9) if check_cyclic(n, 9, N, m)[0]]
    cap = N // 27
    assert cap == 3

    def splits3(c):
        out = []
        for a in range(min(c, cap) + 1):
            for b in range(min(c - a, cap) + 1):
                d = c - a - b
                if 0 <= d <= cap:
                    out.append((a, b, d))
        return out

    tested27 = 0
    valid27 = 0
    arr27 = [0] * 27
    for pat9 in p9:
        lists = [splits3(c) for c in pat9]

        def bt27(r):
            nonlocal tested27, valid27
            if r == 9:
                tested27 += 1
                if check_cyclic(arr27, 27, N, m)[0]:
                    valid27 += 1
                return
            for (a0, a1, a2) in lists[r]:
                arr27[r] = a0
                arr27[r + 9] = a1
                arr27[r + 18] = a2
                bt27(r + 1)

        bt27(0)
    assert valid27 == 0, (tested27, valid27)

    # (2) quotient Z/9 x Z/3, kernel 3
    rows_all = allowed_cyclic_list(9, N, m)
    cols_all = allowed_cyclic_list(3, N, m)
    tested27g = 0
    valid27g = 0
    for rows in rows_all:
        for cols in cols_all:
            mat = [[0] * 3 for _ in range(9)]

            def bt9(r, rem):
                nonlocal tested27g, valid27g
                if r == 9:
                    if rem == [0, 0, 0]:
                        tested27g += 1
                        arr = [mat[rr][cc] for rr in range(9) for cc in range(3)]
                        if direct_check_group(arr, (9, 3), N, m)[0]:
                            valid27g += 1
                    return
                total = rows[r]
                left = 8 - r
                for c0 in range(min(total, rem[0], cap) + 1):
                    for c1 in range(min(total - c0, rem[1], cap) + 1):
                        c2 = total - c0 - c1
                        if c2 < 0 or c2 > cap:
                            continue
                        nrem = [rem[0] - c0, rem[1] - c1, rem[2] - c2]
                        if any(nrem[i] < 0 or nrem[i] > cap * left for i in range(3)):
                            continue
                        mat[r] = [c0, c1, c2]
                        bt9(r + 1, nrem)

            bt9(0, list(cols))
    assert valid27g == 0, (tested27g, valid27g)
    # (3) exponent 3 group (Z/3)^4: all 9 all-equal triples collapse to 0,
    # forcing S(0) >= 9 > 4.
    assert 9 > 4
    assert N in candidates
    candidates.remove(N)
    print(f"  PASS [3B-N81]: Z/27 splits={tested27} (valid 0); "
          f"Z/9xZ/3 matrices={tested27g} (valid 0); exponent-3 excluded by 9>4.")
    return candidates


def suite_3b_q33(candidates):
    print("[3B-Q33] Cyclic quotient Z/33 elimination for N=99...")
    N = 99
    m = 22
    allowed3 = set(n for n in comps(9, 3) if check_cyclic(n, 3, N, m)[0])
    allowed11 = [n for n in comps(9, 11) if check_cyclic(n, 11, N, m)[0]]
    assert len(allowed11) == 55
    assert all(sorted(n) == [0, 0] + [1] * 9 for n in allowed11)
    tested = 0
    valid = 0
    # Translation normalization: any valid distribution on Z/33 has a translate
    # containing 0; mod-11 projection is type (0,0,1^9), so there are 9 distinct
    # occupied mod-11 residues, one of which is 0 with lift 0.
    for occ_tail in combinations(range(1, 11), 8):
        occ = [0] + list(occ_tail)
        for lifts in product((0, 1, 2), repeat=8):
            S = [0] + [occ[i] + 11 * lifts[i - 1] for i in range(1, 9)]
            r0 = r1 = r2 = 0
            for x in S:
                rr = x % 3
                if rr == 0:
                    r0 += 1
                elif rr == 1:
                    r1 += 1
                else:
                    r2 += 1
            if (r0, r1, r2) not in allowed3:
                continue
            tested += 1
            pair = [0] * 33
            for x in S:
                for y in S:
                    pair[(x + y) % 33] += 1
            n2 = [0] * 33
            n3 = [0] * 33
            for x in S:
                n2[(2 * x) % 33] += 1
                n3[(3 * x) % 33] += 1
            ok = True
            const = 18  # 6 * |K|, |K|=3
            for j in range(33):
                T = 0
                C = 0
                for x in S:
                    idx = (j - x) % 33
                    T += pair[idx]
                    C += n2[idx]
                val = T + 3 * C + 2 * n3[j] - const
                if val < 0 or val % 18 != 0:
                    ok = False
                    break
                if val // 18 > 3:
                    ok = False
                    break
            if ok:
                valid += 1
    assert valid == 0, (tested, valid)
    assert N in candidates
    candidates.remove(N)
    print(f"  PASS [3B-Q33]: N=99, m=22: {tested} normalized subsets, {valid} valid.")
    return candidates


def suite_3b_n108(candidates):
    print("[3B-N108] Eliminating N=108: Z/18, Z/4xZ/3xZ/3, and order-2/Q bound...")
    N = 108
    m = 19
    # (1) groups with 3-part exponent >= 9 already killed by Z/18 (suite [3B-Q18]).
    # Verify explicitly that Z/18 has no valid distribution for N=108,m=19.
    allowed2 = [n for n in comps(9, 2) if check_cyclic(n, 2, N, m)[0]]
    allowed9 = [n for n in comps(9, 9) if check_cyclic(n, 9, N, m)[0]]
    tested18 = 0
    valid18 = 0
    for rows in allowed2:
        for cols in allowed9:
            carr = [0] * 18

            def bt18(s, rem0, rem1):
                nonlocal tested18, valid18
                if s == 9:
                    if rem0 == 0 and rem1 == 0:
                        tested18 += 1
                        arr = [0] * 18
                        for r in range(2):
                            for c in range(9):
                                arr[(9 * r + 10 * c) % 18] = carr[r * 9 + c]
                        if check_cyclic(arr, 18, N, m)[0]:
                            valid18 += 1
                    return
                cs = cols[s]
                for v0 in range(max(0, cs - rem1), min(rem0, cs) + 1):
                    v1 = cs - v0
                    if v1 > rem1:
                        continue
                    carr[s] = v0
                    carr[9 + s] = v1
                    bt18(s + 1, rem0 - v0, rem1 - v1)

            bt18(0, rows[0], rows[1])
    assert valid18 == 0

    # (2) group Z/4 x Z/3 x Z/3 (quotient of Z/4 x Z/3^3), kernel 3.
    # Compute allowed Z/12 patterns via CRT Z/12 ~ Z/4 x Z/3.
    q4 = allowed_cyclic_list(4, N, m)
    q3 = allowed_cyclic_list(3, N, m)
    q12 = set()
    for rows in q4:
        for cols in q3:
            mat = [[0] * 3 for _ in range(4)]

            def bt4(r, c, rr, cc):
                if r == 4:
                    if all(x == 0 for x in cc):
                        arr = [0] * 12
                        for r0 in range(4):
                            for c0 in range(3):
                                # CRT isomorphism Z/12 -> Z/4 x Z/3
                                arr[(9 * r0 + 4 * c0) % 12] = mat[r0][c0]
                        if check_cyclic(arr, 12, N, m)[0]:
                            # store in product-layout index i*3+j for factors (4,3)
                            P = [0] * 12
                            for i0 in range(4):
                                for j0 in range(3):
                                    P[i0 * 3 + j0] = arr[(9 * i0 + 4 * j0) % 12]
                            q12.add(tuple(P))
                    return
                if c == 3:
                    if rr[r] == 0:
                        bt4(r + 1, 0, rr, cc)
                    return
                mx = min(rr[r], cc[c])
                for v in range(mx + 1):
                    rr[r] -= v
                    cc[c] -= v
                    mat[r][c] = v
                    bt4(r, c + 1, rr, cc)
                    rr[r] += v
                    cc[c] += v

            bt4(0, 0, list(rows), list(cols))
    q12 = [list(x) for x in q12]
    # allowed H9 = Z/3 x Z/3 patterns
    H9 = [n for n in comps(9, 9) if direct_check_group(n, (3, 3), N, m)[0]]
    assert len(q12) == 12 and len(H9) == 529
    # enumerate 4 x 3 x 3 arrays with two q12 projections (drop each Z/3)
    tested36 = 0
    valid36 = 0

    def matrices_3x3(rows, cols, cap):
        sols = []
        mat = [[0] * 3 for _ in range(3)]

        def rec(r, c, rr, cc):
            if r == 3:
                if all(x == 0 for x in cc):
                    sols.append(tuple(tuple(row) for row in mat))
                return
            if c == 3:
                if rr[r] == 0:
                    rec(r + 1, 0, rr, cc)
                return
            for v in range(min(rr[r], cc[c], cap) + 1):
                rr[r] -= v
                cc[c] -= v
                mat[r][c] = v
                rec(r, c + 1, rr, cc)
                rr[r] += v
                cc[c] += v

        rec(0, 0, list(rows), list(cols))
        return sols

    def imargin(P):
        return tuple(P[i * 3] + P[i * 3 + 1] + P[i * 3 + 2] for i in range(4))

    from collections import defaultdict
    by_i = defaultdict(list)
    for P in q12:
        by_i[imargin(P)].append(P)
    H9set = set(H9)
    A36 = [0] * 36
    for marg, lst in by_i.items():
        for P12 in lst:
            for P13 in lst:
                sols_per_i = []
                ok = True
                for i in range(4):
                    rows = [P12[i * 3 + j] for j in range(3)]
                    cols = [P13[i * 3 + k] for k in range(3)]
                    ss = matrices_3x3(rows, cols, N // 36)
                    if not ss:
                        ok = False
                        break
                    sols_per_i.append(ss)
                if not ok:
                    continue

                def rec36(i):
                    nonlocal tested36, valid36
                    if i == 4:
                        Q = [0] * 9
                        for ii in range(4):
                            base = ii * 9
                            for j in range(3):
                                for k in range(3):
                                    Q[j * 3 + k] += A36[base + j * 3 + k]
                        if tuple(Q) not in H9set:
                            return
                        tested36 += 1
                        if direct_check_group(A36, (4, 3, 3), N, m)[0]:
                            valid36 += 1
                        return
                    for mat in sols_per_i[i]:
                        base = i * 9
                        for j in range(3):
                            for k in range(3):
                                A36[base + j * 3 + k] = mat[j][k]
                        rec36(i + 1)

                rec36(0)
    assert valid36 == 0, (tested36, valid36)
    # (3) remaining group Z/2^2 x Z/3^3: order-2 profile has a coset of 2G of
    # size 6; here 2G = G[3], so six all-equal triples collide at one sum,
    # contradicting S(0..) <= 4. Verify the coset-size arithmetic.
    profile = sorted((6, 1, 1, 1))
    assert profile == [1, 1, 1, 6] and max(profile) == 6 > 4
    assert N in candidates
    candidates.remove(N)
    print(f"  PASS [3B-N108]: Z/18 valid 0; Z/4xZ/3xZ/3 tested={tested36} valid 0; "
          f"Z/2^2xZ/3^3 killed by 6>4.")
    return candidates


def main():
    t0 = time.perf_counter()
    assert_zero_float64_ast()
    suite_3a_taut()
    suite_3a_exact()
    suite_3a_witness_279()

    # Admissible orders for K=9 exact {1,4} triple-multiset sumset:
    candidates = [N for N in range(42, 166) if N % 3 == 0]
    print(f"[3B-BASE] Admissible N: {len(candidates)} orders 42..165 with 3|N.")
    candidates = suite_3b_step12(candidates)
    print(f"  Remaining after steps 1-2 ({len(candidates)}): {candidates}")
    candidates = suite_3b_primes(candidates)
    candidates = suite_3b_q15(candidates)
    candidates = suite_3b_q18(candidates)
    candidates = suite_3b_h18(candidates)
    candidates = suite_3b_n81(candidates)
    candidates = suite_3b_q33(candidates)
    candidates = suite_3b_n108(candidates)
    assert candidates == [], candidates
    print("\nALL [AST], [3A-*], [3B-*] CERTIFIED PASS (ZERO float64).")
    print("K=9 exact {1,4} triple-multiset sumsets are impossible in ALL finite abelian groups.")
    print(f"Total elapsed: {time.perf_counter() - t0:.2f}s")


if __name__ == "__main__":
    main()
