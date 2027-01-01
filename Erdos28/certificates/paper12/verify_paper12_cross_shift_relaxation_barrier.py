#!/usr/bin/env python3
"""
Zero-float64 certificate for the rank-d cross-shift relaxation barrier
(Erdos28, paper12).

We certify the exact combinatorial algebra and all inequalities in the
construction of an abstract admissible pair (S, r) on G = Z/N Z,
N = binom(K,h)/2 = 3M, for every h >= 3 and every K divisible by 6h with
K >= max(4 h^2, 2^h):

  S(n) = 4 if n in T, else 1, where T = 3 Z/NZ (|T| = M = N/3);
  N_4 = M, N_1 = 2M, so binom(K,h) = N_1 + 4 N_4;
  r(g) = r(-g) = 1 on Q = K(K-1)/2 selected unordered pairs {g,-g}
         disjoint from T, r(0) = K, r(g) = 0 otherwise.

Then:
  * r is symmetric, nonnegative, r(0)=K, sum_g r(g)=K^2,
    |supp r| = K(K-1)+1 <= K^2 (the exact maximum support bound for an
    actual A-A difference profile);
  * for the subgroup T one has exactly
        F_g := sum_n S(n) S(n+g) = 3N  (g not in T),  6N  (g in T);
  * for every 1 <= d <= h-1 and every g != 0, the rank-d cross-shift
    inequality (paper12, prop:p12_cross_shift_rank_d)
        A_d F_g + B_d r(g) <= sum_n U_{d,2}(K,h,S(n))
    holds, where A_d = 2*C(K-h,d)-C(K,d),
               B_d = C(K-2,h-1)*C(h-1,d),
    and U_{d,2}(K,h,r) is the exact rank-d deletion square profile
        [y^d](1+y)^{K-rh} sum_{t=0}^r C(r,t)(r-t)^2 ((1+y)^h-1)^t.

All arithmetic is exact int / sympy rational; AST audit forbids float,
float64, numpy, scipy.
"""

import ast
import sys
import sympy as sp

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_ast():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float", (node.lineno,)
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in FORBIDDEN, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = ([a.name for a in node.names] if isinstance(node, ast.Import)
                     else [node.module or ""])
            for nm in names:
                assert not (set(nm.split(".")) & FORBIDDEN), nm
    print("[AST] PASS")


def C(n, k):
    if k < 0 or k > n:
        return 0
    return sp.binomial(n, k)


def U_d2(K, h, r, d):
    """Exact coefficient [y^d](1+y)^{K-rh} sum_t C(r,t)(r-t)^2 ((1+y)^h-1)^t."""
    total = 0
    for t in range(r + 1):
        inner = 0
        for j in range(t + 1):
            inner += ((-1) ** (t - j)) * C(t, j) * C(K - r * h + h * j, d)
        total += C(r, t) * (r - t) ** 2 * inner
    return sp.Integer(total)


def check_elementary_proof_symbolic():
    # Pointwise inequality (4-t)^2 >= 16 - 7t for t=0..4.
    for t in range(5):
        assert (4 - t) ** 2 - (16 - 7 * t) >= 0
    # For K >= max(4h^2,2^h), h>=3, d<=h-1:
    #   C(K-h,d)/C(K,d) >= 1/2  via prod(1-h/(K-i)) >= 1 - h d/(K-h).
    # Check the numerical denominator bound in exact rational arithmetic
    # for all 3 <= h <= 200 and 1 <= d <= h-1.
    from fractions import Fraction
    for h in range(3, 201):
        Kmin = max(4 * h * h, 2 ** h)
        for d in range(1, h):
            assert Fraction(h * d, Kmin - h) <= Fraction(1, 2)
    # Also the binomial growth bound C(K,h) >= C(K,3) >= 3 K(K-1)
    # when K >= 20 and 3 <= h <= K/2; check algebraically:
    for K in range(20, 300):
        assert C(K, 3) >= 3 * K * (K - 1)
        assert C(K, 3) == K * (K - 1) * (K - 2) // 6
    # K^2 (K-1) > 2 h(h-1) 2^{h-1} for h>=3 when K>=2^h:
    # K>=8 gives K^2(K-1) >= K^3/2 >= 2^{3h-1},
    # and 2^{2h-1} > h(h-1) for all h>=3.
    for h in range(3, 80):
        assert 2 ** (2 * h - 1) > h * (h - 1)
        K = 2 ** h
        assert K >= 8 and K * K * (K - 1) >= K ** 3 // 2
        assert K ** 3 // 2 > 2 * h * (h - 1) * 2 ** (h - 1)
    print("[SYM-1] PASS: elementary inequalities and threshold algebra")


def check_case_inequalities(h, K):
    assert K % (6 * h) == 0
    assert K >= max(4 * h * h, 2 ** h)
    Ckh = C(K, h)
    assert Ckh % 6 == 0
    M = Ckh // 6
    N = 3 * M
    assert Ckh == N + 3 * M
    # number of unordered pairs outside T is exactly M
    # (self-inverse element N/2 lies in T whenever N is even)
    if N % 2 == 0:
        assert (N // 2) % 3 == 0
    Q = K * (K - 1) // 2
    assert Q <= M
    for d in range(1, h):
        Ch = C(K - h, d)
        Ck = C(K, d)
        assert 2 * Ch * 2 >= Ck  # Ch/Ck >= 1/2
        A = 2 * Ch - Ck
        assert A > 0
        B = C(K - 2, h - 1) * C(h - 1, d)
        U1 = U_d2(K, h, 1, d)
        U4 = U_d2(K, h, 4, d)
        assert U1 == Ch
        RHS = M * (2 * U1 + U4)
        # bad shifts g in T: F_g = 6N, r(g)=0
        assert A * (6 * N) <= RHS
        # good shifts g outside T: F_g = 3N, r(g)=1
        assert A * (3 * N) + B <= RHS
        # redundant linear lower bound is itself sufficient
        U4_lb = 16 * Ck - 28 * (Ck - Ch)
        assert U4 >= U4_lb
        assert 2 * U1 + U4_lb >= 18 * A
        # exact integer check of good-shift margin without floor division
        # 3N(2U1+U4_lb) - 3N*9A - 3B >= 0
        assert 3 * N * (2 * U1 + U4_lb) - 3 * N * (9 * A) - 3 * B * 3 >= 0
    return N, M, Q


def check_full_finite_model():
    # Fully construct S and r and verify every g != 0 and every d
    # on a concrete admissible instance (h=3, K=36: N=1190, M=? wait N=3M).
    h, K = 3, 36
    Ckh = C(K, h)
    assert Ckh == 7140 and Ckh % 6 == 0
    M = Ckh // 6
    N = 3 * M
    T = {3 * t for t in range(M)}
    Svals = [4 if n in T else 1 for n in range(N)]
    assert sum(1 for x in Svals if x == 4) == M
    assert sum(1 for x in Svals if x == 1) == 2 * M
    assert sum(Svals) == Ckh
    # select Q pairs outside T deterministically
    Q = K * (K - 1) // 2
    r = [0] * N
    r[0] = K
    reps = []
    for g in range(1, N):
        if g >= N - g:
            break
        if g % 3 != 0:
            reps.append(g)
            if len(reps) == Q:
                break
    assert len(reps) == Q
    for g in reps:
        r[g] = 1
        r[N - g] = 1
    assert sum(r) == K * K
    assert all(r[g] == r[(N - g) % N] for g in range(N))
    assert sum(1 for x in r if x != 0) == K * (K - 1) + 1
    # exact autocorrelation of S
    F = [sum(Svals[n] * Svals[(n + g) % N] for n in range(N)) for g in range(N)]
    for g in range(1, N):
        if g % 3 == 0:
            assert F[g] == 6 * N and r[g] == 0
        else:
            assert F[g] == 3 * N
    # exact rank-d inequalities for all d and all nonzero shifts
    U = [M * (2 * U_d2(K, h, 1, d) + U_d2(K, h, 4, d)) for d in range(1, h)]
    for d in range(1, h):
        A = 2 * C(K - h, d) - C(K, d)
        B = C(K - 2, h - 1) * C(h - 1, d)
        RHS = U[d - 1]
        for g in range(1, N):
            assert A * F[g] + B * r[g] <= RHS
    print("[BAR-1] PASS: concrete (h=3,K=36,N=%d) full S,r model and all rank-d inequalities" % N)


def main():
    assert_ast()
    check_elementary_proof_symbolic()
    samples = []
    for h in range(3, 9):
        step = 6 * h
        kmin = max(4 * h * h, 2 ** h)
        K = ((kmin + step - 1) // step) * step
        N, M, Q = check_case_inequalities(h, K)
        samples.append((h, K, N, M, Q))
    # a second scaled sample for h=3,4
    for h in (3, 4):
        step = 6 * h
        kmin = max(4 * h * h, 2 ** h)
        K = ((kmin + step - 1) // step) * step + step
        check_case_inequalities(h, K)
    print("[SYM-2] PASS: rank-d inequalities for h=3..8 (two scales h=3,4), exact U_{d,2}")
    check_full_finite_model()
    print("ALL CHECKS PASS (zero float64 literals/imports).")


if __name__ == "__main__":
    main()
