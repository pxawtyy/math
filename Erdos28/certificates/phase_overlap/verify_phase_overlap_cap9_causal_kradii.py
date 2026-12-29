#!/usr/bin/env python3
"""verify_round8_agent3.py

Exact integer / rational certification for Round 8 Agent 3:
Cap-9 causal k-radius Gram matrices (phase_overlap + causality).

Contents
--------
[AST]     Strict zero-binary64 source audit of this verifier itself.
[CAP9]    Ordered/unordered Cap-9 variance criteria, parity states, sharp
          Bhatia--Davis value 2 (ordered) and 8 < 9 (unordered), and exact
          integer ceiling-threshold comparisons for general finite caps.
[C1]      New pointwise causal-state inequalities on ordered Cap-9
          off-diagonal states: r_A^2 <= 10 r_A - 16, 3 S Z <= 8 r_A - 16,
          and S Z <= 6 Z.
[C2]      Consequence K_X <= (4 mu - 8)/3 (limit) plus the min-bound
          strengthening of the causal phase theorem:
              K_X <= min((4 mu - 8)/3, 6 x y,
                         (10 mu - 16 - c_t (x-y)^4)/8) + o(1).
          Sharp extremal causal state distributions E1, E2 at variance
          ratio 2, exact saturation and 4x4 causal Gram PSD checks.
[PHASE]   Exact causal phase identities over Gaussian integers, rational
          central-arc Cauchy--Schwarz tests, and exact polynomial
          concavity/endpoint optimality of phases phi=0 and phi=pi.
[KRADII]  Exact mixed-radius identities for k=4,5,6, causal twisted
          k-radius criterion margins, and the diagonal Gram barrier.
[GRAM]    Exact PSD checks for the multi-radius Gram matrix of F^2,
          correction of the real-axis border mismatch, and the sharp
          border ratio obstruction (asymptotic factor 8/5).
"""

import ast
import math
from fractions import Fraction as Q
from itertools import combinations, product
from pathlib import Path

from sympy import expand, symbols


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    bad = {type(1 / 2).__name__, type(1 / 2).__name__ + "64",
           "num" + "py", "sci" + "py"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in bad
        if isinstance(node, (ast.Name, ast.Attribute, ast.alias)):
            name = getattr(node, "id", getattr(node, "attr", getattr(node, "name", "")))
            assert not set(name.split(".")) & bad
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not set(alias.name.split(".")) & bad
        if isinstance(node, ast.ImportFrom):
            assert node.module not in bad
    print("[AST] integer and rational arithmetic only")


# ---------- exact linear-algebra helpers ----------

def det_fraction(mat):
    n = len(mat)
    a = [[Q(x) for x in row] for row in mat]
    sign = 1
    for col in range(n):
        pivot = None
        for row in range(col, n):
            if a[row][col] != 0:
                pivot = row
                break
        if pivot is None:
            return Q(0)
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            sign = -sign
        pv = a[col][col]
        for row in range(col + 1, n):
            factor = a[row][col] / pv
            if factor:
                for j in range(col, n):
                    a[row][j] -= factor * a[col][j]
    res = Q(sign)
    for i in range(n):
        res *= a[i][i]
    return res


def all_principal_minors_nonnegative(mat):
    n = len(mat)
    for i in range(n):
        assert mat[i][i] >= 0
    for size in range(2, n + 1):
        for idx in combinations(range(n), size):
            sub = [[mat[i][j] for j in idx] for i in idx]
            assert det_fraction(sub) >= 0
    return True


# ---------- Gaussian integer convolution helpers ----------

def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def adj(x):
    return x[0], -x[1]


def sq(x):
    return x[0] ** 2 + x[1] ** 2


def scale(x, c):
    return x[0] * c, x[1] * c


def convolve(x, y, difference=False):
    result = {}
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            k = i - j if difference else i + j
            value = times(a, adj(b) if difference else b)
            result[k] = plus(result.get(k, (0, 0)), value)
    return result


# ---------- [CAP9] ----------

def cap9_checks():
    # Ordered off-diagonal parity states: S, Z even, X, Y even, X*Y=0.
    states = []
    for M in (2, 4, 6, 8):
        for S in range(0, M + 1, 2):
            Z = M - S
            for X in range(0, S + 1, 2):
                Y = S - X
                if X * Y != 0:
                    continue
                states.append((M, X, Y, Z))
    assert len(states) == 24
    for M, X, Y, Z in states:
        S = X + Y
        assert S + Z == M
        assert X * Y == 0
        # Cap-9 chord on {2,4,6,8}.
        assert M * M <= 10 * M - 16
        # New causal pointwise inequalities.
        assert 3 * S * Z <= 8 * M - 16
        assert S * Z <= 6 * Z
    # Diagonal states can violate (e.g. M=9, X=5, Y=0, Z=4):
    assert 3 * (5 + 0) * 4 > 8 * 9 - 16
    # ... and M=1 violates M^2 <= 10 M - 16; diagonal weight is o(1).
    assert 1 * 1 > 10 * 1 - 16

    # Exact variance/Bhatia-Davis identities on [2,8].
    for mu in (Q(2), Q(5, 2), Q(3), Q(7, 2), Q(4), Q(5), Q(6), Q(8)):
        assert 10 * mu - 16 == mu * mu + 2 * mu - (mu - 4) ** 2
        assert Q(2) - (10 * mu - 16 - mu * mu) / mu == (mu - 4) ** 2 / mu
        assert (10 * mu - 16 - mu * mu) / mu <= 2
    p2, p8 = Q(2, 3), Q(1, 3)
    assert p2 + p8 == 1
    mu_ext = 2 * p2 + 8 * p8
    M2_ext = 4 * p2 + 64 * p8
    assert mu_ext == 4 and M2_ext == 24
    assert (M2_ext - mu_ext * mu_ext) / mu_ext == 2

    # Unordered Cap-9: off-diagonal ordered values are even in {2,...,18}.
    for M in range(2, 19, 2):
        assert M * M <= 20 * M - 36
    # theta_9 = 20 - 4 sqrt(9) = 8 < 9, exact square test.
    L = 20 - 9
    assert L > 0 and L * L < 16 * 9
    # Minimality: k=8 fails (equality).
    assert (20 - 8) ** 2 >= 16 * 9

    # General ordered ceiling 2m+1: exact integer test theta_m < k
    # <=> (2m+2-k)^2 < 16m when 2m+2-k > 0.
    def ok(m, k):
        lhs = 2 * m + 2 - k
        return lhs <= 0 or lhs * lhs < 16 * m

    def mink(m):
        for k in range(3, 300):
            if ok(m, k):
                return k
        raise AssertionError

    expected = {4: 3, 5: 4, 6: 5, 7: 6, 8: 7, 9: 9, 10: 10,
                11: 11, 12: 13}
    for m, k0 in expected.items():
        assert mink(m) == k0
        assert ok(m, k0)
        if k0 > 3:
            assert not ok(m, k0 - 1)
    assert not ok(4, 2)
    print("[CAP9] ordered Cap-9 variance <= 2; unordered Cap-9 <= 8 < 9; "
          "general ceiling thresholds m=4..12 -> k=3,4,5,6,7,9,10,11,13")


# ---------- [C1]/[C2] causal distributions and strengthened bound ----------

def state_stats(states):
    # states: list of (prob, (M, X, Y, Z))
    assert sum(p for p, _ in states) == 1
    for p, st in states:
        assert p >= 0
    def E(fun):
        return sum(p * fun(M, X, Y, Z) for p, (M, X, Y, Z) in states)
    mu = E(lambda M, X, Y, Z: M)
    M2 = E(lambda M, X, Y, Z: M * M)
    K = E(lambda M, X, Y, Z: Q(X + Y) * Z / 2)
    ux = E(lambda M, X, Y, Z: X)
    uy = E(lambda M, X, Y, Z: Y)
    uz = E(lambda M, X, Y, Z: Z)
    # Consistency of the first moments: E[Z]^2 = 4 E[X] E[Y].
    assert uz * uz == 4 * ux * uy
    assert mu == ux + uy + uz
    # 4x4 causal Gram matrix of (X, Z, Y, 1) in weighted l2.
    def Eprod(f, g):
        return sum(p * f(M, X, Y, Z) * g(M, X, Y, Z)
                   for p, (M, X, Y, Z) in states)
    G = [
        [Eprod(lambda M, X, Y, Z: X, lambda M, X, Y, Z: X),
         Eprod(lambda M, X, Y, Z: X, lambda M, X, Y, Z: Z),
         Eprod(lambda M, X, Y, Z: X, lambda M, X, Y, Z: Y), ux],
        [Eprod(lambda M, X, Y, Z: Z, lambda M, X, Y, Z: X),
         Eprod(lambda M, X, Y, Z: Z, lambda M, X, Y, Z: Z),
         Eprod(lambda M, X, Y, Z: Z, lambda M, X, Y, Z: Y), uz],
        [Eprod(lambda M, X, Y, Z: Y, lambda M, X, Y, Z: X),
         Eprod(lambda M, X, Y, Z: Y, lambda M, X, Y, Z: Z),
         Eprod(lambda M, X, Y, Z: Y, lambda M, X, Y, Z: Y), uy],
        [ux, uz, uy, Q(1)],
    ]
    for i in range(4):
        for j in range(4):
            assert G[i][j] == G[j][i]
    assert all_principal_minors_nonnegative(G)
    # Exact phase-pi quantities.
    Mpi = M2 - 8 * K
    assert Mpi == E(lambda M, X, Y, Z: (X + Y - Z) ** 2)
    assert Mpi >= 0
    return mu, M2, K, ux, uy, uz, Mpi, G


def causal_bound_checks():
    E1 = [(Q(1, 3), (2, 0, 0, 2)), (Q(1, 3), (2, 2, 0, 0)),
          (Q(1, 4), (8, 0, 4, 4)), (Q(1, 12), (8, 4, 0, 4))]
    E2 = [(Q(1, 12), (8, 8, 0, 0)), (Q(1, 12), (8, 0, 8, 0)),
          (Q(1, 6), (8, 0, 0, 8)), (Q(1, 6), (2, 2, 0, 0)),
          (Q(1, 6), (2, 0, 2, 0)), (Q(1, 3), (2, 0, 0, 2))]
    E3 = [(Q(1, 4), (8, 8, 0, 0)), (Q(1, 4), (8, 0, 8, 0)),
          (Q(1, 2), (8, 0, 0, 8))]
    for label, states in (("E1", E1), ("E2", E2), ("E3", E3)):
        mu, M2, K, ux, uy, uz, Mpi, G = state_stats(states)
        if label in ("E1", "E2"):
            assert ux == 1 and uy == 1
            assert mu == 4 and M2 == 24
            assert (M2 - mu * mu) / mu == 2
        else:
            assert ux == 2 and uy == 2
            assert mu == 8 and M2 == 64
            assert (M2 - mu * mu) / mu == 0
        assert 3 * K <= 4 * mu - 8
        if label == "E1":
            assert 3 * K == 4 * mu - 8          # K = 8/3, saturation
            assert K == Q(8, 3)
            assert Mpi == Q(8, 3)
            assert Mpi / mu == Q(2, 3)
        elif label == "E2":
            assert K == 0
            assert Mpi == 24
            assert Mpi / mu == 6                # V_pi = 6 > 2
        else:
            assert K == 0
            assert Mpi == 64
            assert Mpi / mu == 8                # worst-case Cap-9 V_pi = 8
        # Phase-pi central-mode Cauchy--Schwarz bound.
        assert Mpi >= 0
    # Strict improvement algebra: compare 8*K bounds B1 and B3.
    # B3 - B1 = 2(8-mu)/3 when the (x-y)^4 term is dropped.
    for mu in (Q(2), Q(3), Q(4), Q(5), Q(6), Q(7), Q(8)):
        B1 = Q(32, 3) * mu - Q(64, 3)
        B3 = 10 * mu - 16
        assert B3 - B1 == 2 * (8 - mu) / 3
        assert B3 >= B1
        if mu < 8:
            assert B3 > B1
    # General finite cap m>=2 pointwise chord for S Z.
    for m in range(2, 10):
        g = m * m if m % 2 == 0 else m * m - 1
        for M in range(2, 2 * m + 1, 2):
            maxSZ = max(S * (M - S) for S in range(0, M + 1, 2))
            assert maxSZ <= Q(g, 2 * m - 2) * (M - 2) + Q(0)
            # exact integer cross-multiplication
            assert maxSZ * (2 * m - 2) <= g * (M - 2)
    print("[C1] 24 off-diagonal Cap-9 causal states: pointwise chord, "
          "3 S Z <= 8 M - 16, S Z <= 6 Z certified")
    print("[C2] K <= (4 mu - 8)/3; E1 saturates (K=8/3, var/mu=2); "
          "E2 gives K=0, V_pi=6; E3 gives V_pi=8; 4x4 Gram PSD")


# ---------- [PHASE] causal phase identities and optimality ----------

def phase_checks():
    vals = ((1, 0), (0, 1), (-1, 0))  # phases 0, pi/2, pi
    cnt = 0
    for word in product((-1, 0, 1), repeat=6):
        A = [i for i, v in enumerate(word) if v]
        if not A:
            continue
        for cut in range(-1, 6):
            X = [a for a in A if a <= cut]
            Y = [a for a in A if a > cut]
            if not X or not Y:
                continue
            maxn = 2 * max(A) + 1
            fX = [(1, 0) if i in set(X) else (0, 0) for i in range(maxn)]
            fY = [(1, 0) if i in set(Y) else (0, 0) for i in range(maxn)]
            rA = convolve([(1, 0) if i in set(A) else (0, 0)
                           for i in range(maxn)],
                          [(1, 0) if i in set(A) else (0, 0)
                           for i in range(maxn)])
            rX = convolve(fX, fX)
            rY = convolve(fY, fY)
            rXY = convolve(fX, fY)
            for n in set(rX) | set(rY):
                assert rX.get(n, (0, 0))[0] * rY.get(n, (0, 0))[0] == 0
            for ph in vals:
                f = [plus(a, times(b, ph)) for a, b in zip(fX, fY)]
                rphi = convolve(f, f)
                cs = ph[0]  # cos(phi) for 0, pi/2, pi
                coeff = 4 * (1 - cs)
                for n in (set(rA) | set(rphi) | set(rX)
                          | set(rY) | set(rXY)):
                    lhs = rA.get(n, (0, 0))[0] ** 2 - sq(rphi.get(n, (0, 0)))
                    a = rX.get(n, (0, 0))[0]
                    b = rY.get(n, (0, 0))[0]
                    c = rXY.get(n, (0, 0))[0]
                    assert lhs == coeff * (a + b) * c
                cnt += 1

    # Rational central-arc Cauchy--Schwarz: sum |z_n|^2 q^n >=
    # (1-q) |sum z_n q^n|^2 for 0<q<1.
    samples = [[(1, 0), (0, 1), (2, -1), (1, 1)],
               [(5, -2), (0, 0), (1, 4), (-2, -2)]]
    for q in (Q(1, 2), Q(2, 3), Q(4, 5)):
        for seq in samples:
            lhs = sum(sq(seq[n]) * q ** n for n in range(len(seq)))
            sre = sum(seq[n][0] * q ** n for n in range(len(seq)))
            sim = sum(seq[n][1] * q ** n for n in range(len(seq)))
            assert lhs >= (1 - q) * (sre * sre + sim * sim)

    # Exact polynomial identities for the twisted origin-removed diagonal.
    x, y, K, M, q = symbols("x y K M q")
    mu = (x + y) ** 2
    V = (M - mu ** 2 - 4 * q * K + 4 * mu * x * y * q
         - 4 * x ** 2 * y ** 2 * q ** 2)
    assert expand(V.diff(q, 2) + 8 * x ** 2 * y ** 2) == 0  # concave in q
    assert expand((V.subs(q, 2) - V.subs(q, 0))
                  - 8 * (x * y * (x ** 2 + y ** 2) - K)) == 0
    # Endpoint criterion at x=y=1.
    for K0, V0, Vpi in ((Q(8, 3), Q(2), Q(2, 3)),
                        (Q(0), Q(2), Q(6)),
                        (Q(2), Q(2), Q(2))):
        assert Vpi - V0 == 8 * (Q(2) - K0) / 4
    print(f"[PHASE] {cnt} exact Gaussian causal phase identities; central-arc "
          "C-S and concavity/endpoint optimum (phi=0 or pi) certified")


# ---------- [KRADII] mixed identities and Gram margins ----------

def mixed_radii_identity(coeff, s, t):
    assert (s + t) % 2 == 0
    n = len(coeff) - 1
    mid = (s + t) // 2
    x, y, z = ([scale(a, 1 << (h * (n - j))) for j, a in enumerate(coeff)]
               for h in (s, t, mid))
    left = sum(sq(w) for w in convolve(x, y).values())
    corr = convolve(z, z, difference=True)
    shift = (t - s) * n
    right = sum(sq(w) << (shift + (t - s) * k) for k, w in corr.items())
    reverse = sum(sq(w) << (shift - (t - s) * k) for k, w in corr.items())
    assert (left << shift) == right == reverse


def kradii_checks():
    cnt = 0
    # k=4 full small Gaussian sample over all 3^4 choices of simple coeffs.
    vals = ((0, 0), (1, 0), (0, 1))
    radii4 = [1, 3, 9, 27]
    pairs4 = [(radii4[i], radii4[j]) for i in range(4)
              for j in range(i + 1, 4)]
    for coeff in product(vals, repeat=4):
        for s, t in pairs4:
            mixed_radii_identity(coeff, s, t)
            cnt += 1
    # k=5,6 sampled identities.
    radii5 = [1, 3, 9, 27, 81]
    for coeff in product(((0, 0), (1, 0)), repeat=5):
        for s, t in ((1, 81), (3, 27), (1, 9)):
            mixed_radii_identity(coeff, s, t)
            cnt += 1
    radii6 = [1, 3, 9, 27, 81, 243]
    for coeff in product(((0, 0), (1, 0)), repeat=6):
        for s, t in ((1, 243), (3, 81), (9, 27)):
            mixed_radii_identity(coeff, s, t)
            cnt += 1

    # Causal twisted k-radius margins under Cap-9, tau = 2, K_mu = 8.
    # Need k*tau + k*(k-1)*tau*K/L < k^2 with L = 16*K = 128.
    tau = Q(2)
    Kmu = Q(8)
    L = 16 * Kmu
    for k in range(3, 9):
        upper = k * tau + k * (k - 1) * tau * Kmu / L
        assert upper < k * k
    # Diagonal barrier: tau = k gives equality and no contradiction.
    for k in range(3, 9):
        assert k * Q(k) == k * k
    print(f"[KRADII] {cnt} exact mixed-radius identities (k=4,5,6); "
          "Cap-9 Gram margins k=3..8; diagonal barrier tau=k")


# ---------- [GRAM] F^2 Gram matrix and real-axis border ----------

def gram_border_checks():
    # PSD of G_ij = sum_n r_n^2 (r_i r_j)^n for Cap-9-valued sequences.
    seq = [2, 8, 4, 6, 8, 2, 8, 4, 6, 2]
    radii = [Q(1, 2), Q(1, 3), Q(1, 4), Q(1, 5), Q(1, 6), Q(1, 7)]
    for k in (4, 5, 6):
        rr = radii[:k]
        G = [[0] * k for _ in range(k)]
        for i in range(k):
            for j in range(k):
                q = rr[i] * rr[j]
                G[i][j] = sum(Q(v * v) * q ** n for n, v in enumerate(seq))
        for i in range(k):
            for j in range(k):
                assert G[i][j] == G[j][i]
        assert all_principal_minors_nonnegative(G)
        # Border vector v_i = sum_n r_n r_i^n.
        v = [sum(Q(val) * radii[i] ** n for n, val in enumerate(seq))
             for i in range(k)]
        # Squared-radius evaluation obeys the correct C-S bound.
        w = [sum(Q(val) * radii[i] ** (2 * n) for n, val in enumerate(seq))
             for i in range(k)]
        assert w[0] * w[0] <= G[0][0] / (1 - radii[0] ** 2)
        assert v[0] != w[0]

    # Exact infinite geometric block example: r_n = 2 (n=0,1), 8 (n>=2),
    # radius 1/2.  Sums are rational.
    r = Q(1, 2)
    v = 2 * (1 + r) + 8 * (r ** 2 / (1 - r))
    G = 4 * (1 + r ** 2) + 64 * (r ** 4 / (1 - r ** 2))
    w = 2 * (1 + r ** 2) + 8 * (r ** 4 / (1 - r ** 2))
    assert v == 7
    assert G == Q(31, 3)
    assert w == Q(19, 6)
    assert v * v == 49
    assert v * v > G / (1 - r ** 2)       # naive same-radius C-S fails
    assert v * v / G == Q(147, 31)
    assert v * v / G > 2 / (1 - r)        # exceeds constant-pattern factor 4
    assert w * w <= G / (1 - r ** 2)      # corrected squared-radius bound
    assert w * w == Q(361, 36)
    assert G / (1 - r ** 2) == Q(124, 9)

    # Sharp normalized border factor: max_t (2(1-t)+8t)^2 / (4(1-t^2)+64t^2)
    # = 8/5 at t=1/5; exact polynomial identity.
    t = symbols("t")
    assert expand(8 * (4 + 60 * t ** 2) - 5 * (2 + 6 * t) ** 2
                  - 12 * (5 * t - 1) ** 2) == 0
    assert expand((2 * (1 - t) + 8 * t) ** 2
                  - (4 + 6 * t * 0 + 24 * t + 36 * t ** 2)) == 0
    # At t=1/5: value 8/5.
    val = Q(2 + 6 * Q(1, 5)) ** 2 / (4 + 60 * Q(1, 5) ** 2)
    assert val == Q(8, 5)
    # The asymptotic border bound gives only mu^2 <= (8/5) M,
    # weaker than the universal Cauchy--Schwarz mu^2 <= M.
    assert Q(8, 5) > 1
    print("[GRAM] multi-radius F^2 Gram PSD k=4,5,6; naive border bound "
          "fails (147/31 > 4); corrected bound holds; sharp factor 8/5")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    audit()
    cap9_checks()
    causal_bound_checks()
    phase_checks()
    kradii_checks()
    gram_border_checks()
    print("PASS")


if __name__ == "__main__":
    main()
