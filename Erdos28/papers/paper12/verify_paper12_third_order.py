#!/usr/bin/env python3
r"""
Dedicated zero-float64 verifier for the third-order Fourier--Boolean closure
and Regime-II cubic coset obstruction added to paper12:
  [AST]      integrated zero-float64 self audit (no float literals, no
             float/float64/numpy/scipy names, imports or attributes, no '/'
             true-division anywhere in this script).
  [NEWTON]   exact verification in the cyclotomic ring Z[omega] (omega^2 =
             -1 - omega) of the cubic Newton identity
                 6 \hat S_3(xi) = z^3 - 3|z|^2 + 2K,
             for all count triples (a0,a1,a2) with a0+a1+a2 <= 24, plus
             exhaustive finite-abelian checks on all subsets of Z/3, Z/6, Z/9
             and the exact integer coset cubic identity
                 (6C0 - 3(C1+C2) + 3s - 2K)^2 + 27(C1-C2)^2 = s^3.
  [BOOL]     exhaustive truth-table and set-level verification of the valid
             Boolean degree-3 (Sherali--Adams level 3) triple-correlation
             inequalities, and explicit counterexample to the invalid
             symmetric form K - d(s1) - d(s2) - d(s2-s1) + 2T >= 0.
  [TENSOR]   exact integer checks of the triple-correlation tensor identities
             sum T = K^3, marginals sum_{s2} T(s1,s2) = K r(s1),
             diagonal T(s,s)=T(0,s)=r(s), symmetry, and the pure-r
             third-order marginal inequality
                 sum_s min(r(g), r(s), r(s-g)) >= K r(g).
  [BARRIER]  symbolic/exact separation of the synthetic witness family of
             thm:p12_rankd_cross_shift_relaxation_barrier: at a nontrivial
             order-3 character, \hat S_T(xi)=N while
             \hat r_D(xi)=K-Q=-K(K-3)/2 < 0 (all D), so the cubic closure
             identity has no solution; the exact cubic residual is strictly
             positive.  Rechecks the rank-d inequalities at (h,K)=(3,36) to
             confirm that third order strictly separates what all second-order
             rank-d inequalities admit.
  [REGIME]   exact exhaustive certificate at the canonical barrier-admissible
             Regime-II instance K=36, N=binom(36,3)/2=3570, T=N/3=1190: the
             integer cubic coset system
                 t0+t1+t2 = T,  (9(2t0-t1-t2)-2K+3s)^2 + 243(t1-t2)^2 = s^3,
                 0 <= s <= K^2
             has ZERO integer solutions, so no exact {1,4} restricted triple
             sumset with |A|=36 exists on any finite abelian group of order
             3570.  Also records a valid solution at K=54,T=4134 showing that
             the cubic identity alone is not a universal contradiction by
             size/residue reasons (sharpness of the K=36 exclusion).
All arithmetic is exact int / sympy-free; no floating point is constructed.
"""
import ast
import itertools
import math
import pathlib

FORBIDDEN = {"fl" + "oat", "fl" + "oat64", "nu" + "mpy", "sc" + "ipy"}


def check_ast():
    src_path = pathlib.Path(__file__).resolve()
    src = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(src_path))
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ not in {"int", "str", "bool", "NoneType"}:
                bad.append((node.lineno, type(node.value).__name__))
        if isinstance(node, ast.Name) and node.id.lower() in FORBIDDEN:
            bad.append((node.lineno, node.id))
        if isinstance(node, ast.Attribute) and node.attr.lower() in FORBIDDEN:
            bad.append((node.lineno, node.attr))
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0].lower() in FORBIDDEN:
                    bad.append((node.lineno, al.name))
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0].lower()
            if root in FORBIDDEN:
                bad.append((node.lineno, node.module))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append((node.lineno, "true-division /"))
    assert not bad, bad
    print("[AST] PASS: zero float literals/names/imports and zero '/' divisions in Python.")


# ---------- exact arithmetic in Z[omega], omega^2 = -1 - omega ----------
def zadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zmul(x, y):
    a, b = x
    c, d = y
    # (a+b w)(c+d w) = ac + (ad+bc)w + bd w^2 = (ac-bd) + (ad+bc-bd)w
    return (a * c - b * d, a * d + b * c - b * d)


def zscale(k, x):
    return (k * x[0], k * x[1])


def zpow(x, n):
    r = (1, 0)
    for _ in range(n):
        r = zmul(r, x)
    return r


def norm_z(x):
    # z * conj(z); conj(a+b w) = (a-b) - b w? since conj(w)=w^2=-1-w:
    # a + b(-1-w) = (a-b) - b w.  Norm = a^2 - a b + b^2.
    a, b = x
    return a * a - a * b + b * b


def z_from_powers(powers):
    """powers: list of 0,1,2 meaning 1,omega,omega^2."""
    a = b = 0
    for p in powers:
        if p == 0:
            a += 1
        elif p == 1:
            b += 1
        elif p == 2:
            # omega^2 = -1 - omega
            a -= 1
            b -= 1
        else:
            raise AssertionError(p)
    return (a, b)


def e3_counts(a0, a1, a2):
    """sum over 3-subsets of multiset 1^a0 w^a1 w2^a2 of product."""
    tot = (0, 0)
    for t0 in range(min(3, a0) + 1):
        for t1 in range(min(3 - t0, a1) + 1):
            t2 = 3 - t0 - t1
            if t2 < 0 or t2 > a2:
                continue
            ways = math.comb(a0, t0) * math.comb(a1, t1) * math.comb(a2, t2)
            # product of phases: omega^{t1 + 2 t2} = omega^{(t1+2t2) mod 3}
            val = z_from_powers([(t1 + 2 * t2) % 3])
            tot = zadd(tot, zscale(ways, val))
    return tot


def check_newton():
    # 1) Algebraic identity over Z[omega] for all count triples with K <= 24.
    for K in range(0, 25):
        for a0 in range(K + 1):
            for a1 in range(K - a0 + 1):
                a2 = K - a0 - a1
                z = (a0 - a2, a1 - a2)
                s = norm_z(z)
                assert s == a0 * a0 + a1 * a1 + a2 * a2 - a0 * a1 - a1 * a2 - a2 * a0
                lhs = zscale(6, e3_counts(a0, a1, a2))
                rhs = zadd(zsub(zpow(z, 3), zscale(3, (s, 0))), (2 * K, 0))
                assert lhs == rhs, (K, a0, a1, a2, lhs, rhs)

    # 2) Exhaustive finite-group checks on all subsets of Z/N, N=3,6,9.
    tested = 0
    for N in (3, 6, 9):
        assert N % 3 == 0
        coset_size = N // 3
        for mask in range(1 << N):
            A = [x for x in range(N) if (mask >> x) & 1]
            K = len(A)
            S = [0] * N
            for tri in itertools.combinations(A, 3):
                S[sum(tri) % N] += 1
            # coset totals C_j = sum_{n = j mod 3} S(n)
            C = [0, 0, 0]
            for n in range(N):
                C[n % 3] += S[n]
            # counts a_j of A in residue classes mod 3
            cnt = [0, 0, 0]
            for a in A:
                cnt[a % 3] += 1
            z = (cnt[0] - cnt[2], cnt[1] - cnt[2])
            s = norm_z(z)
            # \hat S at chi(n)=omega^n equals C0 + C1 omega + C2 omega^2
            Shat = z_from_powers([0] * C[0] + [1] * C[1] + [2] * C[2])
            assert zscale(6, Shat) == zadd(zsub(zpow(z, 3), zscale(3, (s, 0))), (2 * K, 0))
            # integer coset cubic identity
            lhs = (6 * C[0] - 3 * (C[1] + C[2]) + 3 * s - 2 * K) ** 2 + 27 * (C[1] - C[2]) ** 2
            assert lhs == s ** 3, (N, A, C, s, lhs, s ** 3)
            # when S takes only values {1,4}, C_j = coset_size + 3 t_j
            if all(v in (1, 4) for v in S):
                for j in range(3):
                    assert (C[j] - coset_size) % 3 == 0
            tested += 1
    print("[NEWTON] PASS: Z[omega] cubic Newton identity for K<=24 and exhaustive Z/3,Z/6,Z/9 sets (%d subsets) + integer coset identity." % tested)


def triple_tensor(A, N):
    K = len(A)
    inA = [0] * N
    for a in A:
        inA[a % N] = 1
    T = [[0] * N for _ in range(N)]
    for s1 in range(N):
        for s2 in range(N):
            T[s1][s2] = sum(inA[x] * inA[(x + s1) % N] * inA[(x + s2) % N] for x in range(N))
    r = [sum(inA[x] * inA[(x + g) % N] for x in range(N)) for g in range(N)]
    return T, r


def check_bool_and_tensor():
    # Truth table: all valid degree-3 pointwise inequalities
    # for binary (a,b,c) = (1_A(x),1_A(x+s1),1_A(x+s2)).
    for a, b, c in itertools.product((0, 1), repeat=3):
        assert a * (1 - b) * (1 - c) >= 0          # T >= r(s1)+r(s2)-K
        assert (1 - a) * (1 - b) * (1 - c) >= 0    # N-3K+r1+r2+r12-T >= 0
        assert a * b * (1 - c) >= 0                # r1 - T >= 0
        assert a * (1 - b) * c >= 0                # r2 - T >= 0
        assert (1 - a) * b * c >= 0                # r12 - T >= 0
        assert a * b * c >= 0
        assert (a + b + c - a * b - a * c - b * c + a * b * c) >= 0  # 3K - r1-r2-r12+T >= 0
        # Counterexample polynomial for the invalid symmetric inequality:
        # q = a - ab - ac - bc + 2abc takes value -1 at (0,1,1).
    assert 0 - 0 - 0 - 1 + 2 * 0 == -1

    tested_sets = 0
    for N in (4, 6, 9):
        for mask in range(1 << N):
            A = [x for x in range(N) if (mask >> x) & 1]
            K = len(A)
            T, r = triple_tensor(A, N)
            # explicit counterexample to the invalid symmetric inequality
            if N == 4:
                A4 = {0, 1, 2}
                d1 = sum(1 for a in A4 if (a + 1) % 4 in A4)
                d2 = sum(1 for a in A4 if (a + 2) % 4 in A4)
                T12 = sum(1 for a in A4 if (a + 1) % 4 in A4 and (a + 2) % 4 in A4)
                # s1=1, s2=2: d(s1)=2,d(s2)=2,d(s2-s1)=2,T=1 => 3-2-2-2+2=-1
                assert d1 == 2 and d2 == 2 and T12 == 1
                assert len(A4) - d1 - d2 - 2 + 2 * T12 == -1
            for s1 in range(N):
                for s2 in range(N):
                    t = T[s1][s2]
                    d1, d2, d12 = r[s1], r[s2], r[(s2 - s1) % N]
                    assert t >= 0
                    assert t >= max(0, d1 + d2 - K)
                    assert t >= max(0, d1 + d12 - K)
                    assert t >= max(0, d2 + d12 - K)
                    assert t <= min(d1, d2, d12)
                    assert t <= N - 3 * K + d1 + d2 + d12
                    assert 3 * K - d1 - d2 - d12 + t >= 0
                    assert t >= d1 + d2 + d12 - 3 * K
            # tensor sum/marginals/diagonal/symmetry
            assert sum(sum(row) for row in T) == K ** 3
            for s in range(N):
                assert sum(T[s]) == K * r[s]
                assert sum(T[x][s] for x in range(N)) == K * r[s]
                assert T[0][s] == r[s] and T[s][0] == r[s] and T[s][s] == r[s]
                for s2 in range(N):
                    assert T[s][s2] == T[s2][s]
                    assert T[s][s2] == T[(-s) % N][(s2 - s) % N]
            # pure-r third-order marginal inequality:
            # sum_{s2} T(g,s2) = K r(g) <= sum_{s2} min(r(g),r(s2),r(s2-g))
            for g in range(N):
                rhs = sum(min(r[g], r[s], r[(s - g) % N]) for s in range(N))
                assert rhs >= K * r[g], (N, A, g, rhs, K * r[g])
            tested_sets += 1
    print("[BOOL] PASS: valid Boolean degree-3 triple inequalities, truth-table certificate, and counterexample to symmetric form.")
    print("[TENSOR] PASS: sum/marginals/diagonal/symmetry of T and pure-r third-order marginal inequality on %d small sets." % tested_sets)


def barrier_parameters(h, K):
    # same formulas as thm:p12_rankd_cross_shift_relaxation_barrier
    Ckh = math.comb(K, h)
    assert Ckh % 6 == 0
    M = Ckh // 6
    N = 3 * M
    assert N == Ckh // 2
    Q = K * (K - 1) // 2
    return Ckh, M, N, Q


def check_barrier():
    # Barrier theorem admissible K: multiples of 6h with K >= max(4h^2,2^h).
    checked = 0
    for h in range(3, 9):
        step = 6 * h
        kmin = max(4 * h * h, 2 ** h)
        K = ((kmin + step - 1) // step) * step
        for _ in range(2):
            Ckh, M, N, Q = barrier_parameters(h, K)
            assert Q <= M
            # fake r-D Fourier value at any nontrivial order-3 character of G/T:
            # rhat = K + sum_{g in D} chi(g) = K + Q*(omega + omega^2) = K - Q
            s = K - Q
            assert s == K - Q == -(K * (K - 3)) // 2
            assert s < 0, (h, K, s)
            # h=3 cubic closure residual of the fake pair:
            if h == 3:
                # \hat S_T(xi)=N (real), so residual = (6N+3s-2K)^2 - s^3 > 0
                res = (6 * N + 3 * s - 2 * K) ** 2 - s ** 3
                assert res > 0
            # h=3,K=36 full finite check of all rank-d inequalities for fake (S,r)
            if h == 3 and K == 36:
                T = {3 * t for t in range(M)}
                Svals = [4 if n in T else 1 for n in range(N)]
                assert sum(1 for x in Svals if x == 4) == M
                assert sum(1 for x in Svals if x == 1) == 2 * M
                F = [sum(Svals[n] * Svals[(n + g) % N] for n in range(N)) for g in range(N)]
                for g in range(1, N):
                    if g % 3 == 0:
                        assert F[g] == 6 * N
                    else:
                        assert F[g] == 3 * N
                # exact rank-d inequalities for d=1,2 using U_{d,2}
                def C(n, k):
                    if k < 0 or k > n:
                        return 0
                    return math.comb(n, k)
                def U_d2(Kv, hv, r, d):
                    tot = 0
                    for t in range(r + 1):
                        inner = 0
                        for j in range(t + 1):
                            inner += ((-1) ** (t - j)) * C(t, j) * C(Kv - r * hv + hv * j, d)
                        tot += C(r, t) * (r - t) ** 2 * inner
                    return tot
                for d in (1, 2):
                    A_d = 2 * C(K - h, d) - C(K, d)
                    B_d = C(K - 2, h - 1) * C(h - 1, d)
                    rhs = M * (2 * U_d2(K, h, 1, d) + U_d2(K, h, 4, d))
                    for g in range(1, N):
                        rg = 0 if g % 3 == 0 else 1
                        assert A_d * F[g] + B_d * rg <= rhs
            checked += 1
            K += step
    # general h=3 cubic residual strictly positive for all K multiple 18, K>=36:
    for K in range(36, 1000, 18):
        Ckh, M, N, Q = barrier_parameters(3, K)
        s = K - Q
        assert s < 0
        assert (6 * N + 3 * s - 2 * K) ** 2 - s ** 3 > 0
    print("[BARRIER] PASS: fake (S_T,r_D) fails cubic order-3 closure for all admissible samples; rhat=K-Q<0 independent of D; rank-d inequalities rechecked at h=3,K=36.")


def coset_system_solutions(K):
    """Exhaustively enumerate integer solutions to the cubic coset system for
    h=3, N=binom(K,3)/2, T=N/3.  Returns list of (t0,t1,t2,s)."""
    Ckh = math.comb(K, 3)
    assert Ckh % 2 == 0
    N = Ckh // 2
    assert N % 3 == 0
    T = N // 3
    sols = []
    for s in range(K * K + 1):
        s3 = s ** 3
        dmax = math.isqrt(s3 // 243)
        if dmax > T:
            dmax = T
        for d in range(-dmax, dmax + 1):
            val = s3 - 243 * d * d
            if val < 0:
                continue
            r = math.isqrt(val)
            if r * r != val:
                continue
            for u in (r - 3 * s, -r - 3 * s):
                num = u + 9 * T + 2 * K
                if num % 27 != 0:
                    continue
                t0 = num // 27
                if t0 < 0 or t0 > T:
                    continue
                rem = T - t0
                if (rem + d) % 2 != 0:
                    continue
                t1 = (rem + d) // 2
                t2 = (rem - d) // 2
                if t1 < 0 or t2 < 0 or t1 + t2 != rem:
                    continue
                if 9 * (2 * t0 - t1 - t2) - 2 * K != u:
                    continue
                sols.append((t0, t1, t2, s))
    return N, T, sols


def check_regime():
    # K=36 canonical barrier-admissible Regime-II instance
    N, T, sols = coset_system_solutions(36)
    assert N == 3570 and T == 1190
    assert len(sols) == 0, sols[:5]
    # K=54 sharpness: system is not universally empty
    N54, T54, sols54 = coset_system_solutions(54)
    assert N54 == 12402 and T54 == 4134
    assert len(sols54) > 0
    t0, t1, t2, s = (1382, 1376, 1376, 0)
    assert t0 + t1 + t2 == T54
    u = 9 * (2 * t0 - t1 - t2) - 2 * 54
    d = t1 - t2
    assert (u + 3 * s) ** 2 + 243 * d * d == s ** 3
    print("[REGIME] PASS: K=36,N=3570,T=1190 cubic coset system has 0 integer solutions; K=54 has solution (1382,1376,1376,0) (identity not universally empty).")


def main():
    check_ast()
    check_newton()
    check_bool_and_tensor()
    check_barrier()
    check_regime()
    print("ALL [AST],[NEWTON],[BOOL],[TENSOR],[BARRIER],[REGIME] PASS (zero float64).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
