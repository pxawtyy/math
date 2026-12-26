#!/usr/bin/env python3
"""
Zero-float64 exact/interval verifier for Paper 12:
  1. Sharp collision ceiling 0 <= D <= (4 - R_dist)/2, forbidden interval
     (7/2, 4) (and (5/2, 4) on {1,4}) for Q = r_{h,A}^{ord}/h!, and exact
     pure-f_A quadratic fixed-point defect floor Q_fp(A) = Var(D(3-D)) = Theta_h(K^{-1})
     separating genuine {1,4} sumsets from the smooth barrier D_* by Theta(K).
  2. Exact Newton-partition multi-harmonic nullspace T_4 u_lambda = 0 (unconditional
     under R_{h,A} <= 4) and (-1)-eigenspace T_v u_lambda = -u_lambda (on {1,4})
     for all nontrivial partitions lambda |- h, refuting both Corner 2+ and the
     <T_v, D_{Z_A}> sign witness Y_wit on Z/279Z (K=14, h=3).
  3. Exact atomic (-1)-eigenspace hierarchy {psi_{a,S}}, PSD frame operator bound
     0 <= W_r <= 3*C(h-2,r-1)*I, Chebyshev peak-shell localization forcing
     ||M_{S_delta}||_HS^2 >= Omega_h(N^{r/h}) and Tr(M_{S_delta}^+) = Tr(M_{S_delta}^-) >= Omega_h(N^{r/h}),
     paired with the exact collision-support dimension barrier |supp(D)| <= C(K+h-1,h)-C(K,h) = O_h(N^{1-1/h}).
  4. Exact all-order r-step telescoping identity and mod-3 dilation-shift conservation
     law for every h >= 2 (bypassing 3 | h!), macroscopic TV/KL chasm for h == 2 (mod 3),
     and distinct h = 3 complement calculus with cubic witness at p = 67.
  5. Four-line F_3-Parseval rigidity theorem for R_{2,A}^{dist} == 1 (mod 3) of
     arbitrary subgroup index [F_p^* : <2,3>] and g_p >= 1, plus deterministic
     F_3-Fourier elimination of p = 337 and p = 769 (closing 160/166 primes in
     [5, 1000] and 100% of all index <= 2 primes <= 1000).
  6. Sharp infinite cubic-coset counterexample family for every prime p == 4, 7 (mod 9)
     with 2, 3 in (F_p^*)^3 (certifying all 5 primes 439, 499, 643, 727, 997 in
     [5, 1000] and all 10 primes in [5, 2000], deciding 107/107 = 100% of primes
     in [5, 600] and 165/166 = 99.4% of primes in [5, 1000]).

Suites:
  [AST] Zero-float64 AST self-audit
  [NP1] Sharp D <= (4-R_dist)/2 ceiling, Q_fp(A) pure-f_A floor vs smooth barrier
  [NP2] Newton-partition T_4 u_lambda = 0 / T_v u_lambda = -u_lambda & Z/279Z refutation
  [NP3] Atomic (-1)-eigenspace hierarchy, frame bound, Chebyshev shell & dim barrier
  [NP4] All-order r-step telescoping mod-3 conservation law & distinct h=3 (p=67)
  [NP5] F_3-Parseval rigidity (arbitrary index / g_p) + deterministic p=337, 769
  [NP6] Infinite cubic-coset counterexample family & complete [5,1000] classification

Strict zero-float64 invariant: zero float literals, zero float/float64/numpy/scipy
imports, names, or attributes. Uses only int, fractions.Fraction, exact SymPy,
and mpmath.iv at 60 decimal digits constructed from integers/rationals/strings.
"""

import ast
import itertools
import math
import pathlib
import time
from fractions import Fraction
from math import comb, factorial

import sympy as sp
from mpmath import iv, mp

iv.dps = 60
mp.dps = 60


def iv_frac(f):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def fmt_iv(x, digits=12):
    lo = mp.nstr(mp.make_mpf(x._mpi_[0]), digits)
    hi = mp.nstr(mp.make_mpf(x._mpi_[1]), digits)
    return f"[{lo}, {hi}]"


def check_AST():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "np", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"float literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden:
                    raise AssertionError(f"forbidden import at line {node.lineno}: {al.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"forbidden name at line {node.lineno}: {node.id}")
        if isinstance(node, ast.Attribute) and node.attr in forbidden:
            raise AssertionError(f"forbidden attribute at line {node.lineno}: {node.attr}")
    print(f"[AST] PASS (0 float literals, 0 forbidden imports/names/attrs, {time.perf_counter() - t0:.2f}s)")


# ----------------------------------------------------------------------------
# Exact combinatorics & DFT helpers (no float64)
# ----------------------------------------------------------------------------
def partitions_list(n, maxpart=None):
    if maxpart is None or maxpart > n:
        maxpart = n
    if n == 0:
        return [[]]
    out = []
    for first in range(min(maxpart, n), 0, -1):
        for rest in partitions_list(n - first, first):
            out.append([first] + rest)
    return out


def S2_partition(K, h):
    total = Fraction(0)
    for part in partitions_list(h):
        if all(x == 1 for x in part):
            continue
        ell = len(part)
        if ell > K:
            continue
        mult = {}
        for x in part:
            mult[x] = mult.get(x, 0) + 1
        num = comb(K, ell) * factorial(ell)
        den = 1
        for j, m in mult.items():
            den *= factorial(m) * (factorial(j) ** (2 * m))
        total += Fraction(num, den)
    return total


def collision_data(A, N, h):
    K = len(A)
    Q = [Fraction(0)] * N
    Rdist = [0] * N
    Rmult = [0] * N
    for idxs in itertools.combinations_with_replacement(range(K), h):
        s = sum(A[i] for i in idxs) % N
        Rmult[s] += 1
        counts = {}
        for i in idxs:
            counts[i] = counts.get(i, 0) + 1
        den = 1
        for m in counts.values():
            den *= factorial(m)
        Q[s] += Fraction(1, den)
        if len(counts) == h:
            Rdist[s] += 1
    D = [Q[n] - Rdist[n] for n in range(N)]
    return Q, Rdist, Rmult, D


def roots_of_unity_iv(N):
    two_pi = 2 * iv.pi
    return [(iv.cos(two_pi * t / N), -iv.sin(two_pi * t / N)) for t in range(N)]


def dft_real_iv(vec_frac, W):
    N = len(vec_frac)
    vec_iv = [iv_frac(x) for x in vec_frac]
    invN = iv.mpf(1) / iv.mpf(N)
    out = [None] * N
    for xi in range(N // 2 + 1):
        sr = iv.mpf(0)
        si = iv.mpf(0)
        for n in range(N):
            val = vec_iv[n]
            if val.a == 0 and val.b == 0:
                continue
            wr, wi = W[(xi * n) % N]
            sr += val * wr
            si += val * wi
        v_xi = (sr * invN, si * invN)
        out[xi] = v_xi
        if xi != 0 and N - xi != xi:
            out[N - xi] = (v_xi[0], -v_xi[1])
    return out


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_abs2(a):
    return a[0] ** 2 + a[1] ** 2


def assert_close_iv(val, target_frac, tol_str="1e-40"):
    tol = iv.mpf(tol_str)
    diff = val - iv_frac(target_frac)
    assert diff.a > -tol and diff.b < tol, (val, target_frac)


# ----------------------------------------------------------------------------
# [NP1] Sharp D <= (4-R_dist)/2 ceiling & pure-f_A quadratic fixed-point floor
# ----------------------------------------------------------------------------
def check_NP1():
    t0 = time.perf_counter()
    # Concrete R_{h,A} <= 4 sets (including the N=279, K=14, h=3 set from paper12).
    A279 = [10, 46, 57, 71, 75, 91, 114, 127, 135, 178, 227, 237, 240, 249]
    test_sets = [
        (13, [0, 1, 3, 9], 2),
        (17, [0, 1, 4, 10], 3),
        (279, A279, 3),
    ]
    for N, A, h in test_sets:
        Q, Rdist, Rmult, D = collision_data(A, N, h)
        assert max(Rmult) <= 4
        for n in range(N):
            assert Fraction(0) <= D[n] <= Fraction(4 - Rdist[n], 2)
            # Forbidden open interval (7/2, 4) for all R_mult <= 4
            assert not (Fraction(7, 2) < Q[n] < Fraction(4))
            if Rdist[n] in (1, 4):
                assert not (Fraction(5, 2) < Q[n] < Fraction(4))

    # Synthetic Z/15Z exact verification in 60-dps interval arithmetic:
    # pure-w quadratic fixed-point residual equals Var_n(D(3 - D)) identically.
    N = 15
    Y_int = [2, 2, 2, 2, 2] + [-1] * 10
    W = roots_of_unity_iv(N)
    supp_minus = [n for n in range(N) if Y_int[n] == -1]

    def verify_qfp(D_list):
        Delta = sum(D_list)
        delta = Delta / N
        Q = [Fraction(Y_int[n]) + 2 + D_list[n] for n in range(N)]
        for n in range(N):
            assert (Q[n] - 1) * (Q[n] - 4) == -D_list[n] * (3 - D_list[n])
            assert Fraction(-9, 4) <= (Q[n] - 1) * (Q[n] - 4) <= Fraction(0)
        w = dft_real_iv(Q, W)
        # Compute sum_{zeta != 0} |sum_{xi1+xi2=zeta, xi1,xi2!=0} w(xi1)w(xi2) - (1-2delta)w(zeta)|^2
        qfp_iv = iv.mpf(0)
        coef = iv.mpf(1) - 2 * iv_frac(delta)
        for zeta in range(1, N):
            cr = iv.mpf(0)
            ci = iv.mpf(0)
            for xi1 in range(1, N):
                xi2 = (zeta - xi1) % N
                if xi2 == 0:
                    continue
                pr, pi = c_mul(w[xi1], w[xi2])
                cr += pr
                ci += pi
            rr = cr - coef * w[zeta][0]
            ri = ci - coef * w[zeta][1]
            qfp_iv += rr ** 2 + ri ** 2
        g = [d * (3 - d) for d in D_list]
        mean_g = sum(g) / N
        var_g = sum((x - mean_g) ** 2 for x in g) / N
        assert_close_iv(qfp_iv, var_g)
        return var_g

    # Smooth barrier D_* = (3/2) delta on {Y=-1}, Delta = 2 => delta = 2/15, D_* = 1/5 <= 3/2
    Delta = Fraction(2)
    delta = Delta / N
    D_smooth = [Fraction(0) if Y_int[n] == 2 else Fraction(3, 2) * delta for n in range(N)]
    var_smooth = verify_qfp(D_smooth)
    assert var_smooth == Fraction(9, 2) * (delta ** 2) * ((1 - delta / 2) ** 2)

    # Atomic-like D with 4 half-unit atoms on {Y=-1} (total mass Delta = 2)
    D_atom = [Fraction(0)] * N
    for idx in range(4):
        D_atom[supp_minus[idx]] = Fraction(1, 2)
    var_atom = verify_qfp(D_atom)
    assert var_atom > var_smooth

    # Admissible parameter rows (C(K,h) = 2N, 3 | N, K > 10 h(h-1)):
    # atomic lower bound (9/4)S/N - (3 delta - S/N)^2 > smooth barrier (9/2) delta^2 (1 - delta/2)^2
    rows = [(2, 28), (3, 72), (4, 136), (5, 225)]
    for h, K in rows:
        C = comb(K, h)
        assert C % 2 == 0
        N_r = C // 2
        assert N_r % 3 == 0
        S = S2_partition(K, h)
        Delta_r = Fraction(K ** h, factorial(h)) - 2 * N_r
        delta_r = Delta_r / N_r
        # Exact atomic lower bound via strict monotonicity of phi(B) = (9/4)B - (3 delta - B)^2 on [0, (3/2)delta]
        qfp_lo = Fraction(9, 4) * S / N_r - ((3 * delta_r - S / N_r) ** 2)
        qfp_hi = Fraction(27, 4) * delta_r - Fraction(9, 4) * (delta_r ** 2)
        qfp_smooth = Fraction(9, 2) * (delta_r ** 2) * ((1 - delta_r / 2) ** 2)
        assert qfp_lo > 0 and qfp_lo > qfp_smooth and qfp_lo < qfp_hi
        # Tightened phase-defect upper bound b <= (3/2) delta - delta^2
        L_r = S / N_r - delta_r ** 2
        b_hi_new = Fraction(3, 2) * delta_r - delta_r ** 2
        b_hi_old = 3 * delta_r - delta_r ** 2
        assert L_r <= b_hi_new < b_hi_old
        cos2_lo_new = (1 - delta_r / 2) ** 2 / (1 - delta_r + b_hi_new / 2)
        cos2_lo_old = (1 - delta_r / 2) ** 2 / (1 - delta_r + b_hi_old / 2)
        assert cos2_lo_old < cos2_lo_new < Fraction(1)
        ratio_iv = iv_frac(qfp_lo / qfp_smooth)
        print(
            f"  row h={h} K={K:3d} N={N_r:10d}: Q_fp_lo in {fmt_iv(iv_frac(qfp_lo), 8)}, "
            f"smooth in {fmt_iv(iv_frac(qfp_smooth), 8)}, ratio >= {mp.nstr(mp.make_mpf(ratio_iv._mpi_[0]), 6)}x"
        )
    print(f"[NP1] PASS (sharp D<=(4-R_dist)/2, forbidden (5/2,4)/(7/2,4), Q_fp floor > smooth; {time.perf_counter() - t0:.2f}s)")


# ----------------------------------------------------------------------------
# [NP2] Newton-partition nullspace T_4 u_lambda = 0 / (-1)-eigenspace & Z/279Z
# ----------------------------------------------------------------------------
def power_sum_conv(A, part, N):
    """Exact physical-space p_lambda = 1_{lam_1 A} * ... * 1_{lam_l A} on Z/NZ."""
    res = [0] * N
    res[0] = 1
    for m in part:
        nxt = [0] * N
        for a in A:
            sh = (m * a) % N
            for x, val in enumerate(res):
                if val:
                    nxt[(x + sh) % N] += val
        res = nxt
    return res


def partition_conj_size(h, part):
    """Number of permutations in S_h of cycle type `part`: h! / (prod j^{m_j} m_j!)."""
    mult = {}
    for x in part:
        mult[x] = mult.get(x, 0) + 1
    den = 1
    for j, m in mult.items():
        den *= (j ** m) * factorial(m)
    return factorial(h) // den


def check_NP2():
    t0 = time.perf_counter()
    # 1. Exact Newton identity h! * R_{h,A}^{dist} == sum_{lam |- h} (-1)^{h - ell(lam)} c_lam p_lam
    for N, A, h in [
        (13, [0, 1, 3, 9], 2),
        (17, [0, 1, 4, 10, 12], 3),
        (19, [0, 1, 3, 7, 11, 16], 4),
        (17, [0, 1, 2, 5, 8, 12, 15], 5),
    ]:
        _, Rdist, Rmult, _ = collision_data(A, N, h)
        parts = partitions_list(h)
        acc = [0] * N
        for part in parts:
            c_lam = partition_conj_size(h, part)
            sign = 1 if (h - len(part)) % 2 == 0 else -1
            plam = power_sum_conv(A, part, N)
            assert sum(plam) == len(A) ** len(part)
            for n in range(N):
                acc[n] += sign * c_lam * plam[n]
            # Unconditional T_4 u_lambda == 0 whenever R_mult <= 4 and part != (1^h)
            if max(Rmult) <= 4 and not all(x == 1 for x in part):
                for n in range(N):
                    if Rdist[n] == 4:
                        assert plam[n] == 0
        assert acc == [factorial(h) * r for r in Rdist]

    # 2. Exact Z/279Z (K=14, h=3) witness refutation against prop:tv_dza_algebra_barrier
    N, K, h = 279, 14, 3
    A279 = [10, 46, 57, 71, 75, 91, 114, 127, 135, 178, 227, 237, 240, 249]
    pos_two = [
        5, 12, 15, 19, 21, 23, 26, 28, 31, 32, 34, 35, 36, 44, 48, 53, 57, 60,
        64, 68, 70, 71, 77, 79, 83, 86, 92, 93, 96, 97, 102, 104, 112, 113,
        114, 115, 122, 124, 126, 128, 132, 135, 136, 138, 140, 141, 144, 145,
        148, 149, 153, 155, 157, 158, 161, 166, 175, 177, 178, 181, 183, 184,
        185, 188, 191, 196, 197, 199, 200, 201, 202, 206, 209, 213, 225, 234,
        236, 237, 240, 245, 246, 248, 249, 251, 253, 255, 258, 259, 261, 262,
        266, 270, 271,
    ]
    Y_wit = [2 if n in set(pos_two) else -1 for n in range(N)]
    Q, Rdist, Rmult, D = collision_data(A279, N, h)
    assert max(Rmult) <= 4
    p21 = power_sum_conv(A279, [2, 1], N)
    p3 = power_sum_conv(A279, [3], N)
    # Exact Newton D = (1/2) p21 - (1/3) p3
    assert all(D[n] == Fraction(p21[n], 2) - Fraction(p3[n], 3) for n in range(N))
    # Unconditional S_4 annihilation on A279
    assert all(p21[n] == 0 and p3[n] == 0 for n in range(N) if Rdist[n] == 4)
    # Exact rational failure of Y_wit on both partitions (2,1) and (3)
    lin_21 = Fraction(sum(Y_wit[n] * p21[n] for n in range(N)), sum(p21))
    ray_21 = Fraction(sum(Y_wit[n] * (p21[n] ** 2) for n in range(N)), sum(x ** 2 for x in p21))
    def_21 = Fraction(sum(((Y_wit[n] + 1) ** 2) * (p21[n] ** 2) for n in range(N)), sum(x ** 2 for x in p21))
    lin_3 = Fraction(sum(Y_wit[n] * p3[n] for n in range(N)), sum(p3))
    ray_3 = Fraction(sum(Y_wit[n] * (p3[n] ** 2) for n in range(N)), sum(x ** 2 for x in p3))
    def_3 = Fraction(sum(((Y_wit[n] + 1) ** 2) * (p3[n] ** 2) for n in range(N)), sum(x ** 2 for x in p3))
    assert lin_21 == Fraction(-1, 4)
    assert ray_21 == Fraction(-13, 34)
    assert def_21 == Fraction(63, 34)
    assert lin_3 == Fraction(1, 2)
    assert ray_3 == Fraction(1, 2)
    assert def_3 == Fraction(9, 2)
    print(
        f"[NP2] PASS (Newton identity h=2..5, T_4 u_lam=0; Z/279Z Y_wit refuted: "
        f"lam=(2,1) lin={lin_21} def={def_21}, lam=(3) lin={lin_3} def={def_3}; {time.perf_counter() - t0:.2f}s)"
    )


# ----------------------------------------------------------------------------
# [NP3] Atomic (-1)-eigenspace hierarchy, PSD frame bound, Chebyshev & dim barrier
# ----------------------------------------------------------------------------
def r_dist_mod(A, k, N):
    out = [0] * N
    if k == 0:
        out[0] = 1
        return out
    for c in itertools.combinations(A, k):
        out[sum(c) % N] += 1
    return out


def check_NP3():
    t0 = time.perf_counter()
    # 1. Exact atomic family D_{a,S} overlap bound & Gram matrix operator bound on concrete R_{h,A} <= 4 sets.
    # Use sets with 1 <= R_mult <= 4 (or general R_mult <= 4 giving bound 4*C(h-2,r-1), and <= 3*C(h-2,r-1) when R_dist >= 1).
    A279 = [10, 46, 57, 71, 75, 91, 114, 127, 135, 178, 227, 237, 240, 249]
    cases = [
        (19, [0, 1, 2, 4, 7, 12], 3, 1),   # genuinely covered: 1 <= R_dist <= R_mult <= 4
        (37, [0, 1, 2, 4, 9], 4, 1),       # h = 4, r = 1, max R_mult <= 4
        (37, [0, 1, 2, 4, 9], 4, 2),       # h = 4, r = 2, max R_mult <= 4
        (279, A279, 3, 1),                 # benchmark N = 279, K = 14, h = 3
    ]
    for N, A, h, r in cases:
        K = len(A)
        _, Rdist, Rmult, D = collision_data(A, N, h)
        assert max(Rmult) <= 4
        # Build all D_{a, S} for a in A, S in C(A\{a}, r-1)
        D_vecs = []
        for a in A:
            rem_a = [x for x in A if x != a]
            for S in itertools.combinations(rem_a, r - 1):
                Sset = set(S)
                rem_aS = [x for x in rem_a if x not in Sset]
                R_k = r_dist_mod(rem_aS, h - 1 - r, N)
                shift = (2 * a + sum(S)) % N
                vec = [0] * N
                for u, val in enumerate(R_k):
                    if val:
                        vec[(u + shift) % N] = val
                # Exact S_4 annihilation
                assert all(vec[n] == 0 for n in range(N) if Rdist[n] == 4)
                D_vecs.append(vec)
        assert len(D_vecs) == K * comb(K - 1, r - 1)
        # Check exact overlap multiplicity at every n
        mult_cap = (3 if min(Rdist) >= 1 else 4) * comb(h - 2, r - 1)
        for n in range(N):
            tot_n = sum(v[n] for v in D_vecs)
            cap_n = (4 - Rdist[n]) * comb(h - 2, r - 1)
            assert tot_n <= cap_n <= mult_cap
        # Check exact PSD inequality: M := cap*I - G_norm >= 0 via exact rational Cholesky / leading minors
        # on the smaller cases (N <= 19), and exact quadratic form on all cases!
        if len(D_vecs) <= 30:
            m = len(D_vecs)
            norms2 = [sum(x * x for x in v) for v in D_vecs]
            assert all(x > 0 for x in norms2)
            # Exact rational matrix M_tilde = cap * diag(norms2) - G_raw  (congruent to cap*I - G_norm!)
            # Since D_u(n) >= 0 integer, D_u(n) <= D_u(n)^2 => sum_n D_u(n) <= norms2[u]
            G_raw = [[sum(D_vecs[i][n] * D_vecs[j][n] for n in range(N)) for j in range(m)] for i in range(m)]
            M_mat = sp.Matrix(
                m,
                m,
                lambda i, j: sp.Integer(mult_cap * norms2[i] - G_raw[i][i]) if i == j else sp.Integer(-G_raw[i][j]),
            )
            # Verify PSD by exact LDL^T / Sylvester (or exact Cholesky over QQ)
            # Using exact SymPy matrix eigenvalues / pivot check via exact Gaussian elimination with zero pivots allowed:
            pivots = []
            A_qq = [[Fraction(int(M_mat[i, j])) for j in range(m)] for i in range(m)]
            for i in range(m):
                piv = A_qq[i][i]
                assert piv >= 0
                pivots.append(piv)
                if piv == 0:
                    assert all(A_qq[i][j] == 0 for j in range(i, m))
                    continue
                for r_idx in range(i + 1, m):
                    fac = A_qq[r_idx][i] / piv
                    if fac != 0:
                        for c_idx in range(i, m):
                            A_qq[r_idx][c_idx] -= fac * A_qq[i][c_idx]
            assert all(p >= 0 for p in pivots)
        # Verify exact collision-support dimension ceiling
        supp_D = sum(1 for d in D if d > 0)
        assert supp_D <= comb(K + h - 1, h) - comb(K, h)

    # 2. Exact symbolic Chebyshev shell variance identity:
    #    ((k+2)! - 2(k+1)(k+1)! + (k+1)^2 k!) / k! == k + 1
    for k in range(1, 35):
        num = factorial(k + 2) - 2 * (k + 1) * factorial(k + 1) + ((k + 1) ** 2) * factorial(k)
        assert num == (k + 1) * factorial(k)

    # 3. Certified interval bound for C = 10, h >= 4: eta_0 = 4 / (100 ln h) => 1 - 3*sqrt(eta_0) - eta_0 > 0.45 > 1/3
    eta_h4 = iv.mpf(4) / (iv.mpf(100) * iv.log(iv.mpf(4)))
    margin_h4 = iv.mpf(1) - 3 * iv.sqrt(eta_h4) - eta_h4
    assert margin_h4.a > iv.mpf(1) / iv.mpf(3)
    assert margin_h4.a > iv.mpf("0.461")
    print(
        f"[NP3] PASS (atomic D_{{a,S}} frame PSD certified over QQ, Chebyshev k+1 identity k=1..34, "
        f"shell margin(C=10,h>=4) >= {mp.nstr(mp.make_mpf(margin_h4._mpi_[0]), 8)} > 1/3; {time.perf_counter() - t0:.2f}s)"
    )


# ----------------------------------------------------------------------------
# [NP4] All-order r-step telescoping mod-3 conservation law & distinct h=3 (p=67)
# ----------------------------------------------------------------------------
def D2_shift_count(A, m_order, N):
    r"""D_2^{(m)}(n) = sum_{a in A} R_{m-2, A\{a\}}^{dist}(n - 2a)."""
    out = [0] * N
    k = m_order - 2
    for a in A:
        rem = [x for x in A if x != a]
        R_rem = r_dist_mod(rem, k, N)
        sh = (2 * a) % N
        for u, val in enumerate(R_rem):
            if val:
                out[(u + sh) % N] += val
    return out


def conv_indA(A, vec, N):
    out = [0] * N
    for a in A:
        for u, val in enumerate(vec):
            if val:
                out[(u + a) % N] += val
    return out


def conv_indA_pow(A, r, vec, N):
    cur = list(vec)
    for _ in range(r):
        cur = conv_indA(A, cur, N)
    return cur


def falling(n, k):
    res = 1
    for i in range(k):
        res *= (n - i)
    return res


def check_NP4():
    t0 = time.perf_counter()
    # 1. Exact r-step telescoping identity for h = 2, 3, 4, 5 and r = 1, 2, 3
    for N, A, h in [
        (13, [0, 1, 3, 4, 7, 9], 2),
        (17, [0, 1, 2, 5, 8, 11, 14], 3),
        (19, [0, 1, 3, 4, 7, 10, 12, 16], 4),
        (17, [0, 1, 2, 4, 6, 9, 11, 13, 15], 5),
    ]:
        Rh = r_dist_mod(A, h, N)
        for r in (1, 2, 3):
            if h + r > len(A):
                continue
            Rhr = r_dist_mod(A, h + r, N)
            lhs = [falling(h + r, r) * x for x in Rhr]
            for j in range(1, r + 1):
                D2_j = D2_shift_count(A, h + j, N)
                term = conv_indA_pow(A, r - j, D2_j, N)
                fac = falling(h + j - 1, j - 1)
                for n in range(N):
                    lhs[n] += fac * term[n]
            rhs = conv_indA_pow(A, r, Rh, N)
            assert lhs == rhs, (N, h, r)

    # 2. Certified TV & KL separation enclosures for h == 2 (mod 3): h = 5, 8, 11
    for h in (5, 8, 11):
        e3h = iv.exp(iv.mpf(-3 * h))
        tv_lo = (iv.mpf(2) / iv.mpf(3)) * (iv.mpf(1) - e3h)
        kl_lo = -iv.log((iv.mpf(1) + 2 * e3h) / iv.mpf(3))
        assert tv_lo.a > iv.mpf("0.666666")
        assert kl_lo.a > iv.mpf("1.098611")
        if h == 5:
            assert e3h.b < iv.mpf("3.06e-7")

    # 3. Distinct h = 3 complement calculus and exhaustive small-prime check (p = 5, 7, 11, 13)
    expected_counts = {5: 0, 7: 0, 11: 0, 13: 1}
    for p, exp_cnt in expected_counts.items():
        # Verify complement formula on sample subsets B of sizes 0..3
        G = list(range(p))
        for B in [[], [0], [0, 1], [0, 1, 4]]:
            A = [x for x in G if x not in set(B)]
            b = len(B)
            R3A = r_dist_mod(A, 3, p)
            _, _, R3B_mult, _ = collision_data(B, p, 3) if b > 0 else (None, None, [0] * p, None)
            lam_p = (p - 1) * (p - 2) // 6 - b * (p - 1) // 2 + comb(b + 1, 2)
            assert all(R3A[n] == lam_p - R3B_mult[n] for n in range(p))
        # Exhaustive check of R_{3,A}^{dist} == 1 (mod 3)
        cnt = 0
        for mask in range(1, 1 << p):
            A = [i for i in range(p) if (mask >> i) & 1]
            if len(A) < 3:
                continue
            R3 = r_dist_mod(A, 3, p)
            if all(r % 3 == 1 for r in R3):
                cnt += 1
                assert len(A) == p  # only full set at p = 13
        assert cnt == exp_cnt

    # 4. Exact distinct h = 3 cubic-subgroup witness at p = 67: A = (F_67^*)^3, |A| = 22
    p67 = 67
    g67 = 2  # primitive root mod 67
    assert len({pow(g67, k, p67) for k in range(p67 - 1)}) == p67 - 1
    A67 = sorted({pow(g67, 3 * k, p67) for k in range((p67 - 1) // 3)})
    assert len(A67) == 22
    R3_67 = r_dist_mod(A67, 3, p67)
    assert all(r % 3 == 1 for r in R3_67)
    assert set(R3_67) == {22, 25}
    # Verify the r = 3 mod-3 telescoping conservation law directly on A67!
    # 2 D_2^{(6)} + 1_A * D_2^{(5)} + 1_A^{*2} * D_2^{(4)} == K^3 (mod 3)
    D2_4 = D2_shift_count(A67, 4, p67)
    D2_5 = D2_shift_count(A67, 5, p67)
    D2_6 = D2_shift_count(A67, 6, p67)
    t1 = conv_indA(A67, D2_5, p67)
    t2 = conv_indA_pow(A67, 2, D2_4, p67)
    K3_mod3 = (22 ** 3) % 3
    assert all((2 * D2_6[n] + t1[n] + t2[n]) % 3 == K3_mod3 for n in range(p67))
    print(
        f"[NP4] PASS (r-step telescoping h=2..5, TV/KL enclosures h=5,8,11, "
        f"distinct h=3 exhaustive p<=13 + p=67 cubic witness; {time.perf_counter() - t0:.2f}s)"
    )


# ----------------------------------------------------------------------------
# [NP5] 4-line F_3-Parseval rigidity (arbitrary index / g_p) + p = 337, 769
# ----------------------------------------------------------------------------
def primes_upto(n):
    s = [True] * (n + 1)
    s[0] = s[1] = False
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            for j in range(i * i, n + 1, i):
                s[j] = False
    return [i for i in range(2, n + 1) if s[i]]


def subgroup_H(p):
    H = {1}
    st = [1]
    while st:
        x = st.pop()
        for g in (2, 3):
            y = (x * g) % p
            if y not in H:
                H.add(y)
                st.append(y)
    return H


def mult_order(a, m):
    k = 1
    cur = a % m
    while cur != 1:
        cur = (cur * a) % m
        k += 1
    return k


def gcd_witness(p, H):
    m = len(H)
    gen = next(x for x in sorted(H) if mult_order(x, p) == m)
    logs = {}
    cur = 1
    for k in range(m):
        logs[cur] = k
        cur = (cur * gen) % p
    l2, l3 = logs[2 % p], logs[3 % p]
    d = math.gcd(l2, m)
    m1 = m // d
    inv = pow((l2 // d) % m1, -1, m1) if m1 > 1 else 0
    gg = 0
    for b in range(m):
        rhs = (-b * l3) % m
        if rhs % d:
            continue
        a0 = 0 if m1 == 1 else ((rhs // d) * inv) % m1
        for t in range(d):
            a = a0 + t * m1
            if a == 0 and b == 0:
                continue
            h = (1 << a) * (3 ** b)
            assert (h - 1) % p == 0
            q = (h - 1) // p
            if q > 0:
                gg = math.gcd(gg, q)
                if gg == 1:
                    return 1
    return gg


def parseval_excludes(p, H, gv):
    """Return True iff the 4-line F_3-Parseval theorem excludes p == 1 (mod 3)."""
    m = len(H)
    if m % 2 != 0 or math.gcd(p, gv) != 1:
        return False
    if gv == 1:
        return m % 3 == 0
    # Compute phi(h_0) mod gv where h_0 = 2^a 3^b == -1 (mod p)
    gen = next(x for x in sorted(H) if mult_order(x, p) == m)
    logs = {}
    cur = 1
    for k in range(m):
        logs[cur] = k
        cur = (cur * gen) % p
    l2, l3, lm1 = logs[2 % p], logs[3 % p], logs[p - 1]
    a0 = b0 = None
    for b in range(m):
        for a in range(m):
            if (a * l2 + b * l3) % m == lm1:
                a0, b0 = a, b
                break
        if a0 is not None:
            break
    assert (pow(2, a0, p) * pow(3, b0, p)) % p == p - 1
    h0_mod = (pow(2, a0, gv) * pow(3, b0, gv)) % gv
    for r in range(1, gv + 1):
        if gv % r != 0:
            continue
        rp = r // math.gcd(r, (h0_mod + 1) % r)
        if rp == 1:
            dr = 1
        else:
            orb = {1}
            st = [1]
            while st:
                x = st.pop()
                for g0 in (2, 3):
                    y = (x * g0) % rp
                    if y not in orb:
                        orb.add(y)
                        st.append(y)
            dr = len(orb)
        assert m % dr == 0
        if (m // dr) % 3 != 0:
            return False
    return True


# Deterministic F_3[x] polynomial arithmetic for certifying p = 337 and p = 769
def f3_mod(a, m):
    a = list(a)
    while len(a) >= len(m):
        c = a[-1] % 3
        if c:
            sh = len(a) - len(m)
            for i in range(len(m)):
                a[sh + i] = (a[sh + i] - c * m[i]) % 3
        a.pop()
    while a and a[-1] == 0:
        a.pop()
    return a


def f3_mul(a, b, m):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                r[i + j] = (r[i + j] + ai * bj) % 3
    return f3_mod(r, m)


def f3_pow(a, e, m):
    res = [1]
    base = f3_mod(a, m)
    while e > 0:
        if e & 1:
            res = f3_mul(res, base, m)
        base = f3_mul(base, base, m)
        e >>= 1
    return res


def f3_gcd(a, b):
    a, b = list(a), list(b)
    while a and a[-1] == 0:
        a.pop()
    while b and b[-1] == 0:
        b.pop()
    while b:
        inv = pow(b[-1], -1, 3)
        bm = [(x * inv) % 3 for x in b]
        a, b = bm, f3_mod(a, bm)
    if a:
        inv = pow(a[-1], -1, 3)
        a = [(x * inv) % 3 for x in a]
    return a


def f3_is_irreducible(f):
    """Exact deterministic Rabin irreducibility test in F_3[x]."""
    n = len(f) - 1
    assert n >= 1 and f[-1] == 1
    # Check x^{3^n} == x (mod f)
    xp = [0, 1]
    for _ in range(n):
        xp = f3_pow(xp, 3, f)
    if xp != [0, 1]:
        return False
    # Check gcd(x^{3^{n/q}} - x, f) == 1 for every prime divisor q | n
    rem = n
    prime_divs = []
    d = 2
    while d * d <= rem:
        if rem % d == 0:
            prime_divs.append(d)
            while rem % d == 0:
                rem //= d
        d += 1
    if rem > 1:
        prime_divs.append(rem)
    for q in prime_divs:
        xq = [0, 1]
        for _ in range(n // q):
            xq = f3_pow(xq, 3, f)
        diff = list(xq)
        while len(diff) < 2:
            diff.append(0)
        diff[1] = (diff[1] - 1) % 3
        if f3_gcd(diff, f) != [1]:
            return False
    return True


F0_337 = [
    1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 0, 2, 2, 0, 1, 0, 2, 1, 0, 0, 0, 0, 2, 0,
    0, 1, 0, 1, 2, 2, 2, 2, 0, 1, 2, 1, 2, 1, 0, 0, 1, 2, 0, 1, 1, 1, 2, 1,
    0, 0, 0, 0, 1, 2, 2, 0, 2, 0, 2, 2, 2, 0, 0, 2, 1, 2, 0, 2, 1, 1, 0, 1,
    1, 0, 2, 0, 2, 0, 1, 0, 1, 1, 2, 1, 1, 1, 2, 1, 1, 0, 1, 0, 2, 0, 2, 0,
    1, 1, 0, 1, 1, 2, 0, 2, 1, 2, 0, 0, 2, 2, 2, 0, 2, 0, 2, 2, 1, 0, 0, 0,
    0, 1, 2, 1, 1, 1, 0, 2, 1, 0, 0, 1, 2, 1, 2, 1, 0, 2, 2, 2, 2, 1, 0, 1,
    0, 0, 2, 0, 0, 0, 0, 1, 2, 0, 1, 0, 2, 2, 0, 2, 2, 1, 1, 0, 2, 2, 1, 1, 1,
]
OMEGA_337 = [
    1, 0, 0, 2, 0, 2, 1, 2, 0, 2, 1, 2, 1, 2, 2, 1, 2, 0, 2, 1, 2, 2, 1, 2,
    0, 0, 1, 2, 0, 0, 0, 1, 2, 0, 2, 0, 1, 0, 2, 1, 1, 1, 2, 0, 1, 2, 1, 1,
    2, 2, 2, 2, 2, 0, 1, 2, 1, 0, 1, 2, 1, 1, 2, 2, 0, 2, 2, 2, 2, 1, 1, 2,
    1, 0, 2, 2, 2, 1, 1, 0, 2, 2, 1, 2, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 1, 1,
    1, 0, 2, 2, 2, 1, 1, 1, 1, 2, 2, 0, 1, 1, 2, 2, 2, 2, 1, 2, 2, 1, 2, 0,
    1, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 0, 1, 1, 1, 1, 0, 0, 1, 1, 0,
    0, 1, 0, 1, 0, 2, 1, 1, 2, 2, 1, 0, 2, 2, 1, 1, 0, 1, 2, 0, 0, 2,
]

F0_769 = [
    1, 2, 1, 0, 0, 1, 1, 1, 2, 0, 0, 2, 0, 0, 0, 1, 2, 0, 1, 0, 0, 0, 1, 0,
    0, 0, 1, 0, 0, 0, 1, 0, 2, 1, 0, 0, 0, 2, 0, 0, 2, 1, 1, 1, 0, 0, 1, 2, 1,
]
OMEGA_769 = [
    0, 1, 0, 2, 2, 2, 1, 0, 1, 0, 2, 2, 2, 2, 2, 0, 1, 0, 1, 2, 1, 0, 2, 0,
    0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 1, 2, 1, 2, 1, 2, 0, 2, 0, 1, 1, 2, 2, 2,
]


def certify_idx2_gp_prime(p, q, f0, omega):
    """Deterministically certify zero solutions for index-2 prime p with prime g_p = q."""
    e = mult_order(3, p)
    assert len(f0) - 1 == e
    # Certify f0 | Phi_p(x) = 1 + x + ... + x^{p-1} and f0 irreducible over F_3
    assert f3_mod([1] * p, f0) == []
    assert f3_is_irreducible(f0)
    # Certify omega != 0, 1 and omega^q == 1 (mod f0) (hence exact order q since q is prime)
    assert omega != [] and omega != [1]
    assert f3_pow(omega, q, f0) == [1]

    # Build homomorphism phi: H -> (Z/qZ)^*
    phi = {1: 1}
    st = [1]
    while st:
        x = st.pop()
        for b in (2, 3):
            nx = (x * b) % p
            nv = (phi[x] * b) % q
            if nx not in phi:
                phi[nx] = nv
                st.append(nx)
            else:
                assert phi[nx] == nv
    assert len(phi) == (p - 1) // 2 and len(set(phi.values())) == q - 1

    # Primitive root g mod p
    g = next(cand for cand in range(2, p) if mult_order(cand, p) == p - 1)
    K0 = {x for x, v in phi.items() if v == 1}
    d = (p - 1) // len(K0)
    w_pow = [[1]]
    for _ in range(q - 1):
        w_pow.append(f3_mul(w_pow[-1], omega, f0))
    z_pow = [[1]]
    for _ in range(p - 1):
        z_pow.append(f3_mod([0] + z_pow[-1], f0))
    reps = [0] + [pow(g, i, p) for i in range(d)]
    F_vals = []
    for x in reps:
        acc = [0] * e
        for t, pt in phi.items():
            term = f3_mul(w_pow[pt], z_pow[(t * x) % p], f0)
            for i, c in enumerate(term):
                acc[i] = (acc[i] + c) % 3
        while acc and acc[-1] == 0:
            acc.pop()
        assert len(acc) <= 1
        F_vals.append(acc[0] if acc else 0)
    coset_of = [0] * p
    for i in range(d):
        rep = pow(g, i, p)
        for v in K0:
            coset_of[(rep * v) % p] = i + 1
    F_full = [F_vals[coset_of[x]] for x in range(p)]
    QR = set(pow(x, 2, p) for x in range(1, p))

    # Map im(phi) -> representative m in H
    im_reps = {}
    for t, pt in phi.items():
        if pt not in im_reps:
            im_reps[pt] = t

    # Case A: both orbits have order q
    for k2, m2 in im_reps.items():
        gm2 = (g * m2) % p
        for delta in range(p):
            assert any((2 + F_full[(-n) % p] + F_full[(gm2 * (delta - n)) % p]) % 3 == 2 for n in range(p))

    # Case B: exactly one orbit has order q, the other has u=0 or omega=1 (covers both QR and NQR choices)
    for mult_side in (1, g):
        assert 2 in {(2 + F_full[(mult_side * (-n)) % p]) % 3 for n in range(p)}
        for tau in (1, 2):
            for delta in range(p):
                found_two = False
                for n in range(p):
                    v1 = F_full[(mult_side * (-n)) % p]
                    dx = (delta - n) % p
                    v2 = 0 if dx == 0 else (1 + tau * (1 if dx in QR else 2)) % 3
                    if (2 + v1 + v2) % 3 == 2:
                        found_two = True
                        break
                assert found_two


def check_NP5():
    t0 = time.perf_counter()
    ps = [p for p in primes_upto(1000) if p >= 5]
    assert len(ps) == 166
    mod2_list = []
    parseval_list = []
    old_only_list = []
    cubic_ce_list = []
    fourier_idx2_list = []
    open_list = []
    for p in ps:
        if p % 3 == 2:
            mod2_list.append(p)
            continue
        H = subgroup_H(p)
        idx = (p - 1) // len(H)
        if idx % 3 == 0 and p % 9 in (4, 7):
            cubic_ce_list.append(p)
            continue
        gv = gcd_witness(p, H)
        if parseval_excludes(p, H, gv):
            parseval_list.append(p)
        elif idx <= 2 and gv == 1:
            old_only_list.append(p)
        elif p in (337, 769):
            fourier_idx2_list.append(p)
        else:
            open_list.append(p)

    # Confirm Parseval strictly subsumes ALL 59 index <= 2, g_p = 1 primes plus 13 newly excluded primes!
    assert len(mod2_list) == 86
    assert len(parseval_list) == 72
    assert len(old_only_list) == 0
    assert fourier_idx2_list == [337, 769]
    assert cubic_ce_list == [439, 499, 643, 727, 997]
    assert open_list == [601]
    assert 86 + 72 + 2 + 5 + 1 == 166

    # Verify the 13 newly Parseval-excluded primes over cor:p12_atomic_primes_1000
    newly_parseval = [
        p for p in parseval_list
        if ((p - 1) // len(subgroup_H(p)) > 2) or (gcd_witness(p, subgroup_H(p)) > 1)
    ]
    assert newly_parseval == [97, 199, 307, 409, 577, 607, 631, 709, 751, 829, 883, 919, 937]

    # Deterministically certify p = 337 and p = 769 via exact F_3-Fourier inversion
    certify_idx2_gp_prime(337, 7, F0_337, OMEGA_337)
    certify_idx2_gp_prime(769, 13, F0_769, OMEGA_769)

    # Verify 100% of primes in [5, 600] (107 primes) are decided (105 impossible, 2 cubic counterexamples)
    ps600 = [p for p in ps if p <= 600]
    assert len(ps600) == 107
    assert [p for p in open_list if p <= 600] == []
    assert [p for p in cubic_ce_list if p <= 600] == [439, 499]
    print(
        f"[NP5] PASS (5<=p<=1000: 86 mod2 + 72 Parseval + 2 Fourier(337,769) = 160 impossible, "
        f"5 cubic CEs, 1 open (601); 107/107 in [5,600] decided; {time.perf_counter() - t0:.2f}s)"
    )


# ----------------------------------------------------------------------------
# [NP6] Infinite cubic-coset counterexample family (p == 4, 7 mod 9, 2,3 cubes)
# ----------------------------------------------------------------------------
def check_NP6():
    t0 = time.perf_counter()
    # Find all primes 5 <= p <= 2000 with p == 4, 7 (mod 9) and 2, 3 in (F_p^*)^3
    ce_primes_2000 = []
    for p in primes_upto(2000):
        if p < 5 or p % 9 not in (4, 7):
            continue
        m = (p - 1) // 3
        if pow(2, m, p) == 1 and pow(3, m, p) == 1:
            ce_primes_2000.append(p)
    assert len(ce_primes_2000) == 10
    assert [p for p in ce_primes_2000 if p <= 1000] == [439, 499, 643, 727, 997]

    # Directly verify R_{2,A}^{dist}(n) == 1 (mod 3) for ALL n in F_p on all 10 primes <= 2000!
    for p in ce_primes_2000:
        g = next(cand for cand in range(2, p) if mult_order(cand, p) == p - 1)
        C0 = {pow(g, 3 * k, p) for k in range((p - 1) // 3)}
        if p % 9 == 7:
            A = sorted(C0)
            assert len(A) == (p - 1) // 3
        else:
            A = sorted(set(range(1, p)) - C0)
            assert len(A) == 2 * (p - 1) // 3
        # For p <= 1000 compute FULL R_{2,A}^{dist} vector over all n in F_p;
        # for 1000 < p <= 2000 also compute FULL R_{2,A}^{dist} (still < 0.1s each!).
        R = [0] * p
        L = len(A)
        for i in range(L):
            ai = A[i]
            for j in range(i + 1, L):
                R[(ai + A[j]) % p] += 1
        assert all(r % 3 == 1 for r in R)
        assert min(R) >= 22 > 4  # never enters the {1,4} ceiling
        # Also verify the exact cubic-period mod-3 triple uniqueness:
        # m = (p-1)/3; check all 10 unordered triples in F_3^3!
        m_mod3 = ((p - 1) // 3) % 3
        sols = []
        for a in range(3):
            for b in range(a, 3):
                for c in range(b, 3):
                    if (a + b + c) % 3 == 2 and (a * a + b * b + c * c) % 3 == (2 * m_mod3 + 1) % 3:
                        sols.append((a, b, c))
        if p % 9 == 7:
            assert sols == [(0, 1, 1)]
        else:
            assert sols == [(1, 2, 2)]
    print(
        f"[NP6] PASS (all 10 cubic-coset counterexamples <= 2000 certified for ALL n in F_p: "
        f"{ce_primes_2000}; min(R) >= 22 > 4; {time.perf_counter() - t0:.2f}s)"
    )


def main():
    t_all = time.perf_counter()
    check_AST()
    check_NP1()
    check_NP2()
    check_NP3()
    check_NP4()
    check_NP5()
    check_NP6()
    print(f"ALL SUITES [AST], [NP1]--[NP6] PASSED in {time.perf_counter() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
