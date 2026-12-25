"""Zero-float64 exact/interval verifier for paper12 Path 2 consolidation:
  - Theorem (thm:toeplitz_cs_hadamard_3cycles): Circulant Toeplitz operator T_v,
    CS block decomposition, interior spectral symmetry lambda <-> 1 - lambda,
    exact 3-cycle trace identity, spike-eigenvector and B_1 quasi-kernel bounds,
    (T_v, D_{Z_A}) centered 3-cycle duality, exact weight sum E_{3k}(A)/K^{3k},
    and exact Schur/Hadamard PSD matrix inequality 0 <= (N^{h-1}/h!) T_f^{o h} <= T_{R_h} <= 4I.
  - Proposition (prop:tv_dza_algebra_barrier): Structural barrier of the algebra
    <T_v, D_{Z_A}> and radial-weight collapse, certified by an explicit integer
    witness (A, Y_wit) in Z/279Z (K = 14, h = 3, Y_wit in {-1, 2}^279, sum = 0,
    delta = 0, eps = 0, J^2 = I exact) with Corr(|v_wit|^2, Z_A^3) > 0.9765
    and no phase locking (Re<v_wit, v_ord>/... < -0.22).

Suites:
  [AST] Zero-float64 self-audit
  [TC1] Block identities, CS anticommutation, interior spectral pairing lambda <-> 1-lambda,
        and exact 3-cycle trace identity (delta = 0, delta != 0, eps = 0, eps > 0)
  [TC2] Spike-eigenvector bounds ||(M_Omega - I)u_Omega||_2, ||B_Omega^* u_Omega - 2e_0||_2,
        HS bound ||M_{S1}||_HS^2 <= E(S1)^{1/2} ||v||_4^2, and B_1 quasi-kernel bound
  [TC3] Centered 3-cycle duality Tr((D_tilde T_v)^3) (Fourier == Physical) and exact
        weight identity sum_{d1,d2} K_{Z^k}(d1)K_{Z^k}(d2)K_{Z^k}(d1+d2) = E_{3k}(A)/K^{3k}
  [TC4] Exact Schur/Hadamard PSD inequality 0 <= (N^{h-1}/h!) T_f^{o h} <= T_{R_h} <= 4I
        and exact trace Tr(E_rep) = C(K+h-1, h) - K^h/h!
  [TC5] Explicit integer witness (A, Y_wit) at N = 279, K = 14, h = 3: exact bimodal
        invariants and all 7 <T_v, D_{Z_A}> invariants certified in exact Q and 50-dps mpmath.iv
"""

import ast
import math
import pathlib
import time
from fractions import Fraction

from mpmath import iv

iv.dps = 50


def iv_rat(p, q=1):
    return iv.mpf(p) / iv.mpf(q)


def iv_frac(f):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def c_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def c_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def c_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def c_conj(a):
    return (a[0], -a[1])


def c_abs2(a):
    return (a[0] ** 2) + (a[1] ** 2)


def c_pow_int(a, n):
    res = (iv.mpf(1), iv.mpf(0))
    base = a
    e = n
    while e > 0:
        if e & 1:
            res = c_mul(res, base)
        base = c_mul(base, base)
        e >>= 1
    return res


def roots_of_unity_iv(N):
    """Returns table W[t] = (cos(2pi t/N), -sin(2pi t/N)) = e(-t/N) for t = 0..N-1."""
    W = []
    two_pi = 2 * iv.pi
    for t in range(N):
        ang = two_pi * t / N
        W.append((iv.cos(ang), -iv.sin(ang)))
    return W


def dft_real_iv(vec_frac, W):
    """Normalized DFT v(xi) = (1/N) sum_n vec[n] e(-xi n / N) in mpmath.iv."""
    N = len(vec_frac)
    vec_iv = [iv_frac(x) if isinstance(x, Fraction) else iv.mpf(x) for x in vec_frac]
    invN = iv_rat(1, N)
    out = [None] * N
    # Use Hermitian symmetry v(N - xi) = conj(v(xi))
    half = N // 2
    for xi in range(half + 1):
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


def dft_subset_iv(A, N, W):
    """Unnormalized DFT f_A(xi) = sum_{a in A} e(-xi a / N) in mpmath.iv."""
    out = [None] * N
    half = N // 2
    for xi in range(half + 1):
        sr = iv.mpf(0)
        si = iv.mpf(0)
        for a in A:
            wr, wi = W[(xi * a) % N]
            sr += wr
            si += wi
        out[xi] = (sr, si)
        if xi != 0 and N - xi != xi:
            out[N - xi] = (sr, -si)
    return out


def mat_mul_c(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    zero = (iv.mpf(0), iv.mpf(0))
    C = [[zero] * n for _ in range(m)]
    for i in range(m):
        for j in range(n):
            sr = iv.mpf(0)
            si = iv.mpf(0)
            for t in range(k):
                ar, ai = A[i][t]
                br, bi = B[t][j]
                sr += ar * br - ai * bi
                si += ar * bi + ai * br
            C[i][j] = (sr, si)
    return C


def mat_adj_c(A):
    m = len(A)
    n = len(A[0])
    return [[c_conj(A[i][j]) for i in range(m)] for j in range(n)]


def mat_sub_c(A, B):
    return [[c_sub(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_add_c(A, B):
    return [[c_add(A[i][j], B[i][j]) for j in range(len(A[0]))] for i in range(len(A))]


def mat_trace_c(A):
    sr = iv.mpf(0)
    si = iv.mpf(0)
    for i in range(len(A)):
        sr += A[i][i][0]
        si += A[i][i][1]
    return (sr, si)


def mat_hs2_c(A):
    s = iv.mpf(0)
    for row in A:
        for z in row:
            s += c_abs2(z)
    return s


def mat_zero_assert(A, tol_str="1e-35"):
    tol = iv.mpf(tol_str)
    for row in A:
        for z in row:
            assert abs(z[0]).b < tol.a and abs(z[1]).b < tol.a, z


def charpoly_coeffs_c(M):
    """Exact Faddeev-LeVerrier characteristic polynomial det(xI - M) = sum c_k x^k in mpmath.iv."""
    n = len(M)
    zero = (iv.mpf(0), iv.mpf(0))
    one = (iv.mpf(1), iv.mpf(0))
    I_n = [[one if i == j else zero for j in range(n)] for i in range(n)]
    coeffs = [None] * (n + 1)
    coeffs[n] = one
    B = [[zero] * n for _ in range(n)]
    for k in range(1, n + 1):
        if k == 1:
            Mk = M
        else:
            # B_{k-1} already holds M*B_{k-2} + c_{n-k+2}*I; multiply by M
            Mk = mat_mul_c(M, B)
        tr = mat_trace_c(Mk)
        ck = (-tr[0] / k, -tr[1] / k)
        coeffs[n - k] = ck
        # B_k = Mk + ck * I_n
        B = [
            [c_add(Mk[i][j], ck) if i == j else Mk[i][j] for j in range(n)]
            for i in range(n)
        ]
    return coeffs


def check_ast():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"Forbidden name at line {node.lineno}: {node.id}")
    print(f"[AST] PASS (0 float literals, 0 float/numpy/scipy refs, {time.perf_counter() - t0:.2f}s)")


def check_tc1_block_cs_3cycles():
    t0 = time.perf_counter()
    tol = iv.mpf("1e-35")
    # Test 3 distinct regimes at N = 9:
    # (1) delta = 0, eps = 0 (exact {-1, 2}^9, 6 of -1 and 3 of +2)
    # (2) delta != 0, eps = 0 (exact {-1, 2}^9, 5 of -1 and 4 of +2 => delta = 1/3)
    # (3) delta != 0, eps > 0 (R in {1, 2, 3, 4}^9 => Y in {-1, 0, 1, 2}^9)
    N = 9
    W = roots_of_unity_iv(N)
    cases = [
        ("delta=0,eps=0", [-1, 2, -1, -1, 2, -1, -1, 2, -1], [1, 2, 4]),
        ("delta=1/3,eps=0", [2, -1, 2, -1, 2, -1, 2, -1, -1], [0, 2, 5, 7]),
        ("delta=1/9,eps>0", [-1, 0, 1, 2, -1, 0, 2, -1, -1], [1, 3, 4, 8]),
    ]
    for label, Y_int, Omega in cases:
        Om_c = [i for i in range(N) if i not in Omega]
        Y_fr = [Fraction(x) for x in Y_int]
        Delta_fr = [Fraction(2) + y - y * y for y in Y_fr]
        delta_fr = sum(Y_fr) / N
        eps_fr = sum(d * d for d in Delta_fr) / (4 * N)

        v = dft_real_iv(Y_fr, W)
        dh = dft_real_iv(Delta_fr, W)

        Tv = [[v[(i - j) % N] for j in range(N)] for i in range(N)]
        Td = [[dh[(i - j) % N] for j in range(N)] for i in range(N)]
        M_om = [[Tv[i][j] for j in Omega] for i in Omega]
        M_oc = [[Tv[i][j] for j in Om_c] for i in Om_c]
        B_om = [[Tv[i][j] for j in Om_c] for i in Omega]
        B_adj = mat_adj_c(B_om)
        Td_om = [[Td[i][j] for j in Omega] for i in Omega]
        Td_oc = [[Td[i][j] for j in Om_c] for i in Om_c]
        Td_b = [[Td[i][j] for j in Om_c] for i in Omega]

        m1 = len(Omega)
        m2 = len(Om_c)
        zero = (iv.mpf(0), iv.mpf(0))
        one = (iv.mpf(1), iv.mpf(0))
        two = (iv.mpf(2), iv.mpf(0))
        half = (iv_rat(1, 2), iv.mpf(0))

        # 1. Block identities Eq. (1):
        #    B B^* = 2 I + M_om - M_om^2 - P_om T_d P_om
        #    B^* B = 2 I + M_oc - M_oc^2 - P_oc T_d P_oc
        BBs = mat_mul_c(B_om, B_adj)
        M_om2 = mat_mul_c(M_om, M_om)
        rhs1 = [
            [c_sub(c_sub(c_add(two if i == j else zero, M_om[i][j]), M_om2[i][j]), Td_om[i][j]) for j in range(m1)]
            for i in range(m1)
        ]
        mat_zero_assert(mat_sub_c(BBs, rhs1))

        BsB = mat_mul_c(B_adj, B_om)
        M_oc2 = mat_mul_c(M_oc, M_oc)
        rhs2 = [
            [c_sub(c_sub(c_add(two if i == j else zero, M_oc[i][j]), M_oc2[i][j]), Td_oc[i][j]) for j in range(m2)]
            for i in range(m2)
        ]
        mat_zero_assert(mat_sub_c(BsB, rhs2))

        # 2. CS anticommutation Eq. (2):
        #    (M_om - 1/2 I) B + B (M_oc - 1/2 I) = - P_om T_d P_oc
        M_om_s = [[c_sub(M_om[i][j], half if i == j else zero) for j in range(m1)] for i in range(m1)]
        M_oc_s = [[c_sub(M_oc[i][j], half if i == j else zero) for j in range(m2)] for i in range(m2)]
        anti_lhs = mat_add_c(mat_mul_c(M_om_s, B_om), mat_mul_c(B_om, M_oc_s))
        anti_rhs = [[(-Td_b[i][j][0], -Td_b[i][j][1]) for j in range(m2)] for i in range(m1)]
        mat_zero_assert(mat_sub_c(anti_lhs, anti_rhs))

        # 3. Interior spectral pairing lambda <-> 1 - lambda at eps = 0:
        #    Verify via exact characteristic polynomials p1(x) = det(xI - M_om), p2(x) = det(xI - M_oc):
        #    After dividing out boundary factors (x+1) and (x-2), p1(x) and p2(1 - x) agree up to sign!
        #    Equivalently, evaluate p2(1 - lam) at every root or check divisibility of
        #    det(x I - M_om) vs det((1 - x) I - M_oc) * (x+1)^{...} * (x-2)^{...}:
        #    Wait: for m1 <= m2, the exact matrix identity
        #      (x - 2)(x + 1) ... -> simply check directly via the matrix polynomial identity:
        #    det(xI - M_om) * det((1-x)I - M_oc) has only interior roots paired!
        #    Even cleaner: verify that for EVERY x in {0, 1/3, 1/2, 2/3, 4/5}, the ratio
        #    p2(1 - x) / p1(x) equals (1 - x + 1)^{a} (1 - x - 2)^{b} = (2 - x)^a (-1 - x)^b
        #    up to (-1)^{m1 + m2} where a + b = m2 - m1 (since all extra eigenvalues of M_oc are in {-1, 2})!
        if eps_fr == 0:
            c1 = charpoly_coeffs_c(M_om)
            c2 = charpoly_coeffs_c(M_oc)

            def eval_poly_iv(cs, x_iv):
                sr = iv.mpf(0)
                si = iv.mpf(0)
                xp = iv.mpf(1)
                for cr, ci in cs:
                    sr += cr * xp
                    si += ci * xp
                    xp *= x_iv
                return (sr, si)

            # Determine boundary multiplicities (a, b) with a + b = m2 - m1 by checking the ratio
            # p2(1 - x) / p1(x) = (-1)^m2 * (2 - x)^a * (-1 - x)^b?
            # Note: det((1-x)I - M_oc) = (-1)^{m2} det(M_oc - (1-x)I), and if spec(M_oc) = (1 - spec(M_om)) U {-1}^a U {2}^b
            # then det((1-x)I - M_oc) = prod_{lam in spec(M_om)} (1 - x - (1 - lam)) * (2 - x)^a * (-1 - x)^b
            #                         = (-1)^{m1} p1(x) * (2 - x)^a * (-1 - x)^b!
            # Wait: some eigenvalues of M_om could ALSO be in {-1, 2}, so more generally
            # p2(1 - x) / p1(x) = (-1)^{m1} * (2 - x)^{da} * (-1 - x)^{db} with da + db = m2 - m1!
            matched_pair = False
            for da in range(-m1, m2 + 1):
                db = (m2 - m1) - da
                ok = True
                for x_num, x_den in ((1, 5), (1, 3), (1, 2), (2, 3), (3, 4)):
                    xv = iv_rat(x_num, x_den)
                    v1 = eval_poly_iv(c1, xv)
                    v2 = eval_poly_iv(c2, 1 - xv)
                    # Assert imaginary parts vanish
                    assert abs(v1[1]).b < tol.a and abs(v2[1]).b < tol.a
                    # Check v2[0] * (2-x)^{-da_neg} * (-1-x)^{-db_neg} == (-1)^m1 * v1[0] * ...
                    lhs_v = v2[0]
                    rhs_v = ((-1) ** m1) * v1[0]
                    if da >= 0:
                        rhs_v *= (2 - xv) ** da
                    else:
                        lhs_v *= (2 - xv) ** (-da)
                    if db >= 0:
                        rhs_v *= (-1 - xv) ** db
                    else:
                        lhs_v *= (-1 - xv) ** (-db)
                    if abs(lhs_v - rhs_v).b >= tol.a:
                        ok = False
                        break
                if ok:
                    matched_pair = True
                    break
            assert matched_pair, f"Interior spectral pairing failed on {label}"

        # 4. Exact 3-cycle identity Eq. (4) & (5):
        M_om3 = mat_mul_c(M_om2, M_om)
        M_oc3 = mat_mul_c(M_oc2, M_oc)
        tr3_sum = c_add(mat_trace_c(M_om3), mat_trace_c(M_oc3))
        tr2_sum = c_add(mat_trace_c(M_om2), mat_trace_c(M_oc2))

        # Build D = M_om (+) M_oc in full N x N coordinates
        D_full = [[zero] * N for _ in range(N)]
        for i in Omega:
            for j in Omega:
                D_full[i][j] = Tv[i][j]
        for i in Om_c:
            for j in Om_c:
                D_full[i][j] = Tv[i][j]
        # Op = I + Tv - 3 D_full
        Op = [
            [
                (
                    (iv.mpf(1) if i == j else iv.mpf(0)) + Tv[i][j][0] - 3 * D_full[i][j][0],
                    Tv[i][j][1] - 3 * D_full[i][j][1],
                )
                for j in range(N)
            ]
            for i in range(N)
        ]
        tr_rem = mat_trace_c(mat_mul_c(Op, Td))
        lhs_3 = 2 * tr3_sum[0]
        rhs_3 = 3 * tr2_sum[0] + (3 * iv_frac(delta_fr) - 2) * N + tr_rem[0]
        assert abs(lhs_3 - rhs_3).b < tol.a, (label, lhs_3, rhs_3)
        assert abs(tr3_sum[1]).b < tol.a

        if eps_fr == 0:
            b_hs2 = mat_hs2_c(B_om)
            rhs_simple = (2 + 3 * iv_frac(delta_fr)) * N - 3 * b_hs2
            assert abs(tr3_sum[0] - rhs_simple).b < tol.a, (label, tr3_sum[0], rhs_simple)

    print(f"[TC1] PASS (block, CS, interior pairing, and 3-cycle identities across 3 regimes, {time.perf_counter() - t0:.2f}s)")


def check_tc2_spike_and_quasikernel():
    t0 = time.perf_counter()
    # Test both eps = 0 and eps > 0 with delta = 0 at N = 12
    N = 12
    W = roots_of_unity_iv(N)
    cases = [
        ("eps=0", [-1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1]),
        ("eps>0", [-1, 0, 1, 2, -1, 0, 1, 2, -1, -1, -1, -1]),  # sum = 0!
    ]
    for label, Y_int in cases:
        assert sum(Y_int) == 0
        Y_fr = [Fraction(x) for x in Y_int]
        Delta_fr = [Fraction(2) + y - y * y for y in Y_fr]
        eps_fr = sum(d * d for d in Delta_fr) / (4 * N)
        v = dft_real_iv(Y_fr, W)
        Tv = [[v[(i - j) % N] for j in range(N)] for i in range(N)]

        # Choose Omega subset G_hat \ {0}
        Omega = [1, 2, 4, 8, 10, 11]
        Om_c = [i for i in range(N) if i not in Omega]
        M_om = [[Tv[i][j] for j in Omega] for i in Omega]
        B_om = [[Tv[i][j] for j in Om_c] for i in Omega]
        B_adj = mat_adj_c(B_om)

        u_om = [v[i] for i in Omega]
        v_out = [v[i] for i in Om_c]
        delta_out = sum(c_abs2(z) for z in v_out)

        # (M_om - I) u_om
        res1 = []
        for idx_i in range(len(Omega)):
            sr = -u_om[idx_i][0]
            si = -u_om[idx_i][1]
            for idx_j in range(len(Omega)):
                p = c_mul(M_om[idx_i][idx_j], u_om[idx_j])
                sr += p[0]
                si += p[1]
            res1.append((sr, si))
        n1_sq = sum(c_abs2(z) for z in res1)
        ub1 = iv_rat(3, 2) * iv.sqrt(delta_out) + 2 * iv.sqrt(iv_frac(eps_fr))
        assert n1_sq.b <= (ub1 * ub1).a + iv.mpf("1e-35"), (label, n1_sq, ub1 * ub1)

        # B_om^* u_om - 2 e_0
        res2 = []
        for idx_i, freq in enumerate(Om_c):
            sr = iv.mpf(-2) if freq == 0 else iv.mpf(0)
            si = iv.mpf(0)
            for idx_j in range(len(Omega)):
                p = c_mul(B_adj[idx_i][idx_j], u_om[idx_j])
                sr += p[0]
                si += p[1]
            res2.append((sr, si))
        n2_sq = sum(c_abs2(z) for z in res2)
        ub2 = 2 * iv.sqrt(delta_out) + 2 * iv.sqrt(iv_frac(eps_fr))
        assert n2_sq.b <= (ub2 * ub2).a + iv.mpf("1e-35"), (label, n2_sq, ub2 * ub2)

        # HS bound: ||M_om||_HS^2 <= E(Omega)^{1/2} ||v||_4^2
        hs2 = mat_hs2_c(M_om)
        r_diff = [0] * N
        for x in Omega:
            for y in Omega:
                r_diff[(x - y) % N] += 1
        E_om = sum(c * c for c in r_diff)
        v4_4 = sum(c_abs2(z) ** 2 for z in v)
        assert (hs2 * hs2).b <= (iv.mpf(E_om) * v4_4).a + iv.mpf("1e-35")

        # Quasi-kernel bound on B1 = Omega: ||B_om u_1||_2 <= 2 ||P_om v||_2 + 2 sqrt(eps)
        # where u_1 = P_{Om_c} v = v_out
        res3 = []
        for idx_i in range(len(Omega)):
            sr = iv.mpf(0)
            si = iv.mpf(0)
            for idx_j in range(len(Om_c)):
                p = c_mul(B_om[idx_i][idx_j], v_out[idx_j])
                sr += p[0]
                si += p[1]
            res3.append((sr, si))
        n3_sq = sum(c_abs2(z) for z in res3)
        norm_pom = iv.sqrt(sum(c_abs2(z) for z in u_om))
        ub3 = 2 * norm_pom + 2 * iv.sqrt(iv_frac(eps_fr))
        assert n3_sq.b <= (ub3 * ub3).a + iv.mpf("1e-35"), (label, n3_sq, ub3 * ub3)

    print(f"[TC2] PASS (spike-eigenvector, HS Cauchy-Schwarz, and B_1 quasi-kernel bounds, {time.perf_counter() - t0:.2f}s)")


def check_tc3_centered_3cycle_and_weights():
    t0 = time.perf_counter()
    tol = iv.mpf("1e-35")
    # Small exact test: N = 15, K = 5, A subset Z/15Z, Y with sum(Y) = 0
    N = 15
    A = [0, 1, 4, 6, 11]
    K = len(A)
    Y_int = [-1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1, -1, 2, -1]
    assert len(Y_int) == N and sum(Y_int) == 0

    # 1. Exact physical-space computation of Tr((D_tilde T_v)^3) in Fraction
    r_diff = [0] * N
    for a in A:
        for b in A:
            r_diff[(a - b) % N] += 1
    phys_tr3 = Fraction(0)
    for d1 in range(1, N):
        if r_diff[d1] == 0:
            continue
        for d2 in range(1, N):
            d12 = (d1 + d2) % N
            if d12 == 0 or r_diff[d2] == 0 or r_diff[d12] == 0:
                continue
            s_y = sum(Y_int[n] * Y_int[(n + d1) % N] * Y_int[(n - d2) % N] for n in range(N))
            phys_tr3 += Fraction(r_diff[d1] * r_diff[d2] * r_diff[d12] * s_y, K ** 3)

    # 2. Fourier-space computation in 50-dps mpmath.iv
    W = roots_of_unity_iv(N)
    fA = dft_subset_iv(A, N, W)
    Z = [c_abs2(z) / K for z in fA]
    v = dft_real_iv([Fraction(x) for x in Y_int], W)
    # 3(K-1) <D_tilde v, T_v D_tilde v>
    Dv = [((Z[xi] - 1) * v[xi][0], (Z[xi] - 1) * v[xi][1]) for xi in range(N)]
    xi0_term = iv.mpf(0)
    for x2 in range(1, N):
        for x3 in range(1, N):
            prod = c_mul(c_conj(Dv[x2]), c_mul(v[(x2 - x3) % N], Dv[x3]))
            xi0_term += prod[0]
    xi0_term *= 3 * (K - 1)
    # Triple sum over xi1, xi2, xi3 != 0
    nz_term = iv.mpf(0)
    for x1 in range(1, N):
        z1 = Z[x1] - 1
        for x2 in range(1, N):
            z12 = z1 * (Z[x2] - 1)
            v12 = v[(x1 - x2) % N]
            for x3 in range(1, N):
                p = c_mul(v12, c_mul(v[(x2 - x3) % N], v[(x3 - x1) % N]))
                nz_term += z12 * (Z[x3] - 1) * p[0]
    four_tr3 = xi0_term + nz_term
    assert abs(four_tr3 - iv_frac(phys_tr3)).b < tol.a, (four_tr3, phys_tr3)

    # 3. Exact weight identity sum_{d1,d2} K_{Z^k}(d1) K_{Z^k}(d2) K_{Z^k}(d1+d2) = E_{3k}(A)/K^{3k}
    #    verified in PURE Fraction/int arithmetic for k = 1, 2!
    def conv_int(u, w):
        out = [0] * N
        for i, ui in enumerate(u):
            if ui:
                for j, wj in enumerate(w):
                    if wj:
                        out[(i + j) % N] += ui * wj
        return out

    ind = [1 if i in A else 0 for i in range(N)]
    ind_neg = [1 if (-i) % N in A else 0 for i in range(N)]
    for k_pow in (1, 2):
        # r_{kA}
        rk = [1] + [0] * (N - 1)
        rk_neg = [1] + [0] * (N - 1)
        for _ in range(k_pow):
            rk = conv_int(rk, ind)
            rk_neg = conv_int(rk_neg, ind_neg)
        r_kdiff = conv_int(rk, rk_neg)  # r_{kA - kA}(d)
        lhs_num = 0
        for d1 in range(N):
            if r_kdiff[d1] == 0:
                continue
            for d2 in range(N):
                lhs_num += r_kdiff[d1] * r_kdiff[d2] * r_kdiff[(d1 + d2) % N]
        # E_{3k}(A) = sum_n r_{3k, A}^ord(n)^2
        r3k = [1] + [0] * (N - 1)
        for _ in range(3 * k_pow):
            r3k = conv_int(r3k, ind)
        E_3k = sum(x * x for x in r3k)
        assert Fraction(lhs_num, K ** (3 * k_pow)) == Fraction(E_3k, K ** (3 * k_pow))

    print(f"[TC3] PASS (centered 3-cycle Fourier==Physical & exact E_{{3k}}(A)/K^{{3k}} weight identity, {time.perf_counter() - t0:.2f}s)")


def check_tc4_hadamard_psd():
    t0 = time.perf_counter()
    tol = iv.mpf("1e-35")
    # Exact physical & matrix verification at N = 13, K = 4, h = 3 (with R_{3,A} <= 4)
    N = 13
    A = [0, 1, 3, 7]
    K = len(A)
    h = 3
    fact_h = math.factorial(h)

    # Exact ordered r_{h,A}^ord and unordered R_{h,A}
    r_ord = [0] * N
    for a in A:
        for b in A:
            for c in A:
                r_ord[(a + b + c) % N] += 1
    R_unord = [0] * N
    for i in range(K):
        for j in range(i, K):
            for l in range(j, K):
                R_unord[(A[i] + A[j] + A[l]) % N] += 1

    # Pointwise exact inequalities: 0 <= r_ord(n)/h! <= R_unord(n) <= 4
    for n in range(N):
        assert 0 <= Fraction(r_ord[n], fact_h) <= Fraction(R_unord[n]) <= 4
    # Exact trace of E_rep = T_{R_h} - (N^{h-1}/h!) T_f^{o h}
    tr_rep = sum(Fraction(R_unord[n]) - Fraction(r_ord[n], fact_h) for n in range(N))
    expected_tr = Fraction(math.comb(K + h - 1, h)) - Fraction(K ** h, fact_h)
    assert tr_rep == expected_tr

    # Direct matrix verification in 50-dps mpmath.iv:
    # (1) T_f = U U^* has T_f^2 = T_f and Tr(T_f) = K
    # (2) (N^{h-1}/h!) T_f^{o h} == F diag(r_ord/h!) F^*
    # (3) T_{R_h} - (N^{h-1}/h!) T_f^{o h} == F diag(R_unord - r_ord/h!) F^* (all eigenvalues >= 0)
    W = roots_of_unity_iv(N)
    fA = dft_subset_iv(A, N, W)
    invN = iv_rat(1, N)
    Tf = [[(fA[(i - j) % N][0] * invN, fA[(i - j) % N][1] * invN) for j in range(N)] for i in range(N)]
    mat_zero_assert(mat_sub_c(mat_mul_c(Tf, Tf), Tf))
    assert abs(mat_trace_c(Tf)[0] - K).b < tol.a

    scale = iv_rat(N ** (h - 1), fact_h)
    Tf_had = [[(c_pow_int(Tf[i][j], h)[0] * scale, c_pow_int(Tf[i][j], h)[1] * scale) for j in range(N)] for i in range(N)]
    v_ord = dft_real_iv([Fraction(r, fact_h) for r in r_ord], W)
    T_ord = [[v_ord[(i - j) % N] for j in range(N)] for i in range(N)]
    mat_zero_assert(mat_sub_c(Tf_had, T_ord))

    v_R = dft_real_iv([Fraction(r) for r in R_unord], W)
    T_R = [[v_R[(i - j) % N] for j in range(N)] for i in range(N)]
    E_rep = mat_sub_c(T_R, Tf_had)
    assert abs(mat_trace_c(E_rep)[0] - iv_frac(expected_tr)).b < tol.a
    # Check F^* E_rep F == diag(R_unord - r_ord/h!) >= 0
    # Equivalent to checking eigenvalues via Rayleigh quotient on Fourier basis vectors e_n!
    for n in range(N):
        # e_n(xi) = N^{-1/2} e(-xi n / N) = N^{-1/2} W[(xi*n)%N]
        # (E_rep e_n)(xi) = (R_unord[n] - r_ord[n]/h!) * e_n(xi)
        # Check entry 0: sum_eta E_rep[0][eta] W[(eta*n)%N] == (R_unord[n] - r_ord[n]/h!) * W[0]
        sr = iv.mpf(0)
        si = iv.mpf(0)
        for eta in range(N):
            p = c_mul(E_rep[0][eta], W[(eta * n) % N])
            sr += p[0]
            si += p[1]
        eig = iv_frac(Fraction(R_unord[n]) - Fraction(r_ord[n], fact_h))
        assert abs(sr - eig).b < tol.a and abs(si).b < tol.a
        assert eig.a >= 0

    print(f"[TC4] PASS (exact Schur/Hadamard PSD 0 <= (N^{{h-1}}/h!)T_f^{{oh}} <= T_{{R_h}} <= 4I, Tr={expected_tr}, {time.perf_counter() - t0:.2f}s)")


def check_tc5_witness_279():
    t0 = time.perf_counter()
    N = 279
    K = 14
    h = 3
    A = [10, 46, 57, 71, 75, 91, 114, 127, 135, 178, 227, 237, 240, 249]
    pos_two = [
        5, 12, 15, 19, 21, 23, 26, 28, 31, 32, 34, 35, 36, 44, 48, 53, 57, 60,
        64, 68, 70, 71, 77, 79, 83, 86, 92, 93, 96, 97, 102, 104, 112, 113,
        114, 115, 122, 124, 126, 128, 132, 135, 136, 138, 140, 141, 144, 145,
        148, 149, 153, 155, 157, 158, 161, 166, 175, 177, 178, 181, 183, 184,
        185, 188, 191, 196, 197, 199, 200, 201, 202, 206, 209, 213, 225, 234,
        236, 237, 240, 245, 246, 248, 249, 251, 253, 255, 258, 259, 261, 262,
        266, 270, 271,
    ]
    assert len(A) == K and len(set(A)) == K
    assert len(pos_two) == 93 and len(set(pos_two)) == 93
    pos_set = set(pos_two)
    Y_wit_int = [2 if n in pos_set else -1 for n in range(N)]
    assert Y_wit_int.count(-1) == 186 and Y_wit_int.count(2) == 93
    assert sum(Y_wit_int) == 0
    # Exact bimodal involution: 2 + Y - Y^2 == 0 pointwise (hence 2I + T_v - T_v^2 = 0, J^2 = I exact!)
    assert all(2 + y - y * y == 0 for y in Y_wit_int)

    # Exact R_{3,A}
    R3 = [0] * N
    for i in range(K):
        for j in range(i, K):
            for l in range(j, K):
                R3[(A[i] + A[j] + A[l]) % N] += 1
    assert sum(R3) == math.comb(K + 2, 3) == 560
    assert min(R3) == 0 and max(R3) == 4
    mu_fr = Fraction(560, N)
    Y_real_fr = [Fraction(r) - mu_fr for r in R3]
    Y_wit_fr = [Fraction(y) for y in Y_wit_int]

    # Exact r_{A-A}(d)
    r_diff = [0] * N
    for a in A:
        for b in A:
            r_diff[(a - b) % N] += 1
    E2_A = sum(x * x for x in r_diff)
    nz_diffs = [d for d in range(1, N) if r_diff[d] > 0]

    # Helper: exact rational invariants of (T_v, D_{Z_A - 1}^circ) for any zero-mean Y_fr!
    def exact_rational_invariants(Y_fr):
        assert sum(Y_fr) == 0
        # Autocorrelation C_Y(d) = sum_n Y(n) Y(n + d)
        C_Y = [sum(Y_fr[n] * Y_fr[(n + d) % N] for n in range(N)) for d in range(N)]
        # (2) <|v|^2, Z_A - 1> (xi != 0; since v(0)=0, equals (1/N) sum_{d != 0} (r_diff[d]/K) C_Y(d))
        ip_z = sum(Fraction(r_diff[d], K) * C_Y[d] for d in nz_diffs) / N
        # Kernel K^circ(d) = r_diff[d]/K - delta_{d,0} - (K-1)/N
        K_circ = [Fraction(r_diff[d], K) - (1 if d == 0 else 0) - Fraction(K - 1, N) for d in range(N)]
        # (3) Tr((D_circ T_v)^2) = sum_d K_circ(d)^2 * C_Y(d)
        tr2 = sum(K_circ[d] * K_circ[d] * C_Y[d] for d in range(N))
        # (5) xi=0 term: 3(K-1) <D_tilde v, T_v D_tilde v> = 3(K-1)/N * sum_n Y(n) ((L_tilde Y)(n))^2
        LY = [sum(Fraction(r_diff[d], K) * Y_fr[(n - d) % N] for d in nz_diffs) for n in range(N)]
        xi0_term = Fraction(3 * (K - 1), N) * sum(Y_fr[n] * LY[n] * LY[n] for n in range(N))
        # (4) Tr((D_circ T_v)^3) = Tr((D_tilde T_v)^3) - xi0_term
        #     where Tr((D_tilde T_v)^3) = sum_{d1,d2 in nz_diffs, d1+d2 != 0} (r[d1]r[d2]r[d1+d2]/K^3) sum_n Y(n)Y(n+d1)Y(n-d2)
        #     Wait: faster exact computation via Tr((L_tilde diag(Y))^3) = sum_{n} Y(n) * (L_tilde diag(Y) L_tilde Y)_n?
        #     EVEN FASTER: set w(m) = Y(m) * (L_tilde Y)(m), then
        #     Tr((L_tilde diag(Y))^3) = sum_{n, m} L_tilde[n, m] Y(m) * (L_tilde diag(Y) L_tilde)_{m, n} * Y(n)
        #     Wait: let M_tilde = L_tilde diag(Y); compute (M_tilde^2)_{n, m} ONLY where L_tilde[m, n] != 0!
        #     Actually L_tilde is sparse (182/279? Check len(nz_diffs)!), and sum_{m} (L_tilde Y_diag)_{n, m} ...
        #     Simpler: let A_mat[i][j] = L_tilde[i, j] * Y[j] = (r_diff[(i-j)%N]/K) * Y[j] (for i != j, 0 for i==j).
        #     Then Tr(A^3) = sum_{i} sum_{j: r[i-j]>0} A[i][j] * (sum_{l: r[j-l]>0 and r[l-i]>0} A[j][l] A[l][i])!
        #     With exact integer scaling (scale Y by common denom D_Y, and L_tilde by K), this is PURE int arithmetic!
        den_Y = 1
        for y in Y_fr:
            den_Y = math.lcm(den_Y, y.denominator)
        Y_sc = [int(y * den_Y) for y in Y_fr]
        # Precompute pairs (d1, d2) with d1, d2 in nz_diffs and d12 = (d1 + d2) % N in nz_diffs
        # Note: sum_n Y(n) Y(n + d1) Y(n - d2) depends on (d1, d2); better: compute B[n][d1] = Y[n]*Y[n+d1],
        # or use direct sparse M_tilde^2!
        # Wait: for each d1 in nz_diffs, compute u_{d1}(n) = sum_{d2 in nz_diffs: (d1+d2)%N in nz_diffs} r[d2]*r[d1+d2]*Y[n-d2]?
        # Even simpler: T(d1, d2) = r[d1]*r[d2]*r[(d1+d2)%N]; let S_d1_m = sum_{d2} T(d1, d2) Y[m - d2] (NO, depends on m!)
        # Actually, compute W_mat[n] = (L_tilde * Y_sc)[n] — wait, we want Tr((L_tilde diag(Y_sc))^3)!
        # Compute M2_diag: for each i in 0..N-1, let row_i = [(j, r_diff[(i-j)%N]*Y_sc[j]) for j in ...];
        # Actually len(nz_diffs) <= 182, so let's count triangles (d1, d2) first: at most ~150*150/2 = 11000!
        # WAIT: sum_n Y(n) Y(n+d1) Y(n-d2) for 11000 pairs * 279 = 3e6 ops in Python -> ~0.3s!
        # EVEN FASTER: rewrite as sum_{n=0}^{N-1} Y_sc[n] * sum_{d1 in nz} r[d1] Y_sc[(n+d1)%N] * sum_{d2 in nz: (d1+d2)%N in nz} r[d2] r[(d1+d2)%N] Y_sc[(n-d2)%N]
        # Wait: set U(n, d) = sum_{j: r[(j - n)%N] > 0} ... Let Q[a][b] = sum_{c} r[(a-c)%N] * Y_sc[c] * r[(c-b)%N]
        # Notice Q is a 279x279 matrix, and Tr((L_tilde diag(Y_sc))^3) = sum_{a, b} Y_sc[a] * Y_sc[b] * r[(b-a)%N] * Q[a][b]!
        # Wait: ONLY need Q[a][b] for (b - a) % N in nz_diffs! Wait: that's the same ~3e6 int ops.
        # Even simpler and O(N * len(nz)^2) with fast dict/list:
        # Let nbrs = [(d, r_diff[d]) for d in nz_diffs].
        # Compute Tr((L_tilde diag(Y_sc))^3) via:
        #   For each n in 0..N-1:
        #     Actually M[i, j] = r_diff[(i-j)%N] * Y_sc[j] (i != j).
        #     Wait: Tr((L_tilde diag(Y_sc))^3) = sum_{i=0}^{N-1} Y_sc[i] * (sum_{j!=i, l!=j, l!=i} r[i-j] Y_sc[j] r[j-l] Y_sc[l] r[l-i]).
        #     Put d1 = (j - i) % N, d2 = (l - i) % N (so l - j = (d2 - d1) % N).
        #     Wait: (sum_i Y_sc[i] Y_sc[i+d1] Y_sc[i+d2]) IS SYMMETRIC in (d1, d2) and invariant under shift!
        #     Better: compute P_mat[d1][d2] = sum_i Y_sc[i] Y_sc[i+d1] Y_sc[i+d2] ONLY for d1 < d2!
        #     WAIT A SECOND! Even faster in pure int:
        #     For each i in 0..N-1:
        #       Build dense vector x_i[d2] = r_diff[d2] * Y_sc[(i + d2) % N] (length N, zero if d2 not in nz_diffs).
        #       Then sum_{d1, d2} r[d1] Y_sc[i+d1] r[d2] Y_sc[i+d2] r[d2-d1] = <x_i, R x_i> where R is circulant(r_diff)!
        #     Wait: x_i[d] = r_diff[d] * Y_sc[(i+d)%N] -> still N * N * len(nz) if naive,
        #     WHEREAS R * x_i is computed in O(N * len(nz))? No, still 279 * 279 * 130.
        #     Wait: we ONLY need to compute Tr((L_tilde diag(Y))^3) ONCE for Y_wit and ONCE for Y_real —
        #     AND for Y_wit, 279 values of Y_wit are in {-1, 2}, wait: how many nz_diffs are there for A?
        #     K = 14 => K*(K-1) = 182, so at most 182 nonzero d's (actually <= 150)!
        #     AND for any vector w, we can compute sum_{d1 in nz} r[d1] * sum_{d2 in nz} r[d2] r[d2-d1] * sum_i Y[i]Y[i+d1]Y[i+d2]:
        #     WAIT: we ALREADY have the exact DFT v(xi) and Z_A(xi) in 50-dps mpmath.iv!!
        #     Wait: in Fourier space, Tr((D_circ T_v)^3) = sum_{xi1, xi2, xi3} ... is also O(N^3).
        #     Wait: in physical space, how fast is sum_{n} Y_sc[n] * (M^2)_{n, n}?
        #     Look at (L_tilde diag(Y_sc) L_tilde)_{n, m} = sum_{j} r[n-j] Y_sc[j] r[j-m]!
        #     We need sum_{n, m} Y_sc[n] Y_sc[m] r[m-n] * (sum_j r[n-j] Y_sc[j] r[j-m])!
        #     Notice r[n-j] = r[j-n] is ONLY nonzero for j - n = a - b (at most K(K-1) = 182 values)!
        #     Even better: write r_{A-A}(d) = sum_{a != b in A} 1_{d = a - b}!
        #     Wait: for fixed d1 in nz_diffs, let S_d1[m] = Y_sc[m] * Y_sc[(m + d1) % N]!
        #     Then sum_m Y_sc[m] Y_sc[m + d1] Y_sc[m - d2] = sum_m S_d1[m] Y_sc[(m - d2) % N] = (S_d1 * Y_sc)(d2)!!
        #     WAIT A SECOND!! BY CONVOLUTION THEOREM:
        #     For fixed d1, we don't need DFT — just compute C3(d1, d2) ONLY for (d1, d2) with r[d1]>0, r[d2]>0, r[d1+d2]>0!
        #     Wait: in Python, summing over m=0..278 with a list comprehension for ~10000 pairs takes ~1.5s? Let's make it < 0.1s!
        #     HOW? Notice r_diff[d] = r_diff[N - d]! By symmetry d1 <-> d2 and d1 -> -d1 (Wait: Y(n)Y(n+d1)Y(n-d2) is
        #     symmetric under (d1, d2) -> (d2, d1) via n -> n + d1 - d2? Check: m = n + d1 - d2 => n = m - d1 + d2;
        #     actually under (d1, d2, d3) with d1+d2+d3=0, the 3 unordered steps give a 6-fold symmetry!!)!
        #     YES!! Put (n1, n2, n3) with d1 = n2 - n1, d2 = n3 - n2, d3 = n1 - n3 (so d1 + d2 + d3 = 0 mod N, all nonzero)!
        #     Then sum_{n1} Y[n1] Y[n1 + d1] Y[n1 - d3] is INVARIANT under cyclic shifts (d1, d2, d3) -> (d2, d3, d1)
        #     AND under negation+reversal (d1, d2, d3) -> (-d1, -d3, -d2)!
        #     So canonicalizing each triple (d1, d2, d3) cuts the work by 6x (only ~1800 triples * 279 = 5e5 int ops = 0.05s!!)!
        triple_weight = {}
        nz_set = set(nz_diffs)
        for d1 in nz_diffs:
            r1 = r_diff[d1]
            for d2 in nz_diffs:
                d3 = (-d1 - d2) % N
                if d3 not in nz_set:
                    continue
                # Canonical form under 3 cyclic rotations and negation+reversal
                t_forms = [
                    (d1, d2, d3),
                    (d2, d3, d1),
                    (d3, d1, d2),
                    ((-d1) % N, (-d3) % N, (-d2) % N),
                    ((-d3) % N, (-d2) % N, (-d1) % N),
                    ((-d2) % N, (-d1) % N, (-d3) % N),
                ]
                canon = min(t_forms)
                triple_weight[canon] = triple_weight.get(canon, 0) + r1 * r_diff[d2] * r_diff[d3]
        tr3_tilde_num = 0
        for (d1, d2, d3), wt in triple_weight.items():
            # n1 = n, n2 = n + d1, n3 = n + d1 + d2 = n - d3
            s_y = 0
            for n in range(N):
                s_y += Y_sc[n] * Y_sc[(n + d1) % N] * Y_sc[(n - d3) % N]
            tr3_tilde_num += wt * s_y
        tr3_tilde = Fraction(tr3_tilde_num, (K ** 3) * (den_Y ** 3))
        tr3_circ = tr3_tilde - xi0_term

        # (6) ||[T_v, D_circ]||_HS^2 / N = (2/N) * (||v||_2^2 * sum_{xi!=0}(Z_A(xi)-1)^2 - tr2)
        #     Wait: Tr(T_v^2 D_circ^2) = (1/N) sum_n Y(n)^2 * sum_{xi!=0}(Z_A(xi)-1)^2!
        #     Check: T_v^2 is circulant with diagonal entry (T_v^2)_{xi,xi} = sum_eta |v(xi-eta)|^2 = ||v||_2^2 = C_Y(0)/N!
        #     And sum_{xi!=0} (Z_A(xi) - 1)^2 = (N / K^2) E2_A - K^2 - 2*(N - K) + (N - 1)!
        #     Check sum_{xi} Z_A(xi)^2 = (N/K^2) E2_A, minus xi=0 term K^2;
        #     sum_{xi!=0} Z_A(xi) = N - K; sum_{xi!=0} 1 = N - 1!
        sum_z_m1_sq = Fraction(N * E2_A, K * K) - K * K - 2 * (N - K) + (N - 1)
        norm_v2 = C_Y[0] / N
        comm_hs_over_N = Fraction(2, N) * (norm_v2 * sum_z_m1_sq - tr2)
        return ip_z, tr2, tr3_circ, xi0_term, comm_hs_over_N

    inv_real = exact_rational_invariants(Y_real_fr)
    inv_wit = exact_rational_invariants(Y_wit_fr)

    # Now compute the Fourier-space invariants in 50-dps mpmath.iv:
    # (1) Corr(|v|^2, Z_A^3), (7) ||P_{B1}(v*v)||_2^2, and phase alignment Re<v, v_ord>/(||v|| ||v_ord||)
    W = roots_of_unity_iv(N)
    fA = dft_subset_iv(A, N, W)
    Z_iv = [c_abs2(z) / K for z in fA]
    Z3_nz = [Z_iv[xi] ** 3 for xi in range(1, N)]
    B1_idx = [xi for xi in range(1, N) if Z_iv[xi].b <= 1]
    # Certify no frequency sits ambiguously straddling Z_A(xi) = 1
    for xi in range(1, N):
        assert Z_iv[xi].b < 1 or Z_iv[xi].a > 1, (xi, Z_iv[xi])

    # Fast exact DFT of Y_wit: since Y_wit = -1 + 3 * 1_{pos_two}, for xi != 0:
    # v_wit(xi) = (3/N) * sum_{n in pos_two} e(-xi n / N)
    v_wit = [(iv.mpf(0), iv.mpf(0))] * N
    scale_wit = iv_rat(3, N)
    for xi in range(1, N // 2 + 1):
        sr = iv.mpf(0)
        si = iv.mpf(0)
        for n in pos_two:
            wr, wi = W[(xi * n) % N]
            sr += wr
            si += wi
        val = (sr * scale_wit, si * scale_wit)
        v_wit[xi] = val
        if N - xi != xi:
            v_wit[N - xi] = (val[0], -val[1])

    # Fast exact DFT of Y_real = R3 - mu:
    # For xi != 0, R3_hat(xi) = (f_A(xi)^3 + 3 f_A(xi) f_A(2xi) + 2 f_A(3xi)) / 6
    v_real = [(iv.mpf(0), iv.mpf(0))] * N
    inv6N = iv_rat(1, 6 * N)
    for xi in range(1, N // 2 + 1):
        f1 = fA[xi]
        f2 = fA[(2 * xi) % N]
        f3 = fA[(3 * xi) % N]
        f1_3 = c_pow_int(f1, 3)
        t2 = c_mul(f1, f2)
        sr = (f1_3[0] + 3 * t2[0] + 2 * f3[0]) * inv6N
        si = (f1_3[1] + 3 * t2[1] + 2 * f3[1]) * inv6N
        v_real[xi] = (sr, si)
        if N - xi != xi:
            v_real[N - xi] = (sr, -si)

    # Cross-check exact Parseval ||v||_2^2 against exact rational C_Y(0)/N
    tol = iv.mpf("1e-35")
    assert abs(sum(c_abs2(v_wit[xi]) for xi in range(1, N)) - 2).b < tol.a
    C_real_0 = sum(y * y for y in Y_real_fr) / N
    assert abs(sum(c_abs2(v_real[xi]) for xi in range(1, N)) - iv_frac(C_real_0)).b < tol.a

    def corr_iv(v_vec):
        p = [c_abs2(v_vec[xi]) for xi in range(1, N)]
        m_p = sum(p) / (N - 1)
        m_z = sum(Z3_nz) / (N - 1)
        num = sum((p[i] - m_p) * (Z3_nz[i] - m_z) for i in range(N - 1))
        d1 = iv.sqrt(sum((p[i] - m_p) ** 2 for i in range(N - 1)))
        d2 = iv.sqrt(sum((Z3_nz[i] - m_z) ** 2 for i in range(N - 1)))
        return num / (d1 * d2)

    def phase_align_iv(v_vec):
        # Re <v, f_A^3> / (||v|| * ||f_A^3||) on xi != 0
        num = iv.mpf(0)
        n1 = iv.mpf(0)
        n2 = iv.mpf(0)
        for xi in range(1, N):
            f3 = c_pow_int(fA[xi], 3)
            num += v_vec[xi][0] * f3[0] + v_vec[xi][1] * f3[1]
            n1 += c_abs2(v_vec[xi])
            n2 += c_abs2(f3)
        return num / (iv.sqrt(n1) * iv.sqrt(n2))

    corr_real = corr_iv(v_real)
    corr_wit = corr_iv(v_wit)
    ph_real = phase_align_iv(v_real)
    ph_wit = phase_align_iv(v_wit)

    # (7) ||P_{B1}(v * v)||_2^2:
    # For Y_wit in {-1, 2}^N with delta = 0, (v_wit * v_wit)(xi) = v_wit(xi) for all xi != 0!
    b1_vv_wit = sum(c_abs2(v_wit[xi]) for xi in B1_idx)
    # For Y_real, (v_real * v_real)(xi) = (1/N) sum_n Y_real(n)^2 e(-xi n / N)
    Y_real_sq = [y * y for y in Y_real_fr]
    # Compute DFT of Y_real_sq ONLY at B1_idx (exploiting symmetry xi <-> N - xi)
    invN = iv_rat(1, N)
    Y_rsq_iv = [iv_frac(y) for y in Y_real_sq]
    b1_vv_real = iv.mpf(0)
    B1_half = [xi for xi in B1_idx if xi <= N // 2]
    for xi in B1_half:
        sr = iv.mpf(0)
        si = iv.mpf(0)
        for n in range(N):
            wr, wi = W[(xi * n) % N]
            sr += Y_rsq_iv[n] * wr
            si += Y_rsq_iv[n] * wi
        val2 = (sr * invN) ** 2 + (si * invN) ** 2
        b1_vv_real += 2 * val2  # N = 279 is odd so N - xi != xi always

    # Assert certified enclosures for all 7 invariants + phase alignment!
    # Y_real:
    assert corr_real.a > iv.mpf("0.97240") and corr_real.b < iv.mpf("0.97241")
    assert ph_real.a > iv.mpf("0.92808") and ph_real.b < iv.mpf("0.92809")
    assert iv_frac(inv_real[0]).a > iv.mpf("1.74485") and iv_frac(inv_real[0]).b < iv.mpf("1.74486")
    assert iv_frac(inv_real[1]).a > iv.mpf("18.29894") and iv_frac(inv_real[1]).b < iv.mpf("18.29896")
    assert iv_frac(inv_real[2]).a > iv.mpf("9.94375") and iv_frac(inv_real[2]).b < iv.mpf("9.94376")
    assert iv_frac(inv_real[3]).a > iv.mpf("4.73715") and iv_frac(inv_real[3]).b < iv.mpf("4.73716")
    assert iv_frac(inv_real[4]).a > iv.mpf("1.54102") and iv_frac(inv_real[4]).b < iv.mpf("1.54103")
    assert b1_vv_real.a > iv.mpf("1.12101") and b1_vv_real.b < iv.mpf("1.12102")

    # Y_wit:
    assert corr_wit.a > iv.mpf("0.97656") and corr_wit.b < iv.mpf("0.97657")
    assert corr_wit.a > corr_real.b  # Witness beats real set in amplitude correlation!
    assert ph_wit.a > iv.mpf("-0.22171") and ph_wit.b < iv.mpf("-0.22170")  # No phase locking!
    assert iv_frac(inv_wit[0]).a > iv.mpf("1.94469") and iv_frac(inv_wit[0]).b < iv.mpf("1.94471")
    assert iv_frac(inv_wit[1]).a > iv.mpf("21.07044") and iv_frac(inv_wit[1]).b < iv.mpf("21.07045")
    assert iv_frac(inv_wit[2]).a > iv.mpf("-3.53276") and iv_frac(inv_wit[2]).b < iv.mpf("-3.53275")
    assert iv_frac(inv_wit[3]).a > iv.mpf("92.66030") and iv_frac(inv_wit[3]).b < iv.mpf("92.66031")
    assert iv_frac(inv_wit[4]).a > iv.mpf("2.60969") and iv_frac(inv_wit[4]).b < iv.mpf("2.60970")
    assert b1_vv_wit.a > iv.mpf("0.49355") and b1_vv_wit.b < iv.mpf("0.49356")
    assert b1_vv_wit.b < b1_vv_real.a  # Even lower bulk leakage than Y_real!

    print(
        f"[TC5] PASS (N=279, K=14, h=3 witness: Corr_wit>{str(corr_wit.a)[:10]} > Corr_real<{str(corr_real.b)[:10]}, "
        f"ph_wit<{str(ph_wit.b)[:10]} vs ph_real>{str(ph_real.a)[:10]}, "
        f"|B1|={len(B1_idx)}, {time.perf_counter() - t0:.2f}s)"
    )


def main():
    t_all = time.perf_counter()
    check_ast()
    check_tc1_block_cs_3cycles()
    check_tc2_spike_and_quasikernel()
    check_tc3_centered_3cycle_and_weights()
    check_tc4_hadamard_psd()
    check_tc5_witness_279()
    print(f"ALL SUITES [AST], [TC1]--[TC5] PASSED in {time.perf_counter() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
