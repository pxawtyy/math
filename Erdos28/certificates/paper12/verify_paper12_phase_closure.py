"""Zero-float64 exact/interval verifier for paper12 phase-locking closure (Slit A):
  - Theorem (thm:p12_phase_defect_lock): Exact phase-sensitive algebra identity
      C_P^h delta_0 / h! = Q = Y + 2 + D,  D >= 0,
    with D the repeated-multiset collision correction, support localization
    (R_{h,A} <= 4 => D = 0 on {Y = 2}, 0 <= D <= 3 on {Y = -1}), exact
    phase-overlap matrix element Re <T_v e_0, D_{f_A}^h 1>/h! = 4N - K^h/h!,
    exact defect identity ||v - w||^2 = sum_n D(n)^2 / N - (Delta/N)^2,
    atomic lower bound sum_n D(n)^2 >= S_{K,h} = [t^h] I_0(2 sqrt t)^K - C(K,h),
    universal phase-locking defect floor L_{K,h} = S_{K,h}/N - delta^2 ~ h(h-1)/(2K),
    and exact global phase-alignment cosine formula with strict gap if L > delta^2/2.
  - Proposition (prop:p12_phase_atomicity_barrier): sharpness of the atomic
    collision floor and the smooth-relaxation barrier: positivity, support on
    {Y=-1}, 0 <= D <= 3 and mass Delta alone allow D = 3 delta / 2 on {Y=-1},
    which gives b = delta^2/2 and cos^2 Theta = 1 exactly (perfect phase
    alignment), strictly below the atomic floor L ~ h(h-1)/(2K) for large K.

Suites:
  [AST] Zero-float64 self-audit
  [PH1] Exact collision combinatorics: partition sum == Bessel coefficient,
        Q = R_dist + D, sum D, sum D^2 >= S_{K,h}, h = 2 odd-N sharpness
  [PH2] Exact synthetic phase-sensitive identities on Z/15Z (smooth and uneven
        D supported on {Y=-1}) in 60-dps interval arithmetic
  [PH3] Certified admissible parameter rows (K, h, N = C(K,h)/2, 3 | N):
        exact L_{K,h} > delta^2/2, cosine gap enclosures, smooth barrier comparison
  [PH4] Explicit N = 279, K = 14, h = 3 set A and Y_wit: exact phase-sensitive
        collision obstruction (Q has zeros; D_wit has 112 negative entries;
        exact overlap -509/1674 vs projected 2 - delta)
"""

import ast
import itertools
import pathlib
import time
from fractions import Fraction
from math import comb, factorial

from mpmath import iv, nstr

iv.dps = 60


def iv_frac(f):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def roots_of_unity_iv(N):
    """Table W[t] = (cos(2 pi t/N), -sin(2 pi t/N)) = e(-t/N), t = 0..N-1."""
    W = []
    two_pi = 2 * iv.pi
    for t in range(N):
        ang = two_pi * t / N
        W.append((iv.cos(ang), -iv.sin(ang)))
    return W


def dft_real_iv(vec_frac, W):
    """Normalized DFT (1/N) sum_n vec[n] e(-xi n/N) for a real rational vector."""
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


def c_conj(z):
    return (z[0], -z[1])


def c_abs2(z):
    return (z[0] ** 2) + (z[1] ** 2)


def assert_close_iv(expr, target_frac, tol_str="1e-40"):
    tol = iv.mpf(tol_str)
    diff = expr - iv_frac(target_frac)
    assert diff.a > -tol and diff.b < tol, (expr, target_frac)


def check_ast():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and node.value.__class__.__name__ == "float":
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
    print(f"[AST] PASS (0 float literals, 0 float/float64/numpy/scipy refs, {time.perf_counter() - t0:.2f}s)")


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
    """Exact S_{K,h} = sum over repeated h-multisets on K letters of (prod m_x!)^(-2)."""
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


def S2_bessel(K, h):
    """Exact [t^h] (sum_{m>=0} t^m/(m!)^2)^K - C(K,h)."""
    base = [Fraction(1, factorial(m) ** 2) for m in range(h + 1)]
    res = [Fraction(0)] * (h + 1)
    res[0] = Fraction(1)
    for _ in range(K):
        new = [Fraction(0)] * (h + 1)
        for i in range(h + 1):
            if res[i] == 0:
                continue
            for j in range(h + 1 - i):
                new[i + j] += res[i] * base[j]
        res = new
    return res[h] - comb(K, h)


def collision_data(A, N, h):
    """Exact Q (weighted multiset count), R_dist (distinct subsets), D = Q - R_dist."""
    K = len(A)
    Q = [Fraction(0)] * N
    Rdist = [0] * N
    for idxs in itertools.combinations_with_replacement(range(K), h):
        s = sum(A[i] for i in idxs) % N
        counts = {}
        for i in idxs:
            counts[i] = counts.get(i, 0) + 1
        den = 1
        for m in counts.values():
            den *= factorial(m)
        Q[s] += Fraction(1, den)
        if all(m == 1 for m in counts.values()):
            Rdist[s] += 1
    D = [Q[n] - Rdist[n] for n in range(N)]
    return Q, Rdist, D


def check_ph1_combinatorics():
    t0 = time.perf_counter()
    # Partition sum equals Bessel coefficient identity over a grid.
    for K in range(2, 11):
        for h in range(2, 8):
            s1 = S2_partition(K, h)
            s2 = S2_bessel(K, h)
            assert s1 == s2, (K, h, s1, s2)
    # Concrete sets: Q = R_dist + D, mass identities, diagonal square bound.
    tests = [
        (7, [0, 1, 3], 2),
        (13, [0, 2, 5, 9], 2),
        (17, [1, 2, 4, 8], 3),
        (19, [0, 1, 4, 9, 11], 3),
        (31, [0, 1, 3, 7, 12, 20], 3),
    ]
    for N, A, h in tests:
        K = len(A)
        Q, Rdist, D = collision_data(A, N, h)
        assert all(Q[n] == Fraction(Rdist[n]) + D[n] for n in range(N))
        assert all(d >= 0 for d in D)
        assert sum(Q) == Fraction(K ** h, factorial(h))
        assert sum(Rdist) == comb(K, h)
        Delta = Fraction(K ** h, factorial(h)) - comb(K, h)
        assert sum(D) == Delta
        assert sum(d ** 2 for d in D) >= S2_partition(K, h)

    # Sharpness at h = 2 on odd N: repeated multisets are only {a,a}, sums 2a
    # are distinct modulo odd N, so sum_n D(n)^2 = K/4 = S_{K,2} exactly.
    N = 13
    A = [0, 2, 5, 9]
    Q, Rdist, D = collision_data(A, N, 2)
    assert S2_partition(len(A), 2) == Fraction(len(A), 4)
    assert sum(d ** 2 for d in D) == S2_partition(len(A), 2)

    # Leading partition term: S_{K,h} >= (h-1)/4 * C(K,h-1) (all other terms >= 0).
    for K in range(3, 12):
        for h in range(2, 6):
            lead = Fraction(h - 1, 4) * comb(K, h - 1)
            assert S2_partition(K, h) >= lead
    print(f"[PH1] PASS (partition==Bessel grid, collision identities, h=2 sharpness, leading term; {time.perf_counter() - t0:.2f}s)")


def check_ph2_synthetic_identities():
    t0 = time.perf_counter()
    N = 15
    Y_int = [2, 2, 2, 2, 2] + [-1] * 10  # 5 twos + 10 minus ones, sum 0
    assert sum(Y_int) == 0 and all(y in (-1, 2) for y in Y_int)
    W = roots_of_unity_iv(N)
    supp_minus = [n for n in range(N) if Y_int[n] == -1]

    def verify_case(label, D_list):
        Delta = sum(D_list)
        delta = Delta / N
        Q = [Fraction(Y_int[n]) + 2 + D_list[n] for n in range(N)]
        Y_fr = [Fraction(y) for y in Y_int]
        v = dft_real_iv(Y_fr, W)
        w = dft_real_iv(Q, W)
        # Direct Fourier sums over xi != 0 in 60-dps interval arithmetic.
        ov_re = iv.mpf(0)
        norm_v = iv.mpf(0)
        norm_w = iv.mpf(0)
        def_norm = iv.mpf(0)
        for xi in range(1, N):
            ov_re += v[xi][0] * w[xi][0] + v[xi][1] * w[xi][1]
            norm_v += c_abs2(v[xi])
            norm_w += c_abs2(w[xi])
            diff = (v[xi][0] - w[xi][0], v[xi][1] - w[xi][1])
            def_norm += c_abs2(diff)
        b_exact = sum(d ** 2 for d in D_list) / N - delta ** 2
        assert_close_iv(norm_v, Fraction(2))
        assert_close_iv(ov_re, Fraction(2) - delta)
        assert_close_iv(def_norm, b_exact)
        assert_close_iv(norm_w, Fraction(2) - 2 * delta + b_exact)
        cos2_iv = (ov_re ** 2) / (norm_v * norm_w)
        cos2_formula = (1 - delta / 2) ** 2 / (1 - delta + b_exact / 2)
        assert_close_iv(cos2_iv, cos2_formula)
        # Exact smooth-case cos^2 == 1.
        if label == "smooth":
            assert b_exact == delta ** 2 / 2
            assert cos2_formula == Fraction(1)
            assert_close_iv(cos2_iv, Fraction(1))
        return b_exact, cos2_formula

    # Smooth barrier: D constant = 3 Delta / (2N) on {Y = -1}, Delta = 2.
    Delta = Fraction(2)
    c = Fraction(3, 2) * Delta / N  # 3*2/(2*15) = 1/5
    D_smooth = [Fraction(0) if Y_int[n] == 2 else c for n in range(N)]
    assert sum(D_smooth) == Delta and all(d >= 0 and d <= 3 for d in D_smooth)
    b_s, c2_s = verify_case("smooth", D_smooth)
    assert b_s == Fraction(2, 225)  # delta^2/2 = (4/225)/2

    # Uneven supported D: two units at two minus positions, Delta = 2.
    D_even = [Fraction(0)] * N
    D_even[supp_minus[0]] = Fraction(1)
    D_even[supp_minus[1]] = Fraction(1)
    assert sum(D_even) == Delta
    b_e, c2_e = verify_case("uneven", D_even)
    assert b_e > b_s and c2_e < Fraction(1)
    print(
        f"[PH2] PASS (Z/15Z synthetic smooth b={str(b_s)} cos^2=1; uneven b={str(b_e)} cos^2={str(c2_e)}; {time.perf_counter() - t0:.2f}s)"
    )


def check_ph3_parameter_rows():
    t0 = time.perf_counter()
    rows = [(2, 16), (3, 28), (3, 37), (4, 56), (5, 70)]
    for h, K in rows:
        C = comb(K, h)
        assert C % 2 == 0
        N = C // 2
        assert N % 3 == 0
        S = S2_partition(K, h)
        assert S == S2_bessel(K, h)
        Delta = Fraction(K ** h, factorial(h)) - 2 * N
        delta = Delta / N
        L = S / N - delta ** 2
        assert L > delta ** 2 / 2  # strict cosine-gap condition
        cos2_bound = (1 - delta / 2) ** 2 / (1 - delta + L / 2)
        assert cos2_bound < Fraction(1)
        # Existence of positive defect floor and strict cosine gap.
        assert L > 0 and delta > 0
        # Smooth-relaxation barrier strictly below the atomic floor.
        smooth_b = delta ** 2 / 2
        assert smooth_b < L
        smooth_cos2 = (1 - delta / 2) ** 2 / (1 - delta + smooth_b / 2)
        assert smooth_cos2 == Fraction(1)
        # Tight interval enclosures printed at 60 dps.
        L_iv = iv_frac(L)
        cb_iv = iv_frac(cos2_bound)
        print(
            f"  row h={h} K={K} N={N}: Delta={Delta}, S={S}; "
            f"delta={nstr((iv_frac(delta).a + iv_frac(delta).b) / 2, 12)}, "
            f"L={nstr((L_iv.a + L_iv.b) / 2, 12)} > delta^2/2, "
            f"cos^2 bound={nstr((cb_iv.a + cb_iv.b) / 2, 12)} < 1 (smooth b={smooth_b}<L)"
        )
    print(f"[PH3] PASS ({len(rows)} admissible rows; strict floor + cosine gap + smooth barrier; {time.perf_counter() - t0:.2f}s)")


def check_ph4_witness_279():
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
    Y_wit = [2 if n in set(pos_two) else -1 for n in range(N)]
    assert sum(Y_wit) == 0 and all(2 + y - y * y == 0 for y in Y_wit)

    Q, Rdist, Ddist = collision_data(A, N, h)
    assert all(Q[n] == Fraction(Rdist[n]) + Ddist[n] for n in range(N))
    assert all(d >= 0 for d in Ddist)
    assert sum(Q) == Fraction(K ** h, factorial(h))
    assert sum(Rdist) == comb(K, h)
    Delta = Fraction(K ** h, factorial(h)) - comb(K, h)
    assert Delta == Fraction(280, 3)
    assert sum(Ddist) == Delta
    assert sum(d ** 2 for d in Ddist) >= S2_partition(K, h)
    assert min(Q) == 0 and max(Q) == 4
    # Support localization check at the 4-representation residues.
    assert all(Ddist[n] == 0 for n in range(N) if Rdist[n] == 4)
    assert max(Ddist) <= 3

    # Positivity obstruction: Q(n0) = 0 forces Q >= Y + 2 impossible for every Y in {-1,2}^N.
    zero_res = [n for n in range(N) if Q[n] == 0]
    assert len(zero_res) == 20
    assert all(q >= 1 for q in [Fraction(y) + 2 for y in (-1, 2)])  # Y+2 >= 1
    # Explicit witness failure of the phase-sensitive collision inequality.
    D_wit = [Q[n] - Y_wit[n] - 2 for n in range(N)]
    neg_idx = [n for n in range(N) if D_wit[n] < 0]
    assert len(neg_idx) == 112
    assert min(D_wit) == -4 and max(D_wit) == 3
    assert sum(D_wit) == Fraction(-302, 3)
    # Exact phase-sensitive overlap on the witness vs projected formula 2 - Delta/N.
    overlap_wit = sum(Fraction(Y_wit[n]) * Q[n] for n in range(N)) / N
    assert overlap_wit == Fraction(-509, 1674)
    delta = Delta / N
    projected = 2 - delta
    assert overlap_wit < 0 < projected
    b_dist = sum(d ** 2 for d in Ddist) / N - delta ** 2
    assert b_dist >= S2_partition(K, h) / N - delta ** 2
    print(
        f"[PH4] PASS (N=279 K=14 h=3: Q has {len(zero_res)} zeros; D_wit has {len(neg_idx)} negative coords, "
        f"min={min(D_wit)}; overlap_wit={overlap_wit} < 0 < 2-delta={projected}; b_dist={b_dist}; {time.perf_counter() - t0:.2f}s)"
    )


def main():
    t_all = time.perf_counter()
    check_ast()
    check_ph1_combinatorics()
    check_ph2_synthetic_identities()
    check_ph3_parameter_rows()
    check_ph4_witness_279()
    print(f"ALL SUITES [AST], [PH1]--[PH4] PASSED in {time.perf_counter() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
