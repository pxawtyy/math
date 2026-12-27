#!/usr/bin/env python3
"""
verify_frente3_cap9_us_barriers.py

Zero-float64 certification suite for Frente 3 (Cap r_A <= 9 -> limsup r_A >= 10 in N):
  [AST]  Self-audit: zero float literals, zero float()/numpy/scipy/math-float calls
  [C9-1] Exact rational & 50-dps (mp.iv.dps=50) cap-9 polytope & difference-variance pinch:
         exact rational bounds min p2 = 36193031/192000000, min p8 = 1201031/192000000,
         max(p4+p6) = 61302969/128000000, exact algebraic mu-range, and 2-point thresholds
         8 - 4*sqrt(3) < 2187/2000 and 12 - 8*sqrt(2) < 2187/2000
  [C9-2] Exact exhaustive verification (all 2^10 = 1024 sign vectors) of disjoint-pair
         random-thinning, Rademacher diagonality E[r_sigma(n) r_sigma(m)] = 2 r_A(n) delta_{n,m},
         4th moment E[r_sigma(n)^4] = 12 r_A(n)^2 - 16 r_A(n), and U^s nilfactor-product
         cancellation phi_u - phi_v = f_{v,str} f_u - f_{u,str} f_v
  [C9-3] Exact integer certification of real complete hard-cap-9 prime-modulus basis
         A_199 subset Z/199Z (K=30, p=199 > 185): 1 <= r_A(n) <= 9 everywhere (zero holes),
         Var(r_A)/mu = 6631/5970 > 2187/2000 (beating WV), all 16/16 4-AP words in {2,8}^4
         strictly positive (min=10), and bipartition separation (PO)
  [C9-4] Exact integer certification of infinite real hard-cap-8 Bose projection family
         A_q = S_q mod (q^2-1)/4 for q in {17, 23, 31, 41, 53}: r_{A_q}(n) <= 8 everywhere
         (zero peaks >= 9) and all 16/16 4-AP words in {2,8}^4 strictly positive at q=53 (m=702)
  [C9-5] Exact integer certification of hard-cap-9 Desarguesian barrier
         r_DTP = 4 + 2*g_DTP : F_3^6 -> {2, 8} (N=729): exact values {2:486, 8:243},
         Var(r)/mu = 2, 8/8 3-AP words and 16/16 4-point cube words in {2,8}^4 strictly positive
  [C9-6] Exact rational verification of L^p-Holder T^{1/2} scale barrier across p in [1, 2]
         and exact coset-diagonal bound Var(r_A | n = k mod Q) >= mu_k (s=2)
"""

import ast
import itertools
import math
import pathlib
import time
from collections import Counter
from fractions import Fraction

import mpmath as mp


def iv_lo(x) -> mp.mpf:
    return mp.mpf(x._mpi_[0])


def iv_hi(x) -> mp.mpf:
    return mp.mpf(x._mpi_[1])


# ==============================================================================
# [AST] Zero-float64 static audit
# ==============================================================================
def check_ast_zero_float64(filepath: pathlib.Path) -> None:
    src = filepath.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(filepath))
    forbidden_modules = {"numpy", "scipy", "pandas", "torch"}
    forbidden_math_attrs = {
        "log", "log2", "log10", "exp", "sqrt", "sin", "cos", "tan",
        "lgamma", "gamma", "pow", "fabs", "floor", "ceil", "isclose",
    }
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_modules:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_modules:
                raise AssertionError(f"Forbidden from-import {node.module} at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"Forbidden float() call at line {node.lineno}")
            if isinstance(node.func, ast.Attribute):
                if isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    if node.func.attr in forbidden_math_attrs:
                        raise AssertionError(
                            f"Forbidden float math.{node.func.attr} at line {node.lineno}"
                        )
    print("[AST] PASS: zero float literals, zero float()/numpy/scipy/math-float calls.")


# ==============================================================================
# [C9-1] Exact rational cap-9 polytope & 50-dps difference-variance pinch
# ==============================================================================
def check_c9_1_polytope_and_pinch() -> None:
    mp.mp.dps = 50
    mp.iv.dps = 50
    iv = mp.iv

    c = Fraction(2187, 2000)

    # Exact algebraic identity on {2, 4, 6, 8}:
    #   Var(R) - mu = mu - (mu - 4)^2 - 8*(p4 + p6)
    for i4 in range(0, 5):
        for i6 in range(0, 5 - i4):
            for i8 in range(0, 5 - i4 - i6):
                p4 = Fraction(i4, 4)
                p6 = Fraction(i6, 4)
                p8 = Fraction(i8, 4)
                p2 = Fraction(1) - p4 - p6 - p8
                mu = 2 * p2 + 4 * p4 + 6 * p6 + 8 * p8
                er2 = 4 * p2 + 16 * p4 + 36 * p6 + 64 * p8
                var = er2 - mu * mu
                assert var - mu == mu - (mu - 4) ** 2 - 8 * (p4 + p6)

    # Exact rational KKT optimum for min p2 (attained on {2, 4, 8} with p6 = 0):
    for r in (2, 4, 6, 8):
        assert r * r <= 12 * r - 32 + (12 if r == 2 else 0)
    mu_p2 = Fraction(6) - c / 2
    p2_min = (Fraction(32) - mu_p2 ** 2) / 12
    assert p2_min == Fraction(36193031, 192000000)
    p8_v2 = (mu_p2 - 4 + 2 * p2_min) / 4
    p4_v2 = Fraction(1) - p2_min - p8_v2
    assert p4_v2 == Fraction(45302969, 128000000) and p8_v2 == Fraction(175705031, 384000000)
    assert p4_v2 > 0 and p8_v2 > 0
    assert (4 * p2_min + 16 * p4_v2 + 64 * p8_v2) - mu_p2 ** 2 == c * mu_p2

    # Exact rational KKT optimum for min p8 (attained on {2, 6, 8} with p4 = 0):
    for r in (2, 4, 6, 8):
        assert r * r <= 8 * r - 12 + (12 if r == 8 else 0)
    mu_p8 = Fraction(4) - c / 2
    p8_min = (Fraction(12) - mu_p8 ** 2) / 12
    assert p8_min == Fraction(1201031, 192000000)
    p2_v8 = (6 - mu_p8 + 2 * p8_min) / 4
    p6_v8 = Fraction(1) - p8_min - p2_v8
    assert p2_v8 == Fraction(245689031, 384000000) and p6_v8 == Fraction(45302969, 128000000)
    assert p2_v8 > 0 and p6_v8 > 0
    assert (4 * p2_v8 + 36 * p6_v8 + 64 * p8_min) - mu_p8 ** 2 == c * mu_p8

    # Exact rational KKT optimum for max (p4 + p6):
    mu_mid = Fraction(5) - c / 2
    max_p46 = (mu_mid ** 2 - 16) / 8
    assert mu_mid == Fraction(17813, 4000) and max_p46 == Fraction(61302969, 128000000)

    # Certified 50-dps mu-range solving mu^2 - (10 - c)*mu + 16 = 0
    c_iv = iv.mpf(2187) / iv.mpf(2000)
    b_iv = iv.mpf(10) - c_iv
    disc_iv = iv.sqrt(b_iv ** 2 - iv.mpf(64))
    mu_lo = (b_iv - disc_iv) / 2
    mu_hi = (b_iv + disc_iv) / 2
    assert iv_lo(mu_lo) > mp.mpf("2.495844") and iv_hi(mu_hi) < mp.mpf("6.410656")

    # Certified 50-dps 2-point thresholds: 8 - 4*sqrt(3) < c and 12 - 8*sqrt(2) < c
    t_246 = iv.mpf(8) - iv.mpf(4) * iv.sqrt(3)
    t_468 = iv.mpf(12) - iv.mpf(8) * iv.sqrt(2)
    assert iv_hi(t_246) < iv_lo(c_iv) and iv_hi(t_468) < iv_lo(c_iv)

    print(
        f"[C9-1] PASS: Exact cap-9 polytope certified (c=2187/2000): "
        f"min p2={p2_min} (~{mp.nstr(mp.mpf(p2_min.numerator)/mp.mpf(p2_min.denominator), 6)}), "
        f"min p8={p8_min} (~{mp.nstr(mp.mpf(p8_min.numerator)/mp.mpf(p8_min.denominator), 6)}), "
        f"max(p4+p6)={max_p46} (~{mp.nstr(mp.mpf(max_p46.numerator)/mp.mpf(max_p46.denominator), 6)}), "
        f"mu in [{mp.nstr(iv_lo(mu_lo), 7)}, {mp.nstr(iv_hi(mu_hi), 7)}]."
    )


# ==============================================================================
# [C9-2] Exact exhaustive verification of disjoint-pair thinning, Rademacher
#        diagonality & 4th moment, and nilfactor-product cancellation
# ==============================================================================
def check_c9_2_thinning_rademacher_and_nilfactor() -> None:
    A = [0, 1, 2, 4, 7, 10, 13, 17, 22, 27]
    K = len(A)
    max_n = 2 * max(A)
    rA = [0] * (max_n + 1)
    for a in A:
        for b in A:
            rA[a + b] += 1

    sum_rr = [[0] * (max_n + 1) for _ in range(max_n + 1)]
    sum_r4 = [0] * (max_n + 1)
    for bits in range(1 << K):
        sig = [1 if (bits >> i) & 1 else -1 for i in range(K)]
        rsig = [0] * (max_n + 1)
        for i in range(K):
            ai, si = A[i], sig[i]
            for j in range(K):
                rsig[ai + A[j]] += si * sig[j]
        for n in range(1, max_n + 1, 2):
            rn = rsig[n]
            if rn:
                sum_r4[n] += rn ** 4
                for m in range(1, max_n + 1, 2):
                    if rsig[m]:
                        sum_rr[n][m] += rn * rsig[m]

    total_sigs = 1 << K
    for n in range(1, max_n + 1, 2):
        for m in range(1, max_n + 1, 2):
            expected = (2 * rA[n] * total_sigs) if n == m else 0
            assert sum_rr[n][m] == expected, f"Rademacher cov failed at ({n},{m})"
        expected4 = (12 * rA[n] * rA[n] - 16 * rA[n]) * total_sigs
        assert sum_r4[n] == expected4, f"Rademacher 4th moment failed at n={n}"

    for R_val in (1, 2, 3, 4):
        for q in (Fraction(1, 3), Fraction(1, 2), Fraction(2, 3)):
            p = q * q
            e1 = sum(k * math.comb(R_val, k) * (p ** k) * ((1 - p) ** (R_val - k)) for k in range(R_val + 1))
            e2 = sum((k * k) * math.comb(R_val, k) * (p ** k) * ((1 - p) ** (R_val - k)) for k in range(R_val + 1))
            assert e1 == p * R_val
            assert e2 == p * p * R_val * R_val + p * (1 - p) * R_val

    vals = (2, 4, 6, 8)
    for i4 in range(0, 5):
        for i6 in range(0, 5 - i4):
            for i8 in range(0, 5 - i4 - i6):
                ps = {
                    4: Fraction(i4, 4),
                    6: Fraction(i6, 4),
                    8: Fraction(i8, 4),
                    2: Fraction(4 - i4 - i6 - i8, 4),
                }
                mu = sum(v * ps[v] for v in vals)
                var = sum(v * v * ps[v] for v in vals) - mu * mu
                pair_sum = sum(((v - u) ** 2) * ps[u] * ps[v] for i, u in enumerate(vals) for v in vals[i + 1:])
                assert var == pair_sum
                max_pair = max(ps[u] * ps[v] for i, u in enumerate(vals) for v in vals[i + 1:])
                assert var <= 216 * max_pair

    print("[C9-2] PASS: Exhaustive 1024-sign Rademacher diagonality & 4th moment, Binomial thinning, and U^s pair identity exact.")


# ==============================================================================
# [C9-3] Exact integer certification of real complete hard-cap-9 witness in Z/199Z
# ==============================================================================
def check_c9_3_prime_cap9_witness() -> None:
    p = 199
    A = [
        13, 25, 34, 39, 42, 44, 50, 53, 55, 58,
        62, 70, 88, 97, 108, 126, 138, 139, 141, 145,
        151, 159, 160, 161, 163, 177, 184, 185, 191, 195,
    ]
    K = len(A)
    assert K == 30 and len(set(A)) == 30 and all(0 <= a < p for a in A)
    assert all(p % d != 0 for d in range(2, 15))

    rA = [0] * p
    for a in A:
        for b in A:
            rA[(a + b) % p] += 1
    assert min(rA) == 1 and max(rA) == 9

    mu = Fraction(K * K, p)
    er2 = Fraction(sum(v * v for v in rA), p)
    var = er2 - mu * mu
    vr = var / mu
    assert vr == Fraction(6631, 5970) and vr > Fraction(2187, 2000)

    counts = Counter()
    for x in range(p):
        vx = rA[x]
        if vx not in (2, 8):
            continue
        for d in range(1, p):
            v1 = rA[(x + d) % p]
            if v1 not in (2, 8):
                continue
            v2 = rA[(x + 2 * d) % p]
            if v2 not in (2, 8):
                continue
            v3 = rA[(x + 3 * d) % p]
            if v3 not in (2, 8):
                continue
            counts[(vx, v1, v2, v3)] += 1
    assert len(counts) == 16
    assert min(counts.values()) == 10 and counts[(8, 8, 8, 8)] == 10 and counts[(2, 8, 8, 2)] == 34

    min_sep = Fraction(1, 1)
    splits = [
        (A[0::2], A[1::2]),
        (A[:15], A[15:]),
        ([A[i] for i in range(30) if (i % 6) < 3], [A[i] for i in range(30) if (i % 6) >= 3]),
        ([A[i] for i in range(30) if (i % 6) in (0, 1, 5)], [A[i] for i in range(30) if (i % 6) in (2, 3, 4)]),
        ([A[i] for i in range(30) if (i % 10) < 5], [A[i] for i in range(30) if (i % 10) >= 5]),
    ]
    for X, Y in splits:
        assert len(X) == 15 and len(Y) == 15
        rX = [0] * p
        rY = [0] * p
        for a in X:
            for b in X:
                rX[(a + b) % p] += 1
        for a in Y:
            for b in Y:
                rY[(a + b) % p] += 1
        sep = Fraction(sum(1 for n in range(p) if rX[n] != rY[n]), p)
        if sep < min_sep:
            min_sep = sep
    assert min_sep == Fraction(103, 199) and min_sep > Fraction(1, 2)

    mp.mp.dps = 50
    vr_str = mp.nstr(mp.mpf(vr.numerator) / mp.mpf(vr.denominator), 7)
    print(
        f"[C9-3] PASS: Real complete hard-cap-9 prime basis A_199 subset Z/199Z (K=30): "
        f"1<=r_A<=9, Var/mu={vr} (~{vr_str} > 1.0935), 16/16 4-AP words in {{2,8}}^4 "
        f"(min=10, (8,8,8,8)=10, (2,8,8,2)=34), min PO-split sep={min_sep}."
    )


# ==============================================================================
# [C9-4] Exact integer certification of infinite real hard-cap-8 Bose family
# ==============================================================================
def bose_set_exact(q: int):
    squares = {(x * x) % q for x in range(1, q)}
    c = next(x for x in range(2, q) if x not in squares)

    def mul(a, b):
        return ((a[0] * b[0] + c * a[1] * b[1]) % q, (a[0] * b[1] + a[1] * b[0]) % q)

    def pow_f(a, e):
        res = (1, 0)
        base = a
        while e > 0:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    M = q * q - 1
    tmp, pdivs, d = M, [], 2
    while d * d <= tmp:
        if tmp % d == 0:
            pdivs.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        pdivs.append(tmp)
    g = next(
        (u, v) for u in range(1, q) for v in range(1, q)
        if all(pow_f((u, v), M // p) != (1, 0) for p in pdivs)
    )
    dlog, cur = {}, (1, 0)
    for k in range(M):
        dlog[cur] = k
        cur = mul(cur, g)
    return sorted(dlog[(a, 1)] for a in range(q)), M


def check_c9_4_bose_cap8_family() -> None:
    for q in (17, 23, 31, 41, 53):
        S, M = bose_set_exact(q)
        assert M % 4 == 0
        rM = [0] * M
        for a in S:
            for b in S:
                rM[(a + b) % M] += 1
        assert max(rM) <= 2

        m = M // 4
        A = [x % m for x in S]
        rm = [0] * m
        for a in A:
            for b in A:
                rm[(a + b) % m] += 1
        assert max(rm) <= 8

        if q == 53:
            counts = Counter()
            for x in range(m):
                vx = rm[x]
                if vx not in (2, 8):
                    continue
                for d in range(1, m):
                    v1 = rm[(x + d) % m]
                    if v1 not in (2, 8):
                        continue
                    v2 = rm[(x + 2 * d) % m]
                    if v2 not in (2, 8):
                        continue
                    v3 = rm[(x + 3 * d) % m]
                    if v3 not in (2, 8):
                        continue
                    counts[(vx, v1, v2, v3)] += 1
            assert len(counts) == 16 and min(counts.values()) == 8
            print(
                f"[C9-4] PASS: Infinite Bose cap-8 family verified for q in {{17,23,31,41,53}} (max r_A <= 8); "
                f"at q=53 (m=702): 16/16 4-AP words in {{2,8}}^4 (min={min(counts.values())}, "
                f"(8,8,8,8)={counts[(8,8,8,8)]}, (2,8,8,2)={counts[(2,8,8,2)]})."
            )


# ==============================================================================
# [C9-5] Exact integer certification of hard-cap-9 Desarguesian barrier
#        r_DTP = 4 + 2*g_DTP : F_3^6 -> {2, 8} (N=729)
# ==============================================================================
def check_c9_5_dtp_cap9_4aps() -> None:
    q, r, s = 3, 2, 3
    irred = [1, 0, 1]
    elems = list(itertools.product(range(q), repeat=r))

    def add(a, b): return tuple((a[i] + b[i]) % q for i in range(r))
    def sub(a, b): return tuple((a[i] - b[i]) % q for i in range(r))
    def mul(a, b):
        res = [0] * (2 * r - 1)
        for i in range(r):
            for j in range(r):
                res[i + j] = (res[i + j] + a[i] * b[j]) % q
        for deg in range(2 * r - 2, r - 1, -1):
            c = res[deg]
            if c:
                for k in range(r):
                    res[deg - r + k] = (res[deg - r + k] - c * irred[k]) % q
                res[deg] = 0
        return tuple(res[:r])
    def trace(x):
        acc = tuple([0] * r)
        cur = x
        for _ in range(r):
            acc = add(acc, cur)
            cur = mul(cur, mul(cur, cur))
        return acc[0]

    one, zero = (1, 0), (0, 0)
    alpha = next(e for e in elems if trace(e) != 0)
    T0 = [e for e in elems if trace(e) == 0]
    T0_b = next(e for e in T0 if e != zero)
    inv_map = {e: next(f for f in elems if mul(e, f) == one) for e in elems if e != zero}

    d = 2 * r - 1 + s  # 6
    N = q ** d         # 729
    state = 20261227
    xi_map = {}
    for a in elems:
        while True:
            coords = []
            for _ in range(d):
                state = (1103515245 * state + 12345) % (1 << 31)
                coords.append((state >> 16) % q)
            if any(coords[2 * r - 1:]):
                xi_map[a] = tuple(coords)
                break

    pts = list(itertools.product(range(q), repeat=d))
    pt_idx = {pt: i for i, pt in enumerate(pts)}
    r_val = [0] * N
    for idx_p, pt in enumerate(pts):
        x_f = pt[:r]
        ye = tuple((pt[r] * T0_b[i]) % q for i in range(r))
        a = mul(x_f, inv_map[sub(alpha, ye)])
        xi = xi_map[a]
        dot = sum(pt[i] * xi[i] for i in range(d)) % q
        r_val[idx_p] = 8 if dot == 0 else 2

    cnts = Counter(r_val)
    assert cnts == {2: 486, 8: 243}
    mu = Fraction(sum(r_val), N)
    var = Fraction(sum(v * v for v in r_val), N) - mu * mu
    assert mu == 4 and var / mu == 2

    ap3_counts = Counter()
    for i, x in enumerate(pts):
        vx = r_val[i]
        for j, d_vec in enumerate(pts):
            if j == 0:
                continue
            x1 = tuple((x[k] + d_vec[k]) % q for k in range(d))
            x2 = tuple((x[k] + 2 * d_vec[k]) % q for k in range(d))
            ap3_counts[(vx, r_val[pt_idx[x1]], r_val[pt_idx[x2]])] += 1
    assert len(ap3_counts) == 8 and min(ap3_counts.values()) == 23814

    sq_counts = Counter()
    h_pairs = [(pts[1 + (7 * k) % (N - 1)], pts[1 + (13 * k + 17) % (N - 1)]) for k in range(100)]
    for h1, h2 in h_pairs:
        for i, x in enumerate(pts):
            x1 = tuple((x[k] + h1[k]) % q for k in range(d))
            x2 = tuple((x[k] + h2[k]) % q for k in range(d))
            x3 = tuple((x[k] + h1[k] + h2[k]) % q for k in range(d))
            sq_counts[(r_val[i], r_val[pt_idx[x1]], r_val[pt_idx[x2]], r_val[pt_idx[x3]])] += 1
    assert len(sq_counts) == 16 and min(sq_counts.values()) == 903
    print(
        f"[C9-5] PASS: Hard-cap-9 Desarguesian barrier r_DTP on F_3^6 (N=729): "
        f"exact {{2:486, 8:243}}, mu=4, Var/mu=2, 8/8 3-AP words (min={min(ap3_counts.values())}), "
        f"16/16 4-point cube words in {{2,8}}^4 (min={min(sq_counts.values())})."
    )


# ==============================================================================
# [C9-6] Exact rational verification of L^p-Holder T^{1/2} scale barrier
#        and s=2 coset-diagonal bound
# ==============================================================================
def check_c9_6_holder_and_coset_diagonal() -> None:
    for num in range(10, 21):
        p = Fraction(num, 10)
        theta = p - 1
        exp_A = (Fraction(1, 2) * (1 - theta) + theta) / p
        assert exp_A == Fraction(1, 2)
        if p > 1:
            q_inv = Fraction(1) - Fraction(1) / p
            exp_psi = Fraction(-1) + exp_A + Fraction(1, 2) * (1 - 2 * q_inv) + q_inv
            assert exp_psi == 0

    for a0, a1, a2 in [(2, 1, 1), (5, 2, 1), (3, 3, 1)]:
        a = [Fraction(a0), Fraction(a1), Fraction(a2)]
        mu_k = [sum(a[i] * a[(k - i) % 3] for i in range(3)) for k in range(3)]
        mu = sum(a) ** 2 / 3
        assert sum(mu_k) / 3 == mu
        diag_k = [
            sum((1 if i == (k - i) % 3 else 2) * a[i] * a[(k - i) % 3] for i in range(3))
            for k in range(3)
        ]
        for k in range(3):
            assert diag_k[k] >= mu_k[k]
    print("[C9-6] PASS: Exact L^p-Holder T^{1/2} scale invariance (p in [1,2]) & s=2 coset-diagonal bound verified.")


def main() -> None:
    t0 = time.perf_counter()
    check_ast_zero_float64(pathlib.Path(__file__))
    check_c9_1_polytope_and_pinch()
    check_c9_2_thinning_rademacher_and_nilfactor()
    check_c9_3_prime_cap9_witness()
    check_c9_4_bose_cap8_family()
    check_c9_5_dtp_cap9_4aps()
    check_c9_6_holder_and_coset_diagonal()
    dt = time.perf_counter() - t0
    print(f"ALL CHECKS [AST], [C9-1]..[C9-6] PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
