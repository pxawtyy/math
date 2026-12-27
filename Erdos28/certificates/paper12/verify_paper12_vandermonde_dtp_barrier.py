#!/usr/bin/env python3
"""
verify_paper12_vandermonde_dtp_barrier.py

Zero-float64 certification suite for Paper 12 (Regime II — Frente 1):
  [AST]  Self-audit: zero float literals, zero float()/numpy/scipy/math-float calls
  [VD1]  Exact Vandermonde baseline identities (even h=4..32 & odd h=3..33)
         + finite Parseval-Vandermonde & cap-4 budget verification on Z/59Z
  [VD2]  Exact finite combinatorial verification of all 4 collision injections (incl. d=0):
         even 2j-in-even, odd (2j+1)-in-even (shared-atom), odd (2j+1)-in-odd,
         even 2j-in-odd (shared-atom)
  [VD3]  Certified 50-dps mpmath.iv bounds (with mp.iv.dps = 50) for:
         (a) Full additive energy cage E_k(A)/(k! K^k) = 1 + err up to k = h - 3
         (b) Uniform exponential Gabor delocalization |S cap (S+zeta)| <= exp(-gamma*h)*M
             for both even h (12, 20, 40, 100, 200) and odd h (13, 21, 41, 101)
  [VD4]  Exact integer verification of Desarguesian trace partition & dual transversality
         on F_{q^r} x T_0 for (q,r) in {(3,2), (3,3), (5,2)} (incl. zero 3-torsion q=5)
  [VD5]  Exact integer Z[omega] DFT certification of g_DTP on F_3^6 (r=2, s=3, N=729):
         values {-1,+2}, moments (0,2,2,6), 100% L2 mass on S, exact E(S) & Gabor overlaps,
         plus exact Parseval transversality identity on G / W_a^perp
  [VD6]  Certified 50-dps mpmath.iv Hermite energy spectrum of threshold g(X) in {-1,+2}
         for multilinear prime-field barrier g_{M-DTP} (t_star, rho_inf, levels k=1..8)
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
# [AST] Zero-float64 static audit of this file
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
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            root = node.module.split(".")[0]
            if root in forbidden_modules:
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
# [VD1] Exact Vandermonde baseline identities + finite cyclic Parseval check
# ==============================================================================
def check_vd1_vandermonde() -> None:
    for m in range(2, 17):
        lhs = sum(math.comb(m, r) ** 2 for r in range(m))
        rhs = math.comb(2 * m, m) - 1
        assert lhs == rhs, f"Even Vandermonde failed at m={m}"
    for m in range(1, 17):
        lhs = sum(math.comb(m + 1, r + 1) * math.comb(m, r) for r in range(m))
        rhs = math.comb(2 * m + 1, m) - 1
        assert lhs == rhs, f"Odd Vandermonde failed at m={m}"

    # Finite exact cyclic check for h=4 (m=2) on A subset Z/59Z:
    N = 59
    A = [0, 1, 4, 11, 19, 26, 38, 45, 52]
    m = 2
    m_subs = list(itertools.combinations(A, m))
    fm = [0] * N
    for T in m_subs:
        fm[sum(T) % N] += 1
    conv_sum = [0] * N
    Dm = [0] * N
    for x in range(N):
        if fm[x]:
            for y in range(N):
                if fm[y]:
                    conv_sum[(x + y) % N] += fm[x] * fm[y]
                    Dm[(x - y) % N] += fm[x] * fm[y]
    lhs_p = sum(v * v for v in Dm)
    rhs_p = sum(v * v for v in conv_sum)
    assert lhs_p == rhs_p

    K = len(A)
    Dm_r = [[0] * N for _ in range(m + 1)]
    for T1 in m_subs:
        s1 = sum(T1) % N
        set1 = set(T1)
        for T2 in m_subs:
            r = len(set1 - set(T2))
            Dm_r[r][(s1 - sum(T2)) % N] += 1
    for d in range(N):
        assert sum(Dm_r[r][d] for r in range(m + 1)) == Dm[d]
    c1 = [0] * N
    for a in A:
        for b in A:
            if a != b:
                c1[(a - b) % N] += 1
    mult1 = math.comb(K - 2, m - 1)
    for d in range(N):
        assert Dm_r[1][d] == mult1 * c1[d]
    assert lhs_p >= sum(sum(v * v for v in Dm_r[r]) for r in range(m + 1))

    # Exact rational cap-4 budget identity: Var(R) - mu = -(mu - 2)^2 - 2*(p_2 + p_3) <= 0
    for p2_num in range(0, 5):
        for p3_num in range(0, 5 - p2_num):
            for p4_num in range(0, 5 - p2_num - p3_num):
                p2 = Fraction(p2_num, 4)
                p3 = Fraction(p3_num, 4)
                p4 = Fraction(p4_num, 4)
                p1 = Fraction(1) - p2 - p3 - p4
                mu = p1 + 2 * p2 + 3 * p3 + 4 * p4
                er2 = p1 + 4 * p2 + 9 * p3 + 16 * p4
                var = er2 - mu * mu
                assert var - mu == -(mu - 2) ** 2 - 2 * (p2 + p3)
                assert var - mu <= 0

    print("[VD1] PASS: Exact even/odd Vandermonde (h<=33), Z/59Z Parseval decomposition & cap-4 budget identity.")


# ==============================================================================
# [VD2] Exact combinatorial verification of all 4 disjoint-collision injections
# ==============================================================================
def check_vd2_injections() -> None:
    # (1) Even k=2j (j=2, k=4) inside even h (c_{j,j}, ALL d in G incl. d=0)
    S1_e, S2_e, ext_e = {1, 2, 10, 11}, {3, 4, 8, 9}, {30, 70}
    assert sum(S1_e) == sum(S2_e) and S1_e.isdisjoint(S2_e)
    A_e = sorted(S1_e | S2_e)
    by_d_ee = {}
    for X in itertools.combinations(A_e, 2):
        sX = set(X)
        for Y in itertools.combinations(A_e, 2):
            sY = set(Y)
            if sX.isdisjoint(sY):
                by_d_ee.setdefault(sum(X) - sum(Y), []).append((sX, sY))
    cnt_ee = 0
    for lst in by_d_ee.values():
        for i in range(len(lst)):
            for l in range(len(lst)):
                if i == l:
                    continue
                X1, Y1 = lst[i]
                X2, Y2 = lst[l]
                if (X1 | Y2 == S1_e and X2 | Y1 == S2_e) or (X1 | Y2 == S2_e and X2 | Y1 == S1_e):
                    cnt_ee += 1
    assert cnt_ee == 2 * (math.comb(4, 2) ** 2)

    # (2) Odd k=2j+1 (j=1, k=3) inside even h via shared-atom Y_i' = Y_i U {a}
    S1_o, S2_o, ext_o = {1, 4, 10}, {2, 5, 8}, {20, 30, 50}
    assert sum(S1_o) == sum(S2_o) and S1_o.isdisjoint(S2_o)
    A_o = sorted(S1_o | S2_o | ext_o)
    by_d_oe = {}
    for X in itertools.combinations(A_o, 2):
        sX = set(X)
        for Y in itertools.combinations(A_o, 2):
            sY = set(Y)
            if sX.isdisjoint(sY):
                by_d_oe.setdefault(sum(X) - sum(Y), []).append((sX, sY))
    cnt_oe = 0
    for lst in by_d_oe.values():
        for i in range(len(lst)):
            for l in range(len(lst)):
                if i == l:
                    continue
                X1, Y1p = lst[i]
                X2, Y2p = lst[l]
                interY = Y1p & Y2p
                if len(interY) == 1 and X1.isdisjoint(X2):
                    a = next(iter(interY))
                    Y1, Y2 = Y1p - {a}, Y2p - {a}
                    if (X1 | Y2 == S1_o and X2 | Y1 == S2_o) or (X1 | Y2 == S2_o and X2 | Y1 == S1_o):
                        cnt_oe += 1
    assert cnt_oe == 2 * (math.comb(3, 1) ** 2) * len(ext_o)

    # (3) Odd k=2j+1 (j=1, k=3) inside odd h (c_{j+1, j})
    A_oo = sorted(S1_o | S2_o)
    by_d_oo = {}
    for X in itertools.combinations(A_oo, 2):
        sX = set(X)
        for Y in itertools.combinations(A_oo, 1):
            sY = set(Y)
            if sX.isdisjoint(sY):
                by_d_oo.setdefault(sum(X) - sum(Y), []).append((sX, sY))
    cnt_oo = 0
    for lst in by_d_oo.values():
        for i in range(len(lst)):
            for l in range(len(lst)):
                if i == l:
                    continue
                X1, Y1 = lst[i]
                X2, Y2 = lst[l]
                if (X1 | Y2 == S1_o and X2 | Y1 == S2_o) or (X1 | Y2 == S2_o and X2 | Y1 == S1_o):
                    cnt_oo += 1
    assert cnt_oo == 2 * (math.comb(3, 1) ** 2)

    # (4) Even k=2j (j=2, k=4) inside odd h via shared-atom X_i' = X_i U {a}
    A_eo = sorted(S1_e | S2_e | ext_e)
    by_d_eo = {}
    for X in itertools.combinations(A_eo, 3):
        sX = set(X)
        for Y in itertools.combinations(A_eo, 2):
            sY = set(Y)
            if sX.isdisjoint(sY):
                by_d_eo.setdefault(sum(X) - sum(Y), []).append((sX, sY))
    cnt_eo = 0
    for lst in by_d_eo.values():
        for i in range(len(lst)):
            for l in range(len(lst)):
                if i == l:
                    continue
                X1p, Y1 = lst[i]
                X2p, Y2 = lst[l]
                interX = X1p & X2p
                if len(interX) == 1 and Y1.isdisjoint(Y2):
                    a = next(iter(interX))
                    X1, X2 = X1p - {a}, X2p - {a}
                    if (X1 | Y2 == S1_e and X2 | Y1 == S2_e) or (X1 | Y2 == S2_e and X2 | Y1 == S1_e):
                        cnt_eo += 1
    assert cnt_eo == 2 * (math.comb(4, 2) ** 2) * len(ext_e)

    print(
        f"[VD2] PASS: All 4 collision injections exact (incl. d=0): "
        f"ee={cnt_ee}, oe={cnt_oe}, oo={cnt_oo}, eo={cnt_eo}."
    )


# ==============================================================================
# [VD3] Certified 50-dps mpmath.iv bounds for moment cage & uniform Gabor
# ==============================================================================
def disjoint_bound_frac(h: int, s: int) -> Fraction:
    """Exact rational upper bound on E_s^{non-triv, disjoint}(A) / K^s (incl. d=0)."""
    if h % 2 == 0:
        m = h // 2
        if s % 2 == 0:
            j = s // 2
            assert 1 <= j <= m - 1
            return Fraction(
                (math.factorial(j) ** 4) * (math.factorial(m - j) ** 2),
                math.factorial(m) ** 2,
            )
        j = (s - 1) // 2
        assert 0 <= j <= m - 2
        return Fraction(
            (math.factorial(j) ** 2) * (math.factorial(j + 1) ** 2) * (math.factorial(m - j - 1) ** 2),
            math.factorial(m) ** 2,
        )
    else:
        m = (h - 1) // 2
        if s % 2 == 1:
            j = (s - 1) // 2
            assert 0 <= j <= m - 1
            return Fraction(
                (math.factorial(j + 1) ** 2) * (math.factorial(j) ** 2) * (math.factorial(m - j) ** 2),
                math.factorial(m + 1) * math.factorial(m),
            )
        j = s // 2
        assert 1 <= j <= m - 1
        return Fraction(
            (math.factorial(j) ** 4) * (math.factorial(m - j) ** 2),
            math.factorial(m + 1) * math.factorial(m),
        )


def check_vd3_moment_cage_and_gabor() -> None:
    mp.mp.dps = 50
    mp.iv.dps = 50
    iv = mp.iv

    def frac_to_iv(q: Fraction):
        return iv.mpf(q.numerator) / iv.mpf(q.denominator)

    print("[VD3] Certified 50-dps (169-bit iv) moment cage (k = h - 3) & uniform Gabor bounds:")
    test_cases = [
        (12, 4), (13, 5), (20, 8), (21, 8),
        (40, 17), (41, 18), (100, 46), (101, 46), (200, 95),
    ]
    for h, r_opt in test_cases:
        k_t = h - 3
        err_k = Fraction(0)
        for s in range(h // 3 + 1, k_t + 1):
            Es = disjoint_bound_frac(h, s)
            mult = Fraction(
                math.factorial(k_t),
                (math.factorial(s) ** 2) * math.factorial(k_t - s),
            )
            err_k += mult * Es
        assert err_k < Fraction(1, 10), f"Moment cage error too large at h={h}: {err_k}"

        err_g = Fraction(0)
        for t1 in range(r_opt + 1):
            for t2 in range(r_opt + 1):
                k1, k2 = r_opt - t1, r_opt - t2
                s = k1 + k2
                if s <= h // 3:
                    continue
                Es = disjoint_bound_frac(h, s)
                mult = Fraction(
                    math.factorial(r_opt) ** 2,
                    (math.factorial(k1) ** 2) * math.factorial(t1)
                    * (math.factorial(k2) ** 2) * math.factorial(t2),
                )
                err_g += mult * Es
        assert err_g < Fraction(1, 1), f"Gabor error >= 1 at h={h}, r={r_opt}"

        one_plus = frac_to_iv(Fraction(1, 1) + err_g)
        markov = (iv.mpf(math.factorial(r_opt)) ** 2) * one_plus / (iv.mpf(h) ** (2 * r_opt))
        rate = -iv.log(markov) / iv.mpf(h)
        gain = rate - iv.mpf(1)
        assert iv_lo(gain) > 0, f"Rate did not beat e^-h at h={h}"
        print(
            f"  h={h:3d}: E_{k_t:3d}/({k_t:3d}! K^{k_t:3d}) <= 1 + {mp.nstr(iv_hi(frac_to_iv(err_k)), 5):>10s} | "
            f"r={r_opt:2d}, err_g <= {mp.nstr(iv_hi(frac_to_iv(err_g)), 5):>8s} | "
            f"rate >= {mp.nstr(iv_lo(rate), 7)} (gain over M: exp(-{mp.nstr(iv_lo(gain), 7)}*h))"
        )
    print("[VD3] PASS: All even & odd h moment cages and uniform Gabor rates certified at 50 dps.")


# ==============================================================================
# [VD4] Exact integer Desarguesian trace partition & dual transversality
# ==============================================================================
def build_field_Fq_r(q: int, r: int, irred: list[int]):
    elems = list(itertools.product(range(q), repeat=r))

    def add(a, b):
        return tuple((a[i] + b[i]) % q for i in range(r))

    def sub(a, b):
        return tuple((a[i] - b[i]) % q for i in range(r))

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

    def pow_f(x, e):
        res = tuple([1] + [0] * (r - 1))
        base = x
        while e > 0:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    def trace(x):
        acc = tuple([0] * r)
        cur = x
        for _ in range(r):
            acc = add(acc, cur)
            cur = pow_f(cur, q)
        assert all(acc[i] == 0 for i in range(1, r))
        return acc[0]

    return elems, add, sub, mul, trace


def check_vd4_desarguesian() -> None:
    specs = [
        (3, 2, [1, 0, 1]),       # F_9
        (3, 3, [1, 2, 0, 1]),    # F_27
        (5, 2, [2, 0, 1]),       # F_25 (zero 3-torsion)
    ]
    for q, r, irred in specs:
        elems, add, sub, mul, trace = build_field_Fq_r(q, r, irred)
        R = len(elems)
        zero = tuple([0] * r)
        alpha = next(e for e in elems if trace(e) != 0)
        T0 = [e for e in elems if trace(e) == 0]
        Q_rep = [e for e in elems if e[0] == 0]
        assert len(T0) == q ** (r - 1) and len(Q_rep) == q ** (r - 1)

        covered = set()
        for a in elems:
            for y in T0:
                pt = (sub(mul(alpha, a), mul(a, y)), y)
                assert pt not in covered
                covered.add(pt)
        assert len(covered) == R * len(T0)

        ann_counts = Counter()
        for u in elems:
            for v in Q_rep:
                if u == zero and v == zero:
                    continue
                cnt = 0
                for a in elems:
                    diff = sub(v, mul(a, u))
                    if all(diff[i] == 0 for i in range(1, r)):
                        cnt += 1
                ann_counts[cnt] += 1
        assert set(ann_counts.keys()) == {0, q}
        assert ann_counts[q] == (R - 1) * (q ** (r - 1))

        trans_counts = Counter()
        for x in elems:
            for y in T0:
                if x == zero and y == zero:
                    continue
                cnt = sum(1 for a in elems if add(x, mul(a, y)) == zero)
                trans_counts[cnt] += 1
        assert set(trans_counts.keys()) == {0, 1}
        assert trans_counts[1] == R * (len(T0) - 1)
        print(
            f"  [VD4] q={q}, r={r} (R={R}, |V|={R * len(T0)}): "
            f"exact partition, ann_dist={dict(ann_counts)}, dual_trans={dict(trans_counts)}."
        )
    print("[VD4] PASS: Desarguesian trace partition & dual transversality (max==1) exact.")


# ==============================================================================
# [VD5] Exact Z[omega] integer DFT of g_DTP on F_3^6 (r=2, s=3, N=729)
#       + exact Parseval identity on G / W_a^perp
# ==============================================================================
def check_vd5_exact_zomega_dft() -> None:
    q, r, s = 3, 2, 3
    irred = [1, 0, 1]  # F_9
    elems, add, sub, mul, trace = build_field_Fq_r(q, r, irred)
    R = len(elems)  # 9
    one = (1, 0)
    zero = (0, 0)
    alpha = next(e for e in elems if trace(e) != 0)
    T0 = [e for e in elems if trace(e) == 0]
    T0_b = next(e for e in T0 if e != zero)

    inv_map = {}
    for e in elems:
        if e != zero:
            inv_map[e] = next(f for f in elems if mul(e, f) == one)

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
    g_int = {}
    for pt in pts:
        x_f = pt[:r]
        yc = pt[r]
        ye = tuple((yc * T0_b[i]) % q for i in range(r))
        a = mul(x_f, inv_map[sub(alpha, ye)])
        xi = xi_map[a]
        dot = sum(pt[i] * xi[i] for i in range(d)) % q
        g_int[pt] = 2 if dot == 0 else -1

    cnts = Counter(g_int.values())
    assert cnts == {-1: 486, 2: 243}
    assert sum(g_int.values()) == 0
    assert sum(v * v for v in g_int.values()) == 2 * N
    assert sum(v ** 3 for v in g_int.values()) == 2 * N
    assert sum(v ** 4 for v in g_int.values()) == 6 * N

    def z_add(u, v):
        return (u[0] + v[0], u[1] + v[1])

    def mul_w(u):
        return (-u[1], u[0] - u[1])

    def mul_w2(u):
        return (u[1] - u[0], -u[0])

    def fft_f3_exact(vec, inverse: bool = False):
        cur = list(vec)
        for axis in range(d):
            stride = q ** (d - 1 - axis)
            block = stride * q
            nxt = [(0, 0)] * N
            for base in range(0, N, block):
                for off in range(stride):
                    x0 = cur[base + off]
                    x1 = cur[base + stride + off]
                    x2 = cur[base + 2 * stride + off]
                    nxt[base + off] = z_add(z_add(x0, x1), x2)
                    if not inverse:
                        nxt[base + stride + off] = z_add(z_add(x0, mul_w2(x1)), mul_w(x2))
                        nxt[base + 2 * stride + off] = z_add(z_add(x0, mul_w(x1)), mul_w2(x2))
                    else:
                        nxt[base + stride + off] = z_add(z_add(x0, mul_w(x1)), mul_w2(x2))
                        nxt[base + 2 * stride + off] = z_add(z_add(x0, mul_w2(x1)), mul_w(x2))
            cur = nxt
        return cur

    ghat = fft_f3_exact([(g_int[pt], 0) for pt in pts], inverse=False)
    power = [a * a - a * b + b * b for (a, b) in ghat]
    assert power[0] == 0
    total_power = sum(power)
    assert total_power == 2 * N * N

    S_ind = [1 if p > 0 else 0 for p in power]
    M = sum(S_ind)
    assert M <= 2 * R * R
    assert sum(p for p, si in zip(power, S_ind) if si) == total_power

    shat = fft_f3_exact([(v, 0) for v in S_ind], inverse=False)
    spow = [(a * a - a * b + b * b, 0) for (a, b) in shat]
    ov_raw = fft_f3_exact(spow, inverse=True)
    overlaps = []
    for (a, b) in ov_raw:
        assert b == 0 and a % N == 0
        overlaps.append(a // N)
    assert overlaps[0] == M
    max_ov = max(overlaps[1:])
    E_S = sum(v * v for v in overlaps)

    # Exact Parseval verification on G / W_a^perp (Theorem E)
    A_test = [pts[0], pts[1], pts[7], pts[20], pts[40], pts[100], pts[200], pts[300], pts[500], pts[700]]
    Ha_ext = set()
    for yc in range(q):
        ye = tuple((yc * T0_b[i]) % q for i in range(r))
        xe = sub(zero, mul(one, ye))
        for zc in itertools.product(range(q), repeat=s):
            Ha_ext.add(xe + (yc,) + zc)
    assert len(Ha_ext) == 81
    Wa_ext = [
        xi for xi in pts
        if all(sum(xi[i] * h[i] for i in range(d)) % q == 0 for h in Ha_ext)
    ]
    assert len(Wa_ext) == 9
    xi0 = (1, 0, 1, 2, 1, 0)
    lhs_sub = 0
    for w in Wa_ext:
        freq = tuple((xi0[i] + w[i]) % q for i in range(d))
        re_s, om_s = 0, 0
        for pt in A_test:
            dot = sum(pt[i] * freq[i] for i in range(d)) % q
            if dot == 0:
                re_s += 1
            elif dot == 1:
                re_s -= 1
                om_s -= 1
            else:
                om_s += 1
        lhs_sub += re_s * re_s - re_s * om_s + om_s * om_s
    rhs_re, rhs_om = 0, 0
    for x in A_test:
        for y in A_test:
            diff = tuple((x[i] - y[i]) % q for i in range(d))
            if diff in Ha_ext:
                dot = sum(diff[i] * xi0[i] for i in range(d)) % q
                if dot == 0:
                    rhs_re += 1
                elif dot == 1:
                    rhs_re -= 1
                    rhs_om -= 1
                else:
                    rhs_om += 1
    assert rhs_om == 0 and lhs_sub == len(Wa_ext) * rhs_re
    print(
        f"[VD5] PASS: Exact Z[omega] DFT of g_DTP on F_3^6 (N=729): "
        f"M={M}/729 (100% L2), max_ov={max_ov}, "
        f"E(S)/M^3={mp.nstr(mp.mpf(E_S) / mp.mpf(M ** 3), 6)} (vs M/N={mp.nstr(mp.mpf(M) / mp.mpf(N), 6)}), "
        f"subgroup Parseval exact ({lhs_sub}=={len(Wa_ext) * rhs_re})."
    )


# ==============================================================================
# [VD6] Certified 50-dps Hermite spectrum of threshold g(X) in {-1,+2}
# ==============================================================================
def check_vd6_hermite_spectrum() -> None:
    mp.mp.dps = 50
    mp.iv.dps = 50
    iv = mp.iv

    lo = mp.mpf("0.4307272992954574")
    hi = mp.mpf("0.4307272992954576")
    f_lo = mp.mpf(1) / 2 * mp.erfc(lo / mp.sqrt(2)) - mp.mpf(1) / 3
    f_hi = mp.mpf(1) / 2 * mp.erfc(hi / mp.sqrt(2)) - mp.mpf(1) / 3
    assert f_lo > 0 and f_hi < 0
    t_iv = iv.mpf([lo, hi])
    phi_iv = iv.exp(-(t_iv ** 2) / 2) / iv.sqrt(2 * iv.pi)
    rho_iv = (3 * phi_iv) ** 2 / 2
    assert iv_lo(rho_iv) > mp.mpf("0.59492158") and iv_hi(rho_iv) < mp.mpf("0.59492159")

    def He_iv(n: int, x):
        if n == 0:
            return iv.mpf(1)
        if n == 1:
            return x
        a, b = iv.mpf(1), x
        for k in range(2, n + 1):
            a, b = b, x * b - (k - 1) * a
        return b

    cum = iv.mpf(0)
    for k in range(1, 9):
        ck = 3 * phi_iv * He_iv(k - 1, t_iv)
        cum += (ck ** 2) / (2 * iv.mpf(math.factorial(k)))
    assert iv_lo(cum) > mp.mpf("0.82364") and iv_hi(cum) < mp.mpf("0.82366")
    print(
        f"[VD6] PASS: 50-dps (169-bit iv) Hermite threshold certified: "
        f"t_star in [{mp.nstr(iv_lo(t_iv), 14)}, {mp.nstr(iv_hi(t_iv), 14)}], "
        f"rho_inf = {mp.nstr(iv_lo(rho_iv), 10)}, cum(k<=8) = {mp.nstr(iv_lo(cum), 8)}."
    )


def main() -> None:
    t0 = time.perf_counter()
    check_ast_zero_float64(pathlib.Path(__file__))
    check_vd1_vandermonde()
    check_vd2_injections()
    check_vd3_moment_cage_and_gabor()
    check_vd4_desarguesian()
    check_vd5_exact_zomega_dft()
    check_vd6_hermite_spectrum()
    dt = time.perf_counter() - t0
    print(f"ALL CHECKS [AST], [VD1]..[VD6] PASSED in {dt:.2f}s.")


if __name__ == "__main__":
    main()
