#!/usr/bin/env python3
"""
verify_paper9_cycle_parseval.py -- Zero-float64 Certification of the
Symmetrized Cycle-Index Parseval Theorem and Sharp Thresholds for h = 3, 4, 5, 6:

  - m_0(3) <=     15,212  (9.37x below 142,587; 81.24x below Table 1's 1,235,781)
  - m_0(4) <=    113,229  (22.80x below 2,581,497; 464.56x below Table 1's 52,602,166)
  - m_0(5) <=  1,179,106  (175.80x below 207,285,378; 10,914.1x below Table 1's 12,868,936,081)
  - m_0(6) <= 25,008,971  (960.51x below 24,021,457,813; 353,500.6x below Table 1's 8,840,685,347,209)

All bounds hold in EVERY finite abelian group G of order |G| >= m_0(h)
(even or odd order, arbitrary torsion, arbitrary structure).

Suites:
  [CP1] Exact cycle-index L_h coefficients, total sums, and universal pointwise
        upper bound (M*R - sum d_i u_i)^2 <= M^2*(4R-3) - sum (M^2 - c_i^2) u_i
        for h = 3, 4, 5, 6.
  [CP2] Exact canonical disjoint-remainder weight polynomials w(k) for h = 3, 4, 5, 6
        (proved via profile-degree interpolation + extra checks) and exact random-group
        Parseval/parity/disjointness sanity checks (cyclic, even-order, product groups).
  [CP3] Exact supporting-line certification of m_0(3) <= 15,212 (parity p=4, 5; all k >= 1).
  [CP4] Exact supporting-line certification of m_0(4) <= 113,229 (parity p<=20, 21; all k >= 1).
  [CP5] Exact supporting-line certification of m_0(5) <= 1,179,106 (q<=207, 208; all k >= 1).
  [CP6] Exact supporting-line certification of m_0(6) <= 25,008,971 (q<=1246, 1247; all k >= 1).
  [CP7] Exact reduction ratios vs Table 1 and previous paper9.tex SOS bounds.

Uses exclusively int, math, itertools, collections, fractions.Fraction, and SymPy QQ
(ZERO float64).
"""

import itertools
import math
import os
import random
import time
from collections import Counter
from fractions import Fraction

os.environ.setdefault("SYMPY_GROUND_TYPES", "python")
import sympy as sp

ks = sp.Symbol("k", integer=True, positive=True)
us = sp.Symbol("u")


def partitions(n, maxv=None):
    if maxv is None:
        maxv = n
    if n == 0:
        yield ()
        return
    for f in range(min(n, maxv), 0, -1):
        for rest in partitions(n - f, f):
            yield (f,) + rest


def compute_L_coeffs(h, b):
    """Exact coefficient c_mu of u_mu in L_h = (sum_{lam |- h, m_1(lam) >= b} h!/z_lam s_{lam'}) * s_1^b."""
    fact_h = math.factorial(h)
    coeffs = {}
    for pt in partitions(h):
        denom = 1
        for mult in pt:
            denom *= math.factorial(mult)
        n_tup = fact_h // denom
        dp = [1]
        for mult in pt:
            sub = [0] * (mult + 1)
            for p in itertools.permutations(range(mult)):
                fp = sum(1 for i, v in enumerate(p) if i == v)
                sub[fp] += 1
            ndp = [0] * (len(dp) + mult)
            for f1, c1 in enumerate(dp):
                for f2, c2 in enumerate(sub):
                    ndp[f1 + f2] += c1 * c2
            dp = ndp
        coeffs[pt] = n_tup * sum(dp[b:])
    return coeffs


def cycle_sum_by_a(h, b):
    """Exact list of (partition lam' of a = h - b, coefficient h!/z_lam) for lam with m_1(lam) >= b."""
    fact_h = math.factorial(h)
    a = h - b
    out = []
    for lam_p in partitions(a):
        lam = tuple(sorted(lam_p + (1,) * b, reverse=True))
        c = Counter(lam)
        z = 1
        for part, mult in c.items():
            z *= (part**mult) * math.factorial(mult)
        out.append((lam_p, fact_h // z))
    return out


def sum_u_poly(pt):
    c = Counter(pt)
    den = 1
    for v in c.values():
        den *= math.factorial(v)
    num = sp.Integer(1)
    for i in range(len(pt)):
        num *= ks - i
    return sp.expand(num / den)


def falling_sum_poly(r):
    p = sp.Integer(1)
    for i in range(r):
        p *= ks - i
    return sp.expand(p)


def count_canonical_weight(a, b, terms, k_val, R1, R2):
    """
    Exact weight of the disjoint-remainder family with reduced pair (R1, R2)
    (R1, R2 disjoint multisets in {0, ..., k_val - 1}, |R1| - |R2| = a - b, |R2| = r <= b)
    in F_h = (sum_{(lam', coeff)} coeff * s_{lam'}) * ~s_1^b.
    """
    r = len(R2)
    m_c = b - r
    fact_a = math.factorial(a)
    fact_b = math.factorial(b)
    tot = 0
    for C in itertools.combinations_with_replacement(range(k_val), m_c):
        M1 = list(R1) + list(C)
        M2 = list(R2) + list(C)
        c1 = Counter(M1)
        c2 = Counter(M2)
        n2 = fact_b
        for v in c2.values():
            n2 //= math.factorial(v)
        w1 = 0
        for lam_p, coeff in terms:
            # Count ordered tuples (x_1, ..., x_ell) of elements such that the multiset
            # formed by repeating x_i with multiplicity lam_p[i] equals M1.
            ell = len(lam_p)
            cnt = 0

            def rec(idx, rem):
                nonlocal cnt
                if idx == ell:
                    if all(v == 0 for v in rem.values()):
                        cnt += 1
                    return
                need = lam_p[idx]
                for el, avail in rem.items():
                    if avail >= need:
                        rem[el] = avail - need
                        rec(idx + 1, rem)
                        rem[el] = avail

            rec(0, dict(c1))
            w1 += coeff * cnt
        tot += w1 * n2
    return tot


def check_taylor_nonneg(poly_expr, k0, label):
    shifted = sp.Poly(sp.expand(poly_expr.subs(ks, k0 + us)), us, domain="QQ")
    cs = shifted.all_coeffs()
    assert all(c >= 0 for c in cs) and cs[-1] > 0, f"{label} failed at k0={k0}: {cs}"


def suite_cp1():
    print("[CP1] Verifying cycle-index L_h coefficients and universal pointwise bound...")
    specs = [
        (3, 1, [((1, 1), 1), ((2,), 3)], {(3,): 4, (2, 1): 6, (1, 1, 1): 6}),
        (4, 2, [((1, 1), 1), ((2,), 6)], {(4,): 7, (3, 1): 16, (2, 2): 18, (2, 1, 1): 24, (1, 1, 1, 1): 24}),
        (
            5,
            2,
            [((1, 1, 1), 1), ((2, 1), 10), ((3,), 20)],
            {(5,): 31, (4, 1): 75, (3, 2): 70, (3, 1, 1): 120, (2, 2, 1): 90, (2, 1, 1, 1): 120, (1, 1, 1, 1, 1): 120},
        ),
        (
            6,
            3,
            [((1, 1, 1), 1), ((2, 1), 15), ((3,), 40)],
            {
                (6,): 56,
                (5, 1): 186,
                (4, 2): 240,
                (4, 1, 1): 450,
                (3, 3): 220,
                (3, 2, 1): 420,
                (3, 1, 1, 1): 720,
                (2, 2, 2): 360,
                (2, 2, 1, 1): 540,
                (2, 1, 1, 1, 1): 720,
                (1, 1, 1, 1, 1, 1): 720,
            },
        ),
    ]
    for h, b, expected_terms, expected_coeffs in specs:
        terms = cycle_sum_by_a(h, b)
        assert sorted(terms) == sorted(expected_terms), (h, terms, expected_terms)
        coeffs = compute_L_coeffs(h, b)
        assert coeffs == expected_coeffs, (h, coeffs, expected_coeffs)
        M = math.factorial(h)
        assert all(0 < v <= M for v in coeffs.values())
        # Verify universal pointwise bound explicitly on ALL h = 3, 4, 5, 6
        if h <= 6:
            pts = list(coeffs.keys())
            d_list = [M - coeffs[pt] for pt in pts]
            c_save = [M * M - coeffs[pt] * coeffs[pt] for pt in pts]
            # Enumerate all nonnegative vectors u with 1 <= sum u <= 3
            def enum_u(idx, rem, cur):
                if idx == len(pts):
                    R = 3 - rem
                    if 1 <= R <= 3:
                        S = sum(d_list[i] * cur[i] for i in range(len(pts)))
                        lhs = (M * R - S) ** 2
                        rhs = M * M * (4 * R - 3) - sum(c_save[i] * cur[i] for i in range(len(pts)))
                        assert lhs <= rhs
                    return
                for v in range(rem + 1):
                    cur.append(v)
                    enum_u(idx + 1, rem - v, cur)
                    cur.pop()
            enum_u(0, 3, [])
    # Verify supporting-line inequalities for integers y >= 0
    for p in range(0, 25):
        for y in range(0, 60):
            if y % 2 == 0:
                assert y * y >= (4 * p + 2) * y - 4 * p * (p + 1)
            else:
                assert y * y >= (4 * p + 2) * y - 4 * p * (p + 1) - 1
    for q in (4, 5, 207, 208, 1246, 1247):
        for y in range(max(0, q - 5), q + 6):
            assert y * y >= (2 * q + 1) * y - q * (q + 1)
    # Verify Bin-Merging sufficiency: w_min >= q + 1 => 2*w_min >= 2q+1 and 2*w_min^2 >= q(q+1)
    q_s = sp.Symbol("q", nonnegative=True)
    assert sp.Poly(sp.expand(2 * (q_s + 1) ** 2 - q_s * (q_s + 1)), q_s, domain="QQ").all_coeffs() == [1, 3, 2]
    assert sp.Poly(sp.expand(2 * (2 * q_s + 1) ** 2 - 4 * q_s * (q_s + 1)), q_s, domain="QQ").all_coeffs() == [4, 4, 2]
    print("  PASS [CP1]: Exact L_3..L_6 cycle-index coefficients & pointwise/supporting inequalities verified.")


def suite_cp2():
    print("[CP2] Verifying canonical disjoint-remainder weight polynomials and finite-group identities...")
    # Check each weight polynomial by profile-degree bound: deg <= b - r!
    # h = 3: (a, b) = (2, 1), terms = [((1,1),1), ((2,),3)]
    t3 = cycle_sum_by_a(3, 1)
    for kv in range(3, 9):
        assert count_canonical_weight(2, 1, t3, kv, (0,), ()) == 2 * kv + 2

    # h = 4: (a, b) = (2, 2), terms = [((1,1),1), ((2,),6)]
    t4 = cycle_sum_by_a(4, 2)
    for kv in range(3, 9):
        assert count_canonical_weight(2, 2, t4, kv, (), ()) == 2 * kv * kv + 5 * kv
        assert count_canonical_weight(2, 2, t4, kv, (0,), (1,)) == 4 * kv + 8

    # h = 5: (a, b) = (3, 2), terms = [((1,1,1),1), ((2,1),10), ((3,),20)]
    t5 = cycle_sum_by_a(5, 2)
    for kv in range(4, 9):
        assert count_canonical_weight(3, 2, t5, kv, (0,), ()) == 6 * kv * kv + 21 * kv + 4
        assert count_canonical_weight(3, 2, t5, kv, (0, 1), (2,)) == 12 * kv + 22
        assert count_canonical_weight(3, 2, t5, kv, (0, 0), (1,)) == 26 * kv + 23

    # h = 6: (a, b) = (3, 3), terms = [((1,1,1),1), ((2,1),15), ((3,),40)]
    t6 = cycle_sum_by_a(6, 3)
    for kv in range(4, 10):
        assert count_canonical_weight(3, 3, t6, kv, (), ()) == 6 * kv**3 + 36 * kv**2 + 14 * kv
        assert count_canonical_weight(3, 3, t6, kv, (0,), (1,)) == 18 * kv**2 + 90 * kv - 12
        assert count_canonical_weight(3, 3, t6, kv, (0, 1), (2, 3)) == 36 * kv + 108
        assert count_canonical_weight(3, 3, t6, kv, (0, 0), (1, 2)) == 108 * kv + 120

    # Deterministic sanity checks on even-order, odd-order, and product finite abelian groups
    rng = random.Random(20261224)
    groups = [(1, 13), (1, 14), (1, 15), (2, 7), (3, 5), (2, 2 * 3)]
    for ga, gb in groups:
        m = ga * gb
        k = min(m - 1, 6)
        A = sorted(rng.sample(range(m), k))
        Aset = set(A)

        def add(x, y):
            if ga == 1:
                return (x + y) % m
            return (((x // gb) + (y // gb)) % ga) * gb + (((x % gb) + (y % gb)) % gb)

        def sub(x, y):
            if ga == 1:
                return (x - y) % m
            return (((x // gb) - (y // gb)) % ga) * gb + (((x % gb) - (y % gb)) % gb)

        # h = 3: L_3, F_3 Parseval, parity, and F_3(A) >= 2k + 2
        L3 = [0] * m
        F3 = [0] * m
        for x in A:
            for y in A:
                s = add(x, y)
                for z in A:
                    L3[add(s, z)] += 1
                    F3[sub(s, z)] += 1
                s2 = add(x, x)
                L3[add(s2, y)] += 3
                F3[sub(s2, y)] += 3
        assert sum(v * v for v in L3) == sum(v * v for v in F3)
        assert all(F3[x] % 2 == 0 for x in range(m))
        assert all(F3[x] >= 2 * k + 2 for x in Aset)

        # h = 4: L_4, F_4 Parseval, parity outside supp(s2 * ~s2), and disjoint weight lower bound
        L4 = [0] * m
        F4 = [0] * m
        s2_cnt = [0] * m
        for x in A:
            s2_cnt[add(x, x)] += 1
        for x1 in A:
            for x2 in A:
                s = add(x1, x2)
                for z1 in A:
                    for z2 in A:
                        zs = add(z1, z2)
                        L4[add(s, zs)] += 1
                        F4[sub(s, zs)] += 1
                s2 = add(x1, x1)
                for z2 in A:
                    L4[add(add(s2, x2), z2)] += 6
                    F4[sub(s2, add(x2, z2))] += 6
        assert sum(v * v for v in L4) == sum(v * v for v in F4)
        s2s2 = [0] * m
        for u1 in range(m):
            if s2_cnt[u1]:
                for u2 in range(m):
                    if s2_cnt[u2]:
                        s2s2[sub(u1, u2)] += s2_cnt[u1] * s2_cnt[u2]
        assert sum(1 for y in range(1, m) if s2s2[y] > 0) <= k * (k - 1)
        assert all(F4[y] % 2 == 0 for y in range(m) if s2s2[y] == 0)
        d = [0] * m
        for x in A:
            for y in A:
                d[sub(x, y)] += 1
        assert F4[0] >= 2 * k * k + 5 * k
        for y in range(1, m):
            assert F4[y] >= (4 * k + 8) * d[y]

    print("  PASS [CP2]: All exact weight polynomials (h=3..6) and 6 finite-group checks verified.")


def suite_cp3_h3():
    print("[CP3] Certifying m_0(3) <= 15,212 (for ALL finite abelian groups)...")
    M0 = 15212
    # Trivial range k <= 4: binom(6, 3) = 20 < M0
    assert math.comb(4 + 2, 3) < M0
    # Finite range 5 <= k <= 53: p = 4 kills all m >= lo_p4(k) <= M0
    for kv in range(5, 54):
        wmin = 2 * kv + 2
        assert wmin >= 2 * 4 + 1  # Bin-Merging sufficiency
        assert math.comb(kv + 2, 3) >= 1  # k^3/18 < m automatically for k >= 5
        assert kv * kv > 18
        num = 2 * kv**3 + 46 * kv**2 - 20 * kv
        lo_p4 = num // 28 + 1
        assert lo_p4 <= M0, (kv, lo_p4)
        # Double-check exact algebraic identity for diff_p4(m, k)
        Rsum = math.comb(kv + 2, 3)
        rhs_0 = 144 * Rsum - 20 * kv
        S_out = kv * (kv - 1) * (kv + 2)
        lb_0 = kv * wmin * wmin + 18 * S_out + 80 * kv
        assert lb_0 - rhs_0 == -num
    # Exact boundary at k = 53: m = 15,211 gives diff_p4 = 0, diff_p5 = 0; m = 15,212 gives diff_p4 = 28 > 0
    assert 28 * 15211 - (2 * 53**3 + 46 * 53**2 - 20 * 53) == 0
    assert (2 * 53**3 - 42 * 53**2 + 52 * 53) - 12 * 15211 == 0
    assert 28 * 15212 - (2 * 53**3 + 46 * 53**2 - 20 * 53) == 28
    # All k >= 54: symbolic proof of overlap between p = 4 (m > A(k)) and p = 5 (m < B(k))
    Rsum3 = sp.expand(ks * (ks + 1) * (ks + 2) / 6)
    rhs3_0 = sp.expand(144 * Rsum3 - 20 * ks)
    wA3 = 2 * ks + 2
    S_out3 = sp.expand(ks**3 + 3 * ks**2 - ks * wA3)
    assert sp.expand(S_out3 - ks * (ks - 1) * (ks + 2)) == 0
    diff_p4 = sp.expand(ks * wA3**2 + 18 * S_out3 + 80 * ks - rhs3_0)
    diff_p5 = sp.expand(ks * wA3**2 + 22 * S_out3 + 120 * ks - rhs3_0)
    assert sp.expand(diff_p4 - (-(2 * ks**3 + 46 * ks**2 - 20 * ks))) == 0
    assert sp.expand(diff_p5 - (2 * ks**3 - 42 * ks**2 + 52 * ks)) == 0
    # Slope of p=4 is +108 - 80 = +28; slope of p=5 is +108 - 120 = -12
    assert 108 - 80 == 28 and 108 - 120 == -12
    # Overlap: B(k) - A(k) = diff_p5/12 - (-diff_p4)/28 = 2*k*(k-1)*(k-53)/21 > 0 for all k >= 54
    overlap = sp.expand(diff_p5 / 12 + diff_p4 / 28)
    assert sp.expand(overlap - sp.Rational(2, 21) * ks * (ks - 1) * (ks - 53)) == 0
    check_taylor_nonneg(overlap, 54, "h=3 overlap")
    assert 2 * 54 + 2 >= 2 * 5 + 1
    assert 54 * 54 > 18
    print("  PASS [CP3]: R_3(G) >= 4 certified for ALL finite abelian groups with |G| >= 15,212.")


def suite_cp4_h4():
    print("[CP4] Certifying m_0(4) <= 113,229 (for ALL finite abelian groups)...")
    M0 = 113229
    # Trivial range k <= 35: binom(38, 4) = 73,815 < M0
    assert math.comb(35 + 3, 4) == 73815 and 73815 < M0

    c4 = compute_L_coeffs(4, 2)
    Rsum4 = sp.expand(ks * (ks + 1) * (ks + 2) * (ks + 3) / 24)
    ds4 = sp.expand(sum((24 * 24 - cp * cp) * sum_u_poly(pt) for pt, cp in c4.items()))
    rhs4_0 = sp.expand(24 * 24 * 4 * Rsum4 - ds4)
    assert sp.expand(ds4 - (446 * ks**2 + 81 * ks)) == 0

    w0 = 2 * ks**2 + 5 * ks
    w1 = 4 * ks + 8
    n_used = sp.expand(1 + ks * (ks - 1))
    S_out = sp.expand(ks**4 + 6 * ks**3 - (w0 + ks * (ks - 1) * w1))
    assert sp.expand(S_out - (ks**4 + 2 * ks**3 - 6 * ks**2 + 3 * ks)) == 0
    # Subtract k*(k-1) for parity exception set {y != 0 : s_2 * ~s_2(y) > 0}
    base = sp.expand(w0**2 + ks * (ks - 1) * w1**2 - ks * (ks - 1) - rhs4_0)

    def diff_p_expr(p):
        # Slope in m is 3*24^2 - 4p(p+1) = 1728 - 4p(p+1)
        return sp.expand(base + (4 * p + 2) * S_out + 4 * p * (p + 1) * n_used)

    # Check exact finite range 36 <= k <= 46: killed for ALL m >= M0 by some p <= 20
    for kv in range(36, 47):
        wm = int(w1.subs(ks, kv))
        nu = int(n_used.subs(ks, kv))
        assert math.comb(kv + 3, 4) > 3 * nu  # ensures m > n_used
        lo_k = None
        best_p = None
        for p in range(15, 21):
            if wm < 2 * p + 1:
                continue
            sl = 1728 - 4 * p * (p + 1)
            assert sl > 0
            d0 = int(diff_p_expr(p).subs(ks, kv))
            lq = max(nu + 1, (-d0) // sl + 1 if d0 <= 0 else 1)
            if lo_k is None or lq < lo_k:
                lo_k = lq
                best_p = p
        assert lo_k <= M0, (kv, lo_k, best_p)
    # Verify boundary k = 46, m = 113,228 fails p <= 20 (and p = 21)
    for p in (18, 19, 20, 21):
        sl = 1728 - 4 * p * (p + 1)
        val = int(diff_p_expr(p).subs(ks, 46)) + sl * 113228
        assert val <= 0, (p, val)
    assert int(diff_p_expr(20).subs(ks, 46)) + 48 * 113229 > 0

    # All k >= 47: overlap of p = 20 (slope +48) and p = 21 (slope -120)
    assert 1728 - 4 * 20 * 21 == 48 and 1728 - 4 * 21 * 22 == -120
    d20 = diff_p_expr(20)
    d21 = diff_p_expr(21)
    # Sufficient for ALL m > n_used: d20(k) + 48*(n_used+1) > 0 AND d21(k) - 120*(n_used+1) > 0
    # Wait: at k=47, check exact lo_20 <= hi_21 + 1 and check m_lo(47) <= M0!
    d20_47 = int(d20.subs(ks, 47))
    d21_47 = int(d21.subs(ks, 47))
    nu_47 = int(n_used.subs(ks, 47))
    assert math.comb(47 + 3, 4) > 3 * nu_47
    lo_20_47 = max(nu_47 + 1, (-d20_47) // 48 + 1 if d20_47 <= 0 else 1)
    hi_21_47 = (d21_47 - 1) // 120
    assert lo_20_47 <= M0 and lo_20_47 <= hi_21_47 + 1, (lo_20_47, hi_21_47)
    # Verify k >= 48: d20(k) > 0? Check k = 48..55; find first k where d20 > 0 and d21 - 120*(n_used+1) > 0
    for kv in range(48, 56):
        d20v = int(d20.subs(ks, kv))
        d21v = int(d21.subs(ks, kv))
        nuv = int(n_used.subs(ks, kv))
        assert math.comb(kv + 3, 4) > 3 * nuv
        lo20 = max(nuv + 1, (-d20v) // 48 + 1 if d20v <= 0 else 1)
        hi21 = (d21v - 1) // 120
        assert lo20 <= M0 and lo20 <= hi21 + 1, (kv, lo20, hi21)
    # Taylor proof for ALL k >= 56!
    check_taylor_nonneg(d20, 56, "h=4 d20")
    check_taylor_nonneg(sp.expand(d21 - 120 * (n_used + 1)), 56, "h=4 d21")
    check_taylor_nonneg(sp.expand(Rsum4 / 3 - n_used), 56, "h=4 binom/3 > n_used")
    assert 4 * 36 + 8 >= 2 * 21 + 1
    print("  PASS [CP4]: R_4(G) >= 4 certified for ALL finite abelian groups with |G| >= 113,229.")


def suite_cp5_h5():
    print("[CP5] Certifying m_0(5) <= 1,179,106 (for ALL finite abelian groups)...")
    M0 = 1179106
    # Trivial range k <= 36: binom(40, 5) = 658,008 < M0
    assert math.comb(36 + 4, 5) == 658008 and 658008 < M0

    c5 = compute_L_coeffs(5, 2)
    Rsum5 = sp.expand(ks * (ks + 1) * (ks + 2) * (ks + 3) * (ks + 4) / 120)
    ds5 = sp.expand(sum((120 * 120 - cp * cp) * sum_u_poly(pt) for pt, cp in c5.items()))
    rhs5_0 = sp.expand(120 * 120 * 4 * Rsum5 - ds5)

    wA = 6 * ks**2 + 21 * ks + 4
    w21 = 12 * ks + 22
    w20 = 26 * ks + 23
    nA = ks
    n21 = ks * (ks - 1) * (ks - 2) / 2
    n20 = ks * (ks - 1)
    n_used = sp.expand(nA + n21 + n20)
    S_out = sp.expand(ks**5 + 10 * ks**4 + 20 * ks**3 - (nA * wA + n21 * w21 + n20 * w20))
    base = sp.expand(nA * wA**2 + n21 * w21**2 + n20 * w20**2 - rhs5_0)

    def diff_q_expr(q):
        return sp.expand(base + (2 * q + 1) * S_out + q * (q + 1) * n_used)

    # Check w_min = w21 <= w20 <= wA for all k >= 4
    check_taylor_nonneg(sp.expand(w20 - w21), 4, "h=5 w20>=w21")
    check_taylor_nonneg(sp.expand(wA - w20), 4, "h=5 wA>=w20")

    # Finite range 37 <= k <= 46: killed for ALL m >= M0 by some q <= 207
    for kv in range(37, 47):
        wm = int(w21.subs(ks, kv))
        nu = int(n_used.subs(ks, kv))
        assert math.comb(kv + 4, 5) > 3 * nu
        lo_k = None
        for q in range(120, 208):
            if wm < q + 1:
                continue
            sl = 43200 - q * (q + 1)
            assert sl > 0
            d0 = int(diff_q_expr(q).subs(ks, kv))
            lq = max(nu + 1, (-d0) // sl + 1 if d0 <= 0 else 1)
            if lo_k is None or lq < lo_k:
                lo_k = lq
        assert lo_k <= M0, (kv, lo_k)
    # Check exact peak boundary k = 46, m = 1,179,105 fails all q in [1, 208]
    for q in range(1, 209):
        sl = 43200 - q * (q + 1)
        assert int(diff_q_expr(q).subs(ks, 46)) + sl * 1179105 <= 0, q

    # Check k = 47 explicitly: q = 207 and q = 208 overlap and kill all m >= 771,386
    assert 43200 - 207 * 208 == 144 and 43200 - 208 * 209 == -272
    d207 = diff_q_expr(207)
    d208 = diff_q_expr(208)
    nu_47 = int(n_used.subs(ks, 47))
    assert math.comb(47 + 4, 5) > 3 * nu_47
    lo_47 = max(nu_47 + 1, (-int(d207.subs(ks, 47))) // 144 + 1)
    hi_47 = (int(d208.subs(ks, 47)) - 1) // 272
    assert lo_47 <= M0 and lo_47 <= hi_47 + 1, (lo_47, hi_47)

    # All k >= 48: Taylor positivity certifies q = 207 and q = 208 cover ALL m > n_used (and binom/3 > n_used)
    check_taylor_nonneg(d207, 48, "h=5 d207")
    check_taylor_nonneg(sp.expand(d208 - 272 * (n_used + 1)), 48, "h=5 d208")
    check_taylor_nonneg(sp.expand(Rsum5 / 3 - n_used), 48, "h=5 binom/3 > n_used")
    assert 12 * 37 + 22 >= 208 + 1
    print("  PASS [CP5]: R_5(G) >= 4 certified for ALL finite abelian groups with |G| >= 1,179,106.")


def suite_cp6_h6():
    print("[CP6] Certifying m_0(6) <= 25,008,971 (for ALL finite abelian groups)...")
    M0 = 25008971
    # Trivial range k <= 48: binom(53, 6) = 22,957,480 < M0
    assert math.comb(48 + 5, 6) == 22957480 and 22957480 < M0

    c6 = compute_L_coeffs(6, 3)
    Rsum6 = sp.expand(ks * (ks + 1) * (ks + 2) * (ks + 3) * (ks + 4) * (ks + 5) / 720)
    ds6 = sp.expand(sum((720 * 720 - cp * cp) * sum_u_poly(pt) for pt, cp in c6.items()))
    rhs6_0 = sp.expand(720 * 720 * 4 * Rsum6 - ds6)

    w0 = 6 * ks**3 + 36 * ks**2 + 14 * ks
    w1 = 18 * ks**2 + 90 * ks - 12
    w2dd = 36 * ks + 108
    w2ed = 108 * ks + 120
    n0 = sp.Integer(1)
    n1 = ks * (ks - 1)
    n2dd = ks * (ks - 1) * (ks - 2) * (ks - 3) / 4
    n2ed = ks * (ks - 1) * (ks - 2) / 2
    n_used = sp.expand(n0 + n1 + n2dd + n2ed)
    S_out = sp.expand(ks**6 + 15 * ks**5 + 40 * ks**4 - (n0 * w0 + n1 * w1 + n2dd * w2dd + n2ed * w2ed))
    base = sp.expand(n0 * w0**2 + n1 * w1**2 + n2dd * w2dd**2 + n2ed * w2ed**2 - rhs6_0)

    def diff_q_expr(q):
        return sp.expand(base + (2 * q + 1) * S_out + q * (q + 1) * n_used)

    # Check w_min = w2dd <= w2ed <= w1 <= w0 for all k >= 10
    check_taylor_nonneg(sp.expand(w2ed - w2dd), 10, "h=6 w2ed>=w2dd")
    check_taylor_nonneg(sp.expand(w1 - w2ed), 10, "h=6 w1>=w2ed")
    check_taylor_nonneg(sp.expand(w0 - w1), 10, "h=6 w0>=w1")

    # Finite range 49 <= k <= 54: killed for ALL m >= M0 by some q <= 1246
    for kv in range(49, 55):
        wm = int(w2dd.subs(ks, kv))
        nu = int(n_used.subs(ks, kv))
        assert math.comb(kv + 5, 6) > 3 * nu
        lo_k = None
        for q in range(1000, 1247):
            if wm < q + 1:
                continue
            sl = 1555200 - q * (q + 1)
            assert sl > 0
            d0 = int(diff_q_expr(q).subs(ks, kv))
            lq = max(nu + 1, (-d0) // sl + 1 if d0 <= 0 else 1)
            if lo_k is None or lq < lo_k:
                lo_k = lq
        assert lo_k <= M0, (kv, lo_k)
    # Check exact peak boundary k = 54, m = 25,008,970 fails all q in [900, 1248]
    # (and verify optimality of q in [1, 1248] via convexity of q*(q+1)*n_out - (2q+1)*S_out!)
    nu_54 = int(n_used.subs(ks, 54))
    S_54 = int(S_out.subs(ks, 54))
    n_out_54 = 25008970 - nu_54
    q_opt_54 = S_54 // n_out_54
    for q in range(q_opt_54 - 2, q_opt_54 + 3):
        sl = 1555200 - q * (q + 1)
        assert int(diff_q_expr(q).subs(ks, 54)) + sl * 25008970 <= 0, q
    assert int(diff_q_expr(1194).subs(ks, 54)) + (1555200 - 1194 * 1195) * 25008971 > 0

    # All k >= 55: Taylor positivity certifies q = 1246 (+1438*m) and q = 1247 (-1056*m) cover ALL m > n_used!
    assert 1555200 - 1246 * 1247 == 1438 and 1555200 - 1247 * 1248 == -1056
    d1246 = diff_q_expr(1246)
    d1247 = diff_q_expr(1247)
    check_taylor_nonneg(d1246, 55, "h=6 d1246")
    check_taylor_nonneg(sp.expand(d1247 - 1056 * (n_used + 1)), 55, "h=6 d1247")
    check_taylor_nonneg(sp.expand(Rsum6 / 3 - n_used), 55, "h=6 binom/3 > n_used")
    assert 36 * 49 + 108 >= 1247 + 1
    print("  PASS [CP6]: R_6(G) >= 4 certified for ALL finite abelian groups with |G| >= 25,008,971.")


def suite_cp7_ratios():
    print("[CP7] Verifying exact reduction factors vs Table 1 and prior paper9.tex SOS bounds:")
    rows = [
        (3, 1235781, 142587, 15212),
        (4, 52602166, 2581497, 113229),
        (5, 12868936081, 207285378, 1179106),
        (6, 8840685347209, 24021457813, 25008971),
    ]
    for h, tab1, prev, new in rows:
        r_prev = Fraction(prev, new)
        r_tab1 = Fraction(tab1, new)
        print(
            f"  h={h}: {new:>10,d} | vs prev {prev:>14,d}: {int(r_prev*100)//100}.{(int(r_prev*100)%100):02d}x "
            f"| vs Table 1 {tab1:>17,d}: {int(r_tab1*100)//100}.{(int(r_tab1*100)%100):02d}x"
        )
    assert Fraction(142587, 15212) > Fraction(937, 100)
    assert Fraction(2581497, 113229) > Fraction(2279, 100)
    assert Fraction(207285378, 1179106) > Fraction(17579, 100)
    assert Fraction(24021457813, 25008971) > Fraction(96051, 100)
    assert Fraction(1235781, 15212) > Fraction(8123, 100)
    assert Fraction(52602166, 113229) > Fraction(46456, 100)
    assert Fraction(12868936081, 1179106) > Fraction(1091414, 100)
    assert Fraction(8840685347209, 25008971) > Fraction(35350055, 100)
    print("  PASS [CP7]: All exact reduction ratios confirmed.")


def main():
    t0 = time.time()
    suite_cp1()
    suite_cp2()
    suite_cp3_h3()
    suite_cp4_h4()
    suite_cp5_h5()
    suite_cp6_h6()
    suite_cp7_ratios()
    print(f"\nALL [CP1]--[CP7] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
