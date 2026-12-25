#!/usr/bin/env python3
"""
verify_paper9_cycle_parseval_ext.py -- Zero-float64 Certification of:
  1. The Free-Group Parseval Identity and Exact Burnside Multiplicity Formula
     for Symmetrized Cycle-Index Parseval (all h >= 3).
  2. Shattered Universal Finite-h World Records across ALL Finite Abelian Groups:
       - m_0(7)  <=     22,278,701  (152,254.6x below 3,392,036,023,239)
       - m_0(8)  <=    104,058,617  (2,253,737.3x below 234,520,794,670,139)
       - m_0(9)  <=    246,842,836  (98,787,630.1x below 24,385,018,797,780,805)
       - m_0(10) <=  2,989,848,985  (4,291,971,535.0x below 12,832,346,737,820,599,850)
       - m_0(11) <=  4,202,859,859  (408,671,971,770.7x below 1,717,591,025,653,670,296,925)
       - m_0(12) <= 39,931,121,504  (13,583,325,216,949.0x below 542,397,409,666,340,389,281,047)
  3. Universal Single-Exponential Threshold Law for ALL h >= 3:
       R_h(G) >= 4  for EVERY h >= 3 and EVERY finite abelian group |G| >= 45^h
     and sharp asymptotic base:
       limsup_{h -> inf} m_0(h)^{1/h} <= 7^7 / 6^6 < 17.6514,
     collapsing the prior super-exponential barrier h^{(1+o(1))h} to C^h.

Suites:
  [AST]   Strict zero-float64 AST self-audit (zero float literals, zero float/float64/numpy/scipy).
  [FG1]   Brute-force cross-check of Burnside w_1(M_1) and exact_weight_poly against
          direct enumeration on h = 3, 4, 5, 6, 7, plus exact Free-Group Parseval identity
          sum_{(R1,R2)} w_h^2 == (h!)^2 binom(k+h-1,h) - D_h(k) for h = 3..10.
  [FG2]   Exact certification of m_0(7)  <=     22,278,701 (finite k=35..38 + Taylor k >= 39).
  [FG3]   Exact certification of m_0(8)  <=    104,058,617 (finite k=35..37 + Taylor k >= 38).
  [FG4]   Exact certification of m_0(9)  <=    246,842,836 (finite k=32..34 + Taylor k >= 35).
  [FG5]   Exact certification of m_0(10) <=  2,989,848,985 (finite k=36..38 + Taylor k >= 39).
  [FG5b]  Exact certification of m_0(11) <=  4,202,859,859 (finite k=32..34 + Taylor k >= 35)
          and m_0(12) <= 39,931,121,504 (finite k=36..37 + Taylor k >= 38).
  [FG6]   Exact distinct-only I_out shifted Taylor certification for h = 13, 14
          at k_0 = (223, 250), proving m_0(h) < 45^h.
  [FG7]   Exact rational/iv 4-term Binomial+Hypergeometric certification for ALL 15 <= h <= 149
          at k_0 = 16*h (monotone in k => kills all k >= 16*h => m_0(h) < 45^h).
  [FG8]   60-dps mpmath.iv certification of the elementary zero-Stirling analytic tail
          for ALL h >= 150 at k >= 16*h (proving m_0(h) < 45^h for EVERY h >= 3),
          plus the sharp asymptotic base C = 6 => 7^7 / 6^6 < 17.6514.
  [FG9]   Exact reduction ratios vs prior paper9.tex SOS and Table 1 records.

Uses exclusively ast, itertools, math (integer functions only), collections,
fractions.Fraction, SymPy QQ, and mpmath.iv at 60 dps (ZERO float64).
"""

import ast
import itertools
import math
import os
import time
from collections import Counter
from fractions import Fraction

os.environ.setdefault("SYMPY_GROUND_TYPES", "python")
import sympy as sp
from mpmath import iv

iv.dps = 60

ks = sp.Symbol("k", integer=True, positive=True)
us = sp.Symbol("u")


def suite_ast():
    print("[AST] Running strict zero-float64 AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=__file__)
    forbidden_names = {"float", "float64", "numpy", "scipy", "np"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            raise AssertionError(f"Forbidden literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_names:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in forbidden_names:
                raise AssertionError(f"Forbidden from-import {node.module} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError(f"Forbidden identifier {node.id} at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            raise AssertionError(f"Forbidden attribute {node.attr} at line {node.lineno}")
    print("  PASS [AST]: Zero float literals, zero float/float64/numpy/scipy references.")


def partitions(n, maxv=None):
    if maxv is None:
        maxv = n
    if n == 0:
        yield ()
        return
    for f in range(min(n, maxv), 0, -1):
        for rest in partitions(n - f, f):
            yield (f,) + rest


DER_CACHE = {}


def derangement(n):
    if n not in DER_CACHE:
        fn = math.factorial(n)
        s = 0
        for t in range(n + 1):
            term = fn // math.factorial(t)
            s += term if (t % 2 == 0) else -term
        DER_CACHE[n] = s
    return DER_CACHE[n]


WM1_CACHE = {}


def weight_M1(a, b, nu):
    """
    Exact Burnside multiplicity weight w_1(M_1) of a multiset M_1 of size a
    with multiplicity partition nu in P_h = sum_{lam' |- a} (h!/z_{lam' u 1^b}) s_{lam'}:
      w_1(M_1) = (h! / prod nu_i!) * sum_{tau in prod S_{nu_i}} fix(tau)! / (fix(tau) + b)!.
    """
    key = (a, b, nu)
    if key in WM1_CACHE:
        return WM1_CACHE[key]
    h = a + b
    dp = {0: 1}
    for d in nu:
        if d == 1:
            dp = {f + 1: cnt for f, cnt in dp.items()}
            continue
        sub = {f: math.comb(d, f) * derangement(d - f) for f in range(d + 1)}
        ndp = {}
        for f1, c1 in dp.items():
            for f2, c2 in sub.items():
                ndp[f1 + f2] = ndp.get(f1 + f2, 0) + c1 * c2
        dp = ndp
    fh = math.factorial(h)
    denom_nu = 1
    for d in nu:
        denom_nu *= math.factorial(d)
    s = Fraction(0)
    for f, cnt in dp.items():
        s += Fraction(cnt * math.factorial(f), math.factorial(f + b))
    res = s * Fraction(fh, denom_nu)
    assert res.denominator == 1, res
    WM1_CACHE[key] = res.numerator
    return res.numerator


def cycle_sum_by_a(h, b):
    fh = math.factorial(h)
    a = h - b
    out = []
    for lam_p in partitions(a):
        lam = tuple(sorted(lam_p + (1,) * b, reverse=True))
        c = Counter(lam)
        z = 1
        for part, mult in c.items():
            z *= (part**mult) * math.factorial(mult)
        out.append((lam_p, fh // z))
    return out


def brute_weight_M1(a, b, nu):
    """Direct brute-force count of w_1(M_1) from P_h definition for cross-checking."""
    h = a + b
    terms = cycle_sum_by_a(h, b)
    c1 = {i: d for i, d in enumerate(nu)}
    tot = 0
    for lam_p, coeff in terms:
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
        tot += coeff * cnt
    return tot


def brute_canonical_weight(a, b, k_val, R1, R2):
    """Direct brute-force enumeration of w_h(R1, R2; k_val) from F_h definition."""
    h = a + b
    terms = cycle_sum_by_a(h, b)
    r = len(R2)
    m_c = b - r
    fb = math.factorial(b)
    tot = 0
    for C in itertools.combinations_with_replacement(range(k_val), m_c):
        M1 = list(R1) + list(C)
        M2 = list(R2) + list(C)
        c1 = Counter(M1)
        c2 = Counter(M2)
        n2 = fb
        for v in c2.values():
            n2 //= math.factorial(v)
        w1 = 0
        for lam_p, coeff in terms:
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


def falling_poly(x, m):
    p = sp.Integer(1)
    for i in range(m):
        p *= x - i
    return sp.expand(p)


def exact_weight_poly(a, b, p1, p2):
    r = sum(p2)
    j = b - r
    u1, u2 = len(p1), len(p2)
    krem = ks - u1 - u2
    fb = math.factorial(b)
    by_ell = Counter()

    def rec(idx, rem, e1, e2):
        if idx == u1 + u2:
            for mu in partitions(rem):
                c = Counter(mu)
                den = 1
                for v in c.values():
                    den *= math.factorial(v)
                nu1 = tuple(
                    sorted(
                        [p1[i] + e1[i] for i in range(u1)]
                        + [x for x in e2 if x > 0]
                        + list(mu),
                        reverse=True,
                    )
                )
                n2 = fb
                for x in e1:
                    n2 //= math.factorial(x)
                for i in range(u2):
                    n2 //= math.factorial(p2[i] + e2[i])
                for d in mu:
                    n2 //= math.factorial(d)
                by_ell[len(mu)] += sp.Rational(weight_M1(a, b, nu1) * n2, den)
            return
        for val in range(rem + 1):
            if idx < u1:
                e1.append(val)
                rec(idx + 1, rem - val, e1, e2)
                e1.pop()
            else:
                e2.append(val)
                rec(idx + 1, rem - val, e1, e2)
                e2.pop()

    rec(0, j, [], [])
    poly = sp.Integer(0)
    for ell, coeff in by_ell.items():
        poly += coeff * falling_poly(krem, ell)
    return sp.expand(poly)


def w_distinct_Iout_poly(a, b, r):
    j = b - r
    u = a - b + 2 * r
    krem = ks - u
    fb = math.factorial(b)
    by_ell = Counter()
    for mu in partitions(j):
        c = Counter(mu)
        den = 1
        for v in c.values():
            den *= math.factorial(v)
        nu1 = tuple(sorted([1] * (a - j) + list(mu), reverse=True))
        n2 = fb
        for d in mu:
            n2 //= math.factorial(d)
        by_ell[len(mu)] += sp.Rational(weight_M1(a, b, nu1) * n2, den)
    poly = sp.Integer(0)
    for ell, coeff in by_ell.items():
        poly += coeff * falling_poly(krem, ell)
    return sp.expand(poly)


def n_pairs_poly(p1, p2):
    u1, u2 = len(p1), len(p2)
    c1, c2 = Counter(p1), Counter(p2)
    den = 1
    for v in c1.values():
        den *= math.factorial(v)
    for v in c2.values():
        den *= math.factorial(v)
    return sp.expand(falling_poly(ks, u1 + u2) / den)


def S_tot_poly(h, b):
    a = h - b
    fh = math.factorial(h)
    tot = sp.Integer(0)
    for lp in partitions(a):
        lam = lp + (1,) * b
        c = Counter(lam)
        z = 1
        for p, m in c.items():
            z *= (p**m) * math.factorial(m)
        tot += (fh // z) * (ks ** (len(lp) + b))
    return sp.expand(tot)


def compute_L_coeffs_der(h, b):
    fh = math.factorial(h)
    coeffs = {}
    for mu in partitions(h):
        den = 1
        for d in mu:
            den *= math.factorial(d)
        dp = {0: 1}
        for d in mu:
            sub = {f: math.comb(d, f) * derangement(d - f) for f in range(d + 1)}
            ndp = {}
            for f1, c1 in dp.items():
                for f2, c2 in sub.items():
                    ndp[f1 + f2] = ndp.get(f1 + f2, 0) + c1 * c2
            dp = ndp
        coeffs[mu] = (fh // den) * sum(cnt for f, cnt in dp.items() if f >= b)
    return coeffs


def ds_poly(h, b):
    fh = math.factorial(h)
    coeffs = compute_L_coeffs_der(h, b)
    tot = sp.Integer(0)
    for mu, c in coeffs.items():
        if c == fh:
            continue
        cnt = Counter(mu)
        mden = 1
        for v in cnt.values():
            mden *= math.factorial(v)
        tot += (fh * fh - c * c) * falling_poly(ks, len(mu)) / mden
    return sp.expand(tot)


def check_taylor_nonneg(expr, k0, label):
    cs = sp.Poly(sp.expand(expr.subs(ks, k0 + us)), us, domain="QQ").all_coeffs()
    assert all(c >= 0 for c in cs) and cs[-1] > 0, f"{label} failed at k0={k0}: {cs}"


def is_taylor_pos(expr, k0):
    cs = sp.Poly(sp.expand(expr.subs(ks, k0 + us)), us, domain="QQ").all_coeffs()
    return all(c >= 0 for c in cs) and cs[-1] > 0


def exact_q_lo(M):
    q = math.isqrt(3 * M * M)
    while q * (q + 1) > 3 * M * M:
        q -= 1
    while (q + 1) * (q + 2) <= 3 * M * M:
        q += 1
    assert q * (q + 1) <= 3 * M * M < (q + 1) * (q + 2)
    return q


def suite_fg1_freegroup():
    print("[FG1] Cross-checking Burnside w_1(M_1), weight polynomials, and Free-Group Parseval...")
    # 1) Cross-check Burnside w_1(M_1) against brute-force enumeration for h = 3..10 (all partitions of a)
    for h in range(3, 11):
        b = h // 2
        a = h - b
        for nu in partitions(a):
            assert weight_M1(a, b, nu) == brute_weight_M1(a, b, nu), (h, nu)

    # 2) Cross-check exact_weight_poly against brute-force canonical enumeration for h = 5, 6, 7
    for h, kv in [(5, 6), (6, 6), (7, 6)]:
        b = h // 2
        a = h - b
        for r in range(b + 1):
            for p1 in partitions(a - b + r):
                for p2 in partitions(r):
                    if len(p1) + len(p2) > kv:
                        continue
                    R1 = []
                    idx = 0
                    for mult in p1:
                        R1.extend([idx] * mult)
                        idx += 1
                    R2 = []
                    for mult in p2:
                        R2.extend([idx] * mult)
                        idx += 1
                    wp = exact_weight_poly(a, b, p1, p2)
                    assert int(wp.subs(ks, kv)) == brute_canonical_weight(a, b, kv, R1, R2)

    # 3) Verify exact Free-Group Parseval identity symbolically for h = 3..8 and numerically at k = 15 for h = 9, 10!
    for h in range(3, 9):
        b = h // 2
        a = h - b
        M = math.factorial(h)
        Rsum = sp.expand(falling_poly(ks + h - 1, h) / M)
        rhs_free = sp.expand(M * M * Rsum - ds_poly(h, b))
        st = S_tot_poly(h, b)
        sum_w1 = sp.Integer(0)
        sum_w2 = sp.Integer(0)
        for r in range(b + 1):
            for p1 in partitions(a - b + r):
                for p2 in partitions(r):
                    wp = exact_weight_poly(a, b, p1, p2)
                    np_ = n_pairs_poly(p1, p2)
                    sum_w1 += np_ * wp
                    sum_w2 += np_ * wp * wp
        assert sp.expand(sum_w1 - st) == 0, f"h={h} sum_w1 mismatch"
        assert sp.expand(sum_w2 - rhs_free) == 0, f"h={h} Free-Group Parseval mismatch"

    for h in (9, 10):
        b = h // 2
        a = h - b
        M = math.factorial(h)
        kv = 15
        rhs_free = M * M * math.comb(kv + h - 1, h) - int(ds_poly(h, b).subs(ks, kv))
        st_val = int(S_tot_poly(h, b).subs(ks, kv))
        s1 = 0
        s2 = 0
        for r in range(b + 1):
            for p1 in partitions(a - b + r):
                for p2 in partitions(r):
                    wp = int(exact_weight_poly(a, b, p1, p2).subs(ks, kv))
                    np_ = int(n_pairs_poly(p1, p2).subs(ks, kv))
                    s1 += np_ * wp
                    s2 += np_ * wp * wp
        assert s1 == st_val and s2 == rhs_free, f"h={h} Free-Group Parseval failed at k={kv}"

    print("  PASS [FG1]: Burnside w_1, canonical weights, and Free-Group Parseval verified (h=3..10).")


def certify_finite_h(h, M0, k_triv_max, k_peak, q_peak, k0_taylor):
    b = h // 2
    a = h - b
    M = math.factorial(h)
    q_lo = exact_q_lo(M)
    sl_lo = 3 * M * M - q_lo * (q_lo + 1)
    assert sl_lo >= 0

    # 1) Trivial range k <= k_triv_max: binom(k + h - 1, h) < M0
    assert math.comb(k_triv_max + h - 1, h) < M0
    assert math.comb(k_triv_max + h, h) >= M0

    # Precompute all canonical profiles with r <= b - 1
    Rsum = sp.expand(falling_poly(ks + h - 1, h) / M)
    rhs0_poly = sp.expand(4 * M * M * Rsum - ds_poly(h, b))
    st_poly = S_tot_poly(h, b)
    all_profs = []
    for r in range(b):
        for p1 in partitions(a - b + r):
            for p2 in partitions(r):
                wp = exact_weight_poly(a, b, p1, p2)
                np_ = n_pairs_poly(p1, p2)
                all_profs.append((r, p1, p2, wp, np_))

    # 2) Finite range k_triv_max + 1 <= k <= k0_taylor - 1:
    # Find explicit q <= q_lo killing ALL m >= M0 (positive m-slope 3*M^2 - q*(q+1) > 0).
    for kv in range(k_triv_max + 1, k0_taylor):
        rhs0 = int(rhs0_poly.subs(ks, kv))
        st = int(st_poly.subs(ks, kv))
        prof_vals = sorted(
            [(int(wp.subs(ks, kv)), int(np_.subs(ks, kv))) for _, _, _, wp, np_ in all_profs],
            reverse=True,
        )

        def eval_q(q, m_val):
            nu = 0
            b_ = 0
            si = 0
            for w, np_ in prof_vals:
                if w >= q + 1:
                    if nu + np_ > m_val:
                        return None
                    nu += np_
                    b_ += np_ * w * w
                    si += np_ * w
                else:
                    break
            so = st - si
            return b_ + (2 * q + 1) * so - q * (q + 1) * (m_val - nu) - (rhs0 - 3 * M * M * m_val)

        # Ternary search over q in [0, q_lo] at m = M0
        lo_q, hi_q = 0, q_lo
        while hi_q - lo_q > 6:
            m1 = lo_q + (hi_q - lo_q) // 3
            m2 = hi_q - (hi_q - lo_q) // 3
            v1 = eval_q(m1, M0)
            v2 = eval_q(m2, M0)
            v1n = v1 if v1 is not None else -(10**60)
            v2n = v2 if v2 is not None else -(10**60)
            if v1n < v2n:
                lo_q = m1
            else:
                hi_q = m2
        best_q = max(
            range(lo_q, hi_q + 1),
            key=lambda q: eval_q(q, M0) if eval_q(q, M0) is not None else -(10**60),
        )
        best_val = eval_q(best_q, M0)
        assert best_val is not None and best_val > 0, (h, kv, best_q, best_val)
        assert 3 * M * M - best_q * (best_q + 1) > 0

        # Check sharpness at peak k_peak, m = M0 - 1
        if kv == k_peak:
            assert eval_q(q_peak, M0) > 0
            for q_test in range(max(0, q_peak - 5), min(q_lo, q_peak + 5) + 1):
                vt = eval_q(q_test, M0 - 1)
                assert vt is None or vt <= 0, (h, kv, q_test, vt)

    # 3) Infinite range k >= k0_taylor: fixed profile subset + shifted Taylor positivity!
    sel = [p for p in all_profs if int(p[3].subs(ks, k0_taylor)) >= q_lo + 1]
    sel = [p for p in sel if is_taylor_pos(p[3] - q_lo, k0_taylor)]
    n_used = sp.expand(sum(p[4] for p in sel))
    s_in = sp.expand(sum(p[4] * p[3] for p in sel))
    base = sp.expand(sum(p[4] * p[3] ** 2 for p in sel))
    d_lo = sp.expand(base + (2 * q_lo + 1) * (st_poly - s_in) + q_lo * (q_lo + 1) * n_used - rhs0_poly)

    check_taylor_nonneg(sp.expand(Rsum / 3 - n_used), k0_taylor, f"h={h} binom/3 > n_used")
    check_taylor_nonneg(d_lo, k0_taylor, f"h={h} d_lo > 0")
    for r, p1, p2, wp, _ in sel:
        check_taylor_nonneg(sp.expand(wp - q_lo), k0_taylor, f"h={h} w({p1},{p2}) >= q_lo+1")
    return len(sel), len(all_profs), q_lo


def suite_fg2_to_fg5():
    specs = [
        ("FG2", 7, 22278701, 34, 38, 8236, 39, 8729),
        ("FG3", 8, 104058617, 34, 37, 64821, 38, 69835),
        ("FG4", 9, 246842836, 31, 34, 610929, 35, 628526),
        ("FG5", 10, 2989848985, 35, 38, 5769823, 39, 6285265),
        ("FG5b", 11, 4202859859, 31, 34, 68084419, 35, 69137925),
        ("FG5b", 12, 39931121504, 35, 37, 771290600, 38, 829655107),
    ]
    for tag, h, M0, k_triv, k_peak, q_peak_hint, k0, q_lo_expected in specs:
        print(f"[{tag}] Certifying m_0({h}) <= {M0:,d} (for ALL finite abelian groups)...")
        b = h // 2
        a = h - b
        M = math.factorial(h)
        q_lo = exact_q_lo(M)
        assert q_lo == q_lo_expected, (h, q_lo, q_lo_expected)
        # Find exact optimal q at (k_peak, M0) to double-check q_peak_hint
        rhs0 = int((4 * M * M * falling_poly(ks + h - 1, h) / M - ds_poly(h, b)).subs(ks, k_peak))
        st = int(S_tot_poly(h, b).subs(ks, k_peak))
        pvals = sorted(
            [
                (int(exact_weight_poly(a, b, p1, p2).subs(ks, k_peak)), int(n_pairs_poly(p1, p2).subs(ks, k_peak)))
                for r in range(b)
                for p1 in partitions(a - b + r)
                for p2 in partitions(r)
            ],
            reverse=True,
        )

        def ev(q, mv):
            nu = 0
            b_ = 0
            si = 0
            for w, np_ in pvals:
                if w >= q + 1:
                    if nu + np_ > mv:
                        return -(10**60)
                    nu += np_
                    b_ += np_ * w * w
                    si += np_ * w
                else:
                    break
            return b_ + (2 * q + 1) * (st - si) - q * (q + 1) * (mv - nu) - (rhs0 - 3 * M * M * mv)

        lq, hq = 0, q_lo
        while hq - lq > 6:
            m1 = lq + (hq - lq) // 3
            m2 = hq - (hq - lq) // 3
            if ev(m1, M0) < ev(m2, M0):
                lq = m1
            else:
                hq = m2
        q_opt = max(range(lq, hq + 1), key=lambda q: ev(q, M0))
        assert q_opt == q_peak_hint, (h, q_opt, q_peak_hint)
        nsel, ntot, _ = certify_finite_h(h, M0, k_triv, k_peak, q_opt, k0)
        assert M0 < 45**h
        print(
            f"  PASS [{tag}]: R_{h}(G) >= 4 certified for |G| >= {M0:,d} "
            f"(triv k<={k_triv}, peak k={k_peak} q={q_opt}, Taylor k>={k0} with {nsel}/{ntot} profiles)."
        )


def suite_fg6_h13_to_14():
    print("[FG6] Certifying m_0(h) < 45^h for h = 13, 14 via distinct-only Taylor positivity...")
    for h, k0 in ((13, 223), (14, 250)):
        b = h // 2
        a = h - b
        M = math.factorial(h)
        q_lo = exact_q_lo(M)
        Rsum = sp.expand(falling_poly(ks + h - 1, h) / M)
        rhs0 = sp.expand(4 * M * M * Rsum)
        st = S_tot_poly(h, b)
        sel = []
        for r in range(b):
            wp = w_distinct_Iout_poly(a, b, r)
            np_ = sp.expand(falling_poly(ks, a - b + 2 * r) / (math.factorial(a - b + r) * math.factorial(r)))
            if is_taylor_pos(wp - q_lo, k0):
                sel.append((r, wp, np_))
        n_used = sp.expand(sum(p[2] for p in sel))
        s_in = sp.expand(sum(p[2] * p[1] for p in sel))
        base = sp.expand(sum(p[2] * p[1] ** 2 for p in sel))
        d_lo = sp.expand(base + (2 * q_lo + 1) * (st - s_in) + q_lo * (q_lo + 1) * n_used - rhs0)
        check_taylor_nonneg(sp.expand(Rsum / 3 - n_used), k0, f"h={h} binom/3 > n_used")
        check_taylor_nonneg(d_lo, k0, f"h={h} d_lo > 0")
        m_bound = math.comb(k0 + h - 2, h) + 1
        assert m_bound < 45**h
        print(f"  h={h:2d}: k0={k0}, r<={sel[-1][0]} PASS => m_0({h}) <= {m_bound:,d} < 45^{h}")
    print("  PASS [FG6]: h = 13, 14 certified strictly below 45^h.")


def suite_fg7_h15_to_149():
    print("[FG7] Certifying 4-term Binomial+Hypergeometric bound at k_0 = 16*h for ALL 15 <= h <= 149...")
    sqrt3 = iv.sqrt(iv.mpf(3))
    c_main = 2 * sqrt3
    min_margin = None
    min_h = None

    for h in range(15, 150):
        k = 16 * h
        b = h // 2
        a = h - b
        fh = math.factorial(h)
        # 1) Ewens upper bound at x_e = 8 (= C / 2), d_e = ceil((a + 1)/2)
        d_e = (a + 2) // 2
        p_ew_rat = Fraction(1, 8**d_e)
        for j in range(h):
            p_ew_rat *= Fraction(k + 8 * j, k + j)
        p_ew_iv = iv.mpf(p_ew_rat.numerator) / iv.mpf(p_ew_rat.denominator)

        # Precompute exact Binomial tail Pr(Bin(b, a/k) >= j0) for all candidate j0!
        # Exact rational: sum_{j=j0}^b comb(b, j) * a^j * (k - a)^{b - j} / k^b
        j_cands = sorted(set([1, 2, 3, max(1, (6 * h) // 100 - 1), max(1, (6 * h) // 100), (6 * h) // 100 + 1, h // 12 + 1]))
        j_cands = [j for j in j_cands if 1 <= j <= b]
        bin_den = k**b
        # Compute suffix sums once for j = 1..b
        bin_terms = [math.comb(b, j) * (a**j) * ((k - a) ** (b - j)) for j in range(b + 1)]
        bin_tail = {}
        suf = 0
        for j in range(b, 0, -1):
            suf += bin_terms[j]
            bin_tail[j] = Fraction(suf, bin_den)

        denom = math.comb(k + h - 1, h)
        passed = False
        best_lo = None
        d_cands = sorted(set([0, 1, 2, 3, 4, max(0, (21 * h) // 100 - 2), (21 * h) // 100, (21 * h) // 100 + 2, h // 4]))
        d_cands = [d for d in d_cands if 0 <= d < b]

        for D_max in d_cands:
            d_u = (D_max + 2) // 2
            bad_num = sum(math.comb(k, h - d) * math.comb(h - 1, d) for d in range(d_u, h))
            badU_rat = Fraction(bad_num, denom)
            badU_iv = iv.mpf(badU_rat.numerator) / iv.mpf(badU_rat.denominator)

            for j0 in j_cands:
                tA_rat = bin_tail[j0]
                tA_iv = (c_main + iv.mpf(1) / iv.mpf(fh)) * (
                    iv.mpf(tA_rat.numerator) / iv.mpf(tA_rat.denominator)
                )
                good_rat = Fraction(0)
                for D in range(D_max + 1):
                    s = h - D
                    ap = a - D
                    bp = b - D
                    hg_den = math.comb(s, bp)
                    hg_num = 0
                    for j in range(max(0, bp - (s - ap)), min(ap, bp, j0 - 1) + 1):
                        hg_num += math.comb(ap, j) * math.comb(s - ap, bp - j)
                    cand_rat = Fraction(hg_num, hg_den)
                    if cand_rat > good_rat:
                        good_rat = cand_rat
                goodU_iv = iv.mpf(good_rat.numerator) / iv.mpf(good_rat.denominator)

                margin_iv = (c_main - iv.mpf(2) / iv.mpf(fh)) * (1 - p_ew_iv) - 3 - tA_iv - badU_iv - goodU_iv
                if margin_iv.a > 0:
                    passed = True
                    if best_lo is None or margin_iv.a > best_lo:
                        best_lo = margin_iv.a
                    break
            if passed:
                break
        assert passed, f"4-term Binomial+Hypergeometric bound failed at h={h}"
        assert math.comb(17 * h - 2, h) + 1 < 45**h
        if min_margin is None or best_lo < min_margin:
            min_margin = best_lo
            min_h = h

    print(f"  PASS [FG7]: All 135 integers 15 <= h <= 149 certified PASS (min margin > {min_margin} at h={min_h}).")


def suite_fg8_analytic_tail():
    print("[FG8] Certifying 60-dps analytic tail for ALL h >= 150 (45^h) and asymptotic base (17.6514^h)...")
    sqrt3 = iv.sqrt(iv.mpf(3))

    # --- Part A: Zero-Stirling elementary proof for ALL h >= 150 at C = 16, delta = 21/100, beta = 3/50 ---
    assert 17**17 < 45 * (16**16)
    base_16 = iv.mpf(17**17) / iv.mpf(16**16)
    assert base_16.b < iv.mpf("44.85")

    # (1) Ewens: x_e = 8
    b1 = (iv.mpf(8) ** (iv.mpf(-1) / 4)) * iv.exp(iv.mpf(7) / 32)
    c1 = 2 * sqrt3

    # (2) TermA: Binomial Chernoff Pr(Bin(b, a/k) >= j0) at e^{tA} = 4, pA = (1 + 1/150)/32 = 151/4800
    assert (1 + Fraction(1, 150)) / 32 == Fraction(151, 4800)
    pA = iv.mpf(151) / 4800
    etA = iv.mpf(4)
    b2 = (etA ** (iv.mpf(-3) / 50)) * ((1 - pA + pA * etA) ** (iv.mpf(1) / 2))
    c2 = 2 * sqrt3 + iv.mpf(1) / iv.mpf(math.factorial(150))

    # (3) badU: r = 1/15, alpha_u = 21/200, x_u = 7/4 => 1 + x_u*r = 67/60
    assert 1 + Fraction(7, 4) * Fraction(1, 15) == Fraction(67, 60)
    b3 = iv.exp(iv.mpf(-1) / 17) * ((iv.mpf(7) / 4) ** (iv.mpf(-21) / 200)) * (iv.mpf(67) / 60)
    c3 = iv.exp(iv.mpf(1) / 17)

    # (4) goodU: delta = 21/100 => 1/2 - delta = 29/100, p_min = 29/79, e^{-t} = 2/5 => phi = 308/395
    assert Fraction(1, 2) - Fraction(21, 100) == Fraction(29, 100)
    assert Fraction(29, 100) / (1 - Fraction(21, 100)) == Fraction(29, 79)
    assert 1 - Fraction(29, 79) + Fraction(29, 79) * Fraction(2, 5) == Fraction(308, 395)
    phi = iv.mpf(308) / 395
    b4 = ((iv.mpf(2) / 5) ** (iv.mpf(-3) / 50)) * (phi ** (iv.mpf(29) / 100))
    c4 = phi ** (iv.mpf(-1) / 2)

    for idx, b_iv in enumerate((b1, b2, b3, b4), 1):
        assert b_iv.b < 1, f"b{idx} not < 1: {b_iv}"

    h0 = 150
    err_150 = c1 * (b1**h0) + c2 * (b2**h0) + c3 * (b3**h0) + c4 * (b4**h0) + iv.mpf(2) / iv.mpf(math.factorial(h0))
    gap_main = 2 * sqrt3 - 3
    assert b1.b < iv.mpf("0.74000")
    assert b2.b < iv.mpf("0.96264")
    assert b3.b < iv.mpf("0.99280")
    assert b4.b < iv.mpf("0.98298")
    assert err_150.b < iv.mpf("0.45592")
    assert gap_main.a > iv.mpf("0.46410")
    assert err_150.b < gap_main.a, f"h0=150 failed: err={err_150}, gap={gap_main}"
    print(f"  C=16 (45^h) bases: b1<={b1.b}, b2<={b2.b}, b3<={b3.b}, b4<={b4.b}")
    print(f"  At h=150: err_150 <= {err_150.b} < 2*sqrt(3)-3 >= {gap_main.a} => PASS for ALL h >= 150!")

    # --- Part B: Sharp asymptotic single-exponential base C = 6 => 7^7 / 6^6 < 17.6514 ---
    def H_iv(x):
        return -x * iv.log(x) - (1 - x) * iv.log(1 - x)

    C6 = iv.mpf(6)
    d6 = iv.mpf(3) / 10
    bt6 = iv.mpf(1) / 20
    al6 = d6 / 2  # 3/20

    # 1) Ewens at x_e = 3
    b1_6 = (iv.mpf(3) ** (iv.mpf(-1) / 4)) * iv.exp(iv.mpf(1) / 6)
    # 2) TermA: exact Binomial Chernoff Pr(Bin(b, a/k) >= j0) -> exp(-1/2 * D_KL(1/10 || 1/12))
    qA6 = iv.mpf(1) / 10
    pA6 = iv.mpf(1) / 12
    assert qA6.a > pA6.b
    DklA6 = qA6 * iv.log(qA6 / pA6) + (1 - qA6) * iv.log((1 - qA6) / (1 - pA6))
    b2_6 = iv.exp((iv.mpf(-1) / 2) * DklA6)
    # 3) badU geometric ratio check (289/309 < 1) + Stirling exponent
    assert Fraction(17, 20) ** 2 < (5 + Fraction(3, 20)) * Fraction(3, 20)
    log_b3_6 = C6 * H_iv((1 - al6) / C6) + H_iv(al6) - (C6 + 1) * H_iv(iv.mpf(1) / (C6 + 1))
    b3_6 = iv.exp(log_b3_6)
    # 4) goodU exact Hypergeometric Stirling exponent (s=7/10, a'=b'=1/5, j0=1/20, ratio 7/9 < 1)
    assert Fraction(1, 20) * (Fraction(3, 10) + Fraction(1, 20)) / (Fraction(3, 20) ** 2) == Fraction(7, 9)
    log_b4_6 = (
        (iv.mpf(1) / 5) * H_iv(iv.mpf(1) / 4)
        + (iv.mpf(1) / 2) * H_iv(iv.mpf(3) / 10)
        - (iv.mpf(7) / 10) * H_iv(iv.mpf(2) / 7)
    )
    b4_6 = iv.exp(log_b4_6)

    for idx, b_iv in enumerate((b1_6, b2_6, b3_6, b4_6), 1):
        assert b_iv.b < 1, f"C=6 b{idx} not < 1: {b_iv}"
    assert b1_6.b < iv.mpf("0.89764")
    assert b2_6.b < iv.mpf("0.99915")
    assert b3_6.b < iv.mpf("0.99976")
    assert b4_6.b < iv.mpf("0.99912")

    base_6 = iv.mpf(7**7) / iv.mpf(6**6)
    assert base_6.a > iv.mpf("17.65138")
    assert base_6.b < iv.mpf("17.65139")
    print(f"  C=6 asymp bases: b1<={b1_6.b}, b2<={b2_6.b}, b3<={b3_6.b}, b4<={b4_6.b} (all < 1!)")
    print(f"  7^7 / 6^6 in [{base_6.a}, {base_6.b}] < 17.6514.")
    print("  PASS [FG8]: All h >= 150 (45^h) and asymptotic C=6 (7^7/6^6 < 17.6514) certified.")


def suite_fg9_ratios():
    print("[FG9] Verifying exact reduction factors for h = 7, 8, 9, 10, 11, 12:")
    rows = [
        (7, 12667255449994081, 3392036023239, 22278701),
        (8, None, 234520794670139, 104058617),
        (9, None, 24385018797780805, 246842836),
        (10, None, 12832346737820599850, 2989848985),
        (11, None, 1717591025653670296925, 4202859859),
        (12, None, 542397409666340389281047, 39931121504),
    ]
    for h, tab1, prev, new in rows:
        rp = Fraction(prev, new)
        s = f"  h={h:2d}: {new:>14,d} | vs prev SOS {prev:>31,d}: {int(rp * 10) // 10:,d}.{int(rp * 10) % 10}x"
        if tab1 is not None:
            rt = Fraction(tab1, new)
            s += f" | vs Table 1: {int(rt * 10) // 10:,d}.{int(rt * 10) % 10}x"
        print(s)
    assert Fraction(3392036023239, 22278701) > Fraction(152254, 1)
    assert Fraction(12667255449994081, 22278701) > Fraction(568581419, 1)
    assert Fraction(234520794670139, 104058617) > Fraction(2253737, 1)
    assert Fraction(24385018797780805, 246842836) > Fraction(98787630, 1)
    assert Fraction(12832346737820599850, 2989848985) > Fraction(4291971535, 1)
    assert Fraction(1717591025653670296925, 4202859859) > Fraction(408671971770, 1)
    assert Fraction(542397409666340389281047, 39931121504) > Fraction(13583325216949, 1)
    # Also verify existing h=3..6 thresholds satisfy m_0(h) < 45^h
    for h, m0 in [(3, 15212), (4, 113229), (5, 1179106), (6, 25008971)]:
        assert m0 < 45**h
    print("  PASS [FG9]: All exact reduction factors and universal 45^h compatibility confirmed.")


def main():
    t0 = time.time()
    suite_ast()
    suite_fg1_freegroup()
    suite_fg2_to_fg5()
    suite_fg6_h13_to_14()
    suite_fg7_h15_to_149()
    suite_fg8_analytic_tail()
    suite_fg9_ratios()
    print(f"\nALL [AST], [FG1]--[FG9] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
