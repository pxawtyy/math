"""Zero-float64 verifier for Theorem (thm:harmonic_annihilation_3wave_counterexample)
in Erdos28/papers/paper12/paper12.tex.
Run: python -B verify_paper12_harmonic_annihilation.py
"""
import ast
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial
from pathlib import Path
from mpmath import iv

iv.dps = 50


def audit_ast():
    src = Path(__file__).read_text(encoding="utf-8-sig")
    tree = ast.parse(src)
    banned = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in banned, f"float literal: {node.value}"
        if isinstance(node, (ast.Name, ast.Attribute, ast.alias)):
            nm = getattr(node, "id", getattr(node, "attr", getattr(node, "name", "")))
            assert not (set(nm.split(".")) & banned), f"banned name: {nm}"
        if isinstance(node, ast.ImportFrom):
            assert node.module not in banned, f"banned import: {node.module}"
    print("[AST] zero-float64 audit PASS")


def iv_cos_sin_table(N):
    two_pi = iv.mpf(2) * iv.pi
    table = []
    for k in range(N):
        ang = two_pi * iv.mpf(k) / iv.mpf(N)
        table.append((iv.cos(ang), iv.sin(ang)))
    return table


def iv_ZA_values(N, A):
    K = len(A)
    cs = iv_cos_sin_table(N)
    vals = []
    for xi in range(N):
        re = iv.mpf(0)
        im = iv.mpf(0)
        for a in A:
            c, s = cs[(xi * a) % N]
            re += c
            im -= s
        vals.append((re * re + im * im) / iv.mpf(K))
    return vals


def check_HA1_parseval_and_distinct():
    # Exact Parseval identity and exact distinct-tuple multiplicity W_dist = p! q! R_multi
    N = 19
    A = [0, 1, 4, 11]
    K = len(A)
    ZA = iv_ZA_values(N, A)
    for (a, b, p, q) in [(1, 2, 2, 1), (1, 3, 1, 1), (2, 3, 1, 1)]:
        lhs = sum((ZA[(a * xi) % N] ** p) * (ZA[(b * xi) % N] ** q) for xi in range(N)) / iv.mpf(N)
        W = Counter()
        W_dist = Counter()
        M_dist = {}
        for xs in product(A, repeat=p):
            for ys in product(A, repeat=q):
                s = (a * sum(xs) + b * sum(ys)) % N
                W[s] += 1
                tup = xs + ys
                if len(set(tup)) == p + q:
                    W_dist[s] += 1
                    key = (frozenset(xs), frozenset(ys))
                    M_dist.setdefault(s, set()).add(key)
        rhs = iv.mpf(sum(v * v for v in W.values())) / iv.mpf(K ** (p + q))
        diff = abs(lhs - rhs)
        assert diff.b < iv.mpf("1e-40"), f"Parseval mismatch: {diff}"
        pfqf = factorial(p) * factorial(q)
        for s, cnt in W_dist.items():
            assert cnt == pfqf * len(M_dist[s]), f"Multiplicity mismatch at s={s}"
    print("[HA1] exact Parseval and distinct-tuple p!q! multiplicity PASS")


def check_HA2_exponential_rates():
    # Rate R(a, b, t) = p' ln(p'/e) + q' ln(q'/e), p' = (1 - b*t)/a, q' = t
    # Evaluated at rational points t in (0, 1/b) certified strictly below -1
    cases = [
        (1, 2, Fraction(250, 1000), "-1.44314"),
        (1, 3, Fraction(154, 1000), "-1.31360"),
        (1, 4, Fraction(107, 1000), "-1.23760"),
        (1, 9, Fraction(35, 1000), "-1.09640"),
        (2, 3, Fraction(147, 1000), "-1.06460"),
    ]
    for a, b, t_frac, ub_str in cases:
        t = iv.mpf(t_frac.numerator) / iv.mpf(t_frac.denominator)
        p = (iv.mpf(1) - iv.mpf(b) * t) / iv.mpf(a)
        assert p.a > 0 and t.a > 0
        rate = p * (iv.log(p) - iv.mpf(1)) + t * (iv.log(t) - iv.mpf(1))
        assert rate.b < iv.mpf(ub_str), f"Rate bound failed for {b}/{a}: {rate}"
        assert rate.b < iv.mpf(-1), f"Not below -1 for {b}/{a}: {rate}"
    print("[HA2] harmonic rates (2/1, 3/1, 4/1, 9/1, 3/2) certified below -1 PASS")


def check_HA3_weighted_l2_universal():
    # g(t) = (1 - k*t) ln(1 - k*t) + t ln(t) + t*(k - 1 + ln(M)) < 0 for small t > 0
    for k in (2, 3, 5, 10):
        for M in (1, 10, 1000):
            # Choose explicit rational t_star = 1 / (100 * k * M)
            t = iv.mpf(1) / iv.mpf(100 * k * M)
            u = iv.mpf(1) - iv.mpf(k) * t
            assert u.a > 0
            g_val = u * iv.log(u) + t * iv.log(t) + t * (iv.mpf(k - 1) + iv.log(iv.mpf(M)))
            assert g_val.b < 0, f"g(t) not negative for k={k}, M={M}: {g_val}"
    print("[HA3] weighted L^2 universal negative exponent g(t*) < 0 PASS")


def check_HA4_three_wave_identity_and_rate():
    # Exact 3-wave identity at m = h/2:
    # (1/N^2) sum_{xi1, xi2} Z(xi1)^m Z(xi2)^m Z(xi1+xi2)^m = (1/K^{3m}) sum_Delta D_m(Delta)^3
    N = 13
    A = [0, 1, 4]
    K = len(A)
    m = 2
    ZA = iv_ZA_values(N, A)
    lhs = iv.mpf(0)
    for xi1 in range(N):
        z1 = ZA[xi1] ** m
        for xi2 in range(N):
            lhs += z1 * (ZA[xi2] ** m) * (ZA[(xi1 + xi2) % N] ** m)
    lhs /= iv.mpf(N * N)
    r_m = Counter(sum(tup) % N for tup in product(A, repeat=m))
    Dm = Counter()
    for d in range(N):
        Dm[d] = sum(r_m[n] * r_m[(n + d) % N] for n in range(N))
    rhs = iv.mpf(sum(v ** 3 for v in Dm.values())) / iv.mpf(K ** (3 * m))
    diff = abs(lhs - rhs)
    assert diff.b < iv.mpf("1e-40"), f"3-wave identity mismatch: {diff}"

    # Unconditional 3-wave rate at p/h = 1/6: 2*p*ln(p/e) + (1-p)*ln((1-p)/e) + 2p...
    # Specifically for E[Z(xi1)^p Z(xi2)^p Z(xi1+xi2)^{h-p}] / (h! * h^p) <= 4 * p!^2 (h-p)! / (h! * h^p)
    # Check normalized rate for p/h = 1/6: 2*(1/6)*ln(1/(6e)) + (5/6)*ln(5/(6e)) - (-1) ...
    # Rate of (p!^2 (h-p)!) / h^{h+p} = 2*(p/h)*ln(p/(e*h)) + (1-p/h)*ln((1-p/h)/e)
    p_rat = iv.mpf(1) / iv.mpf(6)
    q_rat = iv.mpf(5) / iv.mpf(6)
    rate_16 = iv.mpf(2) * p_rat * (iv.log(p_rat) - iv.mpf(1)) + q_rat * (iv.log(q_rat) - iv.mpf(1))
    assert rate_16.b < iv.mpf("-1.9158"), f"3-wave rate at 1/6 failed: {rate_16}"
    p_rat2 = iv.mpf(1) / iv.mpf(5)
    q_rat2 = iv.mpf(4) / iv.mpf(5)
    rate_15 = iv.mpf(2) * p_rat2 * (iv.log(p_rat2) - iv.mpf(1)) + q_rat2 * (iv.log(q_rat2) - iv.mpf(1))
    assert rate_15.b < iv.mpf("-2.0"), f"3-wave rate at 1/5 not below -2: {rate_15}"
    print("[HA4] exact 3-wave Parseval identity and rates (-1.9158 at 1/6, < -2 at 1/5) PASS")


def check_HA5_counterexample_disjointness():
    # Multilinear support {-1, 0, +1}^d \ {0} is 100% disjoint from k * ({-1, 0, +1}^d \ {0}) for all k >= 2
    d = 4
    S = {v for v in product((-1, 0, 1), repeat=d) if any(v)}
    for k in range(2, 11):
        kS = {tuple(k * x for x in v) for v in S}
        assert S.isdisjoint(kS), f"Non-disjoint at k={k}"
    print("[HA5] multilinear k-free counterexample disjointness (k=2..10) PASS")


if __name__ == "__main__":
    audit_ast()
    check_HA1_parseval_and_distinct()
    check_HA2_exponential_rates()
    check_HA3_weighted_l2_universal()
    check_HA4_three_wave_identity_and_rate()
    check_HA5_counterexample_disjointness()
    print("PASS")
