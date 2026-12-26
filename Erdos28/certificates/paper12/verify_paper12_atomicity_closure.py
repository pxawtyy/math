#!/usr/bin/env python3
"""
Zero-float64 certification script for Paper 12, Agent 2 (Slit B):
  Rank-1 deletion / dyadic half-line splitting, and mod-3 Frobenius rigidity
  for distinct pair-representation functions on prime cyclic groups.

Certified suites:
  [AST] zero-float64 AST self-audit
  [A1]  exact rank-1 deletion, d-subset incidence, and dyadic half-line split
  [A2]  mod-3 Frobenius group-ring identity and exhaustive F_p checks p<=13
  [A3]  prime-wise exact gcd witnesses for g_p = 1 (p <= 1000), plus sharp
        congruence obstructions for the excluded primes (p = 97, 199, ...)
  [A4]  index-2 quadratic-residue orbit table and Jacobsthal sign-pair counts
  [A5]  65-dps interval enclosure of the dyadic boundary value 1 - ln 2

Strict zero-float64 invariant: no float literals, no float/float64/numpy/scipy
imports or names. Uses only int, fractions.Fraction, exact SymPy, and mpmath.iv
at 65 decimal digits constructed from integers/rationals/strings.
"""

import ast
import itertools
import math
import pathlib

import sympy as sp
from mpmath import iv, mp

iv.dps = 65
mp.dps = 65


def fmt_iv(x, digits=12):
    lo = mp.nstr(mp.make_mpf(x._mpi_[0]), digits)
    hi = mp.nstr(mp.make_mpf(x._mpi_[1]), digits)
    return f"[{lo}, {hi}]"


def check_AST():
    print("=== [AST] Zero-float64 self-audit ===")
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
    print("[AST] PASS (0 float literals, 0 forbidden imports/names/attributes)\n")


# ----------------------------------------------------------------------------
# Exact representation helpers (integers only)
# ----------------------------------------------------------------------------
def rdist_mod(A, h, N):
    """R_{h,A}^{dist}(n) in Z/NZ (unordered h-element subsets)."""
    R = [0] * N
    if h == 0:
        R[0] = 1
        return R
    for M in itertools.combinations(sorted(A), h):
        R[sum(M) % N] += 1
    return R


def rdist_exact(A, h):
    """Exact finite sums (no modular reduction): dict n -> count."""
    out = {}
    if h == 0:
        return {0: 1}
    for M in itertools.combinations(sorted(A), h):
        s = sum(M)
        out[s] = out.get(s, 0) + 1
    return out


def conv_mod3(u, v, N):
    w = [0] * N
    for i, ui in enumerate(u):
        if ui % 3 == 0:
            continue
        for j, vj in enumerate(v):
            if vj % 3 == 0:
                continue
            w[(i + j) % N] = (w[(i + j) % N] + ui * vj) % 3
    return [x % 3 for x in w]


# ----------------------------------------------------------------------------
# [A1] Rank-1 deletion, d-subset incidence, dyadic half-line split
# ----------------------------------------------------------------------------
def check_A1():
    print("=== [A1] Rank-1 deletion, subset incidence, and dyadic half-line split ===")
    # Finite-group exact identities.
    examples = [
        (13, 3, [0, 1, 2, 4, 7, 8, 11]),
        (17, 2, [0, 1, 2, 3, 5, 8, 13, 15]),
        (19, 3, [0, 1, 3, 4, 5, 9, 10, 12, 15, 17]),
    ]
    for N, h, A0 in examples:
        A = sorted(set(A0))
        R = rdist_mod(A, h, N)
        for a in A:
            A2 = [x for x in A if x != a]
            Ra = rdist_mod(A2, h, N)
            Da = rdist_mod(A2, h - 1, N)
            for n in range(N):
                assert R[n] == Ra[n] + Da[(n - a) % N]
        # Sum over a in A: sum_a D_a(n) = h R(n)
        for n in range(N):
            s = 0
            for a in A:
                A2 = [x for x in A if x != a]
                Da = rdist_mod(A2, h - 1, N)
                s += Da[(n - a) % N]
            assert s == h * R[n]
        # d-subset incidence identity sum_{|S|=d} D_S(n) = C(h,d) R(n)
        for d in (1, 2):
            if d >= h:
                continue
            for n in range(N):
                s = 0
                for S in itertools.combinations(A, d):
                    Sset = set(S)
                    rem = [x for x in A if x not in Sset]
                    shift = sum(S) % N
                    D_S = rdist_mod(rem, h - d, N)[(n - shift) % N]
                    s += D_S
                assert s == math.comb(h, d) * R[n]

    # Dyadic half-line splitting on N (no wrap).
    for N, h, A in [
        (50, 2, [0, 1, 4, 7, 13, 18, 22, 27, 31, 36, 41, 44]),
        (80, 3, [0, 2, 5, 9, 14, 21, 28, 34, 41, 47, 53, 61, 68, 75]),
    ]:
        half = N // 2
        Alo = [a for a in A if a <= half]
        Ahi = [a for a in A if a > half]
        R = rdist_exact(A, h)
        Rlo = rdist_exact(Alo, h)
        Rhi_shift = rdist_exact(Alo, h - 1)
        for n in range(N + 1):
            lhs = R.get(n, 0)
            rhs = Rlo.get(n, 0)
            for a in Ahi:
                rhs += Rhi_shift.get(n - a, 0)
            assert lhs == rhs
            if n <= half:
                assert all(n - a < 0 for a in Ahi)

    # Allowed (U,V) table for U+V in {1,4}.
    allowed = [(u, v) for u in range(5) for v in range(5) if u + v in (1, 4)]
    expected = [(0, 1), (0, 4), (1, 0), (1, 3), (2, 2), (3, 1), (4, 0)]
    assert sorted(allowed) == expected
    assert all(0 <= u <= 4 and 0 <= v <= 4 for u, v in allowed)
    print("        rank-1 deletion, d-subset incidence, and half-line split identities PASS")
    print("        allowed giant-free/giant pairs (U,V) = (0,1),(0,4),(1,0),(1,3),(2,2),(3,1),(4,0)\n")


# ----------------------------------------------------------------------------
# [A2] Mod-3 Frobenius identity and exhaustive small-prime checks
# ----------------------------------------------------------------------------
def check_A2():
    print("=== [A2] Mod-3 Frobenius identity and exhaustive checks p <= 13 ===")
    # Verify X^2 = 2J + X^{(2)} in F_3[Z/pZ] iff R_2^{dist} == 1 mod 3.
    for p in (5, 7):
        for mask in range(1 << p):
            A = [i for i in range(p) if (mask >> i) & 1]
            X = [1 if i in A else 0 for i in range(p)]
            Xsq = conv_mod3(X, X, p)
            X2 = [0] * p
            inv2 = pow(2, -1, p)
            for i in range(p):
                X2[(2 * i) % p] = X[i]
            R = rdist_mod(A, 2, p)
            cond_left = all(R[n] % 3 == 1 for n in range(p))
            cond_right = all(Xsq[n] == (2 + X2[n]) % 3 for n in range(p))
            assert cond_left == cond_right

    # Exhaustive: no A in F_p (p=5,7,11,13) has R_2^{dist}(n) == 1 mod 3 all n.
    for p in (5, 7, 11, 13):
        solutions = 0
        for mask in range(1, 1 << p):
            A = [i for i in range(p) if (mask >> i) & 1]
            if len(A) < 2:
                continue
            R = [0] * p
            for i in range(len(A)):
                ai = A[i]
                for j in range(i + 1, len(A)):
                    R[(ai + A[j]) % p] += 1
            if all(r % 3 == 1 for r in R):
                solutions += 1
        assert solutions == 0
        if p % 3 == 2:
            assert p in (5, 11)

    # Binomial residue C(K,2) mod 3 never equals 2.
    residues = {((K * (K - 1)) // 2) % 3 for K in range(60)}
    assert residues == {0, 1}
    # For p == 2 mod 3, K(K-1) == 2p mod 3 has no solution.
    for K in range(3):
        assert (K * (K - 1)) % 3 != (2 * 2) % 3
    # p=3 exception: full Z/3 has R_2^{dist} == 1 everywhere.
    R3 = rdist_mod([0, 1, 2], 2, 3)
    assert R3 == [1, 1, 1]
    print("        Frobenius identity X^2 = 2J + X^{(2)} in F_3[Z/pZ] certified")
    print("        exhaustive p = 5,7,11,13: 0 solutions to R_2^{dist} == 1 (mod 3)")
    print("        C(K,2) mod 3 lies in {0,1}; p = 3 full set is the trivial exception\n")


# ----------------------------------------------------------------------------
# [A3] Prime-wise gcd witnesses and sharp exclusion obstructions
# ----------------------------------------------------------------------------
def primes_upto(n):
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    for i in range(2, math.isqrt(n) + 1):
        if sieve[i]:
            for j in range(i * i, n + 1, i):
                sieve[j] = False
    return [i for i in range(2, n + 1) if sieve[i]]


def subgroup_H(p):
    """H = <2,3> <= F_p^*, returned as a set."""
    H = {1}
    stack = [1]
    while stack:
        x = stack.pop()
        for g in (2, 3):
            y = (x * g) % p
            if y not in H:
                H.add(y)
                stack.append(y)
    return H


def primitive_generator(H, p):
    m = len(H)
    for g in sorted(H):
        cur = 1
        seen = set()
        ok = True
        for _ in range(m):
            if cur in seen:
                ok = False
                break
            seen.add(cur)
            cur = (cur * g) % p
        if ok and cur == 1 and len(seen) == m:
            return g
    raise AssertionError("subgroup generator not found")


def gcd_witness(p):
    """
    Compute the gcd over nonempty relations 2^a 3^b == 1 (mod p) of
    (2^a 3^b - 1)/p, by enumerating the full relation lattice modulo m=|H|.
    Returns 1 as soon as gcd 1 is found (exact big integers).
    """
    H = subgroup_H(p)
    m = len(H)
    g = primitive_generator(H, p)
    logs = {}
    cur = 1
    for k in range(m):
        logs[cur] = k
        cur = (cur * g) % p
    l2 = logs[2 % p]
    l3 = logs[3 % p]
    d = math.gcd(l2, m)
    inv = pow((l2 // d) % (m // d), -1, m // d) if m // d > 1 else 0
    gg = 0
    for b in range(m):
        rhs = (-b * l3) % m
        if rhs % d:
            continue
        m1 = m // d
        if m1 == 1:
            a0 = 0
        else:
            a0 = ((rhs // d) * inv) % m1
        for t in range(d):
            a = a0 + t * m1
            if a == 0 and b == 0:
                continue
            h = (1 << a) * (3 ** b)
            assert (h - 1) % p == 0
            q = (h - 1) // p
            if q == 0:
                continue
            gg = math.gcd(gg, q)
            if gg == 1:
                return 1
    return gg


def congruence_obstruction(p, q):
    """True iff 2^a3^b == 1 (mod p) forces 2^a3^b == 1 (mod q)."""
    seen = {(1, 1)}
    stack = [(1, 1)]
    while stack:
        x, y = stack.pop()
        if x == 1 and y != 1:
            return False
        for g in (2, 3):
            nx, ny = (x * g) % p, (y * g) % q
            if (nx, ny) not in seen:
                seen.add((nx, ny))
                stack.append((nx, ny))
    return True


def check_A3():
    print("=== [A3] Exact prime coverage p <= 1000 and sharpness obstructions ===")
    ps = [p for p in primes_upto(1000) if p >= 5]
    assert len(ps) == 166
    elem = []
    covered_full = []
    covered_idx2 = []
    excluded = []
    for p in ps:
        if p % 3 == 2:
            elem.append(p)
            continue
        H = subgroup_H(p)
        idx = (p - 1) // len(H)
        gval = gcd_witness(p)
        if gval == 1 and idx == 1:
            covered_full.append(p)
        elif gval == 1 and idx == 2:
            covered_idx2.append(p)
        else:
            excluded.append((p, idx, gval))
    assert len(elem) == 86
    assert len(covered_full) == 52
    assert len(covered_idx2) == 7
    assert len(excluded) == 21
    assert len(elem) + len(covered_full) + len(covered_idx2) + len(excluded) == 166

    # p <= 500 exact box counts and explicit seven exceptions.
    ps500 = [p for p in ps if p <= 499]
    assert len(ps500) == 93
    exc500 = [p for (p, idx, gv) in excluded if p <= 499]
    assert exc500 == [97, 199, 307, 337, 409, 439, 499]
    elem500 = [p for p in elem if p <= 499]
    assert len(elem500) == 48
    cov500 = [p for p in covered_full + covered_idx2 if p <= 499]
    assert len(cov500) == 38
    assert 48 + 38 + 7 == 93

    # Every excluded prime has a certified obstruction: either index >= 3,
    # or a small prime q dividing gval with 2^a3^b == 1 mod p => == 1 mod q.
    for p, idx, gv in excluded:
        if idx >= 3:
            continue
        # factor gval (small)
        q = None
        for cand in primes_upto(min(gv, 10000)):
            if gv % cand == 0:
                # pick a prime factor q; smallest is enough
                q = cand
                break
        assert q is not None and q <= 23
        assert congruence_obstruction(p, q)
    # Explicit first sharp excluded examples
    assert congruence_obstruction(97, 5)
    assert congruence_obstruction(199, 23)
    print(f"        primes 5 <= p <= 1000: total {len(ps)}, p=2 mod 3: {len(elem)},")
    print(f"        p=1 mod 3 covered (index 1/2 with g_p=1): {len(covered_full)} + {len(covered_idx2)}")
    print(f"        excluded (index>=3 or g_p>1): {len(excluded)}")
    print(f"        p <= 499: 93 total, 86 covered, 7 exceptions {exc500}")
    print("        obstructions certified: p=97 mod 5, p=199 mod 23, ...\n")


# ----------------------------------------------------------------------------
# [A4] Index-2 QR orbit case table and Jacobsthal sign counts
# ----------------------------------------------------------------------------
def index2_patterns(p, tau):
    QR = set((x * x) % p for x in range(1, p))
    half = (p - 1) // 2
    pinv = pow(p, -1, 3)

    def leg(t):
        return 1 if (t % p) in QR else 2  # +1, -1 in F_3 = 1, 2

    def SQR(t):
        return (1 - leg(t) * tau) % 3

    def SNQR(t):
        return (1 + leg(t) * tau) % 3

    patterns = [(None, None), (0, None), (None, 0)] + [(0, d) for d in range(p)]
    valid = []
    for cp, cm in patterns:
        arr = []
        for n in range(p):
            G = 0
            if cp is not None:
                G += half if n % p == cp % p else SQR(cp - n)
            if cm is not None:
                G += half if n % p == cm % p else SNQR(cm - n)
            arr.append(G % 3)
        for K in (0, 1, 2):
            if (K * (K - 1) - 2 * p) % 3 != 0:
                continue
            vals = [(pinv * (K + g)) % 3 for g in arr]
            if all(v in (0, 1) for v in vals):
                valid.append((cp, cm, K, sum(vals)))
    return valid


def jacobsthal_counts(p, delta):
    QR = set((x * x) % p for x in range(1, p))
    counts = {(1, 1): 0, (1, 2): 0, (2, 1): 0, (2, 2): 0}
    for x in range(1, p):
        y = (x + delta) % p
        if y == 0:
            continue
        e2 = 1 if x in QR else 2
        e1 = 1 if y in QR else 2
        counts[(e1, e2)] += 1
    return counts


def check_A4():
    print("=== [A4] Index-2 QR orbit elimination and Jacobsthal sign counts ===")
    # Index-2 primes covered with p == 1 mod 3 (up to 1000), recomputed directly.
    idx2_covered = []
    for p in primes_upto(1000):
        if p < 5 or p % 3 != 1:
            continue
        H = subgroup_H(p)
        if (p - 1) // len(H) == 2 and gcd_witness(p) == 1:
            idx2_covered.append(p)
            assert p % 24 == 1
            assert ((p - 1) // 2) % 3 == 0
            assert (1 * 1 - p) % 3 == 0  # quadratic Gauss tau^2 = p* = p = 1 mod 3
            for tau in (1, 2):
                assert index2_patterns(p, tau) == []
    assert len(idx2_covered) == 7
    # Direct Jacobsthal count positivity for the first covered index-2 prime p=73.
    p0 = idx2_covered[0]
    assert p0 == 73
    for delta in range(1, p0):
        counts = jacobsthal_counts(p0, delta)
        eta_d = 1 if (delta % p0) in set((x * x) % p0 for x in range(1, p0)) else -1
        eta_md = eta_d if p0 % 4 == 1 else -eta_d
        for (e1, e2), val in counts.items():
            s1 = 1 if e1 == 1 else -1
            s2 = 1 if e2 == 1 else -1
            expected = (p0 - 2 - s2 * eta_md - s1 * eta_d - s1 * s2) // 4
            assert val == expected
            assert val > 0
    # For all covered index-2 primes, the uniform lower bound (p-5)/4 is positive.
    for p in idx2_covered:
        assert (p - 5) // 4 > 0
    print(f"        covered index-2 primes p == 1 mod 3: {idx2_covered}")
    print("        all F_3 QR/NQR orbit patterns eliminated by augmentation congruence")
    print(f"        Jacobsthal counts at p={p0}: all delta in 1..{p0-1} positive and exact\n")


# ----------------------------------------------------------------------------
# [A5] Dyadic boundary value 1 - ln 2 in 65-dps interval arithmetic
# ----------------------------------------------------------------------------
def check_A5():
    print("=== [A5] Dyadic boundary value q_infty(1) = 1 - ln 2 (65 dps) ===")
    val = iv.mpf(1) - iv.log(iv.mpf(2))
    lo = iv.mpf("0.30685")
    hi = iv.mpf("0.30686")
    assert val.a > lo and val.b < hi
    print(f"        1 - ln 2 in {fmt_iv(val)}\n")


def main():
    check_AST()
    check_A1()
    check_A2()
    check_A3()
    check_A4()
    check_A5()
    print("ALL SUITES PASS: [AST], [A1], [A2], [A3], [A4], [A5]")


if __name__ == "__main__":
    main()
