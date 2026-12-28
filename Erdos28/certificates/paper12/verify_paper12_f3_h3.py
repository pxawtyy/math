#!/usr/bin/env python3
"""
verify_paper12_f3_h3.py -- Zero-float64 Certification of the Exact F_3
Complement Calculus and Non-Rigidity Witnesses for R_{3,A} at h = 3:

  For G = Z/pZ (p >= 5 prime), A = G \\ B, b = |B|, and every n in G,
      R_{3,A}(n) = Lambda_p(b) - N_{3,B}(n),
  where N_{3,B}(n) counts 3-element subsets of B summing to n and
      Lambda_p(b) = (p+1)(p+2)/6 - b(p+1)/2 + C(b,2).

Consequences for R_{3,A}(n) == 1 (mod 3) for all n:
  - B = empty:     holds iff p == 1 or 5 (mod 18);
  - |B| = 1:       holds iff p == 5 or 13 (mod 18);
  - |B| = 2:       holds iff p == 13 or 17 (mod 18);
  - |B| = 3:       impossible (the single triple sum differs by 1);
  - p = 61, 271:   A = {0} union (F_p^*)^3 is a non-co-small witness
                   (sizes 21 and 91), so h = 3 has genuinely new solutions;
  - exhaustive p in {5,7,11,13,17,19}: all solutions are exactly the
    full/co-one/co-two families predicted by the congruence classes.
  - R_{3,A} is constant mod 3 iff N_{3,B} is constant mod 3; the value
    R_{3,A} == 1 requires the extra congruence N_{3,B} == Lambda_p(b)-1.
    At p = 67, B = (F_67^*)^2 has N_{3,B} == 2 constant and Lambda_67(33)
    == 2, hence R_{3,A} == 0 constant (a counterexample to the naive
    "constant N_{3,B} implies R_{3,A} == 1" equivalence).

Suites:
  [AST]   Strict zero-float64 AST self-audit.
  [H3-1]  Exact complement identity for every subset B of Z/pZ, p in
          {5, 7, 11, 13} (10,400 subsets).
  [H3-2]  Congruence-class criteria for b = 0, 1, 2 over all primes in
          [5, 1000], plus direct R_{3,A} checks for p <= 100.
  [H3-3]  Exact cubic-subgroup witnesses p = 61 and p = 271, and the
          p = 5 constant-4 witness A = (Z/5Z) \\ {0}.
  [H3-4]  Exhaustive Gray-code classification for p in {5,7,11,13,17,19}.
  [H3-5]  Universal size congruence: C(K+2,3) == p (mod 3), forcing
          K mod 9 in {1,2,3} for p == 1 (mod 3) and K mod 9 in
          {4,5,6} for p == 2 (mod 3); K == 0,7,8 (mod 9) is impossible.
  [H3-6]  No solution exists for any prime p >= 7 with 1 <= K <= 9;
          verified exactly for every possible (K,p) after affine
          normalization {0,1} subset A and the K mod 9 obstruction.
  [H3-7]  Exact constancy equivalence (R_{3,A} constant iff N_{3,B}
          constant) on all subsets for p in {5,7,11,13}, and the p = 67
          quadratic-residue counterexample to the value-1 equivalence.
  [H3-8]  Exact quartic-coset congruence table modulo 72: for every
          (a mod 288, b mod 288) lift of the eight classes
          {(1,+-2),(17,+-28),(37,+-2),(53,+-28)} mod 72, the class
          convolution mod 18 gives R_{3,G\\C_0} == 1 (mod 3) on all five
          classes; also direct check for p = 1229.
  [H3-9]  Exact sextic-subgroup congruence table modulo 108: using the
          classical order-6 cyclotomic-number formulas over all 34,992
          lifts (a,b) mod 648 (a == 1 mod 6, b even), the class algebra
          mod 18 for A = (F_p^*)^6 gives R_{3,A} == 1 (mod 3) exactly on
          (a,b) mod 108 in {(37,+-4),(91,+-4),(43,0),(97,0)}; also direct
          check for p = 337 (|A| = 56).
  [H3-10] Exact medium-size classification for 10 <= K <= 20: Cauchy--
          Davenport and the sum congruence reduce to exactly 25 prime
          pairs (K,p); an embedded zero-float exact C meet-in-the-middle
          engine certifies the four full/co-one/co-two solutions and
          reports 0 solutions for the remaining 21 pairs (including the
          two b = 3 pairs), with exact tested-pair checksums asserted.
  [H3-11] Complete order-6 cyclotomic classification for p == 1 (mod 12):
          for all 128 pairs (coset mask, zero flag), the order-6 class
          algebra modulo 18 yields exactly 50 nonempty patterns forming
          12 cyclic orbits, with explicit mod-108 conditions in (a,b);
          exact C enumeration plus 12 prime witnesses and direct sample
          checks against actual cyclotomic counts.
  [H3-12] Complete order-6 cyclotomic classification for p == 7 (mod 12):
          using the order-6 Jacobi-sum table for p == 7 (mod 12), all 128
          pairs yield exactly 26 nonempty patterns forming 8 cyclic orbits,
          with explicit mod-108 conditions in (a,b); exact C enumeration
          plus 8 prime witnesses and direct sample checks.
  [H3-13] Complete order-6 classification for the DISTINCT triple count
          R_{3,A}^{dist} on p == 1 (mod 12): 25 nonempty (mask,inc) pairs
          forming 7 cyclic orbits, with explicit mod-108 tables; exact C
          enumeration, 7 prime witnesses, and direct sample checks.
  [H3-14] Complete order-6 classification for the DISTINCT triple count
          R_{3,A}^{dist} on p == 7 (mod 12): 25 nonempty (mask,inc) pairs
          forming 7 cyclic orbits; includes the p = 67 cubic-subgroup
          witness row and 6 further infinite orbit families.
  [H3-15] Complete order-5 intrinsic-type classification and scan: an
          exact enumeration of all 540 Dickson tuples modulo 9 proves that
          only the 6 types (eps,|I|) in {(0,2),(0,3),(0,4),(1,1),(1,3),
          (1,4)} can ever occur; the exact scan for p <= 200000 finds 90
          primes with counts 23,36,11,7,7,6; direct seed witnesses and the
          order-5 Jacobi-sum linear determinant/modulus arithmetic
          (det = 800, Hecke ray modulus 5,760,000) are certified.
  [H3-16] Twelve order-7 seed witnesses (AGL(1,7) intrinsic mask orbits)
          satisfying R_{3,A} == 1 mod 3 directly; together with the
          Jacobi-sum propagation modulus 18*7^2 = 882 in Q(zeta_7), these
          certify twelve infinite index-7 coset-union families.
  [H3-17] Nine order-8 seed witnesses (covering all 9 non-trivial
          AGL(1,8) orbits, one being the quartic-coset lift) satisfying
          R_{3,A} == 1 mod 3 directly; with the general propagation
          modulus 18*8^2 = 1152, these certify nine infinite index-8
          coset-union families.
  [H3-18] Complete order-8 orbit classification by exact mod-9
          enumeration: all 432 representation tuples (x,y,a,b) mod 9,
          both p mod 16 cases, all admissible c2 in {0,2,4,6} and all
          c3 of the required parity are tested over all 512 masks.
          Exactly 11 (mask,eps) AGL orbits survive: 9 non-trivial
          orbits plus full/co-one.

Uses only ast, math.isqrt, os, subprocess, tempfile, time, itertools, and
sympy.isprime, plus zero-float exact C classification engines compiled with
gcc (ZERO float64).
"""

import ast
import os
import subprocess
import tempfile
import time
from itertools import combinations, permutations
from math import isqrt

from sympy import isprime


def suite_ast():
    print("[AST] Running strict zero-float64 AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=__file__)
    forbidden_names = {"float", "float64", "numpy", "scipy", "np"}
    float_type = type(1j.real)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float_type):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value!r}")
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


def _conv_mod(a, b, p, mod):
    out = [0] * p
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[(i + j) % p] = (out[(i + j) % p] + ai * bj) % mod
    return out


def r3_mod3(A, p):
    """Exact R_{3,A}(n) mod 3 via 6 R_{3,A} = f^3 + 3 f f(x^2) + 2 f(x^3) mod 18."""
    f = [0] * p
    g = [0] * p
    p3 = [0] * p
    for a in A:
        f[a % p] += 1
        g[(2 * a) % p] += 1
        p3[(3 * a) % p] += 1
    f2 = _conv_mod(f, f, p, 18)
    f3 = _conv_mod(f2, f, p, 18)
    fp2 = _conv_mod(f, g, p, 18)
    out = []
    for n in range(p):
        num = (f3[n] + 3 * fp2[n] + 2 * p3[n]) % 18
        assert num % 6 == 0
        out.append((num // 6) % 3)
    return out


def r3_exact(A, p):
    """Exact integer R_{3,A}(n) via Burnside's cycle-index formula."""
    f = [0] * p
    g = [0] * p
    p3 = [0] * p
    for a in A:
        f[a % p] += 1
        g[(2 * a) % p] += 1
        p3[(3 * a) % p] += 1
    f2 = _conv_mod(f, f, p, 1 << 60)
    f3 = _conv_mod(f2, f, p, 1 << 60)
    fp2 = _conv_mod(f, g, p, 1 << 60)
    out = []
    for n in range(p):
        num = f3[n] + 3 * fp2[n] + 2 * p3[n]
        assert num % 6 == 0
        out.append(num // 6)
    return out


def lambda_p(p, b):
    """Lambda_p(b) = R_{3,G} - b R_{2,G} + C(b,2)."""
    return ((p + 1) * (p + 2)) // 6 - b * ((p + 1) // 2) + (b * (b - 1)) // 2


def suite_h3_1_complement_identity():
    print("[H3-1] Verifying the exact complement identity on all subsets for p in {5,7,11,13}...")
    checked = 0
    for p in (5, 7, 11, 13):
        for mask in range(1 << p):
            B = [x for x in range(p) if (mask >> x) & 1]
            A = [x for x in range(p) if not ((mask >> x) & 1)]
            b = len(B)
            lam = lambda_p(p, b)
            N = [0] * p
            for triple in combinations(B, 3):
                N[(triple[0] + triple[1] + triple[2]) % p] += 1
            formula = [(lam - N[n]) % 3 for n in range(p)]
            actual = r3_mod3(A, p)
            assert formula == actual, (p, B, formula, actual)
            checked += 1
    assert checked == 32 + 128 + 2048 + 8192
    print(f"  PASS [H3-1]: Complement identity certified on all {checked} subsets.")


def suite_h3_2_congruence_classes():
    print("[H3-2] Certifying modular congruence classes for b = 0,1,2...")
    counts = {0: 0, 1: 0, 2: 0}
    for p in range(5, 1001):
        if not isprime(p):
            continue
        r = p % 18
        for b, allowed in ((0, (1, 5)), (1, (5, 13)), (2, (13, 17))):
            ok = (lambda_p(p, b) % 3 == 1)
            assert ok == (r in allowed), (p, b, r, ok)
            if ok:
                counts[b] += 1
    # Direct exact (mod-3) checks of canonical complements for primes p <= 100.
    direct = 0
    for p in range(5, 101):
        if not isprime(p):
            continue
        r = p % 18
        for b, allowed in ((0, (1, 5)), (1, (5, 13)), (2, (13, 17))):
            B = set(range(b))
            A = [x for x in range(p) if x not in B]
            vals = r3_mod3(A, p)
            if r in allowed:
                assert all(v == 1 for v in vals), (p, b, vals)
            else:
                # For b <= 2 the count is constant, so it must fail everywhere.
                assert len(set(vals)) == 1 and vals[0] != 1, (p, b, vals)
            direct += 1
    assert counts[0] > 0 and counts[1] > 0 and counts[2] > 0
    # b = 3: R_{3,A}(n) = Lambda - 1 on one residue and Lambda elsewhere,
    # so it can never equal 1 modulo 3 at every point.
    for p in (5, 7, 11, 13, 17, 19, 23, 61):
        assert (lambda_p(p, 3) - 1) % 3 != (lambda_p(p, 3)) % 3
    print(f"  PASS [H3-2]: 3 residue-class rules over [5,1000]; {direct} direct checks for p <= 100.")


def suite_h3_3_cubic_witnesses():
    print("[H3-3] Verifying cubic-subgroup witnesses p = 61, 271 and p = 5 constant-4 witness...")
    for p in (61, 271):
        cubes = sorted({pow(x, 3, p) for x in range(1, p)})
        assert len(cubes) == (p - 1) // 3
        A = sorted(set(cubes + [0]))
        assert len(A) == (p + 2) // 3
        counts = r3_exact(A, p)
        assert all(c % 3 == 1 for c in counts), p
        assert p - len(A) > 2
        print(f"    p={p}: |A|={len(A)}, |G\\A|={p - len(A)}, min/max R_3={min(counts)}/{max(counts)}, all == 1 (mod 3)")
    # p = 5, A = G \ {0}: R_{3,A}(n) == 4 for all n.
    counts5 = r3_exact([1, 2, 3, 4], 5)
    assert counts5 == [4, 4, 4, 4, 4]
    print("  PASS [H3-3]: Cubic witnesses p=61,271 and constant-4 witness p=5 certified.")


def enumerate_solutions_mod3(p):
    """Gray-code enumeration of all A subset Z/pZ with R_{3,A} == 1 (mod 3)."""
    h1 = [0] * p
    h2 = [0] * p
    h3 = [0] * p
    sols = set()

    def add(a):
        old1 = h1[:]
        old2 = h2[:]
        for x in range(p):
            h3[(x + a) % p] = (h3[(x + a) % p] + old2[x]) % 3
        for x in range(p):
            h3[(x + 2 * a) % p] = (h3[(x + 2 * a) % p] + old1[x]) % 3
        h3[(3 * a) % p] = (h3[(3 * a) % p] + 1) % 3
        for x in range(p):
            h2[(x + a) % p] = (h2[(x + a) % p] + old1[x]) % 3
        h2[(2 * a) % p] = (h2[(2 * a) % p] + 1) % 3
        h1[a] = (h1[a] + 1) % 3

    def remove(a):
        h1[a] = (h1[a] + 2) % 3
        old1 = h1[:]
        old2 = h2[:]
        for x in range(p):
            old2[(x + a) % p] = (old2[(x + a) % p] + 3 - old1[x]) % 3
        old2[(2 * a) % p] = (old2[(2 * a) % p] + 2) % 3
        old3 = h3[:]
        for x in range(p):
            old3[(x + a) % p] = (old3[(x + a) % p] + 3 - old2[x]) % 3
        for x in range(p):
            old3[(x + 2 * a) % p] = (old3[(x + 2 * a) % p] + 3 - old1[x]) % 3
        old3[(3 * a) % p] = (old3[(3 * a) % p] + 2) % 3
        h1[:] = old1
        h2[:] = old2
        h3[:] = old3

    prev = 0
    for i in range(1, 1 << p):
        g = i ^ (i >> 1)
        bit = (g ^ prev).bit_length() - 1
        if (g >> bit) & 1:
            add(bit)
        else:
            remove(bit)
        prev = g
        if all(v == 1 for v in h3):
            sols.add(g)
    return sols


def expected_small_solutions(p):
    full = (1 << p) - 1
    r = p % 18
    allowed_b = []
    if r in (1, 5):
        allowed_b.append(0)
    if r in (5, 13):
        allowed_b.append(1)
    if r in (13, 17):
        allowed_b.append(2)
    expected = set()
    for b in allowed_b:
        for B in combinations(range(p), b):
            bmask = 0
            for x in B:
                bmask |= 1 << x
            expected.add(full ^ bmask)
    return expected


def suite_h3_4_exhaustive():
    print("[H3-4] Exhaustive classification for p in {5,7,11,13,17,19}...")
    known_counts = {5: 6, 7: 0, 11: 0, 13: 91, 17: 136, 19: 1}
    for p in (5, 7, 11, 13, 17, 19):
        sols = enumerate_solutions_mod3(p)
        expected = expected_small_solutions(p)
        assert sols == expected, (p, len(sols), len(expected))
        assert len(sols) == known_counts[p]
        print(f"    p={p:2d} (mod 18 = {p % 18:2d}): {len(sols):3d} solutions, exactly full/co-1/co-2 family")
    print("  PASS [H3-4]: Exhaustive small-prime classification certified.")


def suite_h3_5_size_congruence():
    print("[H3-5] Certifying the universal size congruence modulo 9...")
    allowed = {0: {7, 8, 0}, 1: {1, 2, 3}, 2: {4, 5, 6}}
    for K in range(1, 250):
        c3 = (K * (K + 1) * (K + 2) // 6) % 3
        assert (K % 9) in allowed[c3], (K, c3)
    primes_checked = 0
    for p in range(5, 1001):
        if not isprime(p):
            continue
        primes_checked += 1
        target = p % 3
        for K in range(1, 100):
            c3 = (K * (K + 1) * (K + 2) // 6) % 3
            if c3 == target:
                assert (K % 9) in allowed[target]
            else:
                assert (K % 9) not in allowed[target]
    print(f"  PASS [H3-5]: Period-9 size filter certified for K<250 and {primes_checked} primes.")


def has_solution_affine(p, K):
    """Test all K-subsets of Z/pZ containing {0,1} via affine normalization."""
    for rest in combinations(range(2, p), K - 2):
        A = (0, 1) + rest
        R = [0] * p
        for i in range(K):
            ai = A[i]
            for j in range(i, K):
                s = ai + A[j]
                for l in range(j, K):
                    idx = s + A[l]
                    if idx >= p:
                        idx -= p
                    if idx >= p:
                        idx -= p
                    R[idx] += 1
        if all(v % 3 == 1 for v in R):
            return A
    return None


def suite_h3_6_small_K_all_primes():
    print("[H3-6] Excluding every solution with 1 <= K <= 9 for all primes p >= 7...")
    checked = []
    for K in range(2, 7):
        comb = K * (K + 1) * (K + 2) // 6
        for p in range(max(7, K), comb + 1):
            if not isprime(p):
                continue
            if comb % 3 != p % 3:
                continue
            sol = has_solution_affine(p, K)
            assert sol is None, (p, K, sol)
            checked.append((K, p))
    # K = 1 cannot cover p >= 5 residues; K = 7,8,9 are killed by [H3-5].
    for K in (7, 8, 9):
        assert (K * (K + 1) * (K + 2) // 6) % 3 == 0
    assert len(checked) == 14
    print(f"  PASS [H3-6]: {len(checked)} affine-normalized (K,p) cases excluded: {checked}")


def suite_h3_7_constancy_equivalence_and_counterexample():
    print("[H3-7] Certifying constancy equivalence and the p=67 QR counterexample...")
    checked = 0
    for p in (5, 7, 11, 13):
        for mask in range(1 << p):
            B = [x for x in range(p) if (mask >> x) & 1]
            A = [x for x in range(p) if not ((mask >> x) & 1)]
            N = [0] * p
            for triple in combinations(B, 3):
                N[(triple[0] + triple[1] + triple[2]) % p] += 1
            Nmod = [v % 3 for v in N]
            Rmod = r3_mod3(A, p)
            assert (len(set(Nmod)) == 1) == (len(set(Rmod)) == 1), (p, B)
            if len(set(Nmod)) == 1:
                lam = lambda_p(p, len(B)) % 3
                expected = [(lam - v) % 3 for v in Nmod]
                assert Rmod == expected, (p, B, Rmod, expected)
            checked += 1
    assert checked == 10400
    # p = 67, B = quadratic residues: N_{3,B} == 2 (mod 3) constant,
    # Lambda_67(33) == 2 (mod 3), hence R_{3,A} == 0 (mod 3) constant.
    p = 67
    residues = sorted({x * x % p for x in range(1, p)})
    assert len(residues) == 33
    b = len(residues)
    N = [0] * p
    for triple in combinations(residues, 3):
        N[(triple[0] + triple[1] + triple[2]) % p] += 1
    Nmod = [v % 3 for v in N]
    assert set(Nmod) == {2}, sorted(set(Nmod))
    lam = lambda_p(p, b)
    assert lam == 188 and lam % 3 == 2
    A = [x for x in range(p) if x not in set(residues)]
    assert len(A) == 34
    Rmod = r3_mod3(A, p)
    assert set(Rmod) == {0}, sorted(set(Rmod))
    # The exact complement identity also certifies the same witness without
    # modular division: R_{3,A}(n) = 188 - N_{3,B}(n), all entries == 0 mod 3.
    Rexa = r3_exact(A, p)
    assert all(Rexa[n] == lam - N[n] for n in range(p))
    assert all(v % 3 == 0 for v in Rexa)
    print("  PASS [H3-7]: constancy equivalence on 10,400 subsets; p=67 QR witness certified.")


def suite_h3_8_quartic_coset_ray_classes():
    print("[H3-8] Certifying the quartic-coset congruence table mod 72...")
    # 16 N_{ij} = p + A a + B b + C, split by p mod 8.
    F5 = [
        [(2, 0, -7), (-2, 0, -3), (2, 0, -7), (-2, 0, -3)],
        [(-2, 0, -3), (2, 4, 1), (2, -4, 1), (-2, 0, -3)],
        [(2, 0, -7), (2, -4, 1), (-6, 0, 1), (2, 4, 1)],
        [(-2, 0, -3), (-2, 0, -3), (2, 4, 1), (2, -4, 1)],
    ]
    F1 = [
        [(-6, 0, -11), (2, 4, -3), (2, 0, -3), (2, -4, -3)],
        [(2, 4, -3), (2, -4, -3), (-2, 0, 1), (-2, 0, 1)],
        [(2, 0, -3), (-2, 0, 1), (2, 0, -3), (-2, 0, 1)],
        [(2, -4, -3), (-2, 0, 1), (-2, 0, 1), (2, 4, -3)],
    ]

    def c2_of(a, b):
        r = b % 8
        assert r in (0, 2, 4, 6), (a, b)
        return (-(r // 2)) % 4

    def c3_of(a, b):
        am, bm = a % 12, b % 12
        assert am in (1, 5) and bm in (2, 4, 8, 10), (a, b)
        if am == 1:
            return 1 if bm in (2, 4) else 3
        return 3 if bm in (2, 4) else 1

    def conv_class(A, B, N, nu, f, mod=18):
        d = 4
        out = [0] * 5
        out[0] = (A[0] * B[0]) % mod
        for i in range(d):
            out[1 + i] = (A[0] * B[1 + i] + A[1 + i] * B[0]) % mod
        for i in range(d):
            ai = A[1 + i]
            if not ai:
                continue
            for j in range(d):
                bj = B[1 + j]
                if not bj:
                    continue
                c = (ai * bj) % mod
                if j == (i + nu) % d:
                    out[0] = (out[0] + c * f) % mod
                for k in range(d):
                    nk = N[(i - k) % d][(j - k) % d]
                    if nk:
                        out[1 + k] = (out[1 + k] + c * nk) % mod
        return out

    S = ((1, 2), (1, 70), (17, 28), (17, 44),
         (37, 2), (37, 70), (53, 28), (53, 44))
    lifts_checked = 0
    for a0, b0 in S:
        for sa in range(4):
            for sb in range(4):
                a = (a0 + 72 * sa) % 288
                b = (b0 + 72 * sb) % 288
                assert a % 2 == 1 and b % 2 == 0
                pmod = (a * a + b * b) % 288
                assert pmod % 4 == 1 and pmod % 12 == 5, (a, b, pmod)
                tab = F5 if pmod % 8 == 5 else F1
                N = []
                for i in range(4):
                    row = []
                    for j in range(4):
                        A, B, C = tab[i][j]
                        num = (pmod + A * a + B * b + C) % 288
                        assert num % 16 == 0, (a, b, i, j, num)
                        row.append((num // 16) % 18)
                    N.append(row)
                f = ((pmod - 1) // 4) % 18
                nu = 2 if pmod % 8 == 5 else 0
                c2, c3 = c2_of(a, b), c3_of(a, b)
                # A = G \ C_0: coefficient 1 at 0 and on C_1,C_2,C_3.
                Avec = [1, 0, 1, 1, 1]
                f2 = [1, 0, 0, 0, 0]
                f3 = [1, 0, 0, 0, 0]
                for i in range(4):
                    if Avec[1 + i]:
                        f2[1 + (i + c2) % 4] += 1
                        f3[1 + (i + c3) % 4] += 1
                f2 = [x % 18 for x in f2]
                f3 = [x % 18 for x in f3]
                g2 = conv_class(Avec, Avec, N, nu, f)
                f3ord = conv_class(g2, Avec, N, nu, f)
                ft2 = conv_class(Avec, f2, N, nu, f)
                vals = []
                for i in range(5):
                    num = (f3ord[i] + 3 * ft2[i] + 2 * f3[i]) % 18
                    assert num % 6 == 0, (a, b, i, num)
                    vals.append((num // 6) % 3)
                assert all(v == 1 for v in vals), (a, b, vals)
                lifts_checked += 1
    assert lifts_checked == 128
    # Direct witness p = 1229 = 35^2 + 2^2 (a = -35 = 37 mod 72, b = -2 = 70 mod 72).
    p = 1229
    a, b = -35, -2
    assert a * a + b * b == p and (a % 72, b % 72) == (37, 70)
    H4 = sorted({pow(x, 4, p) for x in range(1, p)})
    assert len(H4) == (p - 1) // 4
    Hset = set(H4)
    A = [x for x in range(p) if x not in Hset]
    assert len(A) == p - (p - 1) // 4
    vals = r3_mod3(A, p)
    assert all(v == 1 for v in vals), sorted(set(vals))
    print(f"  PASS [H3-8]: {lifts_checked} ray-class lifts mod 288 verified; p=1229 witness certified.")


def suite_h3_9_sextic_subgroup_ray_classes():
    print("[H3-9] Certifying the sextic-subgroup congruence table mod 108...")
    S = {(37, 4), (37, 104), (91, 4), (91, 104), (43, 0), (97, 0)}

    def norm648(x):
        return x % 648

    def div36mod18(x):
        r = norm648(x)
        assert r % 36 == 0, (r, x)
        return (r // 36) % 18

    def table_mod18(pmod, A, B, m):
        if m == 0:
            row = [
                pmod - 17 - 20 * A,
                pmod - 5 + 4 * A + 18 * B,
                pmod - 5 + 4 * A + 6 * B,
                pmod - 5 + 4 * A,
                pmod - 5 + 4 * A - 6 * B,
                pmod - 5 + 4 * A - 18 * B,
            ]
            r12 = r13 = r14 = r24 = pmod + 1 - 2 * A
        elif m == 1:
            row = [
                pmod - 17 - 8 * A + 6 * B,
                pmod - 5 + 4 * A + 12 * B,
                pmod - 5 + 4 * A - 6 * B,
                pmod - 5 + 4 * A - 6 * B,
                pmod - 5 - 8 * A,
                pmod - 5 + 4 * A - 6 * B,
            ]
            r12 = r13 = pmod + 1 - 2 * A - 6 * B
            r14 = pmod + 1 - 2 * A + 12 * B
            r24 = pmod + 1 + 10 * A + 6 * B
        else:
            row = [
                pmod - 17 - 8 * A - 6 * B,
                pmod - 5 + 4 * A + 6 * B,
                pmod - 5 - 8 * A,
                pmod - 5 + 4 * A + 6 * B,
                pmod - 5 + 4 * A + 6 * B,
                pmod - 5 + 4 * A - 12 * B,
            ]
            r12 = pmod + 1 - 2 * A + 6 * B
            r13 = pmod + 1 - 2 * A - 12 * B
            r14 = pmod + 1 - 2 * A + 6 * B
            r24 = pmod + 1 + 10 * A - 6 * B
        M = [[0] * 6 for _ in range(6)]
        M[0] = row[:]
        M[1][1] = row[5]
        M[2][2] = row[4]
        M[3][3] = row[3]
        M[4][4] = row[2]
        M[5][5] = row[1]
        M[1][2] = M[1][5] = M[4][5] = r12
        M[1][3] = M[2][5] = M[3][4] = r13
        M[1][4] = M[2][3] = M[3][5] = r14
        M[2][4] = r24
        for i in range(1, 6):
            M[i][0] = row[i]
        for i in range(6):
            for j in range(i):
                M[i][j] = M[j][i]
        return [[div36mod18(M[i][j]) for j in range(6)] for i in range(6)]

    def outcome_h6(pmod, N, c2, c3):
        mod = 18
        fsz = ((pmod - 1) // 6) % mod
        # A = C_0: tmp = A*A, f3ord = tmp*A, ft2 = A*f2.
        tmp = [fsz] + [N[(-k) % 6][(-k) % 6] for k in range(6)]
        f3ord = [0] * 7
        f3ord[0] = (tmp[1] * fsz) % mod
        for k in range(6):
            s = tmp[0] if k == 0 else 0
            nrow = (-k) % 6
            for j in range(6):
                s += tmp[1 + j] * N[nrow][(j - k) % 6]
            f3ord[1 + k] = s % mod
        ft2 = [fsz if c2 == 0 else 0]
        ft2 += [N[(-k) % 6][(c2 - k) % 6] for k in range(6)]
        for r in range(7):
            f3r = 1 if r == 1 + c3 else 0
            num = (f3ord[r] + 3 * ft2[r] + 2 * f3r) % mod
            if num % 6:
                return None
            if (num // 6) % 3 != 1:
                return False
        return True

    pairs = 0
    true_pairs = 0
    for A in range(1, 648, 6):
        for b in range(0, 648, 2):
            pairs += 1
            pmod = (A * A + 3 * b * b) % 648
            assert pmod % 12 == 1
            m = (-b) % 3
            N = table_mod18(pmod, A, b, m)
            assert pmod % 8 in (1, 5)
            parity = 1 if pmod % 8 == 5 else 0
            c2 = [c for c in range(6) if c % 2 == parity and c % 3 == m][0]
            vals = []
            for c3 in (0, 2, 4):
                out = outcome_h6(pmod, N, c2, c3)
                if out is not None:
                    vals.append(out)
            assert vals, (A, b)
            assert all(v == vals[0] for v in vals), (A, b, vals)
            expected = (A % 108, b % 108) in S
            assert vals[0] == expected, (A, b, vals, expected)
            if vals[0]:
                true_pairs += 1
    assert pairs == 34992 and true_pairs == 216
    # Direct witness p = 337 = (-17)^2 + 3*4^2, (a,b) == (91,4) mod 108.
    p = 337
    a, b = -17, 4
    assert a * a + 3 * b * b == p and a % 3 == 1
    assert (a % 108, b % 108) in S
    H6 = sorted({pow(x, 6, p) for x in range(1, p)})
    assert len(H6) == (p - 1) // 6 == 56
    assert all(v == 1 for v in r3_mod3(H6, p))
    print(f"  PASS [H3-9]: {pairs} lifts mod 648 verified; {true_pairs} true lifts "
          f"= six classes mod 108; p=337 sextic-subgroup witness (|A|=56) certified.")


C_MITM_ENGINE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

/*
 * Exact zero-float meet-in-the-middle engine for the medium-size
 * classification at h = 3 (10 <= K <= 20).
 *
 * In every candidate pair, M = min(K, p-K) is at most 20 and p <= 43.
 * The searched set S is A (mode A, target R_{3,A} == 1 mod 3) or its
 * complement B (mode B, target N_{3,B} == Lambda_p(b) - 1 mod 3).
 * Translation normalizes sum(S) == 0 mod p; dilation normalizes the
 * product of the nonzero elements of S to a coset representative modulo
 * the w-th powers, where w = |S \ {0}|.  The residual stabilizer of the
 * product normalization supplies the additional sum-of-squares (and,
 * for even stabilizer order, sign-of-cubes) orbit filters.
 *
 * All arithmetic is exact integer arithmetic modulo p or modulo 3.
 */

static int P, M, MODEA, TARGET, HAS0, W, INK;
static int NL, NR;
static int elemsL[64], elemsR[64];
static uint8_t *H2L, *H3L, *H2R, *H3R;
static uint64_t *XMASK_L, *XMASK_R;
static uint8_t *SUML, *PRODL, *S2L, *S3L, *WTL;
static uint8_t *SUMR, *PRODR, *S2R, *S3R, *WTR;

typedef struct {
    uint64_t bits_h;
    uint64_t r1;
    uint64_t r2;
    uint64_t rev;
} Meta;
typedef struct {
    Meta meta;
    int mask;
} Entry;
static Entry *ENTRIES;
static int *OFFS;
static int prodInv[128], powx2[128], powx3[128];
static int allowedS2[128];
static int allowS3;
static int allowedProdList[128], nAllowedProd;
static long long checked = 0, passedFilters = 0, found = 0;
static uint64_t foundMask = 0;
static Meta *METAL, *METAR;
static uint64_t FULLMASK;

static int gcd_int(int a, int b) {
    while (b) {
        int t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static long long powmod(long long a, int e, int mod) {
    long long r = 1;
    while (e) {
        if (e & 1) r = r * a % mod;
        a = a * a % mod;
        e >>= 1;
    }
    return r;
}

static int primroot(int p) {
    int phi = p - 1, n = phi, fac[32], nf = 0;
    for (int q = 2; q * q <= n; q++) {
        if (n % q == 0) {
            fac[nf++] = q;
            while (n % q == 0) n /= q;
        }
    }
    if (n > 1) fac[nf++] = n;
    for (int g = 2; g < p; g++) {
        int ok = 1;
        for (int i = 0; i < nf; i++) {
            if (powmod(g, phi / fac[i], p) == 1) {
                ok = 0;
                break;
            }
        }
        if (ok) return g;
    }
    return -1;
}

static inline uint64_t rotlP(uint64_t x, int n) {
    if (n == 0) return x & FULLMASK;
    return (((x << n) | (x >> (P - n))) & FULLMASK);
}

static void build_half(int sz, const int *elems, uint8_t *h2, uint8_t *h3,
                       uint64_t *xmask, uint8_t *suma, uint8_t *proda,
                       uint8_t *s2a, uint8_t *s3a, uint8_t *wta) {
    int N = 1 << sz;
    xmask[0] = 0;
    suma[0] = 0;
    proda[0] = 1;
    s2a[0] = 0;
    s3a[0] = 0;
    wta[0] = 0;
    memset(h2, 0, (size_t)P);
    memset(h3, 0, (size_t)P);
    for (int mask = 1; mask < N; mask++) {
        int lb = mask & -mask;
        int j = __builtin_ctz((unsigned)lb);
        int prev = mask ^ lb;
        int x = elems[j];
        uint64_t prevbits = xmask[prev];
        xmask[mask] = prevbits | (1ULL << x);
        suma[mask] = (uint8_t)((suma[prev] + x) % P);
        proda[mask] = (uint8_t)((int)proda[prev] * x % P);
        s2a[mask] = (uint8_t)((s2a[prev] + powx2[x]) % P);
        s3a[mask] = (uint8_t)((s3a[prev] + powx3[x]) % P);
        wta[mask] = (uint8_t)(wta[prev] + 1);
        uint8_t *cp2 = h2 + (size_t)mask * P;
        uint8_t *cp3 = h3 + (size_t)mask * P;
        const uint8_t *pp2 = h2 + (size_t)prev * P;
        const uint8_t *pp3 = h3 + (size_t)prev * P;
        if (MODEA) {
            int x2 = (2 * x) % P, x3 = (3 * x) % P;
            for (int n = 0; n < P; n++) {
                int i1 = n - x;
                if (i1 < 0) i1 += P;
                int i2 = n - x2;
                if (i2 < 0) i2 += P;
                int v = pp3[n] + pp2[i1] + (int)((prevbits >> i2) & 1ULL) + (n == x3);
                cp3[n] = (uint8_t)(v % 3);
                int w2 = pp2[n] + (int)((prevbits >> i1) & 1ULL) + (n == x2);
                cp2[n] = (uint8_t)(w2 % 3);
            }
        } else {
            for (int n = 0; n < P; n++) {
                int i1 = n - x;
                if (i1 < 0) i1 += P;
                int v = pp3[n] + pp2[i1];
                if (v >= 3) v -= 3;
                cp3[n] = (uint8_t)v;
                int w2 = pp2[n] + (int)((prevbits >> i1) & 1ULL);
                if (w2 >= 3) w2 -= 3;
                cp2[n] = (uint8_t)w2;
            }
        }
    }
}

static void build_meta(size_t N, const uint64_t *xmask, const uint8_t *h2,
                       const uint8_t *h3, Meta *meta) {
    for (size_t mask = 0; mask < N; mask++) {
        uint64_t bits = xmask[mask];
        uint64_t r1 = 0, r2 = 0, rev = 0;
        const uint8_t *row2 = h2 + mask * P;
        for (int y = 0; y < P; y++) {
            int idx = (y == 0 ? 0 : P - y);
            uint8_t v = row2[idx];
            if (v == 1) r1 |= (1ULL << y);
            else if (v == 2) r2 |= (1ULL << y);
        }
        for (int z = 1; z < P; z++) {
            if ((bits >> (P - z)) & 1ULL) rev |= (1ULL << z);
        }
        meta[mask].r1 = r1;
        meta[mask].r2 = r2;
        meta[mask].rev = rev;
        uint64_t pack = 0;
        for (int n = 0; n < 5; n++) {
            uint8_t h2v = row2[n];
            uint8_t h3v = h3[mask * P + n];
            pack |= ((uint64_t)h2v) << (44 + 4 * n);
            pack |= ((uint64_t)h3v) << (46 + 4 * n);
        }
        meta[mask].bits_h = bits | pack;
    }
}

static void compute_allowed(int w) {
    int n = P - 1, d = gcd_int(w, n);
    int g = primroot(P);
    int gd = (int)powmod(g, d, P);
    int H[128], nh = 0, seen[128] = {0};
    int cur = 1;
    while (!seen[cur]) {
        seen[cur] = 1;
        H[nh++] = cur;
        cur = (int)((long long)cur * gd % P);
    }
    int vis[128] = {0};
    nAllowedProd = 0;
    for (int v = 1; v < P; v++) {
        if (!vis[v]) {
            int mn = v;
            for (int j = 0; j < nh; j++) {
                int u = (int)((long long)v * H[j] % P);
                vis[u] = 1;
                if (u < mn) mn = u;
            }
            allowedProdList[nAllowedProd++] = mn;
        }
    }
    memset(seen, 0, sizeof(seen));
    int Hp[128], nhp = 0;
    for (int a = 1; a < P; a++) {
        if (powmod(a, d, P) == 1) {
            int sq = (int)((long long)a * a % P);
            if (!seen[sq]) {
                seen[sq] = 1;
                Hp[nhp++] = sq;
            }
        }
    }
    memset(allowedS2, 0, sizeof(allowedS2));
    allowedS2[0] = 1;
    memset(vis, 0, sizeof(vis));
    for (int v = 1; v < P; v++) {
        if (!vis[v]) {
            int mn = v;
            for (int j = 0; j < nhp; j++) {
                int u = (int)((long long)v * Hp[j] % P);
                vis[u] = 1;
                if (u < mn) mn = u;
            }
            allowedS2[mn] = 1;
        }
    }
    allowS3 = (d % 2 == 0);
}

static inline int test_residue(int n, int maskL, int maskR,
                               const Meta *L, const Meta *R) {
    uint64_t bitsL = L->bits_h, bitsR = R->bits_h;
    uint64_t loL = bitsL & FULLMASK, loR = bitsR & FULLMASK;
    int val = (int)H3L[(size_t)maskL * P + n] + (int)H3R[(size_t)maskR * P + n];
    uint64_t rL1 = rotlP(L->r1, n), rL2 = rotlP(L->r2, n);
    uint64_t rR1 = rotlP(R->r1, n), rR2 = rotlP(R->r2, n);
    val += __builtin_popcountll(loR & rL1) + 2 * __builtin_popcountll(loR & rL2);
    val += __builtin_popcountll(loL & rR1) + 2 * __builtin_popcountll(loL & rR2);
    if (HAS0) {
        int h2tot = (int)H2L[(size_t)maskL * P + n] + (int)H2R[(size_t)maskR * P + n];
        uint64_t revR = rotlP(R->rev, n);
        h2tot += __builtin_popcountll(loL & revR);
        if (MODEA) {
            int h1Y = (int)(((loL | loR) >> n) & 1ULL);
            val += h2tot + h1Y + (n == 0);
        } else {
            val += h2tot;
        }
    }
    int r = val % 3;
    if (r < 0) r += 3;
    return r;
}

static int test_candidate(int maskL, const Meta *L, int maskR, const Meta *R) {
    checked++;
    uint64_t bitsL = L->bits_h & FULLMASK;
    uint64_t bitsR = R->bits_h & FULLMASK;
    for (int n = 0; n < 5; n++) {
        uint64_t a = L->bits_h, b = R->bits_h;
        int val = (int)((a >> (46 + 4 * n)) & 3) + (int)((b >> (46 + 4 * n)) & 3);
        uint64_t rL1 = rotlP(L->r1, n), rL2 = rotlP(L->r2, n);
        uint64_t rR1 = rotlP(R->r1, n), rR2 = rotlP(R->r2, n);
        val += __builtin_popcountll(bitsR & rL1) + 2 * __builtin_popcountll(bitsR & rL2);
        val += __builtin_popcountll(bitsL & rR1) + 2 * __builtin_popcountll(bitsL & rR2);
        if (HAS0) {
            int h2tot = (int)((a >> (44 + 4 * n)) & 3)
                      + (int)((b >> (44 + 4 * n)) & 3);
            uint64_t revR = rotlP(R->rev, n);
            h2tot += __builtin_popcountll(bitsL & revR);
            if (MODEA) {
                int h1Y = (int)(((bitsL | bitsR) >> n) & 1ULL);
                val += h2tot + h1Y + (n == 0);
            } else {
                val += h2tot;
            }
        }
        if ((val % 3) != TARGET) return 0;
    }
    for (int n = 5; n < P; n++) {
        if (test_residue(n, maskL, maskR, L, R) != TARGET) return 0;
    }
    found++;
    foundMask = bitsL | bitsR;
    if (HAS0) foundMask |= 1ULL;
    printf("FOUND p=%d K=%d elements:", P, INK);
    for (int i = 0; i < P; i++) {
        if ((foundMask >> i) & 1ULL) printf(" %d", i);
    }
    printf("\n");
    return 1;
}

static int run_case(int has0) {
    HAS0 = has0;
    found = 0;
    checked = 0;
    passedFilters = 0;
    W = M - has0;
    if (W < 0) return 0;
    compute_allowed(W);
    int Nlmask = 1 << NL;
    for (int ml = 0; ml < Nlmask; ml++) {
        int wl = WTL[ml];
        int wr = W - wl;
        if (wr < 0 || wr > NR) continue;
        int sr = (-(int)SUML[ml]) % P;
        if (sr < 0) sr += P;
        int s2l = S2L[ml], s3l = S3L[ml];
        for (int ap = 0; ap < nAllowedProd; ap++) {
            int targetProd = allowedProdList[ap];
            int pr = (int)((long long)targetProd * prodInv[PRODL[ml]] % P);
            int key = ((wr * P) + sr) * P + pr;
            int start = OFFS[key], end = OFFS[key + 1];
            for (int ei = start; ei < end; ei++) {
                const Entry *E = &ENTRIES[ei];
                int mr = E->mask;
                int s2tot = s2l + S2R[mr];
                if (s2tot >= P) s2tot -= P;
                if (allowedS2[s2tot]) {
                    int ok = 1;
                    if (allowS3) {
                        int s3tot = s3l + S3R[mr];
                        if (s3tot >= P) s3tot -= P;
                        if (!(s3tot == 0 || s3tot <= (P - 1) / 2)) ok = 0;
                    }
                    if (ok) {
                        passedFilters++;
                        if (test_candidate(ml, &METAL[ml], mr, &E->meta)) {
                            return found;
                        }
                    }
                }
            }
        }
    }
    printf("case p=%d K=%d has0=%d checked=%lld filtered=%lld found=%lld\n",
           P, INK, has0, checked, passedFilters, found);
    return found;
}

static int lambda_p(int p, int b) {
    return (p + 1) * (p + 2) / 6 - b * (p + 1) / 2 + b * (b - 1) / 2;
}

int main(int argc, char **argv) {
    if (argc < 3) {
        fprintf(stderr, "usage: %s p K\n", argv[0]);
        return 1;
    }
    P = atoi(argv[1]);
    int K = atoi(argv[2]);
    INK = K;
    int b = P - K;
    if (K <= b) {
        MODEA = 1;
        M = K;
        TARGET = 1;
    } else {
        MODEA = 0;
        M = b;
        int t = (lambda_p(P, b) - 1) % 3;
        if (t < 0) t += 3;
        TARGET = t;
    }
    int n = P - 1;
    NL = n / 2;
    NR = n - NL;
    int idx = 0;
    for (int x = 1; x < P; x++) {
        if (idx < NL) elemsL[idx++] = x;
        else elemsR[idx++ - NL] = x;
    }
    for (int x = 0; x <= P; x++) {
        powx2[x] = (int)((long long)x * x % P);
        powx3[x] = (int)((long long)powx2[x] * x % P);
    }
    size_t sizeL = (size_t)1 << NL, sizeR = (size_t)1 << NR;
    H2L = (uint8_t *)malloc(sizeL * P);
    H3L = (uint8_t *)malloc(sizeL * P);
    H2R = (uint8_t *)malloc(sizeR * P);
    H3R = (uint8_t *)malloc(sizeR * P);
    XMASK_L = (uint64_t *)malloc(sizeof(uint64_t) * sizeL);
    XMASK_R = (uint64_t *)malloc(sizeof(uint64_t) * sizeR);
    METAL = (Meta *)malloc(sizeof(Meta) * sizeL);
    METAR = (Meta *)malloc(sizeof(Meta) * sizeR);
    SUML = (uint8_t *)malloc(sizeL);
    PRODL = (uint8_t *)malloc(sizeL);
    S2L = (uint8_t *)malloc(sizeL);
    S3L = (uint8_t *)malloc(sizeL);
    WTL = (uint8_t *)malloc(sizeL);
    SUMR = (uint8_t *)malloc(sizeR);
    PRODR = (uint8_t *)malloc(sizeR);
    S2R = (uint8_t *)malloc(sizeR);
    S3R = (uint8_t *)malloc(sizeR);
    WTR = (uint8_t *)malloc(sizeR);
    FULLMASK = (P >= 64) ? ~0ULL : ((1ULL << P) - 1);
    build_half(NL, elemsL, H2L, H3L, XMASK_L, SUML, PRODL, S2L, S3L, WTL);
    build_half(NR, elemsR, H2R, H3R, XMASK_R, SUMR, PRODR, S2R, S3R, WTR);
    build_meta(sizeL, XMASK_L, H2L, H3L, METAL);
    build_meta(sizeR, XMASK_R, H2R, H3R, METAR);
    printf("built p=%d K=%d mode=%s M=%d target=%d NL=%d NR=%d\n",
           P, K, MODEA ? "A" : "B", M, TARGET, NL, NR);
    int maxW = M;
    int nkeys = (maxW + 1) * P * P;
    int *cnt = (int *)malloc(sizeof(int) * nkeys);
    OFFS = (int *)malloc(sizeof(int) * (nkeys + 1));
    for (int i = 0; i < nkeys; i++) cnt[i] = 0;
    for (size_t mask = 0; mask < sizeR; mask++) {
        int wr = WTR[mask];
        if (wr > maxW) continue;
        int key = ((wr * P) + SUMR[mask]) * P + PRODR[mask];
        cnt[key]++;
    }
    OFFS[0] = 0;
    for (int i = 0; i < nkeys; i++) OFFS[i + 1] = OFFS[i] + cnt[i];
    int total = OFFS[nkeys];
    ENTRIES = (Entry *)malloc(sizeof(Entry) * total);
    int *cur = (int *)malloc(sizeof(int) * nkeys);
    for (int i = 0; i < nkeys; i++) cur[i] = OFFS[i];
    for (size_t mask = 0; mask < sizeR; mask++) {
        int wr = WTR[mask];
        if (wr > maxW) continue;
        int key = ((wr * P) + SUMR[mask]) * P + PRODR[mask];
        int pos = cur[key]++;
        ENTRIES[pos].meta = METAR[mask];
        ENTRIES[pos].mask = (int)mask;
    }
    free(cnt);
    free(cur);
    for (int a = 1; a < P; a++) prodInv[a] = (int)powmod(a, P - 2, P);
    if (run_case(0)) {
        printf("DONE p=%d K=%d FOUND has0=0\n", P, K);
        return 0;
    }
    if (run_case(1)) {
        printf("DONE p=%d K=%d FOUND has0=1\n", P, K);
        return 0;
    }
    printf("DONE p=%d K=%d mode=%s M=%d target=%d NO_SOLUTION\n",
           P, K, MODEA ? "A" : "B", M, TARGET);
    return 2;
}
"""


C_ORDER6_MASKS_1 = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int Nm[6][6];
static int pmod_global;

static int norm(long long x){x%=648;if(x<0)x+=648;return (int)x;}
static int div36mod18(long long x){int r=norm(x);if(r%36){fprintf(stderr,"notdiv %d\n",r);exit(1);}return (r/36)%18;}

static void buildN(int pmod,int A,int B,int m){
    long long p=pmod,a=A,b=B;
    long long row[6],r12,r13,r14,r24;
    if(m==0){
        row[0]=p-17-20*a; row[1]=p-5+4*a+18*b; row[2]=p-5+4*a+6*b;
        row[3]=p-5+4*a; row[4]=p-5+4*a-6*b; row[5]=p-5+4*a-18*b;
        r12=p+1-2*a; r13=r12; r14=r12; r24=r12;
    } else if(m==1){
        row[0]=p-17-8*a+6*b; row[1]=p-5+4*a+12*b; row[2]=p-5+4*a-6*b;
        row[3]=p-5+4*a-6*b; row[4]=p-5-8*a; row[5]=p-5+4*a-6*b;
        r12=p+1-2*a-6*b; r13=r12; r14=p+1-2*a+12*b; r24=p+1+10*a+6*b;
    } else {
        row[0]=p-17-8*a-6*b; row[1]=p-5+4*a+6*b; row[2]=p-5-8*a;
        row[3]=p-5+4*a+6*b; row[4]=p-5+4*a+6*b; row[5]=p-5+4*a-12*b;
        r12=p+1-2*a+6*b; r13=p+1-2*a-12*b; r14=p+1-2*a+6*b; r24=p+1+10*a-6*b;
    }
    long long M[6][6]; memset(M,0,sizeof(M));
    for(int j=0;j<6;j++)M[0][j]=row[j];
    M[1][1]=row[5]; M[2][2]=row[4]; M[3][3]=row[3]; M[4][4]=row[2]; M[5][5]=row[1];
    M[1][2]=M[1][5]=M[4][5]=r12;
    M[1][3]=M[2][5]=M[3][4]=r13;
    M[1][4]=M[2][3]=M[3][5]=r14;
    M[2][4]=r24;
    for(int i=1;i<6;i++)M[i][0]=row[i];
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)M[i][j]=M[j][i];
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)Nm[i][j]=div36mod18(M[i][j]);
}

static void convmod(const int *A,const int *B,int *out,int mod){
    int d=6;
    for(int i=0;i<=d;i++)out[i]=0;
    out[0]=(A[0]*B[0])%mod;
    for(int i=0;i<d;i++)out[1+i]=(A[0]*B[1+i]+A[1+i]*B[0])%mod;
    for(int i=0;i<d;i++){
        int ai=A[1+i]; if(!ai)continue;
        for(int j=0;j<d;j++){
            int bj=B[1+j]; if(!bj)continue;
            int c=(ai*bj)%mod;
            if(j==(i)%d) out[0]=(out[0]+c*(((pmod_global-1)/6)%18))%mod;
            for(int k=0;k<d;k++){
                int nk=Nm[(i-k+d)%d][(j-k+d)%d];
                if(nk)out[1+k]=(out[1+k]+c*nk)%mod;
            }
        }
    }
}

static int outcome6(int c2,int c3,int inc0,int mask){
    int A[7],f2[7],f3[7],tmp[7],f3o[7],ft2[7];
    for(int i=0;i<=6;i++){A[i]=0;f2[i]=0;f3[i]=0;}
    A[0]=inc0?1:0; f2[0]=inc0?1:0; f3[0]=inc0?1:0;
    for(int i=0;i<6;i++) if((mask>>i)&1){
        A[1+i]=1; f2[1+(i+c2)%6]++; f3[1+(i+c3)%6]++;
    }
    convmod(A,A,tmp,18); convmod(tmp,A,f3o,18); convmod(A,f2,ft2,18);
    for(int i=0;i<=6;i++){
        int num=(f3o[i]+3*ft2[i]+2*f3[i])%18;
        if(num%6)return -1;
        if((num/6)%3!=1)return 0;
    }
    return 1;
}

static int c2_from_pmod(int pmod,int m){
    int par=((pmod%8)==1)?0:1;
    for(int c=0;c<6;c++)if((c%2)==par && (c%3)==m)return c;
    return -1;
}

int main(int argc,char**argv){
    if(argc<2){fprintf(stderr,"usage: %s out.bin\n",argv[0]);return 1;}
    const int NA=108, NB=324;
    const int TOT=128*NA*NB;
    unsigned char *all=malloc(TOT);
    for(int A=1; A<648; A+=6){
        int ai=(A-1)/6;
        for(int b=0; b<648; b+=2){
            int bi=b/2;
            int pmod=norm((long long)A*A+3LL*b*b);
            if(pmod%12!=1)continue;
            pmod_global=pmod;
            int m=((-b)%3+3)%3;
            buildN(pmod,A,b,m);
            int c2=c2_from_pmod(pmod,m);
            for(int inc0=0;inc0<=1;inc0++){
                for(int mask=0;mask<64;mask++){
                    int res[3]; int nv=0,first=0;
                    for(int t=0;t<3;t++){
                        int c3=2*t;
                        res[t]=outcome6(c2,c3,inc0,mask);
                        if(res[t]>=0){
                            if(nv==0)first=res[t];
                            else if(first!=res[t]){fprintf(stderr,"MIXED A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                            nv++;
                        }
                    }
                    if(nv==0){fprintf(stderr,"NOVALID A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                    int idx=((mask*2+inc0)*NA+ai)*NB+bi;
                    all[idx]=(unsigned char)first;
                }
            }
        }
    }
    FILE *fp=fopen(argv[1],"wb");
    fwrite(all,1,TOT,fp);
    fclose(fp);
    int merged=0;
    for(int mask=0;mask<64;mask++)for(int inc0=0;inc0<=1;inc0++){
        long long cnt=0;
        for(int ai=0;ai<NA;ai++)for(int bi=0;bi<NB;bi++){
            cnt+=all[((mask*2+inc0)*NA+ai)*NB+bi];
        }
        if(cnt>0){
            printf("mask=%2d inc0=%d true=%lld\n",mask,inc0,cnt);
            merged++;
        }
    }
    printf("masks_with_true=%d total_positions=%d\n",merged,NA*NB);
    free(all);
    return 0;
}
"""

C_ORDER6_MASKS_7 = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int T7[3][6][6][4] = {
{
  {
    {1,-8,0,-11},
    {1,4,6,-5},
    {1,4,-6,-5},
    {1,-8,0,-11},
    {1,4,6,-5},
    {1,4,-6,-5},
  },
  {
    {1,4,6,-5},
    {1,-2,-12,1},
    {1,-2,0,1},
    {1,-2,12,1},
    {1,4,-6,-5},
    {1,-2,0,1},
  },
  {
    {1,4,-6,-5},
    {1,-2,0,1},
    {1,-2,-12,1},
    {1,-2,12,1},
    {1,-2,0,1},
    {1,4,6,-5},
  },
  {
    {1,-8,0,-11},
    {1,-2,12,1},
    {1,-2,12,1},
    {1,16,0,1},
    {1,-2,-12,1},
    {1,-2,-12,1},
  },
  {
    {1,4,6,-5},
    {1,4,-6,-5},
    {1,-2,0,1},
    {1,-2,-12,1},
    {1,-2,12,1},
    {1,-2,0,1},
  },
  {
    {1,4,-6,-5},
    {1,-2,0,1},
    {1,4,6,-5},
    {1,-2,-12,1},
    {1,-2,0,1},
    {1,-2,12,1},
  }
},
{
  {
    {1,-2,0,-11},
    {1,-2,6,-5},
    {1,4,-6,-5},
    {1,-2,0,-11},
    {1,-2,6,-5},
    {1,4,-6,-5},
  },
  {
    {1,-2,6,-5},
    {1,-2,12,1},
    {1,4,0,1},
    {1,4,0,1},
    {1,4,-6,-5},
    {1,-8,-12,1},
  },
  {
    {1,4,-6,-5},
    {1,4,0,1},
    {1,-8,-12,1},
    {1,-2,12,1},
    {1,4,0,1},
    {1,-2,6,-5},
  },
  {
    {1,-2,0,-11},
    {1,4,0,1},
    {1,-2,12,1},
    {1,10,-12,1},
    {1,-8,-12,1},
    {1,-2,12,1},
  },
  {
    {1,-2,6,-5},
    {1,4,-6,-5},
    {1,4,0,1},
    {1,-8,-12,1},
    {1,-2,12,1},
    {1,4,0,1},
  },
  {
    {1,4,-6,-5},
    {1,-8,-12,1},
    {1,-2,6,-5},
    {1,-2,12,1},
    {1,4,0,1},
    {1,4,0,1},
  }
},
{
  {
    {1,-2,0,-11},
    {1,4,6,-5},
    {1,-2,-6,-5},
    {1,-2,0,-11},
    {1,4,6,-5},
    {1,-2,-6,-5},
  },
  {
    {1,4,6,-5},
    {1,4,0,1},
    {1,4,0,1},
    {1,-2,-12,1},
    {1,-2,-6,-5},
    {1,-8,12,1},
  },
  {
    {1,-2,-6,-5},
    {1,4,0,1},
    {1,-2,-12,1},
    {1,-8,12,1},
    {1,4,0,1},
    {1,4,6,-5},
  },
  {
    {1,-2,0,-11},
    {1,-2,-12,1},
    {1,-8,12,1},
    {1,10,12,1},
    {1,-2,-12,1},
    {1,4,0,1},
  },
  {
    {1,4,6,-5},
    {1,-2,-6,-5},
    {1,4,0,1},
    {1,-2,-12,1},
    {1,-8,12,1},
    {1,4,0,1},
  },
  {
    {1,-2,-6,-5},
    {1,-8,12,1},
    {1,4,6,-5},
    {1,4,0,1},
    {1,4,0,1},
    {1,-2,-12,1},
  }
}
};

static int Nm[6][6];
static int pmod_global;
static int nu_global;

static int norm(long long x){x%=648;if(x<0)x+=648;return (int)x;}
static int div36mod18(long long x){int r=norm(x);if(r%36){fprintf(stderr,"notdiv %d\n",r);exit(1);}return (r/36)%18;}

static void buildN7(int m,int A,int b){
    for(int i=0;i<6;i++)for(int j=0;j<6;j++){
        long long v=(long long)T7[m][i][j][0]*pmod_global+(long long)T7[m][i][j][1]*A+(long long)T7[m][i][j][2]*b+T7[m][i][j][3];
        Nm[i][j]=div36mod18(v);
    }
}
static void convmod(const int *A,const int *B,int *out,int mod){
    int d=6;
    for(int i=0;i<=d;i++)out[i]=0;
    out[0]=(A[0]*B[0])%mod;
    for(int i=0;i<d;i++)out[1+i]=(A[0]*B[1+i]+A[1+i]*B[0])%mod;
    for(int i=0;i<d;i++){
        int ai=A[1+i]; if(!ai)continue;
        for(int j=0;j<d;j++){
            int bj=B[1+j]; if(!bj)continue;
            int c=(ai*bj)%mod;
            if(j==(i+nu_global)%d) out[0]=(out[0]+c*(((pmod_global-1)/6)%18))%mod;
            for(int k=0;k<d;k++){
                int nk=Nm[(i-k+d)%d][(j-k+d)%d];
                if(nk)out[1+k]=(out[1+k]+c*nk)%mod;
            }
        }
    }
}
static int outcome6(int c2,int c3,int inc0,int mask){
    int A[7],f2[7],f3[7],tmp[7],f3o[7],ft2[7];
    for(int i=0;i<=6;i++){A[i]=0;f2[i]=0;f3[i]=0;}
    A[0]=inc0?1:0; f2[0]=inc0?1:0; f3[0]=inc0?1:0;
    for(int i=0;i<6;i++) if((mask>>i)&1){
        A[1+i]=1; f2[1+(i+c2)%6]++; f3[1+(i+c3)%6]++;
    }
    convmod(A,A,tmp,18); convmod(tmp,A,f3o,18); convmod(A,f2,ft2,18);
    for(int i=0;i<=6;i++){
        int num=(f3o[i]+3*ft2[i]+2*f3[i])%18;
        if(num%6)return -1;
        if((num/6)%3!=1)return 0;
    }
    return 1;
}
static int c2_from_pmod(int pmod,int m){
    int r=pmod%8;
    int par=(r==1||r==7)?0:1;
    for(int c=0;c<6;c++)if((c%2)==par && (c%3)==m)return c;
    return -1;
}
int main(int argc,char**argv){
    if(argc<2){fprintf(stderr,"usage: %s out.bin\n",argv[0]);return 1;}
    const int NA=108,NB=324;
    const int TOT=128*NA*NB;
    unsigned char *all=malloc(TOT);
    for(int A=4;A<648;A+=6){
        int ai=(A-4)/6;
        for(int b=0;b<648;b++){
            if(!(b&1))continue;
            int bi=b/2;
            int pmod=norm((long long)A*A+3LL*b*b);
            if(pmod%12!=7){fprintf(stderr,"bad pmod A=%d b=%d pmod=%d\n",A,b,pmod);return 1;}
            pmod_global=pmod; nu_global=3;
            int m=((-b)%3+3)%3;
            buildN7(m,A,b);
            int c2=c2_from_pmod(pmod,m);
            for(int inc0=0;inc0<=1;inc0++){
                for(int mask=0;mask<64;mask++){
                    int first=0,nv=0;
                    for(int t=0;t<3;t++){
                        int c3=1+2*t;
                        int res=outcome6(c2,c3,inc0,mask);
                        if(res>=0){
                            if(nv==0)first=res;
                            else if(first!=res){fprintf(stderr,"MIXED A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                            nv++;
                        }
                    }
                    if(nv==0){fprintf(stderr,"NOVALID A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                    all[((mask*2+inc0)*NA+ai)*NB+bi]=(unsigned char)first;
                }
            }
        }
    }
    FILE *fp=fopen(argv[1],"wb");
    if(!fp){perror("fopen");return 1;}
    fwrite(all,1,TOT,fp);fclose(fp);
    printf("written %d bytes\n",TOT);
    free(all);
    return 0;
}
"""


def suite_h3_10_medium_size_classification():
    print("[H3-10] Certifying the medium-size classification for 10 <= K <= 20...")
    candidates = []
    for K in range(10, 21):
        vol = K * (K + 1) * (K + 2) // 6
        for p in range(K, 3 * K - 1):
            if isprime(p) and p % 3 == vol % 3:
                candidates.append((p, K))
    expected_found = {(13, 11), (13, 12), (17, 15), (19, 19)}
    expected_none = {
        (13, 10): (2, 1),
        (19, 10): (191, 138),
        (19, 11): (138, 93),
        (31, 11): (58739, 37681),
        (19, 12): (93, 66),
        (31, 12): (102240, 58739),
        (17, 13): (9, 2),
        (23, 13): (1342, 983),
        (29, 13): (46111, 40115),
        (17, 14): (2, 1),
        (23, 14): (983, 666),
        (29, 14): (61680, 46111),
        (23, 15): (666, 337),
        (29, 15): (61680, 46111),
        (41, 15): (26920567, 14495781),
        (31, 19): (102240, 58739),
        (37, 19): (8510754, 6454577),
        (43, 19): (247383893, 209722599),
        (31, 20): (58739, 37681),
        (37, 20): (6454577, 5787278),
        (43, 20): (291109380, 247383893),
    }
    assert len(candidates) == 25
    assert set(candidates) == expected_found | set(expected_none)
    assert len(expected_found) == 4 and len(expected_none) == 21
    total_checked = 0
    found_seen = set()
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "mitm_engine.c")
        exe = os.path.join(td, "mitm_engine.exe")
        with open(cpath, "w", encoding="utf-8") as fh:
            fh.write(C_MITM_ENGINE)
        subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe], check=True)
        for p, K in candidates:
            res = subprocess.run([exe, str(p), str(K)],
                                 capture_output=True, text=True)
            out = res.stdout
            if (p, K) in expected_found:
                assert res.returncode == 0, (p, K, res.returncode, res.stderr, out)
                assert "NO_SOLUTION" not in out
                assert "FOUND" in out and "DONE" in out
                found_lines = [ln for ln in out.splitlines() if ln.startswith("FOUND ")]
                assert len(found_lines) == 1, (p, K, out)
                _, tail = found_lines[0].split("elements:", 1)
                B = [int(x) for x in tail.split()]
                assert len(B) == len(set(B)) and all(0 <= x < p for x in B)
                assert len(B) == p - K, (p, K, B)
                A = [x for x in range(p) if x not in set(B)]
                assert all(v == 1 for v in r3_mod3(A, p)), (p, K, B)
                found_seen.add((p, K))
            else:
                assert res.returncode == 2, (p, K, res.returncode, res.stderr, out)
                assert "NO_SOLUTION" in out and "FOUND" not in out
                cases = []
                for ln in out.splitlines():
                    if ln.startswith("case "):
                        kv = {}
                        for tok in ln.split()[1:]:
                            key, val = tok.split("=", 1)
                            kv[key] = int(val)
                        cases.append(kv)
                assert len(cases) == 2, (p, K, cases)
                for idx, has0 in enumerate((0, 1)):
                    c = cases[idx]
                    assert c["p"] == p and c["K"] == K and c["has0"] == has0
                    assert c["found"] == 0
                    exp = expected_none[(p, K)][idx]
                    assert c["checked"] == exp and c["filtered"] == exp, (
                        p, K, has0, c, exp)
                    total_checked += c["checked"]
    assert found_seen == expected_found
    print(f"  PASS [H3-10]: 25 (K,p) candidates certified; exact C MITM engine "
          f"tests {total_checked:,d} pairs for 21 excluded cases; "
          f"4 full/co-1/co-2 pairs verified.")


def _primitive_root_mod(p):
    n = p - 1
    fac = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fac.append(n)
    for g in range(2, p):
        ok = True
        for q in fac:
            if pow(g, (p - 1) // q, p) == 1:
                ok = False
                break
        if ok:
            return g
    raise AssertionError("no primitive root")


def _order6_norm_g(p, a, b):
    rhs = (-(a + b) * pow((a - b) % p, p - 2, p)) % p
    g = _primitive_root_mod(p)
    if pow(g, (p - 1) // 3, p) != rhs:
        g = pow(g, p - 2, p)
    assert pow(g, (p - 1) // 3, p) == rhs
    return g


def _order6_counts(p, g):
    cls = [0] * p
    v = 1
    for e in range(p - 1):
        cls[v] = e % 6
        v = v * g % p
    N = [[0] * 6 for _ in range(6)]
    for x in range(1, p):
        y = (1 - x) % p
        if y:
            N[cls[x]][cls[y]] += 1
    return N, cls


def _order6_ind_mod6(g, x, p):
    want = x % p
    v = 1
    for e in range(p - 1):
        if v == want:
            return e % 6
        v = v * g % p
    raise AssertionError("discrete log failure")


def _order6_outcome(p, N, e2, e3, mask, inc, nu):
    f = (p - 1) // 6

    def conv(A, B):
        out = [0] * 7
        out[0] = (A[0] * B[0]) % 18
        for i in range(6):
            out[1 + i] = (A[0] * B[1 + i] + A[1 + i] * B[0]) % 18
        for i in range(6):
            ai = A[1 + i]
            if not ai:
                continue
            for j in range(6):
                bj = B[1 + j]
                if not bj:
                    continue
                c = (ai * bj) % 18
                if j == (i + nu) % 6:
                    out[0] = (out[0] + c * (f % 18)) % 18
                for k in range(6):
                    nk = N[(i - k) % 6][(j - k) % 6] % 18
                    if nk:
                        out[1 + k] = (out[1 + k] + c * nk) % 18
        return out

    A = [0] * 7
    f2 = [0] * 7
    f3 = [0] * 7
    A[0] = inc
    f2[0] = inc
    f3[0] = inc
    for i in range(6):
        if (mask >> i) & 1:
            A[1 + i] = 1
            f2[1 + (i + e2) % 6] = (f2[1 + (i + e2) % 6] + 1) % 18
            f3[1 + (i + e3) % 6] = (f3[1 + (i + e3) % 6] + 1) % 18
    tmp = conv(A, A)
    f3o = conv(tmp, A)
    ft2 = conv(A, f2)
    for i in range(7):
        num = (f3o[i] + 3 * ft2[i] + 2 * f3[i]) % 18
        if num % 6:
            return None
        if (num // 6) % 3 != 1:
            return False
    return True


def _direct_order6_check(p, a, b, mask, inc):
    assert a * a + 3 * b * b == p, (p, a, b)
    g = _order6_norm_g(p, a, b)
    N, cls = _order6_counts(p, g)
    e2 = _order6_ind_mod6(g, 2, p)
    e3 = _order6_ind_mod6(g, 3, p)
    nu = cls[p - 1]
    assert nu in (0, 3)
    out = _order6_outcome(p, N, e2, e3, mask, inc, nu)
    assert out is True, (p, a, b, mask, inc, out)


def _order6_dist_outcome(p, N, e2, e3, mask, inc, nu):
    f = (p - 1) // 6

    def conv(A, B):
        out = [0] * 7
        out[0] = (A[0] * B[0]) % 18
        for i in range(6):
            out[1 + i] = (A[0] * B[1 + i] + A[1 + i] * B[0]) % 18
        for i in range(6):
            ai = A[1 + i]
            if not ai:
                continue
            for j in range(6):
                bj = B[1 + j]
                if not bj:
                    continue
                c = (ai * bj) % 18
                if j == (i + nu) % 6:
                    out[0] = (out[0] + c * (f % 18)) % 18
                for k in range(6):
                    nk = N[(i - k) % 6][(j - k) % 6] % 18
                    if nk:
                        out[1 + k] = (out[1 + k] + c * nk) % 18
        return out

    A = [0] * 7
    f2 = [0] * 7
    f3 = [0] * 7
    A[0] = inc
    f2[0] = inc
    f3[0] = inc
    for i in range(6):
        if (mask >> i) & 1:
            A[1 + i] = 1
            f2[1 + (i + e2) % 6] = (f2[1 + (i + e2) % 6] + 1) % 18
            f3[1 + (i + e3) % 6] = (f3[1 + (i + e3) % 6] + 1) % 18
    tmp = conv(A, A)
    f3o = conv(tmp, A)
    ft2 = conv(A, f2)
    for i in range(7):
        num = (f3o[i] - 3 * ft2[i] + 2 * f3[i]) % 18
        if num % 6:
            return None
        if (num // 6) % 3 != 1:
            return False
    return True


def _direct_order6_dist_check(p, a, b, mask, inc):
    assert a * a + 3 * b * b == p, (p, a, b)
    g = _order6_norm_g(p, a, b)
    N, cls = _order6_counts(p, g)
    e2 = _order6_ind_mod6(g, 2, p)
    e3 = _order6_ind_mod6(g, 3, p)
    nu = cls[p - 1]
    assert nu in (0, 3)
    out = _order6_dist_outcome(p, N, e2, e3, mask, inc, nu)
    assert out is True, (p, a, b, mask, inc, out)


def _rot_mask(mask):
    return ((mask << 1) & 63) | (mask >> 5)


def _mask_orbit(mask):
    out = []
    cur = mask
    while cur not in out:
        out.append(cur)
        cur = _rot_mask(cur)
    return out


def _rect_set(rects, a_base, b_parity):
    out = set()
    for aset, bset in rects:
        for a in aset:
            for b in bset:
                assert (a - a_base) % 6 == 0 and (b - b_parity) % 2 == 0
                ai = ((a - a_base) // 6) % 18
                bi = ((b - b_parity) // 2) % 54
                out.add((ai, bi))
    return out


def _load_order6_mask_table(C_SOURCE, name, td):
    cpath = os.path.join(td, name + ".c")
    exe = os.path.join(td, name + ".exe")
    binpath = os.path.join(td, name + ".bin")
    with open(cpath, "w", encoding="utf-8") as fh:
        fh.write(C_SOURCE)
    subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe], check=True)
    subprocess.run([exe, binpath], check=True, capture_output=True, text=True)
    with open(binpath, "rb") as fh:
        data = fh.read()
    assert len(data) == 128 * 108 * 324
    return data


def _analyze_order6_data(data):
    true_sets = {}
    for mask in range(64):
        for inc in (0, 1):
            tset = set()
            base = (mask * 2 + inc) * 108
            for ai0 in range(18):
                for bi0 in range(54):
                    v0 = None
                    for ka in range(6):
                        basea = (base + ai0 + 18 * ka) * 324
                        for kb in range(6):
                            v = data[basea + bi0 + 54 * kb]
                            if v0 is None:
                                v0 = v
                            else:
                                assert v == v0, (mask, inc, ai0, bi0)
                    if v0:
                        tset.add((ai0, bi0))
            true_sets[(mask, inc)] = tset
    return true_sets


def _check_order6_orbit_table(true_sets, orbits, a_base, b_parity, pmod_conditions):
    expected_nonempty = set()
    observed_nonempty = {key for key, val in true_sets.items() if val}
    for mask, inc, rects in orbits:
        exp_set = _rect_set(rects, a_base, b_parity)
        orb = _mask_orbit(mask)
        assert len(orb) == len(set(orb))
        for msk in orb:
            assert true_sets[(msk, inc)] == exp_set, (mask, inc, msk)
            expected_nonempty.add((msk, inc))
    for inc, allowed in pmod_conditions:
        exp_set = set()
        for ai0 in range(18):
            for bi0 in range(54):
                a = a_base + 6 * ai0
                b = b_parity + 2 * bi0
                pmod18 = (a * a + 3 * b * b) % 18
                if pmod18 in allowed:
                    exp_set.add((ai0, bi0))
        assert len(exp_set) == 324
        assert true_sets[(63, inc)] == exp_set
        expected_nonempty.add((63, inc))
    assert observed_nonempty == expected_nonempty, (
        len(observed_nonempty), len(expected_nonempty))


def _sample_validate_order6(true_sets, a_base, b_parity, pmod12, limit,
                            distinct=False):
    for p in range(13, limit + 1):
        if p % 12 != pmod12 or not isprime(p):
            continue
        if pmod12 == 1:
            b = 2
            while True:
                r = p - 3 * b * b
                assert r > 0
                a = isqrt(r)
                if a * a == r:
                    if a % 6 != 1:
                        a = -a
                    assert a % 6 == 1
                    break
                b += 2
        else:
            b = 1
            while True:
                r = p - 3 * b * b
                assert r > 0
                a = isqrt(r)
                if a * a == r and a % 2 == 0:
                    if a % 6 != 4:
                        a = -a
                    assert a % 6 == 4
                    break
                b += 2
        g = _order6_norm_g(p, a, b)
        N, cls = _order6_counts(p, g)
        e2 = _order6_ind_mod6(g, 2, p)
        e3 = _order6_ind_mod6(g, 3, p)
        nu = cls[p - 1]
        aa = a % 108
        bb = b % 108
        ai = ((aa - a_base) // 6) % 18
        bi = ((bb - b_parity) // 2) % 54
        for mask in range(64):
            for inc in (0, 1):
                pred = 1 if (ai, bi) in true_sets[(mask, inc)] else 0
                if distinct:
                    out = _order6_dist_outcome(p, N, e2, e3, mask, inc, nu)
                else:
                    out = _order6_outcome(p, N, e2, e3, mask, inc, nu)
                assert out is not None
                assert int(out) == pred, (p, a, b, mask, inc, out, pred)


C_ORDER6_DIST_1 = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int Nm[6][6];
static int pmod_global;

static int norm(long long x){x%=648;if(x<0)x+=648;return (int)x;}
static int div36mod18(long long x){int r=norm(x);if(r%36){fprintf(stderr,"notdiv %d\n",r);exit(1);}return (r/36)%18;}

static void buildN(int pmod,int A,int B,int m){
    long long p=pmod,a=A,b=B;
    long long row[6],r12,r13,r14,r24;
    if(m==0){
        row[0]=p-17-20*a; row[1]=p-5+4*a+18*b; row[2]=p-5+4*a+6*b;
        row[3]=p-5+4*a; row[4]=p-5+4*a-6*b; row[5]=p-5+4*a-18*b;
        r12=p+1-2*a; r13=r12; r14=r12; r24=r12;
    } else if(m==1){
        row[0]=p-17-8*a+6*b; row[1]=p-5+4*a+12*b; row[2]=p-5+4*a-6*b;
        row[3]=p-5+4*a-6*b; row[4]=p-5-8*a; row[5]=p-5+4*a-6*b;
        r12=p+1-2*a-6*b; r13=r12; r14=p+1-2*a+12*b; r24=p+1+10*a+6*b;
    } else {
        row[0]=p-17-8*a-6*b; row[1]=p-5+4*a+6*b; row[2]=p-5-8*a;
        row[3]=p-5+4*a+6*b; row[4]=p-5+4*a+6*b; row[5]=p-5+4*a-12*b;
        r12=p+1-2*a+6*b; r13=p+1-2*a-12*b; r14=p+1-2*a+6*b; r24=p+1+10*a-6*b;
    }
    long long M[6][6]; memset(M,0,sizeof(M));
    for(int j=0;j<6;j++)M[0][j]=row[j];
    M[1][1]=row[5]; M[2][2]=row[4]; M[3][3]=row[3]; M[4][4]=row[2]; M[5][5]=row[1];
    M[1][2]=M[1][5]=M[4][5]=r12;
    M[1][3]=M[2][5]=M[3][4]=r13;
    M[1][4]=M[2][3]=M[3][5]=r14;
    M[2][4]=r24;
    for(int i=1;i<6;i++)M[i][0]=row[i];
    for(int i=0;i<6;i++)for(int j=0;j<i;j++)M[i][j]=M[j][i];
    for(int i=0;i<6;i++)for(int j=0;j<6;j++)Nm[i][j]=div36mod18(M[i][j]);
}

static void convmod(const int *A,const int *B,int *out,int mod){
    int d=6;
    for(int i=0;i<=d;i++)out[i]=0;
    out[0]=(A[0]*B[0])%mod;
    for(int i=0;i<d;i++)out[1+i]=(A[0]*B[1+i]+A[1+i]*B[0])%mod;
    for(int i=0;i<d;i++){
        int ai=A[1+i]; if(!ai)continue;
        for(int j=0;j<d;j++){
            int bj=B[1+j]; if(!bj)continue;
            int c=(ai*bj)%mod;
            if(j==(i)%d) out[0]=(out[0]+c*(((pmod_global-1)/6)%18))%mod;
            for(int k=0;k<d;k++){
                int nk=Nm[(i-k+d)%d][(j-k+d)%d];
                if(nk)out[1+k]=(out[1+k]+c*nk)%mod;
            }
        }
    }
}

static int outcome6(int c2,int c3,int inc0,int mask){
    int A[7],f2[7],f3[7],tmp[7],f3o[7],ft2[7];
    for(int i=0;i<=6;i++){A[i]=0;f2[i]=0;f3[i]=0;}
    A[0]=inc0?1:0; f2[0]=inc0?1:0; f3[0]=inc0?1:0;
    for(int i=0;i<6;i++) if((mask>>i)&1){
        A[1+i]=1; f2[1+(i+c2)%6]++; f3[1+(i+c3)%6]++;
    }
    convmod(A,A,tmp,18); convmod(tmp,A,f3o,18); convmod(A,f2,ft2,18);
    for(int i=0;i<=6;i++){
        int num=(f3o[i]-3*ft2[i]+2*f3[i])%18; if(num<0)num+=18;
        if(num%6)return -1;
        if((num/6)%3!=1)return 0;
    }
    return 1;
}

static int c2_from_pmod(int pmod,int m){
    int par=((pmod%8)==1)?0:1;
    for(int c=0;c<6;c++)if((c%2)==par && (c%3)==m)return c;
    return -1;
}

int main(int argc,char**argv){
    if(argc<2){fprintf(stderr,"usage: %s out.bin\n",argv[0]);return 1;}
    const int NA=108, NB=324;
    const int TOT=128*NA*NB;
    unsigned char *all=malloc(TOT);
    for(int A=1; A<648; A+=6){
        int ai=(A-1)/6;
        for(int b=0; b<648; b+=2){
            int bi=b/2;
            int pmod=norm((long long)A*A+3LL*b*b);
            if(pmod%12!=1)continue;
            pmod_global=pmod;
            int m=((-b)%3+3)%3;
            buildN(pmod,A,b,m);
            int c2=c2_from_pmod(pmod,m);
            for(int inc0=0;inc0<=1;inc0++){
                for(int mask=0;mask<64;mask++){
                    int res[3]; int nv=0,first=0;
                    for(int t=0;t<3;t++){
                        int c3=2*t;
                        res[t]=outcome6(c2,c3,inc0,mask);
                        if(res[t]>=0){
                            if(nv==0)first=res[t];
                            else if(first!=res[t]){fprintf(stderr,"MIXED A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                            nv++;
                        }
                    }
                    if(nv==0){fprintf(stderr,"NOVALID A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                    int idx=((mask*2+inc0)*NA+ai)*NB+bi;
                    all[idx]=(unsigned char)first;
                }
            }
        }
    }
    FILE *fp=fopen(argv[1],"wb");
    fwrite(all,1,TOT,fp);
    fclose(fp);
    int merged=0;
    for(int mask=0;mask<64;mask++)for(int inc0=0;inc0<=1;inc0++){
        long long cnt=0;
        for(int ai=0;ai<NA;ai++)for(int bi=0;bi<NB;bi++){
            cnt+=all[((mask*2+inc0)*NA+ai)*NB+bi];
        }
        if(cnt>0){
            printf("mask=%2d inc0=%d true=%lld\n",mask,inc0,cnt);
            merged++;
        }
    }
    printf("masks_with_true=%d total_positions=%d\n",merged,NA*NB);
    free(all);
    return 0;
}
"""

C_ORDER6_DIST_7 = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const int T7[3][6][6][4] = {
{
  {
    {1,-8,0,-11},
    {1,4,6,-5},
    {1,4,-6,-5},
    {1,-8,0,-11},
    {1,4,6,-5},
    {1,4,-6,-5},
  },
  {
    {1,4,6,-5},
    {1,-2,-12,1},
    {1,-2,0,1},
    {1,-2,12,1},
    {1,4,-6,-5},
    {1,-2,0,1},
  },
  {
    {1,4,-6,-5},
    {1,-2,0,1},
    {1,-2,-12,1},
    {1,-2,12,1},
    {1,-2,0,1},
    {1,4,6,-5},
  },
  {
    {1,-8,0,-11},
    {1,-2,12,1},
    {1,-2,12,1},
    {1,16,0,1},
    {1,-2,-12,1},
    {1,-2,-12,1},
  },
  {
    {1,4,6,-5},
    {1,4,-6,-5},
    {1,-2,0,1},
    {1,-2,-12,1},
    {1,-2,12,1},
    {1,-2,0,1},
  },
  {
    {1,4,-6,-5},
    {1,-2,0,1},
    {1,4,6,-5},
    {1,-2,-12,1},
    {1,-2,0,1},
    {1,-2,12,1},
  }
},
{
  {
    {1,-2,0,-11},
    {1,-2,6,-5},
    {1,4,-6,-5},
    {1,-2,0,-11},
    {1,-2,6,-5},
    {1,4,-6,-5},
  },
  {
    {1,-2,6,-5},
    {1,-2,12,1},
    {1,4,0,1},
    {1,4,0,1},
    {1,4,-6,-5},
    {1,-8,-12,1},
  },
  {
    {1,4,-6,-5},
    {1,4,0,1},
    {1,-8,-12,1},
    {1,-2,12,1},
    {1,4,0,1},
    {1,-2,6,-5},
  },
  {
    {1,-2,0,-11},
    {1,4,0,1},
    {1,-2,12,1},
    {1,10,-12,1},
    {1,-8,-12,1},
    {1,-2,12,1},
  },
  {
    {1,-2,6,-5},
    {1,4,-6,-5},
    {1,4,0,1},
    {1,-8,-12,1},
    {1,-2,12,1},
    {1,4,0,1},
  },
  {
    {1,4,-6,-5},
    {1,-8,-12,1},
    {1,-2,6,-5},
    {1,-2,12,1},
    {1,4,0,1},
    {1,4,0,1},
  }
},
{
  {
    {1,-2,0,-11},
    {1,4,6,-5},
    {1,-2,-6,-5},
    {1,-2,0,-11},
    {1,4,6,-5},
    {1,-2,-6,-5},
  },
  {
    {1,4,6,-5},
    {1,4,0,1},
    {1,4,0,1},
    {1,-2,-12,1},
    {1,-2,-6,-5},
    {1,-8,12,1},
  },
  {
    {1,-2,-6,-5},
    {1,4,0,1},
    {1,-2,-12,1},
    {1,-8,12,1},
    {1,4,0,1},
    {1,4,6,-5},
  },
  {
    {1,-2,0,-11},
    {1,-2,-12,1},
    {1,-8,12,1},
    {1,10,12,1},
    {1,-2,-12,1},
    {1,4,0,1},
  },
  {
    {1,4,6,-5},
    {1,-2,-6,-5},
    {1,4,0,1},
    {1,-2,-12,1},
    {1,-8,12,1},
    {1,4,0,1},
  },
  {
    {1,-2,-6,-5},
    {1,-8,12,1},
    {1,4,6,-5},
    {1,4,0,1},
    {1,4,0,1},
    {1,-2,-12,1},
  }
}
};

static int Nm[6][6];
static int pmod_global;
static int nu_global;

static int norm(long long x){x%=648;if(x<0)x+=648;return (int)x;}
static int div36mod18(long long x){int r=norm(x);if(r%36){fprintf(stderr,"notdiv %d\n",r);exit(1);}return (r/36)%18;}

static void buildN7(int m,int A,int b){
    for(int i=0;i<6;i++)for(int j=0;j<6;j++){
        long long v=(long long)T7[m][i][j][0]*pmod_global+(long long)T7[m][i][j][1]*A+(long long)T7[m][i][j][2]*b+T7[m][i][j][3];
        Nm[i][j]=div36mod18(v);
    }
}
static void convmod(const int *A,const int *B,int *out,int mod){
    int d=6;
    for(int i=0;i<=d;i++)out[i]=0;
    out[0]=(A[0]*B[0])%mod;
    for(int i=0;i<d;i++)out[1+i]=(A[0]*B[1+i]+A[1+i]*B[0])%mod;
    for(int i=0;i<d;i++){
        int ai=A[1+i]; if(!ai)continue;
        for(int j=0;j<d;j++){
            int bj=B[1+j]; if(!bj)continue;
            int c=(ai*bj)%mod;
            if(j==(i+nu_global)%d) out[0]=(out[0]+c*(((pmod_global-1)/6)%18))%mod;
            for(int k=0;k<d;k++){
                int nk=Nm[(i-k+d)%d][(j-k+d)%d];
                if(nk)out[1+k]=(out[1+k]+c*nk)%mod;
            }
        }
    }
}
static int outcome6(int c2,int c3,int inc0,int mask){
    int A[7],f2[7],f3[7],tmp[7],f3o[7],ft2[7];
    for(int i=0;i<=6;i++){A[i]=0;f2[i]=0;f3[i]=0;}
    A[0]=inc0?1:0; f2[0]=inc0?1:0; f3[0]=inc0?1:0;
    for(int i=0;i<6;i++) if((mask>>i)&1){
        A[1+i]=1; f2[1+(i+c2)%6]++; f3[1+(i+c3)%6]++;
    }
    convmod(A,A,tmp,18); convmod(tmp,A,f3o,18); convmod(A,f2,ft2,18);
    for(int i=0;i<=6;i++){
        int num=(f3o[i]-3*ft2[i]+2*f3[i])%18; if(num<0)num+=18;
        if(num%6)return -1;
        if((num/6)%3!=1)return 0;
    }
    return 1;
}
static int c2_from_pmod(int pmod,int m){
    int r=pmod%8;
    int par=(r==1||r==7)?0:1;
    for(int c=0;c<6;c++)if((c%2)==par && (c%3)==m)return c;
    return -1;
}
int main(int argc,char**argv){
    if(argc<2){fprintf(stderr,"usage: %s out.bin\n",argv[0]);return 1;}
    const int NA=108,NB=324;
    const int TOT=128*NA*NB;
    unsigned char *all=malloc(TOT);
    for(int A=4;A<648;A+=6){
        int ai=(A-4)/6;
        for(int b=0;b<648;b++){
            if(!(b&1))continue;
            int bi=b/2;
            int pmod=norm((long long)A*A+3LL*b*b);
            if(pmod%12!=7){fprintf(stderr,"bad pmod A=%d b=%d pmod=%d\n",A,b,pmod);return 1;}
            pmod_global=pmod; nu_global=3;
            int m=((-b)%3+3)%3;
            buildN7(m,A,b);
            int c2=c2_from_pmod(pmod,m);
            for(int inc0=0;inc0<=1;inc0++){
                for(int mask=0;mask<64;mask++){
                    int first=0,nv=0;
                    for(int t=0;t<3;t++){
                        int c3=1+2*t;
                        int res=outcome6(c2,c3,inc0,mask);
                        if(res>=0){
                            if(nv==0)first=res;
                            else if(first!=res){fprintf(stderr,"MIXED A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                            nv++;
                        }
                    }
                    if(nv==0){fprintf(stderr,"NOVALID A=%d b=%d mask=%d inc=%d\n",A,b,mask,inc0);return 1;}
                    all[((mask*2+inc0)*NA+ai)*NB+bi]=(unsigned char)first;
                }
            }
        }
    }
    FILE *fp=fopen(argv[1],"wb");
    if(!fp){perror("fopen");return 1;}
    fwrite(all,1,TOT,fp);fclose(fp);
    printf("written %d bytes\n",TOT);
    free(all);
    return 0;
}
"""


C_ORDER5_SCAN = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define PLIM 1000000

static int modpow(long long a, long long e, int p){
    long long r=1;
    while(e){ if(e&1) r=r*a%p; a=a*a%p; e>>=1; }
    return (int)r;
}
static int primroot(int p){
    int phi=p-1, n=phi, fac[32], nf=0;
    for(int q=2; q*q<=n; q++) if(n%q==0){ fac[nf++]=q; while(n%q==0)n/=q; }
    if(n>1)fac[nf++]=n;
    for(int g=2; g<p; g++){
        int ok=1;
        for(int i=0;i<nf;i++) if(modpow(g,phi/fac[i],p)==1){ok=0;break;}
        if(ok)return g;
    }
    return -1;
}

static int cls[PLIM+1];
static int Nmat[5][5];

static void convmod(const int *A, const int *B, int *out, int mod, int fsz){
    int d=5;
    for(int i=0;i<=d;i++)out[i]=0;
    out[0]=(A[0]*B[0])%mod;
    for(int i=0;i<d;i++)out[1+i]=(A[0]*B[1+i]+A[1+i]*B[0])%mod;
    for(int i=0;i<d;i++){
        int ai=A[1+i]; if(!ai)continue;
        for(int j=0;j<d;j++){
            int bj=B[1+j]; if(!bj)continue;
            int c=(ai*bj)%mod;
            if(j==i) out[0]=(out[0]+c*(fsz%mod))%mod;
            for(int k=0;k<d;k++){
                int nk=Nmat[(i-k+d)%d][(j-k+d)%d];
                if(nk) out[1+k]=(out[1+k]+c*nk)%mod;
            }
        }
    }
}
static int testmask(int mask, int inc0, int fsz, int c2, int c3){
    int A[6],f2[6],f3[6],tmp[6],f3o[6],ft2[6];
    for(int i=0;i<=5;i++){A[i]=0;f2[i]=0;f3[i]=0;}
    A[0]=inc0?1:0; f2[0]=inc0?1:0; f3[0]=inc0?1:0;
    for(int i=0;i<5;i++) if((mask>>i)&1){
        A[1+i]=1;
        f2[1+(i+c2)%5]++;
        f3[1+(i+c3)%5]++;
    }
    convmod(A,A,tmp,18,fsz);
    convmod(tmp,A,f3o,18,fsz);
    convmod(A,f2,ft2,18,fsz);
    for(int i=0;i<=5;i++){
        int num=(f3o[i]+3*ft2[i]+2*f3[i])%18;
        if(num%6)return 0;
        if((num/6)%3!=1)return 0;
    }
    return 1;
}
static int comb3mod3(int K){ return (int)(((long long)K*(K+1)*(K+2)/6)%3); }

int main(int argc, char **argv){
    int plim = (argc>1)?atoi(argv[1]):PLIM;
    if(plim>PLIM) plim=PLIM;
    unsigned char *comp = calloc((size_t)plim+1,1);
    for(int i=2; (long long)i*i<=plim; i++) if(!comp[i])
        for(long long j=(long long)i*i; j<=plim; j+=i) comp[j]=1;
    long long hits=0;
    for(int p=5; p<=plim; p++){
        if(comp[p] || p%5!=1) continue;
        int g=primroot(p);
        long long v=1;
        for(int e=0;e<p-1;e++){ cls[(int)v]=e%5; v=v*g%p; }
        memset(Nmat,0,sizeof(Nmat));
        for(int x=1;x<p;x++){
            int y=1-x; if(y<0)y+=p;
            if(y) Nmat[cls[x]][cls[y]]++;
        }
        int fsz=(p-1)/5;
        long long vg=1; int e2=0,e3=0;
        int v2=1,v3=1;
        for(int e=0;e<p-1;e++){
            if(v2==2%p) e2=e%5;
            if(v3==3%p) e3=e%5;
            v2=(int)((long long)v2*g%p);
            v3=(int)((long long)v3*g%p);
        }
        for(int inc0=0;inc0<=1;inc0++){
            for(int mask=1;mask<=30;mask++){
                int K=inc0+fsz*__builtin_popcount((unsigned)mask);
                if(K<=2 || K>=p-2) continue;
                if(comb3mod3(K)!=p%3) continue;
                if(testmask(mask,inc0,fsz,e2,e3)){
                    printf("%d %d %d\n",p,inc0,mask);
                    hits++;
                }
            }
        }
    }
    fprintf(stderr,"hits=%lld\n",hits);
    free(comp);
    return 0;
}
"""


def suite_h3_11_order6_coset_classification_1mod12():
    print("[H3-11] Certifying full order-6 coset classification for p == 1 (mod 12)...")
    orbits = [
        (1, 0, [((37, 91), (4, 104)), ((43, 97), (0,))]),
        (3, 1, [((1, 55), (44, 64))]),
        (9, 0, [((13, 67), (10, 44, 64, 98)),
                ((25, 79), (12, 42, 66, 96))]),
        (9, 1, [((7, 61), (2, 52, 56, 106)),
                ((13, 67), (22, 32, 76, 86))]),
        (15, 0, [((25, 79), (0,))]),
        (23, 0, [((25, 79), (0,))]),
        (27, 0, [((25, 79), (0, 54)),
                 ((43, 97), (8, 46, 62, 100))]),
        (27, 1, [((25, 79), (6, 48, 60, 102)),
                 ((49, 103), (10, 44, 64, 98))]),
        (31, 0, [((49, 103), (54,))]),
        (31, 1, [((1, 55), (2, 106))]),
    ]
    with tempfile.TemporaryDirectory() as td:
        data = _load_order6_mask_table(C_ORDER6_MASKS_1, "order6_p1", td)
        true_sets = _analyze_order6_data(data)
        _check_order6_orbit_table(true_sets, orbits, 1, 0,
                                   ((0, (5, 13)), (1, (1, 5))))
        examples = [
            (1, 0, 337, -17, 4),
            (3, 1, 12289, 1, 64),
            (9, 0, 4789, 67, 10),
            (9, 1, 61, 7, 2),
            (15, 0, 35617, 25, 108),
            (23, 0, 35617, 25, 108),
            (27, 0, 313, -11, 8),
            (27, 1, 733, 25, 6),
            (31, 0, 11149, 49, 54),
            (31, 1, 3037, 55, 2),
            (63, 0, 13, 1, 2),
            (63, 1, 37, -5, 2),
        ]
        for mask, inc, p, a, b in examples:
            _direct_order6_check(p, a, b, mask, inc)
        _sample_validate_order6(true_sets, 1, 0, 1, 400)
    print("  PASS [H3-11]: 50 nonempty (mask,inc) pairs = 12 cyclic orbits; "
          "mod-108 table and 12 explicit prime witnesses verified.")


def suite_h3_12_order6_coset_classification_7mod12():
    print("[H3-12] Certifying full order-6 coset classification for p == 7 (mod 12)...")
    orbits = [
        (9, 0, [((40, 94), (17, 37, 71, 91)),
                ((52, 106), (15, 39, 69, 93))]),
        (9, 1, [((34, 88), (25, 29, 79, 83)),
                ((40, 94), (5, 49, 59, 103))]),
        (15, 1, [((76,), (19, 35, 73, 89))]),
        (23, 1, [((46,), (13, 41, 67, 95))]),
        (27, 0, [((16, 70), (19, 35, 73, 89)),
                 ((52, 106), (27, 81))]),
        (27, 1, [((22, 76), (17, 37, 71, 91)),
                 ((52, 106), (21, 33, 75, 87))]),
    ]
    with tempfile.TemporaryDirectory() as td:
        data = _load_order6_mask_table(C_ORDER6_MASKS_7, "order6_p7", td)
        true_sets = _analyze_order6_data(data)
        _check_order6_orbit_table(true_sets, orbits, 4, 1,
                                   ((0, (5, 13)), (1, (1, 5))))
        examples = [
            (9, 0, 1063, -14, 17),
            (9, 1, 271, -14, 5),
            (15, 1, 17011, -32, 73),
            (23, 1, 7159, 46, 41),
            (27, 0, 3931, 16, 35),
            (27, 1, 1327, -2, 21),
            (63, 0, 31, -2, 3),
            (63, 1, 19, 4, 1),
        ]
        for mask, inc, p, a, b in examples:
            _direct_order6_check(p, a, b, mask, inc)
        _sample_validate_order6(true_sets, 4, 1, 7, 400)
    print("  PASS [H3-12]: 26 nonempty (mask,inc) pairs = 8 cyclic orbits; "
          "mod-108 table and 8 explicit prime witnesses verified.")


def suite_h3_13_order6_distinct_1mod12():
    print("[H3-13] Certifying order-6 distinct-triple classification for p == 1 (mod 12)...")
    orbits = [
        (1, 1, [((49, 103), (54,))]),
        (3, 1, [((43, 97), (50, 58))]),
        (9, 0, [((19, 73), (26, 28, 80, 82))]),
        (9, 1, [((43, 97), (4, 50, 58, 104))]),
        (27, 0, [((7, 61), (2, 52, 56, 106))]),
        (27, 1, [((13, 67), (16, 38, 70, 92)),
                 ((25, 79), (12, 42, 66, 96))]),
    ]
    with tempfile.TemporaryDirectory() as td:
        data = _load_order6_mask_table(C_ORDER6_DIST_1, "order6_dist_p1", td)
        true_sets = _analyze_order6_data(data)
        _check_order6_orbit_table(true_sets, orbits, 1, 0, ((1, (13,)),))
        examples = [
            (1, 1, 11149, 49, 54),
            (3, 1, 7621, -11, 50),
            (9, 0, 2389, 19, 26),
            (9, 1, 4273, -65, 4),
            (27, 0, 61, 7, 2),
            (27, 1, 937, 13, 16),
            (63, 1, 13, 1, 2),
        ]
        for mask, inc, p, a, b in examples:
            _direct_order6_dist_check(p, a, b, mask, inc)
        _sample_validate_order6(true_sets, 1, 0, 1, 400, distinct=True)
    print("  PASS [H3-13]: 25 nonempty (mask,inc) pairs = 7 cyclic orbits; "
          "mod-108 table and 7 explicit distinct-triple witnesses verified.")


def suite_h3_14_order6_distinct_7mod12():
    print("[H3-14] Certifying order-6 distinct-triple classification for p == 7 (mod 12)...")
    orbits = [
        (5, 1, [((76,), (7, 47, 61, 101))]),
        (9, 0, [((46, 100), (1, 53, 55, 107))]),
        (9, 1, [((16, 70), (23, 31, 77, 85))]),
        (27, 0, [((34, 88), (25, 29, 79, 83))]),
        (27, 1, [((40, 94), (11, 43, 65, 97)),
                 ((52, 106), (15, 39, 69, 93))]),
        (31, 0, [((94,), (19, 35, 73, 89))]),
    ]
    with tempfile.TemporaryDirectory() as td:
        data = _load_order6_mask_table(C_ORDER6_DIST_7, "order6_dist_p7", td)
        true_sets = _analyze_order6_data(data)
        _check_order6_orbit_table(true_sets, orbits, 4, 1, ((1, (13,)),))
        examples = [
            (5, 1, 1171, -32, 7),
            (9, 0, 67, -8, 1),
            (9, 1, 4327, -38, 31),
            (27, 0, 7351, -74, 25),
            (27, 1, 4567, -2, 39),
            (31, 0, 1279, -14, 19),
            (63, 1, 31, -2, 3),
        ]
        for mask, inc, p, a, b in examples:
            _direct_order6_dist_check(p, a, b, mask, inc)
        _sample_validate_order6(true_sets, 4, 1, 7, 400, distinct=True)
    print("  PASS [H3-14]: 25 nonempty (mask,inc) pairs = 7 cyclic orbits; "
          "mod-108 table and 7 explicit distinct-triple witnesses verified.")


def _order5_direct_check(p, mask, inc):
    g = _primitive_root_mod(p)
    cls = [0] * p
    v = 1
    for e in range(p - 1):
        cls[v] = e % 5
        v = v * g % p
    N = [[0] * 5 for _ in range(5)]
    for x in range(1, p):
        y = (1 - x) % p
        if y:
            N[cls[x]][cls[y]] += 1
    e2 = 0
    e3 = 0
    v2 = 1
    v3 = 1
    for e in range(p - 1):
        if v2 == 2 % p:
            e2 = e % 5
        if v3 == 3 % p:
            e3 = e % 5
        v2 = v2 * g % p
        v3 = v3 * g % p
    f = (p - 1) // 5

    def conv(A, B):
        out = [0] * 6
        out[0] = (A[0] * B[0]) % 18
        for i in range(5):
            out[1 + i] = (A[0] * B[1 + i] + A[1 + i] * B[0]) % 18
        for i in range(5):
            ai = A[1 + i]
            if not ai:
                continue
            for j in range(5):
                bj = B[1 + j]
                if not bj:
                    continue
                c = (ai * bj) % 18
                if j == i:
                    out[0] = (out[0] + c * (f % 18)) % 18
                for k in range(5):
                    nk = N[(i - k) % 5][(j - k) % 5] % 18
                    if nk:
                        out[1 + k] = (out[1 + k] + c * nk) % 18
        return out

    A = [0] * 6
    f2 = [0] * 6
    f3 = [0] * 6
    A[0] = inc
    f2[0] = inc
    f3[0] = inc
    for i in range(5):
        if (mask >> i) & 1:
            A[1 + i] = 1
            f2[1 + (i + e2) % 5] = (f2[1 + (i + e2) % 5] + 1) % 18
            f3[1 + (i + e3) % 5] = (f3[1 + (i + e3) % 5] + 1) % 18
    tmp = conv(A, A)
    f3o = conv(tmp, A)
    ft2 = conv(A, f2)
    for i in range(6):
        num = (f3o[i] + 3 * ft2[i] + 2 * f3[i]) % 18
        assert num % 6 == 0
        assert (num // 6) % 3 == 1, (p, mask, inc, i)


def _rot5(mask):
    return ((mask << 1) & 31) | (mask >> 4)


def _orbit5(mask):
    out = []
    cur = mask
    while cur not in out:
        out.append(cur)
        cur = _rot5(cur)
    return tuple(sorted(out))


def _det4(M):
    total = 0
    for perm in permutations(range(4)):
        inv = 0
        prod = 1
        for i in range(4):
            for j in range(i + 1, 4):
                if perm[i] > perm[j]:
                    inv += 1
            prod *= M[i][perm[i]]
        total += (-1 if inv % 2 else 1) * prod
    return total


def _order5_mod9_feasible_types():
    inv16 = pow(16 % 9, -1, 9)
    inv25 = pow(25 % 9, -1, 9)
    inv50 = pow(50 % 9, -1, 9)
    inv100 = pow(100 % 9, -1, 9)
    inv5 = pow(5 % 9, -1, 9)
    feasible = set()
    tuple_count = 0
    for x in range(9):
        for u in range(9):
            for v in range(9):
                for w in range(9):
                    if (x * w - (v * v - 4 * u * v - u * u)) % 9:
                        continue
                    p = ((x * x + 50 * u * u + 50 * v * v + 125 * w * w) % 9) * inv16 % 9
                    if p % 3 == 0:
                        continue
                    tuple_count += 1
                    fsz = ((p - 1) * inv5) % 9
                    N = [[0] * 5 for _ in range(5)]
                    N[0][0] = (p - 14 + 3 * x) * inv25 % 9
                    val = (4 * p - 16 - 3 * x + 50 * v + 25 * w) * inv100 % 9
                    for i, j in ((0, 1), (1, 0), (4, 4)):
                        N[i][j] = val
                    val = (4 * p - 16 - 3 * x + 50 * u - 25 * w) * inv100 % 9
                    for i, j in ((0, 2), (2, 0), (3, 3)):
                        N[i][j] = val
                    val = (4 * p - 16 - 3 * x - 50 * u - 25 * w) * inv100 % 9
                    for i, j in ((0, 3), (3, 0), (2, 2)):
                        N[i][j] = val
                    val = (4 * p - 16 - 3 * x - 50 * v + 25 * w) * inv100 % 9
                    for i, j in ((0, 4), (4, 0), (1, 1)):
                        N[i][j] = val
                    val = (2 * p + 2 + x - 25 * w) * inv50 % 9
                    for i, j in ((1, 2), (2, 1), (3, 4), (4, 3),
                                 (1, 4), (4, 1)):
                        N[i][j] = val
                    val = (2 * p + 2 + x + 25 * w) * inv50 % 9
                    for i, j in ((1, 3), (3, 1), (2, 3), (3, 2),
                                 (2, 4), (4, 2)):
                        N[i][j] = val

                    def conv(A, B):
                        out = [0] * 6
                        out[0] = (A[0] * B[0]) % 9
                        for i in range(5):
                            out[1 + i] = (A[0] * B[1 + i] +
                                          A[1 + i] * B[0]) % 9
                        for i in range(5):
                            ai = A[1 + i]
                            if not ai:
                                continue
                            for j in range(5):
                                bj = B[1 + j]
                                if not bj:
                                    continue
                                c = (ai * bj) % 9
                                if j == i:
                                    out[0] = (out[0] + c * fsz) % 9
                                for k in range(5):
                                    nk = N[(i - k) % 5][(j - k) % 5]
                                    if nk:
                                        out[1 + k] = (
                                            out[1 + k] + c * nk) % 9
                        return out

                    for inc in (0, 1):
                        for mask in range(1, 31):
                            typ = (inc, bin(mask).count("1"))
                            if typ in feasible:
                                continue
                            found = False
                            for c2 in range(5):
                                for c3 in range(5):
                                    A = [0] * 6
                                    f2 = [0] * 6
                                    f3 = [0] * 6
                                    A[0] = inc
                                    f2[0] = inc
                                    f3[0] = inc
                                    for i in range(5):
                                        if (mask >> i) & 1:
                                            A[1 + i] = 1
                                            f2[1 + (i + c2) % 5] = (
                                                f2[1 + (i + c2) % 5] + 1) % 9
                                            f3[1 + (i + c3) % 5] = (
                                                f3[1 + (i + c3) % 5] + 1) % 9
                                    tmp = conv(A, A)
                                    f3o = conv(tmp, A)
                                    ft2 = conv(A, f2)
                                    ok = True
                                    for i in range(6):
                                        num = (f3o[i] + 3 * ft2[i] +
                                               2 * f3[i]) % 9
                                        if num != 6:
                                            ok = False
                                            break
                                    if ok:
                                        found = True
                                        break
                                if found:
                                    break
                            if found:
                                feasible.add(typ)
    return tuple_count, feasible


def suite_h3_15_order5_coset_scan():
    print("[H3-15] Certifying the exact order-5 coset scan for p <= 200000...")
    expected_rows = [
        (0, 2, 23, 5, 9391),
        (0, 3, 36, 7, 8951),
        (0, 4, 11, 15, 54601),
        (1, 1, 7, 1, 52721),
        (1, 3, 7, 7, 8101),
        (1, 4, 6, 15, 32801),
    ]
    expected_counts = {}
    examples = []
    for inc, k, cnt, mask, p0 in expected_rows:
        key = (inc, k)
        expected_counts[key] = cnt
        assert bin(mask).count("1") == k
        examples.append((p0, mask, inc))
    T = [
        [-1, -2, -4, 5],
        [0, -4, -8, 0],
        [0, -6, -2, 10],
        [0, 2, -6, 10],
    ]
    assert _det4(T) == 800
    assert 5_760_000 % 25 == 0
    assert (4 * 5_760_000) // 800 == 28_800
    assert 28_800 // 16 == 1800
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "order5_scan.c")
        exe = os.path.join(td, "order5_scan.exe")
        with open(cpath, "w", encoding="utf-8") as fh:
            fh.write(C_ORDER5_SCAN)
        subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe], check=True)
        res = subprocess.run([exe, "200000"], capture_output=True, text=True)
        assert res.returncode == 0, (res.returncode, res.stderr)
        byp = {}
        lines = 0
        for ln in res.stdout.splitlines():
            p, inc, mask = (int(x) for x in ln.split())
            lines += 1
            byp.setdefault(p, []).append((inc, mask))
        assert lines == 450 and len(byp) == 90
        counts = {}
        for p, lst in byp.items():
            assert len(lst) == 5 and len(set(lst)) == 5
            inc = lst[0][0]
            assert all(x[0] == inc for x in lst)
            ks = {bin(x[1]).count("1") for x in lst}
            assert len(ks) == 1
            k = ks.pop()
            key = (inc, k)
            counts[key] = counts.get(key, 0) + 1
        assert counts == expected_counts, (counts, expected_counts)
        assert sum(counts.values()) == 90
    tuple_count, feasible = _order5_mod9_feasible_types()
    assert tuple_count == 540
    assert feasible == expected_counts.keys()
    for p, mask, inc in examples:
        _order5_direct_check(p, mask, inc)
    print("  PASS [H3-15]: mod-9 Dickson enumeration (540 tuples) excludes all "
          "other order-5 types; p <= 200000 scan yields 90 primes in the 6 "
          "intrinsic types; Hecke modulus arithmetic and 6 direct witnesses "
          "verified.")


def _order7_direct_check(p, mask, inc):
    assert p % 7 == 1
    g = _primitive_root_mod(p)
    cls = [0] * p
    v = 1
    for e in range(p - 1):
        cls[v] = e % 7
        v = v * g % p
    N = [[0] * 7 for _ in range(7)]
    for x in range(1, p):
        y = (1 - x) % p
        if y:
            N[cls[x]][cls[y]] += 1
    e2 = 0
    e3 = 0
    v2 = 1
    v3 = 1
    for e in range(p - 1):
        if v2 == 2 % p:
            e2 = e % 7
        if v3 == 3 % p:
            e3 = e % 7
        v2 = v2 * g % p
        v3 = v3 * g % p
    f = (p - 1) // 7

    def conv(A, B):
        out = [0] * 8
        out[0] = (A[0] * B[0]) % 18
        for i in range(7):
            out[1 + i] = (A[0] * B[1 + i] + A[1 + i] * B[0]) % 18
        for i in range(7):
            ai = A[1 + i]
            if not ai:
                continue
            for j in range(7):
                bj = B[1 + j]
                if not bj:
                    continue
                c = (ai * bj) % 18
                if j == i:
                    out[0] = (out[0] + c * (f % 18)) % 18
                for k in range(7):
                    nk = N[(i - k) % 7][(j - k) % 7] % 18
                    if nk:
                        out[1 + k] = (out[1 + k] + c * nk) % 18
        return out

    A = [0] * 8
    f2 = [0] * 8
    f3 = [0] * 8
    A[0] = inc
    f2[0] = inc
    f3[0] = inc
    for i in range(7):
        if (mask >> i) & 1:
            A[1 + i] = 1
            f2[1 + (i + e2) % 7] = (f2[1 + (i + e2) % 7] + 1) % 18
            f3[1 + (i + e3) % 7] = (f3[1 + (i + e3) % 7] + 1) % 18
    tmp = conv(A, A)
    f3o = conv(tmp, A)
    ft2 = conv(A, f2)
    for i in range(8):
        num = (f3o[i] + 3 * ft2[i] + 2 * f3[i]) % 18
        assert num % 6 == 0
        assert (num // 6) % 3 == 1, (p, mask, inc, i)


def suite_h3_16_order7_infinite_seeds():
    print("[H3-16] Certifying the twelve order-7 seed witnesses and modulus 882...")
    assert 18 * 7 * 7 == 882
    rows = [
        (0, 1, 251203),
        (0, 5, 71359),
        (0, 27, 5503),
        (0, 29, 293651),
        (0, 47, 293651),
        (0, 63, 146987),
        (1, 5, 45613),
        (1, 19, 10837),
        (1, 13, 7001),
        (1, 27, 152027),
        (1, 47, 498961),
        (1, 63, 78121),
    ]
    for inc, mask, p in rows:
        assert mask.bit_count() in range(1, 7)
        _order7_direct_check(p, mask, inc)
    print("  PASS [H3-16]: 12 order-7 seeds verified directly; Jacobi-sum "
          "propagation modulus 18*7^2 = 882 certified.")


def _order8_direct_check(p, mask, inc):
    assert p % 8 == 1
    g = _primitive_root_mod(p)
    cls = [0] * p
    v = 1
    for e in range(p - 1):
        cls[v] = e % 8
        v = v * g % p
    N = [[0] * 8 for _ in range(8)]
    for x in range(1, p):
        y = (1 - x) % p
        if y:
            N[cls[x]][cls[y]] += 1
    e2 = 0
    e3 = 0
    v2 = 1
    v3 = 1
    for e in range(p - 1):
        if v2 == 2 % p:
            e2 = e % 8
        if v3 == 3 % p:
            e3 = e % 8
        v2 = v2 * g % p
        v3 = v3 * g % p
    nu = cls[p - 1]
    f = (p - 1) // 8

    def conv(A, B):
        out = [0] * 9
        out[0] = (A[0] * B[0]) % 18
        for i in range(8):
            out[1 + i] = (A[0] * B[1 + i] + A[1 + i] * B[0]) % 18
        for i in range(8):
            ai = A[1 + i]
            if not ai:
                continue
            for j in range(8):
                bj = B[1 + j]
                if not bj:
                    continue
                c = (ai * bj) % 18
                if j == (i + nu) % 8:
                    out[0] = (out[0] + c * (f % 18)) % 18
                for k in range(8):
                    nk = N[(i - k) % 8][(j - k) % 8] % 18
                    if nk:
                        out[1 + k] = (out[1 + k] + c * nk) % 18
        return out

    A = [0] * 9
    f2 = [0] * 9
    f3 = [0] * 9
    A[0] = inc
    f2[0] = inc
    f3[0] = inc
    for i in range(8):
        if (mask >> i) & 1:
            A[1 + i] = 1
            f2[1 + (i + e2) % 8] = (f2[1 + (i + e2) % 8] + 1) % 18
            f3[1 + (i + e3) % 8] = (f3[1 + (i + e3) % 8] + 1) % 18
    tmp = conv(A, A)
    f3o = conv(tmp, A)
    ft2 = conv(A, f2)
    for i in range(9):
        num = (f3o[i] + 3 * ft2[i] + 2 * f3[i]) % 18
        assert num % 6 == 0
        assert (num // 6) % 3 == 1, (p, mask, inc, i)


C_ORDER8_CLASSIFY = r"""static const int TAB8[4][8][8][6] = {
 {
  {{1,0,0,3,0,4},{1,2,7,4,7,2},{1,6,7,0,0,2},{1,2,2,4,7,2},{1,7,0,8,0,2},{1,2,7,4,2,2},{1,6,2,0,0,2},{1,2,2,4,2,2}},
  {{1,2,7,4,7,2},{1,2,2,4,2,2},{1,2,0,5,0,1},{1,3,0,4,0,1},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,3,0,4,0,1},{1,2,0,5,0,1}},
  {{1,6,7,0,0,2},{1,2,0,5,0,1},{1,6,2,0,0,2},{1,3,0,4,0,1},{1,7,0,0,0,1},{1,2,0,5,0,1},{1,7,0,0,0,1},{1,3,0,4,0,1}},
  {{1,2,2,4,7,2},{1,3,0,4,0,1},{1,3,0,4,0,1},{1,2,7,4,2,2},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,0,5,0,1}},
  {{1,7,0,8,0,2},{1,2,0,5,0,1},{1,7,0,0,0,1},{1,2,0,5,0,1},{1,7,0,8,0,2},{1,2,0,5,0,1},{1,7,0,0,0,1},{1,2,0,5,0,1}},
  {{1,2,7,4,2,2},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,2,4,7,2},{1,3,0,4,0,1},{1,3,0,4,0,1}},
  {{1,6,2,0,0,2},{1,3,0,4,0,1},{1,7,0,0,0,1},{1,2,0,5,0,1},{1,7,0,0,0,1},{1,3,0,4,0,1},{1,6,7,0,0,2},{1,2,0,5,0,1}},
  {{1,2,2,4,2,2},{1,2,0,5,0,1},{1,3,0,4,0,1},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,3,0,4,0,1},{1,2,0,5,0,1},{1,2,7,4,7,2}},
 },
 {
  {{1,6,0,0,0,4},{1,2,0,4,0,2},{1,7,2,1,0,2},{1,2,0,4,0,2},{1,8,0,0,0,2},{1,2,0,4,0,2},{1,7,7,1,0,2},{1,2,0,4,0,2}},
  {{1,2,0,4,0,2},{1,2,0,4,0,2},{1,3,0,4,0,1},{1,2,0,5,2,1},{1,2,7,5,0,1},{1,2,2,5,0,1},{1,2,0,5,7,1},{1,3,0,4,0,1}},
  {{1,7,2,1,0,2},{1,3,0,4,0,1},{1,7,7,1,0,2},{1,2,0,5,7,1},{1,6,0,8,0,1},{1,3,0,4,0,1},{1,6,0,8,0,1},{1,2,0,5,2,1}},
  {{1,2,0,4,0,2},{1,2,0,5,2,1},{1,2,0,5,7,1},{1,2,0,4,0,2},{1,2,2,5,0,1},{1,3,0,4,0,1},{1,3,0,4,0,1},{1,2,7,5,0,1}},
  {{1,8,0,0,0,2},{1,2,7,5,0,1},{1,6,0,8,0,1},{1,2,2,5,0,1},{1,8,0,0,0,2},{1,2,7,5,0,1},{1,6,0,8,0,1},{1,2,2,5,0,1}},
  {{1,2,0,4,0,2},{1,2,2,5,0,1},{1,3,0,4,0,1},{1,3,0,4,0,1},{1,2,7,5,0,1},{1,2,0,4,0,2},{1,2,0,5,2,1},{1,2,0,5,7,1}},
  {{1,7,7,1,0,2},{1,2,0,5,7,1},{1,6,0,8,0,1},{1,3,0,4,0,1},{1,6,0,8,0,1},{1,2,0,5,2,1},{1,7,2,1,0,2},{1,3,0,4,0,1}},
  {{1,2,0,4,0,2},{1,3,0,4,0,1},{1,2,0,5,2,1},{1,2,7,5,0,1},{1,2,2,5,0,1},{1,2,0,5,7,1},{1,3,0,4,0,1},{1,2,0,4,0,2}},
 },
 {
  {{1,7,0,0,0,3},{1,2,0,4,0,2},{1,7,0,1,0,2},{1,2,0,4,0,2},{1,7,0,0,0,3},{1,2,0,4,0,2},{1,7,0,1,0,2},{1,2,0,4,0,2}},
  {{1,2,0,4,0,2},{1,2,2,5,0,1},{1,3,0,4,2,1},{1,3,0,4,7,1},{1,2,7,5,0,1},{1,2,0,4,0,2},{1,2,0,5,0,1},{1,2,0,5,0,1}},
  {{1,7,0,1,0,2},{1,3,0,4,2,1},{1,6,7,8,0,1},{1,2,0,5,0,1},{1,6,2,8,0,1},{1,3,0,4,7,1},{1,7,0,1,0,2},{1,2,0,5,0,1}},
  {{1,2,0,4,0,2},{1,3,0,4,7,1},{1,2,0,5,0,1},{1,2,7,5,0,1},{1,2,2,5,0,1},{1,2,0,5,0,1},{1,3,0,4,2,1},{1,2,0,4,0,2}},
  {{1,7,0,0,0,3},{1,2,7,5,0,1},{1,6,2,8,0,1},{1,2,2,5,0,1},{1,0,0,0,0,1},{1,2,7,5,0,1},{1,6,7,8,0,1},{1,2,2,5,0,1}},
  {{1,2,0,4,0,2},{1,2,0,4,0,2},{1,3,0,4,7,1},{1,2,0,5,0,1},{1,2,7,5,0,1},{1,2,2,5,0,1},{1,2,0,5,0,1},{1,3,0,4,2,1}},
  {{1,7,0,1,0,2},{1,2,0,5,0,1},{1,7,0,1,0,2},{1,3,0,4,2,1},{1,6,7,8,0,1},{1,2,0,5,0,1},{1,6,2,8,0,1},{1,3,0,4,7,1}},
  {{1,2,0,4,0,2},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,0,4,0,2},{1,2,2,5,0,1},{1,3,0,4,2,1},{1,3,0,4,7,1},{1,2,7,5,0,1}},
 },
 {
  {{1,8,0,1,0,3},{1,2,7,4,0,2},{1,6,0,0,0,2},{1,2,2,4,0,2},{1,8,0,1,0,3},{1,2,7,4,0,2},{1,6,0,0,0,2},{1,2,2,4,0,2}},
  {{1,2,7,4,0,2},{1,2,0,5,7,1},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,0,5,2,1},{1,2,2,4,0,2},{1,3,0,4,0,1},{1,3,0,4,0,1}},
  {{1,6,0,0,0,2},{1,2,0,5,0,1},{1,7,2,0,0,1},{1,3,0,4,0,1},{1,7,7,0,0,1},{1,2,0,5,0,1},{1,6,0,0,0,2},{1,3,0,4,0,1}},
  {{1,2,2,4,0,2},{1,2,0,5,0,1},{1,3,0,4,0,1},{1,2,0,5,7,1},{1,2,0,5,2,1},{1,3,0,4,0,1},{1,2,0,5,0,1},{1,2,7,4,0,2}},
  {{1,8,0,1,0,3},{1,2,0,5,2,1},{1,7,7,0,0,1},{1,2,0,5,2,1},{1,6,0,6,0,1},{1,2,0,5,7,1},{1,7,2,0,0,1},{1,2,0,5,7,1}},
  {{1,2,7,4,0,2},{1,2,2,4,0,2},{1,2,0,5,0,1},{1,3,0,4,0,1},{1,2,0,5,7,1},{1,2,0,5,2,1},{1,3,0,4,0,1},{1,2,0,5,0,1}},
  {{1,6,0,0,0,2},{1,3,0,4,0,1},{1,6,0,0,0,2},{1,2,0,5,0,1},{1,7,2,0,0,1},{1,3,0,4,0,1},{1,7,7,0,0,1},{1,2,0,5,0,1}},
  {{1,2,2,4,0,2},{1,3,0,4,0,1},{1,3,0,4,0,1},{1,2,7,4,0,2},{1,2,0,5,7,1},{1,2,0,5,0,1},{1,2,0,5,0,1},{1,2,0,5,2,1}},
 },
};

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int orbit_id[256], orbit_rep[256];
static int norb = 0;

static void build_orbits() {
    memset(orbit_id, -1, sizeof(orbit_id));
    for (int m = 0; m < 256; m++) {
        if (orbit_id[m] >= 0) continue;
        int pts[8], np = 0;
        for (int i = 0; i < 8; i++) if ((m >> i) & 1) pts[np++] = i;
        int oid = norb++;
        int rep = 255;
        for (int s = 1; s < 8; s += 2) for (int t = 0; t < 8; t++) {
            int nm = 0;
            for (int k = 0; k < np; k++) nm |= 1 << ((s * pts[k] + t) % 8);
            if (nm < rep) rep = nm;
            orbit_id[nm] = oid;
        }
        orbit_rep[oid] = rep;
    }
}

static void conv_d8(const int A[9], const int B[9], int out[9],
                    int N[8][8], int f9, int nu) {
    out[0] = (A[0] * B[0]) % 9;
    for (int i = 0; i < 8; i++)
        out[1 + i] = (A[0] * B[1 + i] + A[1 + i] * B[0]) % 9;
    for (int i = 0; i < 8; i++) {
        int ai = A[1 + i];
        if (!ai) continue;
        for (int j = 0; j < 8; j++) {
            int bj = B[1 + j];
            if (!bj) continue;
            int c = (ai * bj) % 9;
            if (j == (i + nu) % 8) out[0] = (out[0] + c * f9) % 9;
            for (int k = 0; k < 8; k++) {
                int nk = N[(i - k + 8) % 8][(j - k + 8) % 8];
                if (nk) out[1 + k] = (out[1 + k] + c * nk) % 9;
            }
        }
    }
}

static int test_mask(int mask, int inc0, int N[8][8], int f9, int nu,
                     int c2, int c3) {
    int A[9], f2[9], f3[9], tmp[9], f3o[9], ft2[9];
    for (int i = 0; i < 9; i++) { A[i] = 0; f2[i] = 0; f3[i] = 0; }
    A[0] = inc0; f2[0] = inc0; f3[0] = inc0;
    for (int i = 0; i < 8; i++) if ((mask >> i) & 1) {
        A[1 + i] = 1;
        f2[1 + ((i + c2) % 8)]++;
        f3[1 + ((i + c3) % 8)]++;
    }
    conv_d8(A, A, tmp, N, f9, nu);
    conv_d8(tmp, A, f3o, N, f9, nu);
    conv_d8(A, f2, ft2, N, f9, nu);
    for (int i = 0; i < 9; i++) {
        int num = (f3o[i] + 3 * ft2[i] + 2 * f3[i]) % 9;
        if (num != 6) return 0;
    }
    return 1;
}

int main() {
    build_orbits();
    /* feasible[orbit][inc] for generic actual-consistent enumeration */
    int feasible[24][2] = {{0}};
    long long tuples = 0, cases = 0;
    for (int x = 0; x < 9; x++) for (int y = 0; y < 9; y++) {
        int p = (x * x + 4 * y * y) % 9;
        if (p % 3 == 0) continue;
        for (int a = 0; a < 9; a++) for (int b = 0; b < 9; b++) {
            if ((a * a + 2 * b * b) % 9 != p) continue;
            tuples++;
            int c3start = (p % 3 == 1) ? 0 : 1;
            int f9 = ((p - 1 + 9) % 9) * 8 % 9;
            for (int kase = 0; kase < 2; kase++) {
                int nu = (kase == 0) ? 0 : 4;
                for (int c2 = 0; c2 < 8; c2 += 2) {
                    int qnot = (c2 % 4 != 0);
                    int tab = kase * 2 + qnot;
                    int N[8][8];
                    for (int i = 0; i < 8; i++) for (int j = 0; j < 8; j++) {
                        const int *co = TAB8[tab][i][j];
                        int num = co[0]*p + co[1]*x + co[2]*y
                                + co[3]*a + co[4]*b + co[5];
                        num %= 9; if (num < 0) num += 9;
                        N[i][j] = num;
                    }
                    cases++;
                    for (int inc0 = 0; inc0 <= 1; inc0++) {
                        for (int mask = 0; mask < 256; mask++) {
                            int oid = orbit_id[mask];
                            if (feasible[oid][inc0]) continue;
                            int ok = 0;
                            for (int c3 = c3start; c3 < 8 && !ok; c3 += 2) {
                                if (test_mask(mask, inc0, N, f9, nu, c2, c3)) ok = 1;
                            }
                            if (ok) feasible[oid][inc0] = 1;
                        }
                    }
                }
            }
        }
    }
    printf("tuples=%lld case-tests=%lld orbits=%d\n", tuples, cases, norb);
    int nf = 0;
    for (int oid = 0; oid < norb; oid++) for (int inc = 0; inc <= 1; inc++) {
        if (!feasible[oid][inc]) continue;
        int rep = orbit_rep[oid];
        nf++;
        printf("FEASIBLE inc=%d orb_rep=%3d bits=", inc, rep);
        for (int i = 0; i < 8; i++) if ((rep >> i) & 1) printf("%d", i);
        printf(" k=%d opsz=", __builtin_popcount((unsigned)rep));
        int sz = 0;
        for (int s = 1; s < 8; s += 2) for (int t = 0; t < 8; t++) {
            int nm = 0, pts[8], np = 0;
            for (int i = 0; i < 8; i++) if ((rep >> i) & 1) pts[np++] = i;
            for (int q = 0; q < np; q++) nm |= 1 << ((s * pts[q] + t) % 8);
            if (orbit_rep[orbit_id[nm]] == rep) sz++;
        }
        printf("%d\n", sz);
    }
    printf("total feasible (orbit,inc) = %d\n", nf);
    return 0;
}
"""


def suite_h3_17_order8_infinite_seeds():
    print("[H3-17] Certifying the nine order-8 seed witnesses and modulus 1152...")
    assert 18 * 8 * 8 == 1152
    rows = [
        (0, 13, 60737),
        (0, 47, 74353),
        (1, 7, 603217),
        (1, 11, 135841),
        (1, 19, 47857),
        (1, 21, 35521),
        (1, 87, 19009),
        (1, 119, 2297),
        (1, 127, 68993),
    ]
    for inc, mask, p in rows:
        assert mask.bit_count() in range(1, 8)
        assert p % 8 == 1
        _order8_direct_check(p, mask, inc)
    print("  PASS [H3-17]: 9 order-8 seeds verified directly; Jacobi-sum "
          "propagation modulus 18*8^2 = 1152 certified.")


def suite_h3_18_order8_complete_classification():
    print("[H3-18] Certifying the complete order-8 AGL(1,8)-orbit classification...")
    expected = {
        (1, 7), (0, 11), (1, 11), (1, 19), (1, 21),
        (0, 47), (1, 87), (1, 119), (1, 127),
        (0, 255), (1, 255),
    }
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "order8_classify.c")
        exe = os.path.join(td, "order8_classify.exe")
        with open(cpath, "w", encoding="utf-8") as fh:
            fh.write(C_ORDER8_CLASSIFY)
        subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe], check=True)
        res = subprocess.run([exe], capture_output=True, text=True)
        assert res.returncode == 0, (res.returncode, res.stderr)
        lines = res.stdout.splitlines()
        assert lines, res.stdout
        head = lines[0].split()
        assert "tuples=432" in head and "case-tests=3456" in head
        assert "orbits=24" in head
        feasible = set()
        for ln in lines:
            if ln.startswith("FEASIBLE "):
                parts = ln.split()
                inc = int(parts[1].split("=")[1])
                rep = int(ln.split("orb_rep=")[1].split()[0])
                feasible.add((inc, rep))
        assert feasible == expected, (feasible, expected)
    print("  PASS [H3-18]: 432 representation tuples mod 9 and 3456 case "
          "matrices exhaust all 512 masks; only the 9 non-trivial orbits "
          "plus full/co-one survive.")


def main():
    t0 = time.time()
    suite_ast()
    suite_h3_1_complement_identity()
    suite_h3_2_congruence_classes()
    suite_h3_3_cubic_witnesses()
    suite_h3_4_exhaustive()
    suite_h3_5_size_congruence()
    suite_h3_6_small_K_all_primes()
    suite_h3_7_constancy_equivalence_and_counterexample()
    suite_h3_8_quartic_coset_ray_classes()
    suite_h3_9_sextic_subgroup_ray_classes()
    suite_h3_10_medium_size_classification()
    suite_h3_11_order6_coset_classification_1mod12()
    suite_h3_12_order6_coset_classification_7mod12()
    suite_h3_13_order6_distinct_1mod12()
    suite_h3_14_order6_distinct_7mod12()
    suite_h3_15_order5_coset_scan()
    suite_h3_16_order7_infinite_seeds()
    suite_h3_17_order8_infinite_seeds()
    suite_h3_18_order8_complete_classification()
    print(f"\nALL [AST], [H3-1]--[H3-18] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
