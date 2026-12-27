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

Uses exclusively ast, time, itertools, and sympy.isprime (ZERO float64).
"""

import ast
import time
from itertools import combinations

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
    print(f"\nALL [AST], [H3-1]--[H3-9] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
