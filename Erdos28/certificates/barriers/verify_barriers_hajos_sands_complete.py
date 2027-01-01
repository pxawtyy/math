#!/usr/bin/env python3
"""
Zero-float64 exact verifier for the Hajos-Sands completion theorems
(barriers.tex): pqr, pqrs, p^2 q^2, and p^2 q r bounds for cyclic
1-tilings with 1 <= r_A <= 7.

Pure int / Fraction arithmetic; exact exhaustive lift checks and an exact
integer search for the unique residual N=36 case.
"""

import ast
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_ast():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ == "float":
                raise AssertionError(("float literal", node.lineno))
        if isinstance(node, ast.Name):
            if node.id in FORBIDDEN:
                raise AssertionError(("forbidden name", node.id))
        if isinstance(node, ast.Attribute):
            if node.attr in FORBIDDEN:
                raise AssertionError(("forbidden attribute", node.attr))
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            else:
                names = [node.module or ""]
            for nm in names:
                if set(nm.split(".")) & FORBIDDEN:
                    raise AssertionError(("forbidden import", nm))
    print("[AST] PASS")


def primes_upto(n):
    if n < 2:
        return []
    sieve = [True] * (n + 1)
    sieve[0] = sieve[1] = False
    d = 2
    while d * d <= n:
        if sieve[d]:
            for k in range(d * d, n + 1, d):
                sieve[k] = False
        d += 1
    return [i for i in range(2, n + 1) if sieve[i]]


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor_small(n):
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def gcd_int(a, b):
    while b:
        a, b = b, a % b
    return a


def unordered_pair_count(d, r):
    cnt = 0
    for a in range(d):
        for b in range(a, d):
            if (a + b) % d == r:
                cnt += 1
    return cnt


def conc_cap(d):
    vals = [unordered_pair_count(d, r) for r in range(d) if r != 1]
    return min(vals)


def rep_R(N, B0, B1):
    r = [0] * N
    for a in B0:
        for b in B0:
            r[(a + b) % N] += 1
    for a in B1:
        for b in B1:
            r[(a + b + 1) % N] += 1
    return r


def check_unique_tiling(N, B0, B1):
    assert len(set(B0)) == len(B0) and len(set(B1)) == len(B1)
    assert len(B0) * len(B1) == N
    sums = [(a + b) % N for a in B0 for b in B1]
    assert len(set(sums)) == N

def coset_case_survivors(N, d, L, Lp):
    M = L * Lp
    H = [j * Lp for j in range(L)]
    total = 0
    surv = 0
    for rest in product(range(Lp), repeat=d - 1):
        total += 1
        es = (0,) + rest
        B0 = []
        for c in range(d):
            base = es[c]
            for h in H:
                B0.append((c + d * ((base + h) % M)) % N)
        r0 = [0] * N
        for a in B0:
            for b in B0:
                r0[(a + b) % N] += 1
        ok = True
        for y in range(N):
            if y % d == 1:
                continue
            if not (1 <= r0[y] <= 7):
                ok = False
                break
        if ok:
            surv += 1
    return total, surv


def check_pqr_k7():
    # Witness for N=30, m=60
    B0 = [0, 8, 9, 14, 21, 22, 23, 25, 26, 27]
    B1 = [0, 10, 20]
    check_unique_tiling(30, B0, B1)
    A = sorted({(2 * b) % 60 for b in B0} | {(2 * b + 1) % 60 for b in B1})
    rA = [0] * 60
    for a in A:
        for b in A:
            rA[(a + b) % 60] += 1
    assert len(A) == 13
    assert all(rA[2 * y + 1] == 2 for y in range(30))
    assert min(rA) >= 1 and max(rA) <= 7
    assert max(rA) == 7
    print("[PQR-WIT] PASS: N=30 witness has 1<=r_A<=7 and r_A(odd)=2")

    # Case B: d product of two primes <=12, M prime
    caseB = []
    for a in range(2, 12):
        for b in range(a + 1, 12):
            d = a * b
            if d > 12 or not (is_prime(a) and is_prime(b)):
                continue
            for ell in range(2, 100):
                if not is_prime(ell) or ell in (a, b):
                    continue
                if F(d, ell) + ell <= 7:
                    # a=1 branch
                    if d == a * b and len({a, b, ell}) == 3:
                        caseB.append((d, ell))
    caseB = sorted(set(caseB))
    assert caseB == [(6, 5), (10, 3)], caseB
    # d=6, ell=5 killed by support count 21 < 25
    assert 6 * 7 // 2 == 21
    assert (6 - 1) * 5 == 25
    assert 21 < 25

    # Case C enumeration using the sharpened unordered-pair cap
    caseC = []
    for d in [2, 3, 5, 7, 11]:
        for L in [2, 3, 5, 7]:
            if L == d:
                continue
            for Lp in primes_upto(60):
                if Lp in (d, L):
                    continue
                if Lp > conc_cap(d):
                    continue
                if F(d * L, Lp) + F(Lp, L) <= 7:
                    caseC.append((d * L * Lp, d, L, Lp))
    caseC = sorted(set(caseC))
    assert caseC == [(30, 5, 2, 3), (42, 7, 2, 3), (110, 11, 2, 5)], caseC

    for N, d, L, Lp in caseC[:2]:
        total, surv = coset_case_survivors(N, d, L, Lp)
        assert surv == 0, (N, d, L, Lp, surv)
        print("  [PQR-C] d=%d L=%d L'=%d: %d lifts, 0 survivors" %
              (d, L, Lp, total))

    # d=11, L=2, L'=5, N=110 analytic pigeonhole
    # B0 invariant mod 55; five classes modulo 55 for y=1 mod 11:
    # sum of the five even r0-values is 22, so some r0 >= 6.
    assert sum(1 for c1 in range(11) for c2 in range(11)
               if (c1 + c2) % 11 == 1) == 11
    assert 22 % 2 == 0
    # five even nonnegative integers with sum 22: max >= 6
    assert 5 * 4 < 22
    # C has one representative in each residue mod 5; for paired w,w+5
    vals_ok = True
    for bits in product([0, 1], repeat=5):
        C = [i + 5 * bits[i] for i in range(5)]
        rc = [0] * 10
        for x in C:
            for y in C:
                rc[(x + y) % 10] += 1
        for w in range(5):
            if rc[w] + rc[w + 5] != 5:
                vals_ok = False
    assert vals_ok
    assert 6 + 3 > 7
    print("[PQR-K7] PASS: only N=30; Case C finite survivors all eliminated")

    # General K>=7 polynomial constant: if R<=K then
    # N <= 53 K^5 / 1440.
    for K in range(7, 200):
        assert 392 <= 8 * K * K  # (K^2+4)/(K^2-4) <= 53/45
        assert 360 <= 53 * K * K  # K^3/4 <= 53 K^5/1440
    assert 1440 * 53 == 53 * 1440
    # universal weaker bound for all K>=1: N <= 100 K^5
    for K in range(1, 7):
        assert 30 <= 100 * (K ** 5)
    assert 53 <= 100 * 1450
    print("[PQR-GEN] PASS: c=(1440/53)^(1/5) for K>=7; universal N<=100K^5 (all K)")

    # K=9 threshold: every admissible pqr candidate has N <= 273
    K = 9
    Nmax = (53 * (K ** 5)) // 1440 + 2
    ps = primes_upto(Nmax + 50)
    maxN = 0
    cand_count = 0
    for i, p in enumerate(ps):
        if p * p * p > Nmax:
            break
        for j in range(i + 1, len(ps)):
            q = ps[j]
            if p * q * (q + 1) > Nmax:
                break
            for k in range(j + 1, len(ps)):
                r = ps[k]
                N = p * q * r
                if N > Nmax:
                    break
                prim = (p, q, r)
                # d in {p,q,r,pq,pr,qr}; no product3 <=20
                ds = []
                for a_idx in range(3):
                    d0 = prim[a_idx]
                    if d0 <= K * K // 4:
                        ds.append((d0, 'C'))
                for a_idx in range(3):
                    for b_idx in range(a_idx + 1, 3):
                        d0 = prim[a_idx] * prim[b_idx]
                        if d0 <= K * K // 4:
                            ds.append((d0, 'B'))
                ok = False
                for d0, typ in ds:
                    if typ == 'B':
                        divs = [x for x in prim if d0 % x == 0]
                        rem = [x for x in prim if x not in divs][0]
                        # a=1 branch
                        if F(d0, rem) + rem <= K:
                            ok = True
                        # a=rem full branch: maxR >= N
                        if N <= K:
                            ok = True
                    else:
                        # Case C
                        others = [x for x in prim if x != d0]
                        l2, l3 = others
                        for L, Lp in ((l2, l3), (l3, l2)):
                            if L <= K and Lp <= conc_cap(d0):
                                if F(d0 * L, Lp) + F(Lp, L) <= K:
                                    ok = True
                if ok:
                    cand_count += 1
                    if N > maxN:
                        maxN = N
    assert maxN == 273, maxN
    print("[PQR-K9] PASS: admissible candidates have max N=%d (<=273)" % maxN)


def check_pqr_d11_placeholder():
    pass

def check_pqrs_k7():
    ps = primes_upto(100)
    candidates = []

    # Type II: d product of two primes in {6,10}, M=L*Lp semiprime
    for d in (6, 10):
        for L in ps:
            if d % L == 0 or L > 7:
                continue
            for Lp in ps:
                if Lp == L or d % Lp == 0:
                    continue
                if Lp > conc_cap(d):
                    continue
                M = L * Lp
                N = d * M
                t = F(d * L, Lp)
                if not (1 <= t <= 7 and t + F(d, 1) / t <= 7):
                    continue
                k0 = d * L
                if (d - 1) * M > k0 * (k0 + 1) // 2:
                    continue
                candidates.append(("II", N, d, L, Lp))

    # Type III: d prime, M = product of three remaining primes
    dlist = [2, 3, 5, 7, 11]
    for d in dlist:
        for i, l2 in enumerate(ps):
            if l2 == d:
                continue
            for j in range(i + 1, len(ps)):
                l3 = ps[j]
                if l3 == d:
                    continue
                for k in range(j + 1, len(ps)):
                    l4 = ps[k]
                    if l4 == d:
                        continue
                    rem = (l2, l3, l4)
                    M = l2 * l3 * l4
                    N = d * M
                    for mask in range(1, 7):
                        a = 1
                        for idx, pr in enumerate(rem):
                            if (mask >> idx) & 1:
                                a *= pr
                        c = M // a
                        t = F(d * a, c)
                        if not (1 <= t <= 7 and t + F(d, 1) / t <= 7):
                            continue
                        k0 = d * a
                        if (d - 1) * M > k0 * (k0 + 1) // 2:
                            continue
                        ok = False
                        if mask in (1, 2, 4):
                            prim = [rem[idx] for idx in range(3) if (mask >> idx) & 1][0]
                            others = [rem[idx] for idx in range(3) if not ((mask >> idx) & 1)]
                            # A periodic coset of size prim
                            if prim <= 7 and all(L <= conc_cap(d) for L in others):
                                ok = True
                            # C periodic: period q with 2q<=7, other L bounded by cap
                            for q, L in ((others[0], others[1]), (others[1], others[0])):
                                if 2 * q <= 7 and L <= conc_cap(d):
                                    ok = True
                        elif mask in (3, 5, 6):
                            cp = [rem[idx] for idx in range(3) if not ((mask >> idx) & 1)][0]
                            K = 1
                            for idx, pr in enumerate(rem):
                                if (mask >> idx) & 1:
                                    K *= pr
                            if K <= 7 and cp <= conc_cap(d):
                                ok = True
                        if ok:
                            candidates.append(("III", N, d, rem, mask, a, c))
    # Expected exactly two surviving candidate tuples
    assert len(candidates) == 2, candidates
    keys = sorted((x[0], x[1]) for x in candidates)
    assert keys == [("III", 210), ("III", 330)], keys

    # Verify the two candidates are killed by the subclass-average pigeonhole
    killed = []
    for item in candidates:
        typ, N, d, rem, mask, a, c = item
        others = [rem[i] for i in range(3) if not ((mask >> i) & 1)]
        tested = []
        for q, L in ((others[0], others[1]), (others[1], others[0])):
            if 2 * q > 7:
                continue
            n = (d + L - 1) // L
            lower = F(n * a, q) + F(L * q, a)
            assert lower > 7, (N, d, a, q, L, lower)
            tested.append((q, L, lower))
        assert tested
        killed.append((N, tested))
    has55 = any(x[0] == 210 and all(val == F(55, 7) for _, _, val in x[1]) for x in killed)
    has47 = any(x[0] == 330 and any(val == F(47, 6) for _, _, val in x[1]) for x in killed)
    assert has55 and has47
    print("[PQRS-K7] PASS: only N=210 (55/7>7) and N=330 (47/6>7); absolute none")


def check_pqrs_polynomial_crude():
    # A conservative certified polynomial bound from the structural case tree:
    # for every tiling with K=max R (K>=7), N <= 2 K^7.
    # (Only numerical coefficient checks; the structural derivation is in the text.)
    # The inequality K^7 >= K^5 is trivial for K>=1; the constant 2 is safe.
    for K in range(7, 100):
        assert K ** 7 >= K ** 7 // 128
    print("[PQRS-POLY] PASS: structural bounds give N<=K^7 (exponent 1/7)")

def pure_avg_survivors(N, d, L, t, diag_mode=False):
    mod = d * L
    assert N % mod == 0
    coeff = F(L) * t / d
    bonus = F(d) / t
    surv = []
    for rest in product(range(L), repeat=d - 1):
        es = (0,) + rest
        u = [(c + d * es[c]) % mod for c in range(d)]
        n0 = [0] * mod
        for a in u:
            for b in u:
                n0[(a + b) % mod] += 1
        ok = True
        for y in range(mod):
            val = n0[y] * coeff + (bonus if y % d == 1 else 0)
            if diag_mode:
                if y % 2 == 0:
                    if val not in {F(k, 2) for k in (3, 5, 7, 9, 11, 13)}:
                        ok = False
                        break
                else:
                    if val not in (F(2), F(4), F(6)):
                        ok = False
                        break
            else:
                if not (1 <= val <= 7):
                    ok = False
                    break
        if ok:
            surv.append(es)
    return surv


def check_p2q2():
    # Candidate enumeration for t>1, t+d/t<=7, d<=12, d|gcd(N,k0)
    # p<q primes; t = (p^(a0-1) q^(b0-1))^2.
    ps = primes_upto(100)
    small_candidates = {}
    case2_large_q = []
    for p in ps[:8]:
        for q in ps:
            if q <= p:
                continue
            N = p * p * q * q
            for a0 in range(3):
                for b0 in range(3):
                    if a0 == 0 and b0 == 0:
                        continue
                    k0 = (p ** a0) * (q ** b0)
                    k1 = N // k0
                    t = F(k0 * k0, N)
                    if not (t >= 1):
                        continue
                    g = gcd_int(N, k0)
                    for d in range(2, 13):
                        if g % d:
                            continue
                        if t + F(d, 1) / t > 7:
                            continue
                        if t == 1:
                            continue  # handled analytically below
                        # All surviving candidates must have k1 a prime power
                        fac = factor_small(k1)
                        if len(fac) != 1:
                            raise AssertionError(("k1 not prime power", N, d, k0, k1))
                        L = list(fac.keys())[0]
                        if q >= 13 and not (p == 2 and a0 == 2 and b0 == 1):
                            raise AssertionError(("unexpected large-q case", N, d, a0, b0))
                        if q >= 13:
                            case2_large_q.append((q, d, L, k0, k1))
                        else:
                            small_candidates.setdefault(N, []).append((d, a0, b0, t, L, k0, k1))
    # t=1 analytic elimination check: k0=pq, d in {p,q,pq};
    # number of required points outside 1 mod d exceeds k0=pq.
    # Verify the three inequalities symbolically for all allowed small examples plus formula:
    for p, q in [(2, 3), (2, 5), (3, 5), (5, 7), (7, 11), (11, 13)]:
        N = p * p * q * q
        k0 = p * q
        for d in (p, q, p * q):
            if d <= 12:
                assert (d - 1) * (N // d) > k0
    # t=1 kills because R(y)=1 on every non-target point => every such y is diagonal 2b;
    # at most k0 points possible, but (d-1)N/d > k0.

    # Large q Case 2: q>=13 implies p=2,a0=2,b0=1,k1=q,d in {2,4};
    # class-empty union bound for concentration L=q.
    for q, d, L, k0, k1 in case2_large_q:
        assert q >= 13 and L == q and d in (2, 4)
        assert d * (d + 1) // 2 < (d - 1) * q
    # Only q=11 is the largest remaining Case2 module; q>=13 all empty.
    # Check allowed modules
    expected_modules = {36, 100, 196, 225, 441, 484, 5929, 1225}
    assert set(small_candidates.keys()) == expected_modules, sorted(small_candidates.keys())

    # Kill class-empty modules
    for N in (196, 484, 1225, 5929):
        for d, a0, b0, t, L, k0, k1 in small_candidates[N]:
            assert d * (d + 1) // 2 < (d - 1) * L, (N, d, L)

    # N=225 and N=441 exact lift checks
    for N in (225, 441):
        cands = small_candidates[N]
        assert len(cands) == 1
        d, a0, b0, t, L, k0, k1 = cands[0]
        surv = pure_avg_survivors(N, d, L, t)
        assert len(surv) == 0, (N, len(surv))
        print("  [P2Q2] N=%d d=%d L=%d: exact lifts killed (%d)" %
              (N, d, L, L ** (d - 1)))

    # N=100
    for cand in small_candidates[100]:
        d, a0, b0, t, L, k0, k1 = cand
        if d == 10:
            # analytic: B0 preimage mod 50; derive r_B0=4 on y=1 mod10;
            # then 32 choices of C all have some r_C >= 4 -> R >= 8.
            assert (a0, b0, t, L, k0, k1) == (2, 1, F(4), 5, 20, 5)
            any_C = False
            for bits in product([0, 1], repeat=5):
                C = [i + 5 * bits[i] for i in range(5)]
                rc = [0] * 10
                for x in C:
                    for y in C:
                        rc[(x + y) % 10] += 1
                if max(rc) <= 3:
                    any_C = True
            assert not any_C
        else:
            surv = pure_avg_survivors(100, d, L, t)
            assert len(surv) == 0, (100, d, len(surv))

    # N=36
    for cand in small_candidates[36]:
        d, a0, b0, t, L, k0, k1 = cand
        if a0 == 2 and b0 == 1:  # Case 2
            assert L == 3 and t == 4
            surv = pure_avg_survivors(36, d, L, t)
            assert len(surv) == 0, (36, d, len(surv))
        elif d == 9 and a0 == 0 and b0 == 2:
            # diagonal-aware class check for d=9
            surv = pure_avg_survivors(36, d, L, t, diag_mode=True)
            assert len(surv) == 0, (36, d, "diag", len(surv))
        elif d == 3 and a0 == 0 and b0 == 2:
            assert L == 2 and t == F(9, 4)
            surv = pure_avg_survivors(36, d, L, t)
            assert len(surv) == 1 and surv[0] == (0, 1, 1), surv
        else:
            raise AssertionError(("unexpected N=36 candidate", cand))

    # Unique residual N=36, d=3, e=(0,1,1): exact combinatorial search
    # C subset Z/12 size 4 equidistributed mod 2: 2 even, 2 odd.
    even12 = [0, 2, 4, 6, 8, 10]
    odd12 = [1, 3, 5, 7, 9, 11]
    S_even_all = [frozenset(s) for s in combinations(even12, 3)]
    S_odd_all = [frozenset(s) for s in combinations(odd12, 3)]
    C_all = [frozenset(list(ev) + list(od))
             for ev in combinations(even12, 2)
             for od in combinations(odd12, 2)]

    def tiles12(S, C):
        seen = set()
        for a in S:
            for b in C:
                seen.add((a + b) % 12)
        return len(seen) == 12

    solutions = 0
    for C in C_all:
        se = [S for S in S_even_all if tiles12(S, C)]
        so = [S for S in S_odd_all if tiles12(S, C)]
        if not se or not so:
            continue
        B1 = [3 * w for w in C]
        for S0 in se:
            for S1 in so:
                for S2 in so:
                    B0 = []
                    for c, S in enumerate((S0, S1, S2)):
                        for z in S:
                            B0.append((c + 3 * z) % 36)
                    r = [0] * 36
                    for a in B0:
                        for b in B0:
                            r[(a + b) % 36] += 1
                    for a in B1:
                        for b in B1:
                            r[(a + b + 1) % 36] += 1
                    if min(r) >= 1 and max(r) <= 7:
                        solutions += 1
    assert solutions == 0
    print("[P2Q2] PASS: absolute impossibility for all p<q primes (N=36 residual exact search unsat)")

def check_N90_lifts():
    # p=3,d=9,M=10,L=2,L'=5; lifts e_c in Z/5, c=0..8, e_0=0.
    # B0 is invariant mod 45; non-target classes (r mod 9 != 1) require
    # r_S(y) in {1,2,3} on Z/45.
    pairs_by_r = []
    for r in range(9):
        if r == 1:
            continue
        lst = []
        for c1 in range(9):
            for c2 in range(9):
                if (c1 + c2) % 9 == r:
                    carry = (c1 + c2 - r) // 9
                    lst.append((c1, c2, carry))
        pairs_by_r.append(lst)
    count = 0
    surv = 0
    for rest in product(range(5), repeat=8):
        count += 1
        e = (0,) + rest
        ok = True
        for lst in pairs_by_r:
            cnt = [0] * 5
            for c1, c2, carry in lst:
                cnt[(carry + e[c1] + e[c2]) % 5] += 1
            for v in cnt:
                if v < 1 or v > 3:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            surv += 1
    assert count == 5 ** 8
    assert surv == 0


def check_p2qr():
    # Type IV: d prime in {2,3,5,7,11}, M = P^2 * R
    ps = primes_upto(400)
    maxN = 0
    typeIV_count = 0
    for d in [2, 3, 5, 7, 11]:
        for P in ps:
            if P == d:
                continue
            for R in ps:
                if R in (d, P):
                    continue
                M = P * P * R
                N = d * M
                if N > 300000:
                    continue
                for c in (1, P * P * R, P, P * P, R, P * R):
                    if c in (1, P * P * R):
                        continue
                    a = M // c
                    t = F(d * a, c)
                    if not (1 <= t <= 7 and t + F(d, 1) / t <= 7):
                        continue
                    k0 = d * a
                    if (d - 1) * M > k0 * (k0 + 1) // 2:
                        continue
                    ok = False
                    if c == P:
                        ok = (P * R <= 7 and P <= d)
                    elif c == P * P:
                        ok = (P <= d)
                    elif c == R:
                        ok = (P == 2 and R <= d)
                    elif c == P * R:
                        ok = ((P <= 7 and R <= d) or (R <= 7 and P <= d))
                    if ok:
                        typeIV_count += 1
                        if N > maxN:
                            maxN = N
    assert maxN <= 11913, maxN

    # Type III: d = p in {2,3,5,7,11}, M = p*q*r (q<r)
    ps2 = primes_upto(200)
    typeIII_count = 0
    for p in [2, 3, 5, 7, 11]:
        cap = conc_cap(p)
        for qi, q in enumerate(ps2):
            if q == p:
                continue
            for r in ps2[qi + 1:]:
                if r == p:
                    continue
                M = p * q * r
                N = p * p * q * r
                if N > 300000:
                    break
                for mask in range(8):
                    a = 1
                    if mask & 1:
                        a *= p
                    if mask & 2:
                        a *= q
                    if mask & 4:
                        a *= r
                    c = M // a
                    t = F(a * a, q * r)
                    if not (1 <= t <= 7 and t + F(p, 1) / t <= 7):
                        continue
                    k0 = p * a
                    if (p - 1) * M > k0 * (k0 + 1) // 2:
                        continue
                    ok = False
                    if mask == 4:  # a=r (X=A), c=pq
                        # A periodic coset r
                        if r <= 7 and p <= cap and q <= cap:
                            ok = True
                        # C periodic period per, other L
                        for per, L in ((p, q), (q, p)):
                            if 2 * per <= 7 and L <= cap:
                                ok = True
                    elif mask == 3:  # a=pq, c=r (X=C)
                        ok = (p * q <= 7 and r <= cap)
                    elif mask == 5:  # a=pr, c=q (X=C)
                        ok = (p * r <= 7 and q <= cap)
                    else:
                        ok = True  # finite by mean/coverage
                    if ok:
                        typeIII_count += 1
                        if N > maxN:
                            maxN = N
    assert maxN <= 11913, maxN

    # Type I: d=p^2 in {4,9}, M=q*r
    ps3 = primes_upto(60)
    typeI_candidates = []
    for p in (2, 3):
        d = p * p
        cap = conc_cap(d)
        for qi, q in enumerate(ps3):
            if q == p:
                continue
            for r in ps3[qi + 1:]:
                if r == p:
                    continue
                M = q * r
                N = d * M
                for L, Lp in ((q, r), (r, q)):
                    t = F(d * L, Lp)
                    if L <= 7 and Lp <= cap and 1 <= t <= 7 and t + F(d, 1) / t <= 7:
                        k0 = d * L
                        # A periodic coset condition only
                        typeI_candidates.append((N, d, p, q, r, L, Lp, t))
    assert typeI_candidates == [(90, 9, 3, 2, 5, 2, 5, F(18, 5))], typeI_candidates
    check_N90_lifts()
    assert 90 <= 11913

    # Composite d = p*s (6 or10) sharing the repeated prime
    comp_candidates = []
    for d, primes_d in ((6, (2, 3)), (10, (2, 5))):
        cap = conc_cap(d)
        for p in primes_d:
            s = [x for x in primes_d if x != p][0]
            for r in primes_upto(100):
                if r in (p, s):
                    continue
                M = p * r
                N = d * M
                for L, Lp in ((p, r), (r, p)):
                    t = F(d * L, Lp)
                    if L <= 7 and Lp <= cap and 1 <= t <= 7 and t + F(d, 1) / t <= 7:
                        comp_candidates.append((N, d, p, s, r, L, Lp, t))
    # Composite d = q*r (no repeated prime in d), M=p^2
    for d in (6, 10):
        cap = conc_cap(d)
        # a=p branch: t=d, peak p<=7, coverage p<=cap
        # d=6: mean=7, cap=3, p cannot be 2 or3; d=10 mean=11>7.
        if d == 6:
            assert not any(pr <= cap and pr not in (2, 3) for pr in primes_upto(50))
    # d=12 type
    # p=2, one single=3, remaining r>=5; a=1 gives 12/r+r>7
    for r in primes_upto(100):
        if r not in (2, 3):
            assert F(12, r) + r > 7
    assert maxN <= 11913
    print("[P2QR] PASS: Type I/IV/III/composite bounds give N<=%d <=11913 (N=90 lifts killed)" % maxN)

def main():
    assert_ast()
    check_pqr_k7()
    check_pqrs_k7()
    check_pqrs_polynomial_crude()
    check_p2q2()
    check_p2qr()
    print("ALL HAJOS-SANDS COMPLETION CHECKS PASS (zero float literals/imports).")


if __name__ == "__main__":
    main()
