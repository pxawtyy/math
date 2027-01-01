#!/usr/bin/env python3
r"""
Zero-float64 certificate for the infinite Eisenstein-ring obstruction and
the extension theorems of Erdos28 paper12 (third-order / Regime II).

All arithmetic is exact Python int.  The integrated [AST] audit forbids
float literals, float/float64/numpy/scipy names/attributes/imports, and
the true-division operator '/'.

Certified modules:
  [AST]       strict self audit.
  [EIS]       exact identities in Z[omega] (omega^2 = -1 - omega) for the
              cubic Newton closure at an order-3 character with two-valued
              S = R_{3,A}^{dist} in {a, a+3m}, m >= 1:
                  xy(x-y) = 6m(t1-t2),
                  18m(t0-t2) = x^3+y^3-3xy^2-3s+2K,
                  18m(t0+t1-2t2) = u^3-3u^2+2K+9xy(1-y),
              plus exhaustive residue verification of:
                * K = 3, 6 (mod 9) impossible;
                * K = 9c or 9c+2 (mod 27) forces mT = c (mod 3) via
                  C - aN = 3mT;
                * the refined K = 9c+1 (mod 9) congruence;
                * canonical N = binom(K,3)\/2, S in {1,4}: killed classes
                  {9,11,18,20} mod 27 and surviving admissible classes
                  {0,1,2,10,19} mod 27 (so K=36 is killed at once).
  [HIGHER]    Newton polynomials P_h = h! e_h in Z[omega] for h=4,5:
              divisibility by 3 h! does not exclude K = 3,6 (mod 9)
              (possible K mod 9 sets include 3 and 6), unlike h=3.
  [K10]       exact exclusion of K=10, N=60:
                (i)  Z/2 x Z/30 = C2 x C2 x C3 x C5: the three order-2
                     characters force k in {1,5,9} for three 2x2-cell
                     projections, impossible parity;
                (ii) Z/60: finite exact character-profile enumeration at
                     orders 2,3,4,6,12 in Z[i], Z[omega], Z[zeta12].
                     Counts: 3 (order2), 12 (order3), 4 (order4 compatible
                     with order2), 21 (order6 compatible with orders2,3),
                     768 (order12 matching orders2,3,4); NONE of the 768
                     order12 profiles has its mod-6 projection in the 21
                     admissible order6 profiles.  Thus no A exists.
  [EXT5]      order-5 character at K=10,N=60 admits exactly 11 exact
              Z[zeta5] profiles (including the fully balanced one), so
              order 5 alone does not eliminate K=10; order-9/prime-order
              explorations are logged separately.
"""
import ast
import itertools
import math
import pathlib

FORBIDDEN = {"fl" + "oat", "fl" + "oat64", "nu" + "mpy", "sc" + "ipy"}


def check_ast():
    src_path = pathlib.Path(__file__).resolve()
    src = src_path.read_text(encoding="utf-8")
    tree = ast.parse(src, filename=str(src_path))
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if type(node.value).__name__ not in {"int", "str", "bool", "NoneType"}:
                bad.append((node.lineno, type(node.value).__name__))
        if isinstance(node, ast.Name) and node.id.lower() in FORBIDDEN:
            bad.append((node.lineno, node.id))
        if isinstance(node, ast.Attribute) and node.attr.lower() in FORBIDDEN:
            bad.append((node.lineno, node.attr))
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0].lower() in FORBIDDEN:
                    bad.append((node.lineno, al.name))
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0].lower()
            if root in FORBIDDEN:
                bad.append((node.lineno, node.module))
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            bad.append((node.lineno, "true-division /"))
    assert not bad, bad
    print("[AST] PASS: zero float literals/names/imports and zero '/' divisions.")


# ---------------------------------------------------------------------
# Z[omega], omega^2 = -1 - omega
# ---------------------------------------------------------------------
def e_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def e_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def e_scale(c, a):
    return (c * a[0], c * a[1])


def e_mul(a, b):
    x, y = a
    u, v = b
    return (x * u - y * v, x * v + y * u - y * v)


def e_conj(a):
    return (a[0] - a[1], -a[1])


def e_pow(a, n):
    out = (1, 0)
    base = a
    k = n
    while k > 0:
        if k % 2 == 1:
            out = e_mul(out, base)
        base = e_mul(base, base)
        k //= 2
    return out


def binom3(K):
    if K < 0:
        return 0
    return K * (K - 1) * (K - 2) // 6


def check_eisenstein_infinite():
    # 1) Exact cubic expansion and identity (III) simplification.
    for x in range(-8, 9):
        for y in range(-8, 9):
            z = (x, y)
            z3 = e_mul(e_mul(z, z), z)
            assert z3 == (x ** 3 + y ** 3 - 3 * x * y * y,
                          3 * x * y * (x - y))
            for K in range(0, 30):
                s = x * x - x * y + y * y
                u = x + y
                A = z3[0]
                lhs = A + 3 * x * y * (x - y) - 3 * s + 2 * K
                rhs = u ** 3 - 3 * u ** 2 + 2 * K + 9 * x * y * (1 - y)
                assert lhs == rhs

    # 2) K = 3,6 mod 9 impossible: RHS mod 9 is 2K != 0.
    for K in (3, 6):
        for x in range(9):
            for y in range(9):
                if (x + y - K) % 3 != 0:
                    continue
                if (x * y * (x - y)) % 3 != 0:
                    continue
                u = x + y
                rhs = (u ** 3 - 3 * u ** 2 + 2 * K + 9 * x * y * (1 - y)) % 9
                assert rhs == (2 * K) % 9
                assert rhs != 0

    # 3) K = 9c or 9c+2: RHS mod 27 = 18c, hence mT = c mod 3.
    for Kr in range(27):
        r9 = Kr % 9
        if r9 not in (0, 2):
            continue
        if r9 == 0:
            c = Kr // 9
        else:
            c = (Kr - 2) // 9
        for x in range(27):
            for y in range(27):
                if (x + y - Kr) % 3 != 0:
                    continue
                if (x * y * (x - y)) % 3 != 0:
                    continue
                u = x + y
                rhs = (u ** 3 - 3 * u ** 2 + 2 * Kr
                       + 9 * x * y * (1 - y)) % 27
                assert rhs == (18 * c) % 27, (Kr, c, x, y, rhs)
        # 18mQ = 18c (mod 27)  <=>  mQ = c (mod 3)
        for m3 in range(3):
            for Q3 in range(3):
                lhs = (18 * m3 * Q3) % 27
                ok = (((m3 * Q3 - c) % 3) == 0)
                assert (lhs == (18 * c) % 27) == ok

    # 4) Refined K = 9c+1 congruence modulo 3.
    for Kr in (1, 10, 19):
        c = (Kr - 1) // 9
        for x in range(27):
            for y in range(27):
                if (x + y - Kr) % 3 != 0:
                    continue
                if (x * y * (x - y)) % 3 != 0:
                    continue
                u = x + y
                assert (u - 1) % 3 == 0
                b = (u - 1) // 3
                rhs = (u ** 3 - 3 * u ** 2 + 2 * Kr
                       + 9 * x * y * (1 - y)) % 27
                assert rhs % 9 == 0
                assert (rhs // 9) % 3 == (-b + 2 * c + x * y * (1 - y)) % 3

    # 5) Canonical N = binom(K,3)/2 with S in {1,4}: mod-27 classes.
    killed = []
    survived = []
    admissible = []
    for Kr in range(27):
        r9 = Kr % 9
        if r9 not in (0, 1, 2):
            continue
        admissible.append(Kr)
        if r9 == 1:
            survived.append(Kr)
            continue
        if r9 == 0:
            c = Kr // 9
        else:
            c = (Kr - 2) // 9
        # canonical T = C/6 = 2c (mod 3) for K = 9c or 9c+2
        Tmod = (2 * c) % 3
        if Tmod == c % 3:
            survived.append(Kr)
        else:
            killed.append(Kr)
    assert admissible == [0, 1, 2, 9, 10, 11, 18, 19, 20]
    assert killed == [9, 11, 18, 20]
    assert survived == [0, 1, 2, 10, 19]
    assert 36 % 27 == 9
    print("[EIS] PASS: Z[omega] identities, K=3/6 mod 9 elimination, "
          "general K=9c/9c+2 congruence, refined K=9c+1, and canonical "
          "mod-27 kill set {9,11,18,20} (K=36 killed) all exact.")


# ---------------------------------------------------------------------
# Higher h: Newton polynomials P_h = h! e_h in Z[omega]
# ---------------------------------------------------------------------
def e_factorial_Newton(h, z, K):
    # E_m = m! e_m for power sums p_j = z if j=1, conj(z) if j=2, K if j=0.
    pows = []
    for j in range(h + 1):
        r = j % 3
        if r == 0:
            pows.append((K, 0))
        elif r == 1:
            pows.append(z)
        else:
            pows.append(e_conj(z))
    E = [(1, 0)]
    fact = [1] * (h + 1)
    for i in range(1, h + 1):
        fact[i] = fact[i - 1] * i
    for m in range(1, h + 1):
        acc = (0, 0)
        for i in range(1, m + 1):
            coeff = fact[m - 1] // fact[m - i]
            if i % 2 == 0:
                coeff = -coeff
            term = e_mul(E[m - i], pows[i])
            acc = e_add(acc, e_scale(coeff, term))
        E.append(acc)
    return E[h]


def possible_K_mod(h, mod):
    poss = set()
    for K in range(mod):
        for x in range(mod):
            for y in range(mod):
                if (x + y - K) % 3 != 0:
                    continue
                val = e_factorial_Newton(h, (x, y), K)
                if val[0] % mod == 0 and val[1] % mod == 0:
                    poss.add(K)
    return poss


def check_higher():
    # h=4: modulus 72 = 8*9.  Mod 8 imposes no K restriction; mod 9 allows
    # {0,1,2,3,6}; hence K=3,6 mod 9 are not excluded by divisibility by 72.
    p4_8 = possible_K_mod(4, 8)
    p4_9 = possible_K_mod(4, 9)
    assert p4_8 == set(range(8))
    assert p4_9 == {0, 1, 2, 3, 6}
    # h=5: modulus 360 = 8*9*5.  Mod 8 and 5 impose no K restriction;
    # mod 9 allows {0,1,2,3,4,6,7}, again including 3 and 6.
    p5_8 = possible_K_mod(5, 8)
    p5_9 = possible_K_mod(5, 9)
    p5_5 = possible_K_mod(5, 5)
    assert p5_8 == set(range(8))
    assert p5_5 == set(range(5))
    assert p5_9 == {0, 1, 2, 3, 4, 6, 7}
    print("[HIGHER] PASS: h=4 P_4 gives K mod9 in {0,1,2,3,6}; h=5 P_5 "
          "gives K mod9 in {0,1,2,3,4,6,7}; the h=3 exclusion of 3,6 is special.")


# ---------------------------------------------------------------------
# K=10, N=60 character profiles
# ---------------------------------------------------------------------
def profiles_order3_K10():
    out = []
    K = 10
    N4 = 20
    for k0 in range(K + 1):
        for k1 in range(K - k0 + 1):
            k2 = K - k0 - k1
            z = (k0 - k2, k1 - k2)
            s = z[0] * z[0] - z[0] * z[1] + z[1] * z[1]
            R = e_add(e_sub(e_pow(z, 3), (3 * s, 0)), (2 * K, 0))
            if R[0] % 18 != 0 or R[1] % 18 != 0:
                continue
            q0 = R[0] // 18
            q1 = R[1] // 18
            rem = N4 - q0 - q1
            if rem % 3 != 0:
                continue
            t2 = rem // 3
            t0 = t2 + q0
            t1 = t2 + q1
            if min(t0, t1, t2) < 0 or max(t0, t1, t2) > N4:
                continue
            out.append((k0, k1, k2, t0, t1, t2))
    return out


def profiles_order2_K10():
    out = []
    for kp in range(11):
        z = 2 * kp - 10
        R = z ** 3 - 3 * z * 10 + 2 * z
        if R % 18 != 0:
            continue
        T = R // 18
        if (T + 20) % 2 != 0:
            continue
        tp = (T + 20) // 2
        if 0 <= tp <= 20:
            out.append((kp, tp))
    return out


def profiles_order4_K10(o2set):
    # Z[i] pair (a,b) = a + b i, i^2=-1
    def i_mul(u, v):
        return (u[0] * v[0] - u[1] * v[1],
                u[0] * v[1] + u[1] * v[0])

    def i_scale(c, u):
        return (c * u[0], c * u[1])

    def i_add(u, v):
        return (u[0] + v[0], u[1] + v[1])

    all_prof = []
    for k0 in range(11):
        for k1 in range(11 - k0):
            for k2 in range(11 - k0 - k1):
                k3 = 10 - k0 - k1 - k2
                if k3 < 0 or max(k0, k1, k2, k3) > 15:
                    continue
                z = (k0 - k2, k1 - k3)
                z2 = (k0 - k1 + k2 - k3, 0)
                z3 = (k0 - k2, -(k1 - k3))
                R = i_add(i_add(i_mul(i_mul(z, z), z),
                                i_scale(-3, i_mul(z, z2))),
                          i_scale(2, z3))
                if R[0] % 18 != 0 or R[1] % 18 != 0:
                    continue
                q0 = R[0] // 18
                q1 = R[1] // 18
                rem = 20 - q0 - q1
                if rem % 2 != 0:
                    continue
                half = rem // 2
                for t2 in range(16):
                    t0 = t2 + q0
                    t3 = half - t2
                    t1 = t3 + q1
                    if min(t0, t1, t2, t3) >= 0 and max(t0, t1, t2, t3) <= 15:
                        all_prof.append((k0, k1, k2, k3, t0, t1, t2, t3))
    filt = [p for p in all_prof
            if (p[0] + p[2], p[4] + p[6]) in o2set]
    return filt


def elem_order6(k, power):
    # primitive 6th root zeta6 = 1 + omega
    base = (1, 1)
    out = (0, 0)
    for j, kj in enumerate(k):
        if kj:
            out = e_add(out, e_scale(kj, e_pow(base, (power * j) % 6)))
    return out


def profiles_order6_K10(o2set, o3set, o3_by_k):
    # all t compositions of 20 into 6 parts at most 10
    Ts = []
    cur = []

    def rec6(idx, rem):
        if idx == 5:
            if 0 <= rem <= 10:
                cur.append(rem)
                Ts.append(tuple(cur))
                cur.pop()
            return
        lo = max(0, rem - (5 - idx) * 10)
        hi = min(10, rem)
        for x in range(lo, hi + 1):
            cur.append(x)
            rec6(idx + 1, rem - x)
            cur.pop()

    rec6(0, 20)
    qmap = {}
    for t in Ts:
        Q = elem_order6(t, 1)
        qmap.setdefault(Q, []).append(t)
    out = []
    for k0 in range(11):
        for k1 in range(11 - k0):
            for k2 in range(11 - k0 - k1):
                for k3 in range(11 - k0 - k1 - k2):
                    for k4 in range(11 - k0 - k1 - k2 - k3):
                        k5 = 10 - k0 - k1 - k2 - k3 - k4
                        if k5 < 0:
                            continue
                        k = (k0, k1, k2, k3, k4, k5)
                        z1 = elem_order6(k, 1)
                        z2 = elem_order6(k, 2)
                        z3 = elem_order6(k, 3)
                        R = e_add(e_add(e_mul(e_mul(z1, z1), z1),
                                        e_scale(-3, e_mul(z1, z2))),
                                  e_scale(2, z3))
                        if R[0] % 18 != 0 or R[1] % 18 != 0:
                            continue
                        Q = (R[0] // 18, R[1] // 18)
                        for t in qmap.get(Q, []):
                            k3p = tuple(sum(k[j] for j in range(6)
                                            if j % 3 == r) for r in range(3))
                            t3p = tuple(sum(t[j] for j in range(6)
                                            if j % 3 == r) for r in range(3))
                            if k3p + t3p not in o3set:
                                continue
                            if o3_by_k[k3p] != t3p:
                                continue
                            ke = sum(k[j] for j in range(0, 6, 2))
                            te = sum(t[j] for j in range(0, 6, 2))
                            if (ke, te) not in o2set:
                                continue
                            out.append(k + t)
    return out


def profiles_order12_check(o4_filtered, o3):
    # Z[zeta12], minimal polynomial Phi12(x)=x^4-x^2+1,
    # basis 1,z,z^2,z^3, relation z^4=z^2-1 (reduce high down).
    def reduce12(p):
        p = list(p)
        for d in range(len(p) - 1, 3, -1):
            c = p[d]
            if c:
                p[d - 2] += c
                p[d - 4] -= c
            p[d] = 0
        return tuple(p[:4])

    zp = []
    for e in range(12):
        p = [0] * max(5, e + 1)
        p[e] = 1
        zp.append(reduce12(p))

    def add12(a, b):
        return tuple(a[i] + b[i] for i in range(4))

    def scale12(c, a):
        return tuple(c * a[i] for i in range(4))

    def mul12(a, b):
        p = [0] * 7
        for i in range(4):
            if a[i]:
                for j in range(4):
                    if b[j]:
                        p[i + j] += a[i] * b[j]
        return reduce12(p)

    def elem12(k, power):
        res = [0, 0, 0, 0]
        for j, kj in enumerate(k):
            if kj:
                pv = zp[(power * j) % 12]
                for i in range(4):
                    res[i] += kj * pv[i]
        return tuple(res)

    def calcR12(k):
        z1 = elem12(k, 1)
        z2 = elem12(k, 2)
        z3 = elem12(k, 3)
        return add12(add12(mul12(mul12(z1, z1), z1),
                            scale12(-3, mul12(z1, z2))),
                     scale12(2, z3))

    def comps3(s):
        res = []
        for a in range(max(0, s - 10), min(5, s) + 1):
            for b in range(max(0, s - a - 5), min(5, s - a) + 1):
                c = s - a - b
                if 0 <= c <= 5:
                    res.append((a, b, c))
        return res

    o3k_set = set(p[:3] for p in o3)
    o3t_by_k = {p[:3]: p[3:] for p in o3}
    o3t_set = set(p[3:] for p in o3)

    ks = []
    for p4 in o4_filtered:
        rowopts = [comps3(p4[r]) for r in range(4)]
        for rows in itertools.product(*rowopts):
            col = [0, 0, 0]
            for r in range(4):
                for s in range(3):
                    j = r + 4 * s
                    col[j % 3] += rows[r][s]
            if tuple(col) not in o3k_set:
                continue
            k = [0] * 12
            for r in range(4):
                for s in range(3):
                    k[r + 4 * s] = rows[r][s]
            ks.append(tuple(k))

    ts = []
    rowopts5 = comps3(5)
    for rows in itertools.product(rowopts5, repeat=4):
        col = [0, 0, 0]
        for r in range(4):
            for s in range(3):
                j = r + 4 * s
                col[j % 3] += rows[r][s]
        if tuple(col) not in o3t_set:
            continue
        t = [0] * 12
        for r in range(4):
            for s in range(3):
                t[r + 4 * s] = rows[r][s]
        ts.append((tuple(t), tuple(col)))

    rmap = {}
    for k in ks:
        rmap.setdefault(calcR12(k), []).append(k)
    hits = []
    for t, col in ts:
        Tvec = scale12(18, elem12(t, 1))
        if Tvec in rmap:
            for k in rmap[Tvec]:
                kcol = tuple(sum(k[j] for j in range(12)
                                 if j % 3 == r) for r in range(3))
                if o3t_by_k[kcol] != col:
                    continue
                hits.append((k, t))
    return len(ks), len(ts), hits


def check_k10():
    # ---- group Z/2 x Z/30 = C2 x C2 x C3 x C5 ----
    o2 = profiles_order2_K10()
    assert o2 == [(1, 2), (5, 10), (9, 18)]
    o2set = set(o2)
    # no 2x2 cell count matrix sum 10 with all three projections in {1,5,9}
    found = False
    for n00 in range(11):
        for n01 in range(11 - n00):
            for n10 in range(11 - n00 - n01):
                n11 = 10 - n00 - n01 - n10
                if all(v in {1, 5, 9}
                       for v in (n00 + n01, n00 + n10, n00 + n11)):
                    found = True
    assert not found

    # ---- group Z/60 ----
    o3 = profiles_order3_K10()
    assert len(o3) == 12
    o3set = set(o3)
    o4 = profiles_order4_K10(o2set)
    assert len(o4) == 4
    assert sorted(p[:4] for p in o4) == [(2, 2, 3, 3),
                                         (2, 3, 3, 2),
                                         (3, 2, 2, 3),
                                         (3, 3, 2, 2)]
    o3_by_k = {p[:3]: p[3:] for p in o3}
    o6 = profiles_order6_K10(o2set, o3set, o3_by_k)
    assert len(o6) == 21
    o6set = set(o6)
    nk, nt, hits = profiles_order12_check(o4, o3)
    assert nk == 4464 and nt == 10748
    assert len(hits) == 768
    survivors = []
    for k, t in hits:
        k6 = tuple(k[j] + k[j + 6] for j in range(6))
        t6 = tuple(t[j] + t[j + 6] for j in range(6))
        if k6 + t6 in o6set:
            survivors.append((k, t))
    assert len(survivors) == 0
    print("[K10] PASS: order60 eliminated.  Z/2 x Z/30 by 3 order-2 parity; "
          "Z/60 profiles order2=3, order3=12, order4+2=4, order6+2+3=21, "
          "order12 matches=768, order12&6 survivors=0.")


# ---------------------------------------------------------------------
# Order 5 at K=10 (shows order 5 alone does not eliminate K=10)
# ---------------------------------------------------------------------
def zeta5_reduce(p):
    p = list(p)
    for d in range(len(p) - 1, 4, -1):
        c = p[d]
        if c:
            p[d - 5] += c
        p[d] = 0
    c = p[4]
    if c:
        for i in range(4):
            p[i] -= c
    return tuple(p[:4])


def check_ext5():
    zp = []
    for e in range(5):
        p = [0] * 5
        p[e] = 1
        zp.append(zeta5_reduce(p))

    def add5(a, b):
        return tuple(a[i] + b[i] for i in range(4))

    def scale5(c, a):
        return tuple(c * a[i] for i in range(4))

    def mul5(a, b):
        p = [0] * 7
        for i in range(4):
            if a[i]:
                for j in range(4):
                    if b[j]:
                        p[i + j] += a[i] * b[j]
        return zeta5_reduce(p)

    def elem5(k, power):
        res = [0, 0, 0, 0]
        for j, kj in enumerate(k):
            if kj:
                idx = (power * j) % 5
                pv = zp[idx]
                for i in range(4):
                    res[i] += kj * pv[i]
        return tuple(res)

    def calcR5(k):
        z1 = elem5(k, 1)
        z2 = elem5(k, 2)
        z3 = elem5(k, 3)
        return add5(add5(mul5(mul5(z1, z1), z1),
                         scale5(-3, mul5(z1, z2))),
                    scale5(2, z3))

    Ks = []
    for k0 in range(13):
        for k1 in range(13 - k0):
            for k2 in range(13 - k0 - k1):
                for k3 in range(13 - k0 - k1 - k2):
                    k4 = 10 - k0 - k1 - k2 - k3
                    if 0 <= k4 <= 12:
                        Ks.append((k0, k1, k2, k3, k4))
    Ts = []
    for t0 in range(13):
        for t1 in range(13):
            for t2 in range(13):
                for t3 in range(13):
                    t4 = 20 - t0 - t1 - t2 - t3
                    if 0 <= t4 <= 12:
                        Ts.append((t0, t1, t2, t3, t4))
    qset = {}
    for t in Ts:
        qset[elem5(t, 1)] = t
    sols = []
    for k in Ks:
        R = calcR5(k)
        if all(v % 18 == 0 for v in R):
            Q = tuple(v // 18 for v in R)
            if Q in qset:
                sols.append(k + qset[Q])
    assert len(sols) == 11
    assert (2, 2, 2, 2, 2, 4, 4, 4, 4, 4) in sols
    print("[EXT5] PASS: order-5 character at K=10,N=60 has 11 exact profiles "
          "(balanced profile present); order 5 alone is insufficient.")


def main():
    check_ast()
    check_eisenstein_infinite()
    check_higher()
    check_k10()
    check_ext5()
    print("ALL [AST],[EIS],[HIGHER],[K10],[EXT5] PASS (zero float64).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
