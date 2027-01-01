#!/usr/bin/env python3
"""
Zero-float64 verifier for the extended deterministic barriers in
Erdos28/papers/rp2_upper_64/rp2_upper_64.tex:

  [AST]  self-audit: zero float literals / float / float64 / numpy / scipy.
  [B2]   K=2 half-interval designs with shifts in
         {-1, -1/2, 0, 1/2, 1} (scaled by D=2: {-4,-2,0,2,4}), arbitrary
         subset of all 2*5 slots per coefficient group (up to 30 semi-arcs).
         Exhaustive over all inclusion-minimal covering triples:
         minimum of max(C_L, C_H) equals 58.
         Also certifies the attaining 9-arc five-piece design has
         (C_L, C_H) = (52, 58), and the nine-arc A_new design has C_H = 52.
  [B3]   K=3 equal-third designs with shifts in {-1, -1/2, 0}
         (scaled by D=6: {-6,-3,0}), arbitrary subset of all 3*3 slots per
         coefficient group (up to 27 semi-arcs).  Exhaustive over all
         inclusion-minimal covering triples: minimum ceiling is 66.
  [B4]   K=4 equal-quarter designs with shifts in {-1, 0}
         (scaled by D=2: {-2,0}), arbitrary subset of all 4*2 slots per
         coefficient group (up to 24 semi-arcs).  Exhaustive over all
         inclusion-minimal covering triples: minimum ceiling is 64.
  [VAL]  Direct exact convolution sanity checks at small primes: the
         attaining K=2 design covers and satisfies r_A <= 58 for
         p in {7,11,13,17,19,23,29,31}.

Pure Python int arithmetic (zero float64); integrated [AST] guard.
"""
import ast
import itertools
import sys


def ast_audit():
    blocked = {"fl" + "oat", "float" + "64", "num" + "py", "sci" + "py"}
    allowed_constants = {"int", "str", "bool", "NoneType"}
    source = open(__file__, "r", encoding="utf-8").read()
    tree = ast.parse(source, filename=__file__)
    bad = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            tname = type(node.value).__name__
            if tname in blocked or tname not in allowed_constants:
                bad.append("literal type %s at line %d" % (tname, node.lineno))
        if isinstance(node, ast.Name) and node.id.lower() in blocked:
            bad.append("name %s at line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute) and node.attr.lower() in blocked:
            bad.append("attribute %s at line %d" % (node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0].lower() in blocked:
                    bad.append("import %s at line %d" % (alias.name, node.lineno))
        if isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0].lower()
            if root in blocked:
                bad.append("from-import %s at line %d" % (node.module, node.lineno))
    assert not bad, "[AST] FAIL: %r" % (bad,)
    print("[AST] PASS: zero float literals, zero float/float64/numpy/scipy refs.")


# ---------------------------------------------------------------------------
# K = 2 symbolic ceiling (valid for every prime p >= 5)
# ---------------------------------------------------------------------------
# Shifts are integers scaled by D=2.  For a category t:
#   (rx, ry, delta_scaled) with rx,ry in {0=L,1=H}.
CAT2 = {
    "L": ((0, 0, 0), (0, 1, 2), (1, 0, 2), (1, 1, 2)),
    "H": ((0, 1, 0), (0, 0, 0), (1, 0, 0), (1, 1, 2)),
}
DIAG_PAIRS2 = {
    "L": ((0, 0), (1, 2), (3, 3)),
    "H": ((0, 2), (1, 1), (3, 3)),
}
DBL_CATS2 = {"L": (0, 3), "H": (1, 3)}
D2 = 2


def k2_sums(G):
    L, H = G
    return L, H


def k2_covers_single(G):
    L, H = G
    def ok(A, B, t):
        return any(a + b == t for a in A for b in B)
    return (ok(L, L, 0) and ok(H, H, -2)
            and ok(L, H, 0) and ok(L, H, -2))


def k2_covers_pair(G1, G2):
    L1, H1 = G1
    L2, H2 = G2
    def ok(A, B, t):
        return any(a + b == t for a in A for b in B)
    return (ok(L1, L2, 0) and ok(H1, H2, -2)
            and ok(L1, H2, 0) and ok(L1, H2, -2)
            and ok(H1, L2, 0) and ok(H1, L2, -2))


def k2_W(mode, Gi, Gj, Ss):
    W = {}
    L1, H1 = Gi
    L2, H2 = Gj
    for ci, (rx, ry, d) in enumerate(CAT2[mode]):
        A = L1 if rx == 0 else H1
        B = L2 if ry == 0 else H2
        for c1 in A:
            for c2 in B:
                S = c1 + c2 + d
                if S in Ss:
                    W[(S, ci)] = W.get((S, ci), 0) + 1
    return W


def k2_block(mode, Gi, Gj, Ss):
    W = k2_W(mode, Gi, Gj, Ss)
    out = {}
    for S in Ss:
        w = [W.get((S, t), 0) for t in range(4)]
        ddist = max(w[p[0]] + w[p[1]] for p in DIAG_PAIRS2[mode])
        ddbl = max(w[t] for t in DBL_CATS2[mode])
        m = max(w)
        out[S] = (ddist, ddbl, 2 * m, m)
    return out


def k2_vieta_H(Gi, Gj, Ss):
    W = k2_W("H", Gi, Gj, Ss)
    sumA = 0
    sumB = 0
    for S in Ss:
        w0 = W.get((S, 0), 0)
        w1 = W.get((S, 1), 0)
        w2 = W.get((S, 2), 0)
        w3 = W.get((S, 3), 0)
        m3 = max(w0, w1, w2)
        sumA += max(2 * m3, w3 + m3)
        m2 = max(w0, w1, w3)
        sumB += max(2 * m2, w2 + m2)
    return max(sumA, sumB)


def k2_ceiling(groups):
    G0, G1, G2 = groups
    G0 = tuple(tuple(sorted(G0[r])) for r in (0, 1))
    G1 = tuple(tuple(sorted(G1[r])) for r in (0, 1))
    G2 = tuple(tuple(sorted(G2[r])) for r in (0, 1))
    Ss = sorted({c1 + c2 + d
                 for Gi in (G0, G1, G2) for Gj in (G0, G1, G2)
                 for r1 in (0, 1) for r2 in (0, 1)
                 for c1 in Gi[r1] for c2 in Gj[r2] for d in (0, D2)})
    res = {}
    for mode in ("L", "H"):
        b00 = k2_block(mode, G0, G0, Ss)
        b11 = k2_block(mode, G1, G1, Ss)
        b22 = k2_block(mode, G2, G2, Ss)
        b12 = k2_block(mode, G1, G2, Ss)
        b21 = k2_block(mode, G2, G1, Ss)
        core = 0
        for S in Ss:
            comp = max(b00[S][0],
                       b12[S][2] + b21[S][2],
                       b00[S][1] + b12[S][3] + b21[S][3])
            core += b11[S][0] + b22[S][0] + comp
        if mode == "L":
            b01a = k2_block(mode, G0, G1, Ss)
            b10a = k2_block(mode, G1, G0, Ss)
            b01b = k2_block(mode, G0, G2, Ss)
            b20b = k2_block(mode, G2, G0, Ss)
            cross = 2 * (sum(min(b01a[S][2], b10a[S][2]) for S in Ss)
                         + sum(min(b01b[S][2], b20b[S][2]) for S in Ss))
        else:
            ca = min(k2_vieta_H(G0, G1, Ss), k2_vieta_H(G1, G0, Ss))
            cb = min(k2_vieta_H(G0, G2, Ss), k2_vieta_H(G2, G0, Ss))
            cross = 2 * ca + 2 * cb
        res[mode] = core + cross
    return res["L"], res["H"]


def masks_to_k2_tuples(mask_groups, vals):
    out = []
    for masks in mask_groups:
        g = []
        for r in (0, 1):
            m = masks[r]
            g.append(tuple(vals[i] for i in range(len(vals)) if (m >> i) & 1))
        out.append(tuple(g))
    return tuple(out)


def k2_minimal_designs(vals):
    n = len(vals)
    masks = list(range(1, 1 << n))
    groups = [(a, b) for a in masks for b in masks]
    def cov_single_mask(g):
        return k2_covers_single((tuple(vals[i] for i in range(n) if (g[0] >> i) & 1),
                                 tuple(vals[i] for i in range(n) if (g[1] >> i) & 1)))
    def cov_pair_mask(g1, g2):
        G1 = (tuple(vals[i] for i in range(n) if (g1[0] >> i) & 1),
              tuple(vals[i] for i in range(n) if (g1[1] >> i) & 1))
        G2 = (tuple(vals[i] for i in range(n) if (g2[0] >> i) & 1),
              tuple(vals[i] for i in range(n) if (g2[1] >> i) & 1))
        return k2_covers_pair(G1, G2)

    G0 = [g for g in groups if cov_single_mask(g)]
    G0min = []
    for g in G0:
        bits = [0, 1]
        minimal = True
        for r in bits:
            m = g[r]
            i = 0
            while i < n:
                if (m >> i) & 1:
                    gm = (g[0] ^ (1 << i), g[1]) if r == 0 else (g[0], g[1] ^ (1 << i))
                    if cov_single_mask(gm):
                        minimal = False
                        break
                i += 1
            if not minimal:
                break
        if minimal:
            G0min.append(g)
    pmin = []
    for g1 in groups:
        for g2 in groups:
            if not cov_pair_mask(g1, g2):
                continue
            minimal = True
            for which in (1, 2):
                g = g1 if which == 1 else g2
                for r in (0, 1):
                    i = 0
                    while i < n:
                        if (g[r] >> i) & 1:
                            gm = (g[0] ^ (1 << i), g[1]) if r == 0 else (g[0], g[1] ^ (1 << i))
                            if which == 1:
                                still = cov_pair_mask(gm, g2)
                            else:
                                still = cov_pair_mask(g1, gm)
                            if still:
                                minimal = False
                                break
                        i += 1
                    if not minimal:
                        break
                if not minimal:
                    break
            if minimal:
                pmin.append((g1, g2))
    return G0min, pmin


def check_B2():
    vals = [-4, -2, 0, 2, 4]  # D=2: -1,-1/2,0,1/2,1
    G0min, pmin = k2_minimal_designs(vals)
    assert len(G0min) == 19, len(G0min)
    assert len(pmin) == 914, len(pmin)
    best = 999
    hist = {}
    for gm0 in G0min:
        G0 = masks_to_k2_tuples([gm0], vals)[0]
        for gm1, gm2 in pmin:
            G1, G2 = masks_to_k2_tuples([gm1, gm2], vals)
            L, H = k2_ceiling((G0, G1, G2))
            m = max(L, H)
            hist[m] = hist.get(m, 0) + 1
            if m < best:
                best = m
    assert best == 58, best
    # attaining five-piece design
    opt = (((0,), (-2, 0)), ((0,), (0,)), ((-2, 0), (-2, 0)))
    L, H = k2_ceiling(opt)
    assert (L, H) == (52, 58), (L, H)
    # A_new nine-arc design in scaled shifts: G1 = (0,L),(-1,H);
    # G2 = (0,L),(1,L),(0,H),(-1,H)
    anew = (((0,), (-2, 0)), ((0,), (-2,)), ((0, 2), (-2, 0)))
    La, Ha = k2_ceiling(anew)
    assert Ha == 52, (La, Ha)
    print(
        "[B2] PASS: exhaustive K=2 half-integer barrier over all %d minimal G0 x %d minimal pairs "
        "(arbitrary slot subsets, up to 30 semi-arcs): min max(C_L,C_H)=%d "
        "(5-piece attains (52,58); A_new has C_H=%d)."
        % (len(G0min), len(pmin), best, Ha)
    )


# ---------------------------------------------------------------------------
# General K = 3, 4 symbolic ceiling (valid for every prime p > K)
# ---------------------------------------------------------------------------
def general_feasible_cats(K, q):
    cats = []
    for delta in (0, 1):
        target = q + K * delta
        for r1 in range(K):
            for r2 in range(K):
                if target - 1 <= r1 + r2 <= target:
                    cats.append((r1, r2, delta))
    return cats


def general_ceiling(K, groups, D):
    Ss = sorted({c1 + c2 + d * D
                 for Gi in groups for Gj in groups
                 for r1 in range(K) for r2 in range(K)
                 for c1 in Gi[r1] for c2 in Gj[r2] for d in (0, 1)})
    perq = []
    for q in range(K):
        cats = general_feasible_cats(K, q)
        cidx = {t: i for i, t in enumerate(cats)}

        def bd(Gi, Gj):
            W = {}
            for ci, (r1, r2, d) in enumerate(cats):
                for c1 in Gi[r1]:
                    for c2 in Gj[r2]:
                        S = c1 + c2 + d * D
                        if S in Ss:
                            W[(S, ci)] = W.get((S, ci), 0) + 1
            out = {}
            for S in Ss:
                w = [W.get((S, i), 0) for i in range(len(cats))]
                dmax = 0
                for t in cats:
                    st = (t[1], t[0], t[2])
                    if st not in cidx:
                        continue
                    v = w[cidx[t]] + w[cidx[st]]
                    if v > dmax:
                        dmax = v
                m = max(w) if w else 0
                out[S] = (dmax, 2 * m, m)
            return out

        b00 = bd(groups[0], groups[0])
        baa = bd(groups[1], groups[1])
        bbb = bd(groups[2], groups[2])
        bab = bd(groups[1], groups[2])
        bba = bd(groups[2], groups[1])
        b0a = bd(groups[0], groups[1])
        ba0 = bd(groups[1], groups[0])
        b0b = bd(groups[0], groups[2])
        bb0 = bd(groups[2], groups[0])
        core = 0
        for S in Ss:
            comp = max(b00[S][0],
                       bab[S][1] + bba[S][1],
                       b00[S][2] + bab[S][2] + bba[S][2])
            core += baa[S][0] + bbb[S][0] + comp
        cross = sum(
            2 * min(b0a[S][1], ba0[S][1]) + 2 * min(b0b[S][1], bb0[S][1])
            for S in Ss
        )
        perq.append(core + cross)
    return perq


def general_minimal_designs(K, vals, D):
    n = len(vals)
    nonempty = list(range(1, 1 << n))
    groups = []
    for masks in itertools.product(nonempty, repeat=K):
        g = tuple(tuple(vals[i] for i in range(n) if (m >> i) & 1) for m in masks)
        groups.append(g)
    FP = sorted({(r1, r2, d)
                 for q in range(K) for d in (0, 1)
                 for r1 in range(K) for r2 in range(K)
                 if q + K * d - 1 <= r1 + r2 <= q + K * d})

    def cov_single(g):
        return all(any(c1 + c2 + d * D == 0 for c1 in g[r1] for c2 in g[r2])
                   for r1, r2, d in FP)

    def cov_pair(g1, g2):
        return all(any(c1 + c2 + d * D == 0 for c1 in g1[r1] for c2 in g2[r2])
                   for r1, r2, d in FP)

    G0 = [g for g in groups if cov_single(g)]

    def remove_slot(g, r, idx):
        return tuple(tuple(x for j, x in enumerate(g[i]) if not (i == r and j == idx))
                     for i in range(K))

    G0min = []
    for g in G0:
        minimal = True
        for r in range(K):
            for idx in range(len(g[r])):
                gm = remove_slot(g, r, idx)
                if gm[r] and cov_single(gm):
                    minimal = False
                    break
            if not minimal:
                break
        if minimal:
            G0min.append(g)
    pairs = [(g1, g2) for g1 in groups for g2 in groups if cov_pair(g1, g2)]
    pmin = []
    for g1, g2 in pairs:
        minimal = True
        for which in (0, 1):
            g = g1 if which == 0 else g2
            for r in range(K):
                for idx in range(len(g[r])):
                    gm = remove_slot(g, r, idx)
                    if not gm[r]:
                        continue
                    still = cov_pair(gm, g2) if which == 0 else cov_pair(g1, gm)
                    if still:
                        minimal = False
                        break
                if not minimal:
                    break
            if not minimal:
                break
        if minimal:
            pmin.append((g1, g2))
    return G0min, pmin


def check_B3():
    K = 3
    D = 6
    vals = [-6, -3, 0]  # -1, -1/2, 0
    G0min, pmin = general_minimal_designs(K, vals, D)
    assert len(G0min) == 6, len(G0min)
    assert len(pmin) == 31, len(pmin)
    best = 999
    for G0 in G0min:
        for G1, G2 in pmin:
            res = general_ceiling(K, (G0, G1, G2), D)
            m = max(res)
            if m < best:
                best = m
    assert best == 66, best
    print(
        "[B3] PASS: exhaustive asymmetric K=3 barrier over %d minimal G0 x %d minimal pairs "
        "(shifts in {-1,-1/2,0}, arbitrary slot subsets up to 27 semi-arcs): min ceiling = %d > 58."
        % (len(G0min), len(pmin), best)
    )


def check_B4():
    K = 4
    D = 2
    vals = [-2, 0]  # -1, 0
    G0min, pmin = general_minimal_designs(K, vals, D)
    assert len(G0min) == 1, len(G0min)
    assert len(pmin) == 5, len(pmin)
    best = 999
    for G0 in G0min:
        for G1, G2 in pmin:
            res = general_ceiling(K, (G0, G1, G2), D)
            m = max(res)
            if m < best:
                best = m
    assert best == 64, best
    print(
        "[B4] PASS: exhaustive asymmetric K=4 barrier over %d minimal G0 x %d minimal pairs "
        "(shifts in {-1,0}, arbitrary slot subsets up to 24 semi-arcs): min ceiling = %d > 58."
        % (len(G0min), len(pmin), best)
    )


# ---------------------------------------------------------------------------
# Direct validation at small primes for the attaining K=2 design
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def find_valid_gab(p):
    for g in range(1, p):
        if legendre(g, p) == -1 and legendre(g - 1, p) == -1 and (3 * g + 1) % p != 0:
            disc = (4 * g * (g - 1)) % p
            sr = None
            for t in range(1, p):
                if (t * t) % p == disc:
                    sr = t
                    break
            assert sr is not None
            inv2 = (p + 1) // 2
            a = ((2 * g + sr) * inv2) % p
            b = ((2 * g - sr) * inv2) % p
            return g, a, b
    raise AssertionError("no valid gab for p=%d" % p)


def check_VAL():
    # Attaining five-piece design shifts (actual integer shifts):
    # G0: L{0}, H{0,-1}; G1: L{0},H{0}; G2: L{0,-1},H{0,-1}
    G0 = ((0,), (-1, 0))
    G1 = ((0,), (0,))
    G2 = ((-1, 0), (-1, 0))
    for p in (7, 11, 13, 17, 19, 23, 29, 31):
        assert is_prime(p)
        m = p * p
        h = (p - 1) // 2
        H = h + 1
        g, a, b = find_valid_gab(p)
        coeffs = (1, a, b)
        A = set()
        for ci, G in enumerate((G0, G1, G2)):
            coef = coeffs[ci]
            for r in (0, 1):
                lo, hi = (0, H) if r == 0 else (H, p)
                for sh in G[r]:
                    for u in range(lo, hi):
                        A.add((u + p * ((coef * u * u + sh) % p)) % m)
        A = sorted(A)
        cnt = [0] * m
        for x in A:
            for y in A:
                z = x + y
                if z >= m:
                    z -= m
                cnt[z] += 1
        assert min(cnt) >= 1
        assert max(cnt) <= 58
    print("[VAL] PASS: direct exact coverage and r_A <= 58 verified for attaining K=2 design at primes 7..31.")


def main():
    ast_audit()
    check_B2()
    check_B3()
    check_B4()
    check_VAL()
    print("ALL CHECKS PASSED: verify_rp2_extended_barriers.py")
    return 0


if __name__ == "__main__":
    sys.exit(main())
