#!/usr/bin/env python3
"""
build_algebra_pure.py -- Rebuild from scratch, in pure standard Python (ZERO numpy,
ZERO float), all 107 triangle-free graphs on 7 vertices and all exact integer
tensors used by verify_zero_residual_1_40.py (about 10 s on a laptop).

Usage:
  python build_algebra_pure.py --check-npz   # bit-for-bit check against the .npz files
"""

import argparse
import itertools
import time
from math import comb, perm


class PureTensor:
    """Lightweight pure-Python wrapper supporting T[a, b, c] indexing and T.shape (no numpy)."""
    __slots__ = ("data", "shape")

    def __init__(self, data, shape):
        self.data = data
        self.shape = shape

    def __getitem__(self, idx):
        if isinstance(idx, tuple):
            cur = self.data
            for k in idx:
                cur = cur[k]
            return cur
        sub = self.data[idx]
        if len(self.shape) == 1:
            return sub
        return PureTensor(sub, self.shape[1:])


def code_to_adj(code, n):
    adj = [0] * n
    bit = 0
    for i in range(n):
        for j in range(i + 1, n):
            if (code >> bit) & 1:
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
            bit += 1
    return tuple(adj)


def canonical_form(adj_masks, n, fixed=0):
    free = list(range(fixed, n))
    if not free:
        code = 0
        bit = 0
        for i in range(n):
            for j in range(i + 1, n):
                if (adj_masks[i] >> j) & 1:
                    code |= (1 << bit)
                bit += 1
        return code
    fmask = (1 << fixed) - 1
    sigs = {}
    for v in free:
        sigs.setdefault((adj_masks[v] & fmask, adj_masks[v].bit_count()), []).append(v)
    sigs2 = {}
    for key, vs in sigs.items():
        for v in vs:
            nb = tuple(sorted(
                (adj_masks[u] & fmask, adj_masks[u].bit_count())
                for u in free if (adj_masks[v] >> u) & 1
            ))
            sigs2.setdefault((key, nb), []).append(v)
    groups = [sigs2[k] for k in sorted(sigs2.keys())]
    best = None
    for prod in itertools.product(*[list(itertools.permutations(g)) for g in groups]):
        p = list(range(fixed))
        for gp in prod:
            p.extend(gp)
        code = 0
        bit = 0
        for i in range(n):
            ai = adj_masks[p[i]]
            for j in range(i + 1, n):
                if (ai >> p[j]) & 1:
                    code |= (1 << bit)
                bit += 1
        if best is None or code < best:
            best = code
    return best


def enum_tf_graphs(max_n=7):
    tf = {1: [0]}
    for n in range(2, max_n + 1):
        seen = set()
        for code in tf[n - 1]:
            ap = list(code_to_adj(code, n - 1))
            for mask in range(1 << (n - 1)):
                ok = True
                m = mask
                u = 0
                while m:
                    if (m & 1) and (ap[u] & mask):
                        ok = False
                        break
                    m >>= 1
                    u += 1
                if not ok:
                    continue
                an = ap + [mask]
                for u in range(n - 1):
                    if (mask >> u) & 1:
                        an[u] |= (1 << (n - 1))
                seen.add(canonical_form(an, n, fixed=0))
        tf[n] = sorted(seen)
    return tf


def enum_flags(sigma_adj, r, m):
    cur = {canonical_form(sigma_adj, r, fixed=r)}
    for cur_n in range(r + 1, m + 1):
        nxt = set()
        for code in cur:
            ap = list(code_to_adj(code, cur_n - 1))
            for mask in range(1 << (cur_n - 1)):
                ok = True
                mm = mask
                u = 0
                while mm:
                    if (mm & 1) and (ap[u] & mask):
                        ok = False
                        break
                    mm >>= 1
                    u += 1
                if not ok:
                    continue
                an = ap + [mask]
                for u in range(cur_n - 1):
                    if (mask >> u) & 1:
                        an[u] |= (1 << (cur_n - 1))
                nxt.add(canonical_form(an, cur_n, fixed=r))
        cur = nxt
    return sorted(cur)


def induced_code_masks(am, verts):
    k = len(verts)
    code = 0
    bit = 0
    for i in range(k):
        ai = am[verts[i]]
        for j in range(i + 1, k):
            if (ai >> verts[j]) & 1:
                code |= (1 << bit)
            bit += 1
    return code


def build_exact_algebra_pure():
    t0 = time.time()
    tf = enum_tf_graphs(7)
    N7 = len(tf[7])
    assert N7 == 107
    adjs = [code_to_adj(c, 7) for c in tf[7]]
    _cc = {}

    def canon_raw(rc, n, fixed):
        key = (rc, n, fixed)
        res = _cc.get(key)
        if res is None:
            res = canonical_form(code_to_adj(rc, n), n, fixed=fixed)
            _cc[key] = res
        return res

    # 1. NE_vec (4x4x107), P3_vec (6x6x107), IP2W_{sD,sA0,sB,sC} (5x6x107) -- exact bitmask
    ALL7 = (1 << 7) - 1
    NE_vec = [[[0] * N7 for _ in range(4)] for _ in range(4)]
    P3_vec = [[[0] * N7 for _ in range(6)] for _ in range(6)]
    IP2W = {wk: [[[0] * N7 for _ in range(6)] for _ in range(5)] for wk in ("sD", "sA0", "sB", "sC")}

    for g in range(N7):
        am = adjs[g]
        for p0 in range(7):
            a0 = am[p0]
            for p1 in range(7):
                if p1 == p0 or ((a0 >> p1) & 1):
                    continue
                a1 = am[p1]
                U = a0 | a1
                A_m = a0
                B_m = a1 & (~a0)
                D_m = a0 & a1
                A0_m = a0 & (~a1)
                m01 = (1 << p0) | (1 << p1)
                for p2 in range(7):
                    if (m01 >> p2) & 1:
                        continue
                    a2 = am[p2]
                    uU = (U >> p2) & 1
                    uA = (A_m >> p2) & 1
                    uB = (B_m >> p2) & 1
                    uC = 1 - uA - uB
                    m012 = m01 | (1 << p2)
                    for p3 in range(7):
                        if (m012 >> p3) & 1:
                            continue
                        rem = ALL7 ^ (m012 | (1 << p3))
                        uv = (a2 >> p3) & 1
                        vU = (U >> p3) & 1
                        e1 = uv & uU & vU
                        e12 = (uv & uU & (1 - vU)) * 2
                        e2 = uv & (1 - uU) & (1 - vU)
                        cU = (rem & U).bit_count()
                        for k, w in enumerate((6, 2 * cU, cU * (cU - 1), cU * (cU - 1) * (cU - 2))):
                            if w:
                                NE_vec[0][k][g] += 2 * w
                                NE_vec[1][k][g] += e1 * w
                                NE_vec[2][k][g] += e12 * w
                                NE_vec[3][k][g] += e2 * w
                        vA = (A_m >> p3) & 1
                        vB = (B_m >> p3) & 1
                        vC = 1 - vA - vB
                        eAB = (uv & uA & vB) * 2
                        eAC = (uv & uA & vC) * 2
                        eBC = (uv & uB & vC) * 2
                        eCC = uv & uC & vC
                        rb = rem
                        while rb:
                            lsb = rb & -rb
                            rb ^= lsb
                            rem2 = rem ^ lsb
                            wk = "sD" if (D_m & lsb) else ("sA0" if (A0_m & lsb) else ("sB" if (B_m & lsb) else "sC"))
                            nA = (rem2 & A_m).bit_count()
                            nB = (rem2 & B_m).bit_count()
                            arr = IP2W[wk]
                            for mi, w in enumerate((2, nA, nB, nA * (nA - 1), nA * nB, nB * (nB - 1))):
                                if w:
                                    arr[0][mi][g] += 2 * w
                                    arr[1][mi][g] += eAB * w
                                    arr[2][mi][g] += eAC * w
                                    arr[3][mi][g] += eBC * w
                                    arr[4][mi][g] += eCC * w

        for p1 in range(7):
            a1 = am[p1]
            for p0 in range(7):
                if not ((a1 >> p0) & 1):
                    continue
                a0 = am[p0]
                for p2 in range(7):
                    if p2 == p0 or not ((a1 >> p2) & 1):
                        continue
                    A_m = a0 | am[p2]
                    B_m = a1
                    m012 = (1 << p0) | (1 << p1) | (1 << p2)
                    for p3 in range(7):
                        if (m012 >> p3) & 1:
                            continue
                        a3 = am[p3]
                        uA = (A_m >> p3) & 1
                        uB = (B_m >> p3) & 1
                        uC = 1 - uA - uB
                        m0123 = m012 | (1 << p3)
                        for p4 in range(7):
                            if (m0123 >> p4) & 1:
                                continue
                            rem2 = ALL7 ^ (m0123 | (1 << p4))
                            uv = (a3 >> p4) & 1
                            vA = (A_m >> p4) & 1
                            vB = (B_m >> p4) & 1
                            vC = 1 - vA - vB
                            eAA = uv & uA & vA
                            eAB = (uv & uA & vB) * 2
                            eAC = (uv & uA & vC) * 2
                            eBC = (uv & uB & vC) * 2
                            eCC = uv & uC & vC
                            nA = (rem2 & A_m).bit_count()
                            nB = (rem2 & B_m).bit_count()
                            for mi, w in enumerate((2, nA, nB, nA * (nA - 1), nA * nB, nB * (nB - 1))):
                                if w:
                                    P3_vec[0][mi][g] += 2 * w
                                    P3_vec[1][mi][g] += eAA * w
                                    P3_vec[2][mi][g] += eAB * w
                                    P3_vec[3][mi][g] += eAC * w
                                    P3_vec[4][mi][g] += eBC * w
                                    P3_vec[5][mi][g] += eCC * w

    # 2. 18 std_blocks + 14 loc_blocks
    all_v = tuple(range(7))
    std_blocks = []
    for r, m in [(1, 4), (3, 5), (5, 6)]:
        k = m - r
        denom = perm(7, r) * comb(7 - r, k)
        r_tuples = list(itertools.permutations(all_v, r))
        tc_list = tf[r]
        tc_to_b = {}
        for tc in tc_list:
            fl = enum_flags(code_to_adj(tc, r), r, m)
            d = len(fl)
            tc_to_b[tc] = ({c: i for i, c in enumerate(fl)}, [[[0] * d for _ in range(d)] for _ in range(N7)], d)
        for g in range(N7):
            am = adjs[g]
            for rt in r_tuples:
                entry = tc_to_b.get(induced_code_masks(am, rt))
                if entry is None:
                    continue
                fl_idx, M, _ = entry
                Mg = M[g]
                rem = [v for v in all_v if v not in rt]
                for s1 in itertools.combinations(rem, k):
                    s2 = tuple(v for v in rem if v not in s1)
                    i1 = fl_idx[canon_raw(induced_code_masks(am, rt + s1), m, r)]
                    i2 = fl_idx[canon_raw(induced_code_masks(am, rt + s2), m, r)]
                    Mg[i1][i2] += 1
        for tc in tc_list:
            _, M, d = tc_to_b[tc]
            std_blocks.append((PureTensor(M, (N7, d, d)), denom))

    loc_blocks = []
    for r, m, tc_list in [(2, 4, tf[2]), (4, 5, enum_flags((0,), 1, 4))]:
        k = m - r
        denom = 5 * perm(7, r) * (7 - r) * comb(6 - r, k)
        r_tuples = list(itertools.permutations(all_v, r))
        tc_to_b = {}
        for tc in tc_list:
            fl = enum_flags(code_to_adj(tc, r), r, m)
            d = len(fl)
            tc_to_b[tc] = ({c: i for i, c in enumerate(fl)}, [[[0] * d for _ in range(d)] for _ in range(N7)], d)
        for g in range(N7):
            am = adjs[g]
            for rt in r_tuples:
                entry = tc_to_b.get(induced_code_masks(am, rt))
                if entry is None:
                    continue
                fl_idx, M, _ = entry
                Mg = M[g]
                aa = am[rt[0]]
                rem = [v for v in all_v if v not in rt]
                for z in rem:
                    wz = 2 - 5 * ((aa >> z) & 1)
                    rem2 = [v for v in rem if v != z]
                    for s1 in itertools.combinations(rem2, k):
                        s2 = tuple(v for v in rem2 if v not in s1)
                        i1 = fl_idx[canon_raw(induced_code_masks(am, rt + s1), m, r)]
                        i2 = fl_idx[canon_raw(induced_code_masks(am, rt + s2), m, r)]
                        Mg[i1][i2] += wz
        for tc in tc_list:
            _, M, d = tc_to_b[tc]
            loc_blocks.append((PureTensor(M, (N7, d, d)), denom))

    # 3. DEG6 (111), DEG_Q1 (35), DEG_PR (57), P_H5/E_H5 (14), P_H3/E_H3/EE_H3 (3)
    k1_f5 = enum_flags((0,), 1, 5); k1_f5_idx = {c: i for i, c in enumerate(k1_f5)}
    k1_f6 = enum_flags((0,), 1, 6); k1_f6_idx = {c: i for i, c in enumerate(k1_f6)}
    DEG6_mat = [[0] * N7 for _ in range(len(k1_f6))]
    DEG_Q1_mat = [[0] * N7 for _ in range(len(k1_f5))]

    pair_flags_5 = set(); pair_tmp = {}
    for tc in tf[2]:
        for fc in enum_flags(code_to_adj(tc, 2), 2, 5):
            adj = list(code_to_adj(fc, 5))
            sw = [0] * 5; psw = [1, 0, 2, 3, 4]
            for i in range(5):
                for j in range(5):
                    if (adj[psw[i]] >> psw[j]) & 1:
                        sw[i] |= (1 << j)
            c1 = canonical_form(adj, 5, fixed=2); c2 = canonical_form(sw, 5, fixed=2)
            rep = min(c1, c2); pair_flags_5.add(rep); pair_tmp[c1] = rep
    pair_list = sorted(pair_flags_5); pair_idx = {c: i for i, c in enumerate(pair_list)}
    pair_map = {c1: pair_idx[rep] for c1, rep in pair_tmp.items()}
    DEG_PR_mat = [[0] * N7 for _ in range(len(pair_list))]

    idx5 = {c: i for i, c in enumerate(tf[5])}
    P_H5 = [[0] * N7 for _ in range(len(tf[5]))]; E_H5 = [[0] * N7 for _ in range(len(tf[5]))]
    idx3 = {c: i for i, c in enumerate(tf[3])}
    P_H3 = [[0] * N7 for _ in range(3)]; E_H3 = [[0] * N7 for _ in range(3)]; EE_H3 = [[0] * N7 for _ in range(3)]

    for g in range(N7):
        am = adjs[g]
        for a in range(7):
            aa = am[a]
            rem_a = [v for v in range(7) if v != a]
            for z in rem_a:
                rem = tuple(v for v in rem_a if v != z)
                c = canon_raw(induced_code_masks(am, (a,) + rem), 6, 1)
                DEG6_mat[k1_f6_idx[c]][g] += (2 - 5 * ((aa >> z) & 1))
            for z1 in rem_a:
                w1 = 2 - 5 * ((aa >> z1) & 1)
                for z2 in rem_a:
                    if z2 == z1:
                        continue
                    rem = tuple(v for v in rem_a if v != z1 and v != z2)
                    c = canon_raw(induced_code_masks(am, (a,) + rem), 5, 1)
                    DEG_Q1_mat[k1_f5_idx[c]][g] += w1 * (2 - 5 * ((aa >> z2) & 1))
            for b in rem_a:
                ab = am[b]
                rem_ab = [v for v in rem_a if v != b]
                for z1 in rem_ab:
                    w1 = 2 - 5 * ((aa >> z1) & 1)
                    for z2 in rem_ab:
                        if z2 == z1:
                            continue
                        rem = tuple(v for v in rem_ab if v != z1 and v != z2)
                        c = canon_raw(induced_code_masks(am, (a, b) + rem), 5, 2)
                        DEG_PR_mat[pair_map[c]][g] += w1 * (2 - 5 * ((ab >> z2) & 1))
        for s5 in itertools.combinations(range(7), 5):
            r2 = [v for v in range(7) if v not in s5]
            k = idx5[canon_raw(induced_code_masks(am, s5), 5, 0)]
            P_H5[k][g] += 1; E_H5[k][g] += (am[r2[0]] >> r2[1]) & 1
        for s3 in itertools.combinations(range(7), 3):
            r4 = [v for v in range(7) if v not in s3]
            m = idx3[canon_raw(induced_code_masks(am, s3), 3, 0)]
            for (a, b), (c, d) in [((r4[0], r4[1]), (r4[2], r4[3])),
                                   ((r4[0], r4[2]), (r4[1], r4[3])),
                                   ((r4[0], r4[3]), (r4[1], r4[2]))]:
                e1 = (am[a] >> b) & 1; e2 = (am[c] >> d) & 1
                P_H3[m][g] += 2; E_H3[m][g] += (e1 + e2); EE_H3[m][g] += 2 * e1 * e2

    alg = {
        "NE_vec": PureTensor(NE_vec, (4, 4, N7)),
        "P3_vec": PureTensor(P3_vec, (6, 6, N7)),
        "DEG6_mat": PureTensor(DEG6_mat, (len(DEG6_mat), N7)), "DEG6_den": 5 * 7 * 6,
        "DEG_Q1_mat": PureTensor(DEG_Q1_mat, (len(DEG_Q1_mat), N7)), "DEG_Q1_den": 25 * 7 * 6 * 5,
        "DEG_PR_mat": PureTensor(DEG_PR_mat, (len(DEG_PR_mat), N7)), "DEG_PR_den": 25 * 7 * 6 * 5 * 4,
        "P_H5": PureTensor(P_H5, (len(P_H5), N7)), "E_H5": PureTensor(E_H5, (len(E_H5), N7)), "DEN_H5": comb(7, 5),
        "P_H3": PureTensor(P_H3, (3, N7)), "E_H3": PureTensor(E_H3, (3, N7)), "EE_H3": PureTensor(EE_H3, (3, N7)), "DEN_H3": 210,
        "std_blocks": std_blocks,
        "loc_blocks": loc_blocks,
    }
    for wk in ("sD", "sA0", "sB", "sC"):
        alg[f"IP2W_{wk}"] = PureTensor(IP2W[wk], (5, 6, N7))
    print(f"[pure-algebra] Built ALL 107 TF7 graphs & exact integer tensors from scratch in {time.time() - t0:.2f}s (ZERO numpy)!", flush=True)
    return alg


def check_against_npz():
    import numpy as np
    alg = build_exact_algebra_pure()
    z2 = np.load("flag7_v2_cache.npz", allow_pickle=False)
    z5 = np.load("flag7_v5_ip2w.npz", allow_pickle=False)
    for k in ("NE_vec", "P3_vec", "DEG6_mat", "DEG_Q1_mat", "DEG_PR_mat", "P_H5", "E_H5", "P_H3", "E_H3", "EE_H3"):
        assert np.array_equal(np.array(alg[k].data, dtype=np.int64), z2[k]), f"Mismatch in {k}!"
    for k in ("DEG6_den", "DEG_Q1_den", "DEG_PR_den", "DEN_H5", "DEN_H3"):
        assert alg[k] == int(z2[k]), f"Denom mismatch in {k}!"
    for i, (M, den) in enumerate(alg["std_blocks"]):
        assert den == int(z2[f"std_den_{i}"]) and np.array_equal(np.array(M.data, dtype=np.int64), z2[f"std_M_{i}"]), f"std[{i}] mismatch!"
    for i, (M, den) in enumerate(alg["loc_blocks"]):
        assert den == int(z2[f"loc_den_{i}"]) and np.array_equal(np.array(M.data, dtype=np.int64), z2[f"loc_M_{i}"]), f"loc[{i}] mismatch!"
    for wk in ("sD", "sA0", "sB", "sC"):
        assert np.array_equal(np.array(alg[f"IP2W_{wk}"].data, dtype=np.int64), z5[f"IP2W_{wk}"]), f"IP2W_{wk} mismatch!"
    print("[BIT-EXACT MATCH] 100% IDENTICAL to flag7_v2_cache.npz and flag7_v5_ip2w.npz!")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--check-npz", action="store_true")
    args = ap.parse_args()
    if args.check_npz:
        check_against_npz()
    else:
        build_exact_algebra_pure()
