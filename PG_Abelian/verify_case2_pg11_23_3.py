#!/usr/bin/env python3
"""
Unified Exact Zero-Float64 Certifier for Case 2 of De Winter-Kamischke-Neubert-Wang (arXiv:2007.14115):
Non-existence of rigid-type partial geometry pg(11, 23, 3) with abelian Singer group G (|G| = 1024 = 2^10).

Covers all p(10) = 42 abelian groups of order 1024 across 5 deterministic, zero-float64 modules:
- Module A (27 groups): Pure algebraic theorems (Thms 1-5a) + finite exact checks (C_4^5, (3,3,1,1,1,1), (3,2,2,2,1)).
- Module B ( 6 groups): Involution-free PDS linear 0-1 CP-SAT (linearization_level=0, 1 worker) for exp=32 and (4,4,1,1).
- Module C ( 4 groups): Thm 6 (C_4^3 even-multiplicity) + exact int64 lifts on C_8 x C_4^3 ((3,3,2,2),(4,2,2,2)) and C_8^3 ((4,3,3),(3,3,3,1)).
- Module D ( 4 groups): Order-8 quotients with C_2 factors: D1=(3,3,2,1,1), D2=(4,2,2,1,1), D3=(4,3,2,1), D4=(4,3,1,1,1).
  (Both D4a tuples and D4b C_2^5 orbits are derived dynamically from scratch; zero hardcoded lists.)
- Module E ( 1 group ): Order-16 Z[zeta_16] exact integer certification for (4,4,2) = C_16^2 x C_4.

Usage:
  python3 verify_case2_pg11_23_3.py --module all
  python3 verify_case2_pg11_23_3.py --module A   # or B, C, D1, D2, D3, D4a, D4b, E1, E2, E3, E3a, E3b
"""
import argparse
import sys
import time
from collections import Counter
from itertools import permutations, product
import numpy as np
import sympy as sp
from ortools.sat.python import cp_model

# ============================================================================
# Shared Exact Integer Utilities (zero float64)
# ============================================================================
S1_BENT = [3, 7, 11, 12, 13, 14]  # {x in F_2^4 : x0*x1 + x2*x3 == 1}


def dot(a, b):
    return bin(a & b).count("1") & 1


def popcnt(x):
    return bin(x).count("1")


def partitions(n, max_val=None):
    if max_val is None:
        max_val = n
    if n == 0:
        return [()]
    return [(i,) + p for i in range(min(n, max_val), 0, -1) for p in partitions(n - i, i)]


def rank_f2(mat):
    basis = {}
    for row in mat:
        m = sum((1 << j) for j, v in enumerate(row) if v)
        while m:
            p = m.bit_length() - 1
            if p in basis:
                m ^= basis[p]
            else:
                basis[p] = m
                break
    return len(basis)


def new_exact_solver(enumerate_all=False):
    s = cp_model.CpSolver()
    s.parameters.num_search_workers = 1
    s.parameters.linearization_level = 0
    if enumerate_all:
        s.parameters.enumerate_all_solutions = True
    return s


def verify_ord8_equivalence():
    """Verify exact equivalence on {-3..3}^4: (r != 1 & r+s <= 8 & r-s <= 8) <=> |alpha|^2 + |beta|^2 in {0, 8}."""
    by_rs = set()
    for a0, a1, a2, a3 in product(range(-2, 3), repeat=4):
        r = a0*a0 + a1*a1 + a2*a2 + a3*a3
        if r <= 8:
            s = a1*(a0 + a2) + a3*(a2 - a0)
            by_rs.add((r, s))
    allowed = {(r, s) for (r, s) in by_rs if (8 - r, -s) in by_rs} | {(0, 0)}
    for a0, a1, a2, a3 in product(range(-3, 4), repeat=4):
        r = a0*a0 + a1*a1 + a2*a2 + a3*a3
        s = a1*(a0 + a2) + a3*(a2 - a0)
        assert ((r != 1) and (r + s <= 8) and (r - s <= 8)) == ((r, s) in allowed)


def verify_ord16_identities():
    """Verify exact Z[X]/(X^8+1) norm identity and integer brackets for 10^4 * eta_j."""
    X = sp.Symbol("X")
    phi16 = X**8 + 1

    def red(poly):
        return sp.rem(sp.expand(poly), phi16, X)

    def ipow(k):
        k %= 16
        if k == 0:
            return sp.Integer(1)
        if k < 8:
            return X**k
        if k == 8:
            return sp.Integer(-1)
        return -X**(k - 8)

    eta1, eta2, eta3 = red(ipow(1) + ipow(-1)), red(ipow(2) + ipow(-2)), red(ipow(3) + ipow(-3))
    cs = sp.symbols("c0:8")
    c0, c1, c2, c3, c4, c5, c6, c7 = cs
    P = sum(cs[j] * ipow(j) for j in range(8))
    Pc = sum(cs[j] * ipow(-j) for j in range(8))
    u0 = sum(x*x for x in cs)
    u1 = c0*c1 + c1*c2 + c2*c3 + c3*c4 + c4*c5 + c5*c6 + c6*c7 - c7*c0
    u2 = c0*c2 + c1*c3 + c2*c4 + c3*c5 + c4*c6 + c5*c7 - c6*c0 - c7*c1
    u3 = c0*c3 + c1*c4 + c2*c5 + c3*c6 + c4*c7 - c5*c0 - c6*c1 - c7*c2
    assert red(P * Pc - (u0 + u1*eta1 + u2*eta2 + u3*eta3)) == 0
    assert red(ipow(3)+ipow(-3)-eta3) == 0 and red(ipow(6)+ipow(-6)+eta2) == 0 and red(ipow(9)+ipow(-9)+eta1) == 0
    assert red(ipow(5)+ipow(-5)+eta3) == 0 and red(ipow(10)+ipow(-10)+eta2) == 0 and red(ipow(15)+ipow(-15)-eta1) == 0
    assert red(ipow(7)+ipow(-7)+eta1) == 0 and red(ipow(14)+ipow(-14)-eta2) == 0 and red(ipow(21)+ipow(-21)+eta3) == 0
    # Exact integer brackets (zero float64):
    assert 14142**2 < 2 * 10**8 < 14143**2
    assert 18477**2 < 2 * 10**8 + 14142 * 10**4 and 18478**2 > 2 * 10**8 + 14143 * 10**4
    assert 7653**2 < 2 * 10**8 - 14143 * 10**4 and 7654**2 > 2 * 10**8 - 14142 * 10**4


def get_lifts_3d_np(pts, coeffs_16, anchor_idxs, is_diag=False):
    npts = len(pts)
    M = np.zeros((16, 4, npts), dtype=np.int64)
    for ci, (c0, c1, c2) in enumerate(coeffs_16):
        for i, (e, _) in enumerate(pts):
            ph = (c0*e[0] + c1*e[1] + c2*e[2]) & 7
            M[ci, ph & 3, i] = 1 if ph < 4 else -1
    opts = []
    for i, (_, m) in enumerate(pts):
        if (not is_diag) and (i in anchor_idxs):
            opts.append(list(range(m % 2, m + 1, 2)))
        elif is_diag and (i in anchor_idxs) and m == 1:
            opts.append([1])
        else:
            opts.append(list(range(-m, m + 1, 2)))
    S = np.array(list(product(*opts)), dtype=np.int64)
    A = (S @ M.reshape(64, npts).T).reshape(-1, 16, 4) >> 1
    a0, a1, a2, a3 = A[:, :, 0], A[:, :, 1], A[:, :, 2], A[:, :, 3]
    rv = a0*a0 + a1*a1 + a2*a2 + a3*a3
    sv = a1*(a0 + a2) + a3*(a2 - a0)
    return S[np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1)]


def compat_2way_all(pts, L0, L1, Ld):
    ms = [m for _, m in pts]
    m1_idx = [i for i, m in enumerate(ms) if m == 1]
    by_m1 = {}
    for row in Ld:
        by_m1.setdefault(tuple(int(row[i]) for i in m1_idx), []).append(row)
    out = []
    for s0 in L0:
        for s1 in L1:
            cands = by_m1.get(tuple(int(s0[i]*s1[i]) for i in m1_idx))
            if not cands:
                continue
            for d in cands:
                ok = True
                vt = []
                for i in range(len(ms)):
                    m = ms[i]; a = int(s0[i]); b = int(s1[i]); c = int(d[i])
                    v00 = m + a + b + c; v04 = m + a - b - c; v40 = m - a + b - c; v44 = m - a - b + c
                    if v00 < 0 or v04 < 0 or v40 < 0 or v44 < 0 or (v00 & 3) != 0:
                        ok = False; break
                    vt.append((v00 >> 2, v04 >> 2, v40 >> 2, v44 >> 2))
                if ok:
                    out.append(vt)
    return out


def check_ord16_lift_np(lpts, coeffs_32, basis_pts):
    b_idx = set()
    for bp in basis_pts:
        for i, el in enumerate(lpts):
            if (el[0] & 1, el[1] & 1, el[2] & 1) == bp:
                b_idx.add(i); break
    assert len(b_idx) == 4
    M = np.zeros((32, 8, 12), dtype=np.int64)
    for ci, (c0, c1, c2) in enumerate(coeffs_32):
        for i, el in enumerate(lpts):
            ph = (c0*el[0] + c1*el[1] + c2*el[2]) & 15
            M[ci, ph & 7, i] = 1 if ph < 8 else -1
    opts = [[1] if i in b_idx else [-1, 1] for i in range(12)]
    S = np.array(list(product(*opts)), dtype=np.int64)
    C = (S @ M.reshape(256, 12).T).reshape(-1, 32, 8)
    c0, c1, c2, c3, c4, c5, c6, c7 = [C[:, :, k] for k in range(8)]
    u0 = c0*c0 + c1*c1 + c2*c2 + c3*c3 + c4*c4 + c5*c5 + c6*c6 + c7*c7
    ok = np.all(u0 <= 32, axis=1)
    if not np.any(ok):
        return 0
    C = C[ok]; u0 = u0[ok]
    c0, c1, c2, c3, c4, c5, c6, c7 = [C[:, :, k] for k in range(8)]
    u1 = c0*c1 + c1*c2 + c2*c3 + c3*c4 + c4*c5 + c5*c6 + c6*c7 - c7*c0
    u2 = c0*c2 + c1*c3 + c2*c4 + c3*c5 + c4*c6 + c5*c7 - c6*c0 - c7*c1
    u3 = c0*c3 + c1*c4 + c2*c5 + c3*c6 + c4*c7 - c5*c0 - c6*c1 - c7*c2
    err = np.abs(u1) + np.abs(u2) + np.abs(u3)
    s1 = 10000*u0 + 18478*u1 + 14143*u2 +  7654*u3 - err
    s3 = 10000*u0 +  7654*u1 - 14143*u2 - 18478*u3 - err
    s5 = 10000*u0 -  7654*u1 - 14143*u2 + 18478*u3 - err
    s7 = 10000*u0 - 18478*u1 + 14143*u2 -  7654*u3 - err
    return int(np.sum(np.all((s1 <= 320000) & (s3 <= 320000) & (s5 <= 320000) & (s7 <= 320000), axis=1)))


def enumerate_C4_3_sols(prof_dict, basis_pts, extra_constraints=None, c_anchor_filter=None):
    model = cp_model.CpModel()
    vars_list = []
    by_coset = {}
    for (b0, b1, b2), cnt in prof_dict.items():
        if cnt == 0:
            continue
        grp = []
        anc = []
        for k0, k1, k2 in product([0, 1], repeat=3):
            elem = (b0 + 2*k0, b1 + 2*k1, b2 + 2*k2)
            v = model.NewIntVar(0, cnt, "")
            vars_list.append((elem, v))
            grp.append(v)
            if (b0, b1, b2) in basis_pts:
                if c_anchor_filter is None:
                    if (k0, k1, k2) == (0, 0, 0):
                        anc.append(v)
                elif c_anchor_filter((b0, b1, b2), (k0, k1, k2)):
                    anc.append(v)
        model.Add(sum(grp) == cnt)
        by_coset[(b0, b1, b2)] = grp
        if anc:
            model.Add(sum(anc) >= 1)
    if extra_constraints is not None:
        extra_constraints(model, vars_list, by_coset)
    for c0, c1, c2 in product(range(4), repeat=3):
        if next((c for c in (c0, c1, c2) if c & 1), None) != 1:
            continue
        re_t, im_t = [], []
        for (e0, e1, e2), v in vars_list:
            ph = (c0*e0 + c1*e1 + c2*e2) & 3
            if ph == 0: re_t.append(v)
            elif ph == 2: re_t.append(-v)
            elif ph == 1: im_t.append(v)
            else: im_t.append(-v)
        ac = model.NewIntVar(-1, 1, ""); bc = model.NewIntVar(-1, 1, "")
        model.Add(sum(re_t) == 4 * ac); model.Add(sum(im_t) == 4 * bc)
    sols = []

    class CB(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            sols.append(tuple((e, self.Value(v)) for e, v in vars_list if self.Value(v) > 0))

    s = new_exact_solver(enumerate_all=True)
    st = s.Solve(model, CB())
    assert st == cp_model.OPTIMAL
    return sols


# ============================================================================
# MODULE A: Pure Algebraic Theorems + Finite Exact Checks (27 groups)
# ============================================================================
def run_module_A():
    t0 = time.time()
    print("[Module A] Verifying algebraic theorems, Z[zeta_8], Z[zeta_16], and 27 groups...")
    verify_ord8_equivalence()
    verify_ord16_identities()

    # 1. Bent quadratic form distance on F_2^4 (full space & all 15 affine hyperplanes)
    h = [(((psi & 1) & ((psi >> 1) & 1)) ^ (((psi >> 2) & 1) & ((psi >> 3) & 1))) for psi in range(16)]
    min_full = min(sum(1 for psi in range(16) if h[psi] != (dot(v, psi) ^ c)) for v in range(16) for c in (0, 1))
    assert min_full == 6, f"Expected bent distance 6, got {min_full}"
    min_hyp = min(
        sum(1 for psi in range(16) if dot(e, psi) == 1 and h[psi] != (dot(v, psi) ^ c))
        for e in range(1, 16) for v in range(16) for c in (0, 1)
    )
    assert min_hyp == 2, f"Expected hyperplane distance 2, got {min_hyp}"

    # 2. Verify C_2^4 m=15 cannot contain a '3' (lin=0), hence C_2^5 m=31 is impossible!
    H16 = [[1 if dot(c, x) == 0 else -1 for x in range(16)] for c in range(16)]
    for prof in [(3, 3, 1, 1, 1, 1, 1, 1), (3, 2, 2, 2, 1, 1, 1)]:
        m = cp_model.CpModel()
        a = [m.NewIntVar(0, 3, "") for _ in range(16)]
        m.Add(sum(a) == 12); m.Add(a[0] == 3)
        cnts = Counter(prof)
        for val in (1, 2, 3):
            inds = []
            for x in range(16):
                b = m.NewBoolVar("")
                m.Add(a[x] == val).OnlyEnforceIf(b)
                m.Add(a[x] != val).OnlyEnforceIf(b.Not())
                inds.append(b)
            m.Add(sum(inds) == cnts.get(val, 0))
        for chi in range(1, 16):
            b = m.NewBoolVar("")
            m.Add(sum(H16[chi][x] * a[x] for x in range(16)) == 8 * b - 4)
        assert new_exact_solver().Solve(m) == cp_model.INFEASIBLE

    # 3. Verify (3,3,1,1,1,1) block-sign impossibility on G/4G = C_4^2 x C_2^4
    K1, K2 = [0, 1, 2, 3], [0, 4, 8, 12]
    B01, B10 = [(0, 1), (0, 3), (2, 1), (2, 3)], [(1, 0), (1, 2), (3, 0), (3, 2)]

    def block_im(B, K, c_list):
        out = []
        for c in c_list:
            pts = [y ^ c for y in K]
            for perm in permutations(pts):
                vec = []
                for a_d, b_d in [(1, 1), (1, 3)]:
                    for z in range(1, 16):
                        im = 0
                        for (x1, x2), y in zip(B, perm):
                            ph = (a_d*x1 + b_d*x2) & 3
                            sg = -1 if dot(z, y) else 1
                            if ph == 1: im += sg
                            elif ph == 3: im -= sg
                        vec.append(im // 4)
                out.append(vec)
        return out

    V1, V2 = block_im(B01, K1, [0]), block_im(B10, K2, [0, 1, 2, 3])
    assert all(any(abs(v1[k] + v2[k]) > 1 for k in range(30)) for v1 in V1 for v2 in V2)

    all42 = partitions(10)
    modA = [p for p in all42 if (len(p) >= 7 or p[0] >= 6 or (p[0] + len(p) > 9)
            or (len(p) == 6 and sum(1 for e in p if e >= 2) > 2)
            or p in ((3, 3, 1, 1, 1, 1), (2, 2, 2, 2, 2), (3, 2, 2, 2, 1)))]
    assert len(modA) == 27
    print(f"[Module A] PASS: 27/27 groups certified ({time.time()-t0:.2f}s).")


# ============================================================================
# MODULE B: Involution-Free PDS Linear 0-1 CP-SAT (lin=0, 6 groups)
# ============================================================================
def run_module_B():
    t0 = time.time()
    print("[Module B] Certifying 5 exp=32 groups + (4,4,1,1) via exact CP-SAT (lin=0)...")

    def check_pds(p, add_thms=False):
        t1 = time.time()
        mods = [1 << e for e in p]; exp = 1 << p[0]; r = len(p)
        odd_mults = list(range(1, exp, 2))
        seen = set(); orbits = []; orb_map = {}
        for elem in product(*[range(m) for m in mods]):
            if all(x == 0 for x in elem) or elem in seen:
                continue
            orb = set(tuple((u * x) % m for x, m in zip(elem, mods)) for u in odd_mults)
            idx = len(orbits)
            for e in orb:
                seen.add(e); orb_map[e] = idx
            ord_e = max((m >> ((x & -x).bit_length() - 1)) for x, m in zip(elem, mods) if x != 0)
            orbits.append((elem, ord_e, len(orb)))
        orbs_ge4 = [o for o in orbits if o[1] >= 4]

        def ram(cr, gr, go):
            ph = sum(c * g * (exp // m) for c, g, m in zip(cr, gr, mods)) % exp
            return (go >> 1) if ph == 0 else (-(go >> 1) if ph == (exp >> 1) else 0)

        m = cp_model.CpModel()
        x = [m.NewBoolVar("") for _ in orbs_ge4]
        y = [m.NewBoolVar("") for _ in orbits]
        m.Add(sum(o[2] * x[i] for i, o in enumerate(orbs_ge4)) == 264)
        m.Add(sum(o[2] * y[j] for j, o in enumerate(orbits)) == 759)
        if add_thms:
            target_e = 1 << (8 - r)
            by_cos = {}
            for j, (rep, o, sz) in enumerate(orbits):
                by_cos.setdefault(tuple(v & 1 for v in rep), []).append((j, sz))
            for cos, items in by_cos.items():
                m.Add(sum(sz * (1 - y[j]) for j, sz in items) == (target_e if any(cos) else 8 + target_e))
            for j, (rep, o, sz) in enumerate(orbits):
                if o >= 8:
                    e = o.bit_length() - 1
                    chain = []; cur = rep
                    for _ in range(e):
                        chain.append(orb_map[cur])
                        cur = tuple((2 * v) % md for v, md in zip(cur, mods))
                    m.Add(y[chain[0]] + y[chain[-1]] >= 1)
                    m.Add(sum(y[idx] for idx in chain) >= e - 2)
                if o == 2 and all((v == 0 or p[i] >= 3) for i, v in enumerate(rep)):
                    m.Add(y[j] == 1)
            V_elems = [rep for rep, o, _ in orbits if o == 2]
            W_basis = [tuple((1 << (e - 1)) if j == i else 0 for j in range(r)) for i, e in enumerate(p) if e >= 2]
            for w in W_basis:
                jw = orb_map[w]
                for v in V_elems:
                    if v == w:
                        continue
                    vw = tuple((a + b) % md for a, b, md in zip(v, w, mods))
                    aux = m.NewBoolVar("")
                    m.Add(y[orb_map[vw]] + y[orb_map[v]] + y[jw] == 1 + 2 * aux)
        for j, (cr, co, cs) in enumerate(orbits):
            m.Add(sum(rv * x[i] for i, (gr, go, gs) in enumerate(orbs_ge4) if (rv := ram(cr, gr, go)) != 0) == -24 + 32 * y[j])
        orb_ge4_idx = {o[0]: i for i, o in enumerate(orbs_ge4)}
        for gr, go, gs in orbits:
            t = [rv * y[j] for j, (cr, co, cs) in enumerate(orbits) if (rv := ram(gr, cr, co)) != 0]
            if go == 2:
                m.Add(9 + sum(t) == 0)
            else:
                m.Add(9 + sum(t) == 32 * x[orb_ge4_idx[gr]])
        s = new_exact_solver()
        st = s.Solve(m)
        assert st == cp_model.INFEASIBLE, f"Expected INFEASIBLE for {p}"
        print(f"  {str(p):14s}: INFEASIBLE ({time.time()-t1:.2f}s, br={s.NumBranches()})")

    for p in [(5, 5), (5, 4, 1), (5, 3, 2), (5, 3, 1, 1), (5, 2, 2, 1)]:
        check_pds(p, add_thms=False)
    check_pds((4, 4, 1, 1), add_thms=True)
    print(f"[Module B] PASS: 6/6 groups certified ({time.time()-t0:.2f}s).")


# ============================================================================
# MODULE C: Thm 6 (C_4^3 Parity) + C_8 x C_4^3 + C_8^3 (4 groups)
# ============================================================================
def run_module_C():
    t0 = time.time()
    print("[Module C] Certifying Thm 6 + (3,3,2,2), (4,2,2,2), (4,3,3), (3,3,3,1)...")

    # C1. Theorem 6: P1=(5,1^7) and P3=(3,3,1^6) do not lift to C_4^3
    p1 = {(b0, b1, b2): (5 if (b0, b1, b2) == (0, 0, 0) else 1) for b0, b1, b2 in product([0, 1], repeat=3)}
    p3 = {(b0, b1, b2): (3 if (b0, b1) == (0, 0) else 1) for b0, b1, b2 in product([0, 1], repeat=3)}
    for prof, anc_pt, name in [(p1, (0, 0, 1), "P1"), (p3, (0, 1, 0), "P3")]:
        m = cp_model.CpModel()
        vlist = []
        for (b0, b1, b2), cnt in prof.items():
            grp = []
            for k0, k1, k2 in product([0, 1], repeat=3):
                v = m.NewIntVar(0, cnt, "")
                vlist.append(((b0 + 2*k0, b1 + 2*k1, b2 + 2*k2), v))
                grp.append(v)
            m.Add(sum(grp) == cnt)
            if (b0, b1, b2) == anc_pt:
                m.Add(grp[0] == 1)
        for c0, c1, c2 in product(range(4), repeat=3):
            if next((c for c in (c0, c1, c2) if c & 1), None) != 1:
                continue
            re_t, im_t = [], []
            for (e0, e1, e2), v in vlist:
                ph = (c0*e0 + c1*e1 + c2*e2) & 3
                if ph == 0: re_t.append(v)
                elif ph == 2: re_t.append(-v)
                elif ph == 1: im_t.append(v)
                else: im_t.append(-v)
            ac = m.NewIntVar(-1, 1, ""); bc = m.NewIntVar(-1, 1, "")
            m.Add(sum(re_t) == 4 * ac); m.Add(sum(im_t) == 4 * bc)
        assert new_exact_solver().Solve(m) == cp_model.INFEASIBLE, f"Thm 6 failed on {name}"
    print(f"  Thm 6 (C_4^3 parity P1, P3): INFEASIBLE ({time.time()-t0:.2f}s)")

    # C2. (3,3,2,2) and (4,2,2,2): 2*S_1 on C_8 x C_4^3 -> 10 orbits x 2048 states = 0/20480
    t1 = time.time()
    psi_sides = {}
    for psi in range(1, 16):
        s0 = [u for u in S1_BENT if dot(psi, u) == 0]
        s1 = [u for u in S1_BENT if dot(psi, u) == 1]
        psi_sides[psi] = (tuple(s0), tuple(s1)) if len(s0) == 2 else (tuple(s1), tuple(s0))
    idx_of = {u: i for i, u in enumerate(S1_BENT)}
    rows = []
    for psi, (minor, _) in psi_sides.items():
        i1, i2 = idx_of[minor[0]], idx_of[minor[1]]
        mk = 0
        for bit in range(4):
            if (psi >> bit) & 1:
                mk |= (1 << (4*i1 + bit)) | (1 << (4*i2 + bit))
        rows.append(mk)
    for bit in range(4):
        rows.append(sum(1 << (4*i + bit) for i in range(6)))
    basis = {}
    for mk in rows:
        while mk:
            p = mk.bit_length() - 1
            if p in basis: mk ^= basis[p]
            else: basis[p] = mk; break
    rref = dict(basis)
    for p in sorted(rref):
        for q in sorted(rref):
            if q != p and ((rref[q] >> p) & 1):
                rref[q] ^= rref[p]
    fvars = [v for v in range(24) if v not in rref]
    surv_c44 = []
    for fm in range(1 << len(fvars)):
        vec = 0
        for j, fv in enumerate(fvars):
            if (fm >> j) & 1:
                vec |= (1 << fv)
        for p, bm in rref.items():
            if popcnt(bm & vec) & 1:
                vec |= (1 << p)
        ds = tuple((vec >> (4*i)) & 15 for i in range(6))
        if all(sum(1 for u in maj if dot(psi, ds[idx_of[u]]) == 0) in (0, 2) for psi, (_, maj) in psi_sides.items()):
            surv_c44.append(ds)
    assert len(surv_c44) == 252

    def apply_A(rA, x):
        return sum((1 << r) for r in range(4) if dot(rA[r], x))

    gl3 = [(r1, r2, r3) for r1 in range(1, 8) for r2 in range(1, 8) if r2 != r1
           for r3 in range(1, 8) if r3 not in (r1, r2, r1 ^ r2)]
    stab = []
    S1_set = set(S1_BENT)
    for r1, r2, r3 in gl3:
        for c0b in range(8):
            rA = (1, (r1 << 1) | (c0b & 1), (r2 << 1) | ((c0b >> 1) & 1), (r3 << 1) | ((c0b >> 2) & 1))
            im0 = [apply_A(rA, u) for u in S1_BENT]
            for t in range(16):
                if all((v ^ t) in S1_set for v in im0):
                    stab.append(([idx_of[v ^ t] for v in im0], [apply_A(rA, x) for x in range(16)]))
    seen_d = set(); d_orbits = []
    for ds in surv_c44:
        if ds in seen_d:
            continue
        orb = set()
        for perm, dmap in stab:
            nd = [0] * 6
            for i in range(6):
                nd[perm[i]] = dmap[ds[i]]
            orb.add(tuple(nd))
        seen_d.update(orb); d_orbits.append(ds)
    assert len(d_orbits) == 10
    assert rank_f2([[1, S1_BENT[i]&1, (S1_BENT[i]>>1)&1, (S1_BENT[i]>>2)&1, (S1_BENT[i]>>3)&1] for i in [0, 1, 2, 3, 5]]) == 5
    chars64 = list(product(range(4), repeat=3))
    for ds in d_orbits:
        for r4 in range(16):
            rs = [0, 0, 0, 0, r4, 0]
            for a4 in range(2):
                a_arr = [0, 0, 0, 0, a4, 0]
                p_pts = [((S1_BENT[i]&1)+2*(rs[i]&1)+4*a_arr[i], ((S1_BENT[i]>>1)&1)+2*((rs[i]>>1)&1),
                          ((S1_BENT[i]>>2)&1)+2*((rs[i]>>2)&1), ((S1_BENT[i]>>3)&1)+2*((rs[i]>>3)&1)) for i in range(6)]
                q_base = [((S1_BENT[i]&1)+2*((rs[i]^ds[i])&1), ((S1_BENT[i]>>1)&1)+2*(((rs[i]^ds[i])>>1)&1),
                           ((S1_BENT[i]>>2)&1)+2*(((rs[i]^ds[i])>>2)&1), ((S1_BENT[i]>>3)&1)+2*(((rs[i]^ds[i])>>3)&1)) for i in range(6)]
                for bmask in range(64):
                    ok = True
                    for c1, c2, c3 in chars64:
                        sl0 = sl1 = sl2 = sl3 = 0
                        for i in range(6):
                            pe = p_pts[i]
                            ph = (pe[0] + 2*(c1*pe[1] + c2*pe[2] + c3*pe[3])) & 7
                            if ph == 0: sl0 += 1
                            elif ph == 1: sl1 += 1
                            elif ph == 2: sl2 += 1
                            elif ph == 3: sl3 += 1
                            elif ph == 4: sl0 -= 1
                            elif ph == 5: sl1 -= 1
                            elif ph == 6: sl2 -= 1
                            else: sl3 -= 1
                            qe = q_base[i]
                            ph2 = (qe[0] + (4 if (bmask >> i) & 1 else 0) + 2*(c1*qe[1] + c2*qe[2] + c3*qe[3])) & 7
                            if ph2 == 0: sl0 += 1
                            elif ph2 == 1: sl1 += 1
                            elif ph2 == 2: sl2 += 1
                            elif ph2 == 3: sl3 += 1
                            elif ph2 == 4: sl0 -= 1
                            elif ph2 == 5: sl1 -= 1
                            elif ph2 == 6: sl2 -= 1
                            else: sl3 -= 1
                        a0, a1, a2, a3 = sl0 >> 1, sl1 >> 1, sl2 >> 1, sl3 >> 1
                        rv = a0*a0 + a1*a1 + a2*a2 + a3*a3
                        if rv > 8 or rv == 1:
                            ok = False; break
                        sv = a1*(a0 + a2) + a3*(a2 - a0)
                        if rv + sv > 8 or rv - sv > 8:
                            ok = False; break
                    assert not ok
    print(f"  (3,3,2,2) & (4,2,2,2) on C_8 x C_4^3: 0/20480 survive ({time.time()-t1:.2f}s)")

    # C3. (4,3,3) and (3,3,3,1): P2 on C_8^3 -> 0 triples!
    t2 = time.time()
    p2 = {(b0, b1, b2): (4 if (b0, b1, b2) == (0, 0, 0) else (2 if b2 == 1 else 0)) for b0, b1, b2 in product([0, 1], repeat=3)}
    basis_p2 = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 1)]
    sols_p2 = enumerate_C4_3_sols(p2, basis_p2)
    assert len(sols_p2) == 2458
    c_0   = [(1, 2*ca, 2*cb) for ca in range(4) for cb in range(4)]
    c_1   = [(2*ca, 1, 2*cb) for ca in range(4) for cb in range(4)]
    c_2   = [(2*ca, 2*cb, 1) for ca in range(4) for cb in range(4)]
    c_01  = [(1, co, 2*cb) for co in (1, 3, 5, 7) for cb in range(4)]
    c_02  = [(1, 2*ca, co) for co in (1, 3, 5, 7) for ca in range(4)]
    c_12  = [(2*ca, 1, co) for co in (1, 3, 5, 7) for ca in range(4)]
    c_012 = [(1, c1o, c2o) for c1o in (1, 3, 5, 7) for c2o in (1, 3, 5, 7)]
    c888_hits = 0
    for s in sols_p2:
        anc = {i for i, (e, _) in enumerate(s) if e in basis_p2}
        L0 = get_lifts_3d_np(s, c_0, anc, False)
        if len(L0) == 0: continue
        L1 = get_lifts_3d_np(s, c_1, anc, False)
        if len(L1) == 0: continue
        L2 = get_lifts_3d_np(s, c_2, anc, False)
        if len(L2) == 0: continue
        L01 = get_lifts_3d_np(s, c_01, anc, True)
        if len(L01) == 0 or not compat_2way_all(s, L0, L1, L01): continue
        L02 = get_lifts_3d_np(s, c_02, anc, True)
        if len(L02) == 0 or not compat_2way_all(s, L0, L2, L02): continue
        L12 = get_lifts_3d_np(s, c_12, anc, True)
        if len(L12) == 0 or not compat_2way_all(s, L1, L2, L12): continue
        L012 = get_lifts_3d_np(s, c_012, anc, True)
        if len(L012) == 0: continue
        assert all(m == 1 for _, m in s)
        s01 = set(map(tuple, L01)); s02 = set(map(tuple, L02))
        s12 = set(map(tuple, L12)); s012 = set(map(tuple, L012))
        for r0 in L0:
            for r1 in L1:
                p01 = tuple(int(r0[i]*r1[i]) for i in range(12))
                if p01 not in s01: continue
                for r2 in L2:
                    if tuple(int(r0[i]*r2[i]) for i in range(12)) not in s02: continue
                    if tuple(int(r1[i]*r2[i]) for i in range(12)) not in s12: continue
                    if tuple(int(p01[i]*r2[i]) for i in range(12)) in s012:
                        c888_hits += 1
    assert c888_hits == 0
    print(f"  (4,3,3) & (3,3,3,1) on C_8^3: 0/2458 survive ({time.time()-t2:.2f}s)")
    print(f"[Module C] PASS: 4/4 groups certified ({time.time()-t0:.2f}s).")


# ============================================================================
# MODULE D1: (3, 3, 2, 1, 1) = C_8^2 x C_4 x C_2^2
# ============================================================================
def run_module_D1():
    t0 = time.time()
    print("[Module D1] Certifying (3,3,2,1,1) = C_8^2 x C_4 x C_2^2...")
    # 1. Hyperplane case (k=2, m=15): 0 valid d across all 105 embeddings
    psi_sides = {
        psi: (tuple(u for u in S1_BENT if dot(psi, u) == 0), tuple(u for u in S1_BENT if dot(psi, u) == 1))
        if sum(1 for u in S1_BENT if dot(psi, u) == 0) == 2 else
        (tuple(u for u in S1_BENT if dot(psi, u) == 1), tuple(u for u in S1_BENT if dot(psi, u) == 0))
        for psi in range(1, 16)
    }
    idx_of = {u: i for i, u in enumerate(S1_BENT)}
    for e_bad in range(1, 16):
        U_elems = [v for v in range(16) if dot(e_bad, v) == 0]
        b = []
        for v in U_elems:
            if v == 0: continue
            span = {0}
            for x in b: span |= {s ^ x for s in list(span)}
            if v not in span:
                b.append(v)
                if len(b) == 3: break
        active = [psi for psi in range(1, 16) if any(dot(psi, bv) for bv in b)]
        rows = []
        for psi in active:
            mn, mj = psi_sides[psi]
            i1, i2 = idx_of[mn[0]], idx_of[mn[1]]
            m1 = sum((1 << (3*i1 + bi)) | (1 << (3*i2 + bi)) for bi in range(3) if dot(psi, b[bi]))
            m2 = sum((1 << (3*idx_of[u] + bi)) for u in mj for bi in range(3) if dot(psi, b[bi]))
            rows.extend([m1, m2])
        basis = {}
        for mk in rows:
            while mk:
                p = mk.bit_length() - 1
                if p in basis: mk ^= basis[p]
                else: basis[p] = mk; break
        rref = dict(basis)
        for p in sorted(rref):
            for q in sorted(rref):
                if q != p and ((rref[q] >> p) & 1): rref[q] ^= rref[p]
        fvars = [v for v in range(18) if v not in rref]
        d_sols = []
        for fm in range(1 << len(fvars)):
            vec = sum((1 << fv) for j, fv in enumerate(fvars) if (fm >> j) & 1)
            for p, bm in rref.items():
                if popcnt(bm & vec) & 1: vec |= (1 << p)
            ds = [sum(b[bi] for bi in range(3) if (vec >> (3*i + bi)) & 1) for i in range(6)]
            if all(sum(1 for u in psi_sides[psi][1] if dot(psi, ds[idx_of[u]]) == 0) == 2 for psi in active):
                d_sols.append(ds)
        for v_c4 in U_elems:
            if v_c4 == 0: continue
            funcs = [f for f in range(1, 16) if dot(f, v_c4) == 0 and f != e_bad]
            f1 = funcs[0]; f2 = next(f for f in funcs if f != f1 and (f ^ f1) != e_bad)
            assert not any(all(dot(f1, d) or dot(f2, d) for d in ds) for ds in d_sols)

    # 2. k=1 (m=23): P2 on C_8^2 x C_4 with inj mod G[2] -> only 6 P2a + 8 P2b, all 14 have 0 (y1,y2) lifts!
    p2 = {(b0, b1, b2): (4 if (b0, b1, b2) == (0, 0, 0) else (2 if b2 == 1 else 0)) for b0, b1, b2 in product([0, 1], repeat=3)}
    basis_p2 = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 1)]

    def bin_only(m, vlist, _):
        for _, v in vlist: m.Add(v <= 1)

    sols_bin = [tuple(e for e, _ in s) for s in enumerate_C4_3_sols(p2, basis_p2, extra_constraints=bin_only)]
    c_0  = [(1, 2*ca, 2*cb) for ca in range(4) for cb in range(4)]
    c_1  = [(2*ca, 1, 2*cb) for ca in range(4) for cb in range(4)]
    c_2  = [(2*ca, 2*cb, 1) for ca in range(4) for cb in range(4)]
    c_01 = [(1, co, 2*cb) for co in (1, 3, 5, 7) for cb in range(4)]
    c_02 = [(1, 2*ca, co) for co in (1, 3, 5, 7) for ca in range(4)]
    for inj_list, ca, cb, cab in [
        ([s for s in sols_bin if len(set((e[0], e[1], e[2] & 1) for e in s)) == 12], c_0, c_1, c_01),
        ([s for s in sols_bin if len(set((e[0], e[1] & 1, e[2]) for e in s)) == 12], c_0, c_2, c_02),
    ]:
        for pts in inj_list:
            s_t = tuple((e, 1) for e in pts)
            anc = {i for i, e in enumerate(pts) if e in basis_p2}
            L0 = get_lifts_3d_np(s_t, ca, anc, False)
            if len(L0) == 0: continue
            L1 = get_lifts_3d_np(s_t, cb, anc, False)
            if len(L1) == 0: continue
            Ld = get_lifts_3d_np(s_t, cab, anc, True)
            if len(Ld) == 0 or not compat_2way_all(s_t, L0, L1, Ld): continue
            m_cp = cp_model.CpModel()
            y1 = [m_cp.NewBoolVar("") for _ in range(12)]
            y2 = [m_cp.NewBoolVar("") for _ in range(12)]
            y12 = [m_cp.NewBoolVar("") for _ in range(12)]
            m_cp.Add(y1[0] == 0); m_cp.Add(y2[0] == 0)
            for i in range(12):
                aux = m_cp.NewBoolVar(""); m_cp.Add(y1[i] + y2[i] == y12[i] + 2 * aux)
            by_m2 = {}
            for i, e in enumerate(pts): by_m2.setdefault((e[0]&1, e[1]&1, e[2]&1), []).append(i)
            for idxs in by_m2.values(): m_cp.Add(sum(y1[i] for i in idxs) == len(idxs) // 2)
            for b0, b1, b2 in product([0, 1], repeat=3):
                for ya in (y2, y12):
                    bv = m_cp.NewBoolVar("")
                    m_cp.Add(sum((1 if ((b0*pts[i][0]+b1*pts[i][1]+b2*pts[i][2])%2==0) else -1)*(1 - 2*ya[i]) for i in range(12)) == 8*bv - 4)
            for c0, c1, c2 in product(range(4), repeat=3):
                if next((c for c in (c0, c1, c2) if c & 1), None) != 1: continue
                for ya in (y1, y2, y12):
                    re_t, im_t = [], []
                    for i, e in enumerate(pts):
                        ph = (c0*e[0] + c1*e[1] + c2*e[2]) & 3
                        se = 1 - 2*ya[i]
                        if ph == 0: re_t.append(se)
                        elif ph == 2: re_t.append(-se)
                        elif ph == 1: im_t.append(se)
                        else: im_t.append(-se)
                    ac = m_cp.NewIntVar(-1, 1, ""); bc = m_cp.NewIntVar(-1, 1, "")
                    m_cp.Add(sum(re_t) == 4 * ac); m_cp.Add(sum(im_t) == 4 * bc)
            assert new_exact_solver().Solve(m_cp) == cp_model.INFEASIBLE
    print(f"[Module D1] PASS: (3,3,2,1,1) certified ({time.time()-t0:.2f}s).")


# ============================================================================
# MODULE D2: (4, 2, 2, 1, 1) = C_16 x C_4^2 x C_2^2
# ============================================================================
def run_module_D2():
    t0 = time.time()
    print("[Module D2] Certifying (4,2,2,1,1) = C_16 x C_4^2 x C_2^2 (genuine Aut)...")
    p2 = {(b0, b1, b2): (4 if (b0, b1, b2) == (0, 0, 0) else (2 if b2 == 1 else 0)) for b0, b1, b2 in product([0, 1], repeat=3)}
    basis_p2 = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 1)]
    ord4_28 = [(c0, c1, c2) for c0, c1, c2 in product(range(4), repeat=3) if next((c for c in (c0, c1, c2) if c & 1), None) == 1]
    c25_pats = []
    for r0_is_2 in (True, False):
        for bt in range(16):
            for bb in range(16):
                ut = [2, 0, 0, 0] + [1 if (bt >> i) & 1 else -1 for i in range(4)]
                ub = [(2 if r0_is_2 else -2), 0, 0, 0] + [1 if (bb >> i) & 1 else -1 for i in range(4)]
                if all(abs(sum((ut[x]+ub[x])*(1 if dot(phi, x)==0 else -1) for x in range(8))) == 4 and
                       abs(sum((ut[x]-ub[x])*(1 if dot(phi, x)==0 else -1) for x in range(8))) == 4 for phi in range(8)):
                    c25_pats.append((r0_is_2, bt, bb))

    for c16_coord, label in [(2, "Orient B"), (0, "Orient A")]:
        t1 = time.time()
        other = [k for k in range(3) if k != c16_coord]
        c16_anc = {(0, 0, 0), (1, 0, 1)} if c16_coord == 0 else {(0, 0, 0), (0, 0, 1)}

        def anc_flt(b, ks):
            return ks[other[0]] == 0 and ks[other[1]] == 0 and ((b not in c16_anc) or ks[c16_coord] == 0)

        def cap2_soc(m, vlist, _):
            by_s = {}
            for e, v in vlist:
                m.Add(v <= 2)
                by_s.setdefault((e[c16_coord], e[other[0]] & 1, e[other[1]] & 1), []).append(v)
            for vs in by_s.values(): m.Add(sum(vs) <= 2)

        sols = enumerate_C4_3_sols(p2, basis_p2, extra_constraints=cap2_soc, c_anchor_filter=anc_flt)
        seen = set(); u_sols = []
        for pts in sols:
            best = None
            for s0, s1, s2 in product([1, 3], repeat=3):
                if c16_coord == 2:
                    for sw in (False, True):
                        img = [(((s1*e[1])&3, (s0*e[0])&3, (s2*e[2])&3) if sw else ((s0*e[0])&3, (s1*e[1])&3, (s2*e[2])&3), m) for e, m in pts]
                        t = tuple(sorted(img))
                        if best is None or t < best: best = t
                else:
                    for sh in (0, 1):
                        t = tuple(sorted((((s0*e[0])&3, (s1*e[1] + sh*e[0])&3, (s2*e[2])&3), m) for e, m in pts))
                        if best is None or t < best: best = t
            if best not in seen: seen.add(best); u_sols.append(pts)

        for pts in u_sols:
            pts12 = [e for e, m in pts for _ in range(m)]
            by_key = {}
            for i, e in enumerate(pts12):
                by_key.setdefault((e[c16_coord], e[other[0]] & 1, e[other[1]] & 1), []).append(i)
            fg = []
            for idxs in by_key.values():
                if len(idxs) == 1: fg.append((idxs, [[1], [-1]]))
                else:
                    i1, i2 = idxs
                    fg.append(([i1, i2], [[1, -1]] if pts12[i1] == pts12[i2] else [[1, -1], [-1, 1]]))
            M8 = np.zeros((16, 4, 12), dtype=np.int64)
            ci = 0
            for ca in range(4):
                for cb in range(4):
                    for i, e in enumerate(pts12):
                        ph = (e[c16_coord] + 2*(ca*e[other[0]] + cb*e[other[1]])) & 7
                        M8[ci, ph & 3, i] = 1 if ph < 4 else -1
                    ci += 1
            MT8 = M8.reshape(64, 12).T
            opts_g = []; fixed = False
            for idxs, vals in fg:
                if not fixed and len(vals) == 2: opts_g.append([vals[0]]); fixed = True
                else: opts_g.append(vals)
            rows = []
            for combo in product(*opts_g):
                vec = [0] * 12
                for (idxs, _), val in zip(fg, combo):
                    for i, v in zip(idxs, val): vec[i] = v
                rows.append(vec)
            S = np.array(rows, dtype=np.int64)
            A = (S @ MT8).reshape(-1, 16, 4) >> 1
            a0, a1, a2, a3 = A[:, :, 0], A[:, :, 1], A[:, :, 2], A[:, :, 3]
            rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
            L = S[np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1)]
            if len(L) == 0: continue
            cos_map = {(0,0,0): [], (0,0,1): [], (1,0,1): [], (0,1,1): [], (1,1,1): []}
            for i, e in enumerate(pts12): cos_map[(e[0]&1, e[1]&1, e[2]&1)].append(i)
            c0_idx = cos_map[(0,0,0)]
            c_rest = [cos_map[(0,0,1)], cos_map[(1,0,1)], cos_map[(0,1,1)], cos_map[(1,1,1)]]
            M4 = np.zeros((28, 2, 12), dtype=np.int64)
            for ci, (c0, c1, c2) in enumerate(ord4_28):
                for i, e in enumerate(pts12):
                    ph = (c0*e[0] + c1*e[1] + c2*e[2]) & 3
                    if ph == 0: M4[ci, 0, i] = 1
                    elif ph == 2: M4[ci, 0, i] = -1
                    elif ph == 1: M4[ci, 1, i] = 1
                    else: M4[ci, 1, i] = -1
            MT4 = M4.reshape(56, 12).T
            sy1_rows = []
            for p2i in range(1, 4):
                for m4 in range(16):
                    v = [0] * 12
                    for j in range(4): v[c0_idx[j]] = 1 if (j == 0 or j == p2i) else -1
                    for j in range(4):
                        b = (m4 >> j) & 1
                        v[c_rest[j][0]] = 1 if b == 0 else -1
                        v[c_rest[j][1]] = -v[c_rest[j][0]]
                    sy1_rows.append(v)
            SY1 = np.array(sy1_rows, dtype=np.int64)
            R4 = SY1 @ MT4
            for sy1 in SY1[np.all(((R4 & 3) == 0) & (np.abs(R4) <= 4), axis=1)]:
                A1 = ((L * sy1) @ MT8).reshape(-1, 16, 4) >> 1
                a0, a1, a2, a3 = A1[:, :, 0], A1[:, :, 1], A1[:, :, 2], A1[:, :, 3]
                rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
                L1 = L[np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1)]
                if len(L1) == 0: continue
                sy2_rows = []
                for r0_is_2, bt, bb in c25_pats:
                    v2 = [0] * 12
                    for idx in c0_idx: v2[idx] = 1 if (sy1[idx] == 1 or r0_is_2) else -1
                    for j in range(4):
                        for idx in c_rest[j]:
                            v2[idx] = (1 if ((bt >> j) & 1) else -1) if sy1[idx] == 1 else (1 if ((bb >> j) & 1) else -1)
                    sy2_rows.append(v2)
                SY2 = np.array(sy2_rows, dtype=np.int64); SY12 = SY2 * sy1
                R4_2 = SY2 @ MT4; R4_12 = SY12 @ MT4
                ok2 = np.all(((R4_2 & 3) == 0) & (np.abs(R4_2) <= 4), axis=1) & np.all(((R4_12 & 3) == 0) & (np.abs(R4_12) <= 4), axis=1)
                for idx2 in np.where(ok2)[0]:
                    okL = np.ones(len(L1), dtype=bool)
                    for sy in (SY2[idx2], SY12[idx2]):
                        A2 = ((L1 * sy) @ MT8).reshape(-1, 16, 4) >> 1
                        a0, a1, a2, a3 = A2[:, :, 0], A2[:, :, 1], A2[:, :, 2], A2[:, :, 3]
                        rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
                        okL &= np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1)
                        if not np.any(okL): break
                    assert not np.any(okL)
        print(f"  {label}: 0 hits ({time.time()-t1:.2f}s)")
    print(f"[Module D2] PASS: (4,2,2,1,1) certified ({time.time()-t0:.2f}s).")


# ============================================================================
# MODULE D3: (4, 3, 2, 1) = C_16 x C_8 x C_4 x C_2
# ============================================================================
def run_module_D3():
    t0 = time.time()
    print("[Module D3] Certifying (4,3,2,1) on C_8^2 x C_4 x C_2 (P2a, P2b, P4)...")
    ord2_8 = list(product([0, 1], repeat=3))
    ord4_28 = [(c0, c1, c2) for c0, c1, c2 in product(range(4), repeat=3) if next((c for c in (c0, c1, c2) if c & 1), None) == 1]
    c_0  = [(1, 2*ca, 2*cb) for ca in range(4) for cb in range(4)]
    c_1  = [(2*ca, 1, 2*cb) for ca in range(4) for cb in range(4)]
    c_2  = [(2*ca, 2*cb, 1) for ca in range(4) for cb in range(4)]
    c_01 = [(1, co, 2*cb) for co in (1, 3, 5, 7) for cb in range(4)]
    c_02 = [(1, 2*ca, co) for co in (1, 3, 5, 7) for ca in range(4)]

    # Part 1: P2a & P2b (Case 1 m=15 & Case 2 H0=W)
    p2 = {(b0, b1, b2): (4 if (b0, b1, b2) == (0, 0, 0) else (2 if b2 == 1 else 0)) for b0, b1, b2 in product([0, 1], repeat=3)}
    basis_p2 = [(0, 0, 0), (0, 0, 1), (0, 1, 1), (1, 0, 1)]
    sols_p2 = enumerate_C4_3_sols(p2, basis_p2)
    for c8_pair, ca, cb, cab, ord8_48 in [((0, 1), c_0, c_1, c_01, c_0 + c_1 + c_01),
                                          ((0, 2), c_0, c_2, c_02, c_0 + c_2 + c_02)]:
        i0, i1 = c8_pair
        for s in sols_p2:
            anc = {i for i, (e, _) in enumerate(s) if e in basis_p2}
            L0 = get_lifts_3d_np(s, ca, anc, False)
            if len(L0) == 0: continue
            L1 = get_lifts_3d_np(s, cb, anc, False)
            if len(L1) == 0: continue
            Ld = get_lifts_3d_np(s, cab, anc, True)
            if len(Ld) == 0: continue
            res = compat_2way_all(s, L0, L1, Ld)
            if not res: continue
            ns = len(s)
            opts_b = [list(range(s[0][1] % 2, s[0][1] + 1, 2))] + [list(range(-m, m + 1, 2)) for _, m in s[1:]]
            Sb = np.array(list(product(*opts_b)), dtype=np.int64)
            M2 = np.array([[1 if ((b0*e[0]+b1*e[1]+b2*e[2])%2==0) else -1 for e, _ in s] for b0, b1, b2 in ord2_8], dtype=np.int64)
            R2 = Sb @ M2.T
            ok_any2 = np.all(np.abs(R2) == 4, axis=1) | np.all(R2 == 0, axis=1)
            if not np.any(ok_any2): continue
            M4 = np.zeros((28, 2, ns), dtype=np.int64)
            for ci, (c0, c1, c2) in enumerate(ord4_28):
                for i, (e, _) in enumerate(s):
                    ph = (c0*e[0] + c1*e[1] + c2*e[2]) & 3
                    if ph == 0: M4[ci, 0, i] = 1
                    elif ph == 2: M4[ci, 0, i] = -1
                    elif ph == 1: M4[ci, 1, i] = 1
                    else: M4[ci, 1, i] = -1
            R4 = Sb[ok_any2] @ M4.reshape(56, ns).T
            sy_ok = Sb[ok_any2][np.all(((R4 & 3) == 0) & (np.abs(R4) <= 4), axis=1)]
            if len(sy_ok) == 0: continue
            for vt in res:
                lpts = []; by_base = [[] for _ in range(ns)]
                for bi, ((e, _), v_t) in enumerate(zip(s, vt)):
                    for (sh0, sh1), lm in zip([(0,0), (0,4), (4,0), (4,4)], v_t):
                        if lm > 0:
                            el = list(e); el[i0] += sh0; el[i1] += sh1
                            by_base[bi].append((len(lpts), lm)); lpts.append((tuple(el), lm))
                nl = len(lpts)
                M8 = np.zeros((48, 4, nl), dtype=np.int64)
                for ci, (c0, c1, c2) in enumerate(ord8_48):
                    for li, (el, _) in enumerate(lpts):
                        ph = (c0*el[0] + c1*el[1] + c2*el[2]) & 7
                        M8[ci, ph & 3, li] = 1 if ph < 4 else -1
                MT8 = M8.reshape(192, nl).T
                rows = []
                for sy_b in sy_ok:
                    per_bi = []
                    for bi in range(ns):
                        tgt = int(sy_b[bi]); sub = by_base[bi]
                        if len(sub) == 1: per_bi.append([(tgt,)])
                        else: per_bi.append([c for c in product(*[range(-lm, lm+1, 2) for _, lm in sub]) if sum(c) == tgt])
                    for combo in product(*per_bi):
                        vec = [0] * nl
                        for bi, vals in enumerate(combo):
                            for (li, _), v in zip(by_base[bi], vals): vec[li] = v
                        rows.append(vec)
                V = np.array(rows, dtype=np.int64)
                A = (V @ MT8).reshape(-1, 48, 4) >> 1
                a0, a1, a2, a3 = A[:, :, 0], A[:, :, 1], A[:, :, 2], A[:, :, 3]
                rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
                assert not np.any(np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1))
    print(f"  P2a & P2b on C_8^2 x C_4 x C_2: 0 hits ({time.time()-t0:.2f}s)")

    # Part 2: P4 (Case 3: H0 = {b2 = 0})
    t1 = time.time()
    p4 = {(b0, b1, b2): (0 if (b0, b1) == (0, 0) else 2) for b0, b1, b2 in product([0, 1], repeat=3)}
    basis_p4 = [(0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 1, 0)]

    def p4_sym(m, _, by_c):
        m.Add(by_c[(0, 1, 0)][0] >= by_c[(1, 0, 0)][0])
        m.Add(by_c[(1, 0, 0)][0] >= by_c[(1, 1, 0)][0])

    sols_p4 = enumerate_C4_3_sols(p4, basis_p4, extra_constraints=p4_sym)
    ord8_48 = c_0 + c_1 + c_01
    for s in sols_p4:
        anc = {i for i, (e, _) in enumerate(s) if e in basis_p4}
        L0 = get_lifts_3d_np(s, c_0, anc, False)
        if len(L0) == 0: continue
        L1 = get_lifts_3d_np(s, c_1, anc, False)
        if len(L1) == 0: continue
        Ld = get_lifts_3d_np(s, c_01, anc, True)
        if len(Ld) == 0: continue
        res = compat_2way_all(s, L0, L1, Ld)
        if not res: continue
        by_c = {}
        for i, (e, m) in enumerate(s): by_c.setdefault((e[0]&1, e[1]&1, e[2]&1), []).append((i, m))
        ns = len(s); cols = [(0, 1), (1, 0), (1, 1)]
        rows_b = []
        for act in range(3):
            p_opts = []; c_keys = []
            for ci, (b0, b1) in enumerate(cols):
                tgt = 2 if ci == act else 0
                for b2 in (0, 1):
                    items = by_c[(b0, b1, b2)]; c_keys.append(items)
                    if len(items) == 1: p_opts.append([(tgt,)])
                    else: p_opts.append([(1, 1)] if tgt == 2 else [(1, -1), (-1, 1)])
            for combo in product(*p_opts):
                vec = [0] * ns
                for items, vals in zip(c_keys, combo):
                    for (i, _), v in zip(items, vals): vec[i] = v
                rows_b.append(vec)
        Sb = np.array(rows_b, dtype=np.int64)
        M4 = np.zeros((28, 2, ns), dtype=np.int64)
        for ci, (c0, c1, c2) in enumerate(ord4_28):
            for i, (e, _) in enumerate(s):
                ph = (c0*e[0] + c1*e[1] + c2*e[2]) & 3
                if ph == 0: M4[ci, 0, i] = 1
                elif ph == 2: M4[ci, 0, i] = -1
                elif ph == 1: M4[ci, 1, i] = 1
                else: M4[ci, 1, i] = -1
        R4 = Sb @ M4.reshape(56, ns).T
        sy_ok = Sb[np.all(((R4 & 3) == 0) & (np.abs(R4) <= 4), axis=1)]
        if len(sy_ok) == 0: continue
        for vt in res:
            lpts = []; by_base = [[] for _ in range(ns)]
            for bi, ((e, _), v_t) in enumerate(zip(s, vt)):
                for (sh0, sh1), lm in zip([(0,0), (0,4), (4,0), (4,4)], v_t):
                    if lm > 0:
                        by_base[bi].append((len(lpts), lm)); lpts.append(((e[0]+sh0, e[1]+sh1, e[2]), lm))
            nl = len(lpts)
            M8 = np.zeros((48, 4, nl), dtype=np.int64)
            for ci, (c0, c1, c2) in enumerate(ord8_48):
                for li, (el, _) in enumerate(lpts):
                    ph = (c0*el[0] + c1*el[1] + c2*el[2]) & 7
                    M8[ci, ph & 3, li] = 1 if ph < 4 else -1
            MT8 = M8.reshape(192, nl).T
            rows = []
            for sy_b in sy_ok:
                per_bi = []
                for bi in range(ns):
                    tgt = int(sy_b[bi]); sub = by_base[bi]
                    if len(sub) == 1: per_bi.append([(tgt,)])
                    else: per_bi.append([c for c in product(*[range(-lm, lm+1, 2) for _, lm in sub]) if sum(c) == tgt])
                for combo in product(*per_bi):
                    vec = [0] * nl
                    for bi, vals in enumerate(combo):
                        for (li, _), v in zip(by_base[bi], vals): vec[li] = v
                    rows.append(vec)
            V = np.array(rows, dtype=np.int64)
            A = (V @ MT8).reshape(-1, 48, 4) >> 1
            a0, a1, a2, a3 = A[:, :, 0], A[:, :, 1], A[:, :, 2], A[:, :, 3]
            rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
            assert not np.any(np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1))
    print(f"  P4 on C_8^2 x C_4 x C_2: 0 hits ({time.time()-t1:.2f}s)")
    print(f"[Module D3] PASS: (4,3,2,1) certified ({time.time()-t0:.2f}s).")


# ============================================================================
# MODULE D4a & D4b: (4, 3, 1, 1, 1) = C_16 x C_8 x C_2^3
#   Both D4a difference tuples and D4b C_2^5 orbits are derived dynamically!
# ============================================================================
def _derive_d4a_tuples():
    """Dynamically enumerate all d in {0,1,4,5}^6 satisfying the 12 active psi constraints on S1_BENT."""
    active = [psi for psi in range(1, 16) if (psi & 5) != 0]
    psi_sides = {}
    for psi in active:
        s0 = [i for i, u in enumerate(S1_BENT) if dot(psi, u) == 0]
        s1 = [i for i, u in enumerate(S1_BENT) if dot(psi, u) == 1]
        psi_sides[psi] = (s0, s1) if len(s0) == 2 else (s1, s0)
    ds_list = [
        ds for ds in product((0, 1, 4, 5), repeat=6)
        if all(
            dot(psi, ds[mn[0]]) == dot(psi, ds[mn[1]])
            and sum(1 for i in mj if dot(psi, ds[i]) == 0) == 2
            for psi, (mn, mj) in psi_sides.items()
        )
    ]
    assert len(ds_list) == 4, f"Expected 4 D4a tuples, got {len(ds_list)}"
    return ds_list


def _derive_d4b_orbits():
    """
    Dynamically enumerate all C_2^5 = C_2^2 x C_2^3 profiles for k=2 (zero_cy={1,2})
    and k=4b (zero_cy={3,5,6,7}) across both admissible C_2^2 projections (6,2,2,2)
    and (0,4,4,4), then collapse under genuine Aut(C_8^2 x C_2^3) + y-translations.
    """
    def enum_c2_5(x_prof, zero_cy, max_val):
        m = cp_model.CpModel()
        a = [[m.NewIntVar(0, max_val, "") for _ in range(8)] for _ in range(4)]
        for x in range(4):
            m.Add(sum(a[x]) == x_prof[x])
        for cy in range(8):
            for cx in range(4):
                if cx == 0 and cy == 0:
                    continue
                s = sum(
                    a[x][y] * (1 if (dot(cx, x) ^ dot(cy, y)) == 0 else -1)
                    for x in range(4) for y in range(8)
                )
                if cy in zero_cy:
                    m.Add(s == 0)
                else:
                    b = m.NewBoolVar("")
                    m.Add(s == 8 * b - 4)
        sols = []

        class CB(cp_model.CpSolverSolutionCallback):
            def on_solution_callback(self):
                sols.append(tuple(tuple(self.Value(a[x][y]) for y in range(8)) for x in range(4)))

        st = new_exact_solver(enumerate_all=True).Solve(m, CB())
        assert st in (cp_model.OPTIMAL, cp_model.INFEASIBLE)
        return sols

    def collapse(sols, zero_cy):
        # GL(3,2) maps on C_2^3 whose dual preserves zero_cy (all lift to Aut(C_8^2 x C_2^3))
        gl3 = []
        for r0 in range(1, 8):
            for r1 in range(1, 8):
                if r1 == r0:
                    continue
                for r2 in range(1, 8):
                    if r2 in (r0, r1, r0 ^ r1):
                        continue
                    if all(
                        ((r0 if (cy & 1) else 0) ^ (r1 if (cy & 2) else 0) ^ (r2 if (cy & 4) else 0)) in zero_cy
                        for cy in zero_cy
                    ):
                        gl3.append(tuple(
                            dot(r0, y) | (dot(r1, y) << 1) | (dot(r2, y) << 2)
                            for y in range(8)
                        ))
        # Shears (e0, e1, y) -> (e0, e1, y ^ (e0 & 1)*v) with v annihilating zero_cy
        ann_y = [v for v in range(8) if v and all(dot(cy, v) == 0 for cy in zero_cy)]
        seen = set()
        orbs = []
        for sol in sols:
            if sol in seen:
                continue
            orb = {sol}
            q = [sol]
            while q:
                cur = q.pop()
                for ty in (1, 2, 4):
                    nxt = tuple(tuple(cur[x][y ^ ty] for y in range(8)) for x in range(4))
                    if nxt not in orb:
                        orb.add(nxt); q.append(nxt)
                for px in ((0, 2, 1, 3), (0, 1, 3, 2)):
                    nxt = tuple(cur[px[x]] for x in range(4))
                    if nxt not in orb:
                        orb.add(nxt); q.append(nxt)
                for ym in gl3:
                    nxt = tuple(tuple(cur[x][ym[y]] for y in range(8)) for x in range(4))
                    if nxt not in orb:
                        orb.add(nxt); q.append(nxt)
                for v in ann_y:
                    nxt = tuple(tuple(cur[x][y ^ (v if (x & 1) else 0)] for y in range(8)) for x in range(4))
                    if nxt not in orb:
                        orb.add(nxt); q.append(nxt)
            seen.update(orb)
            rep = min(orb)
            orbs.append([(x, y, rep[x][y]) for x in range(4) for y in range(8) if rep[x][y] > 0])
        return orbs

    out = []
    specs = [
        ("k2_6222", (6, 2, 2, 2), {1, 2}, 2, [0, 1, 2], 2),
        ("k2_0444", (0, 4, 4, 4), {1, 2}, 2, [1, 2, 3], 1),
        ("k4b_6222", (6, 2, 2, 2), {3, 5, 6, 7}, 2, [0, 1, 2], 0),
        ("k4b_0444", (0, 4, 4, 4), {3, 5, 6, 7}, 2, [1, 2, 3], 1),
    ]
    for label, x_prof, zero_cy, max_val, bxs, exp_orbs in specs:
        sols = enum_c2_5(x_prof, zero_cy, max_val)
        orbs = collapse(sols, zero_cy)
        assert len(orbs) == exp_orbs, f"{label}: expected {exp_orbs} orbits, got {len(orbs)}"
        for i, items in enumerate(orbs):
            out.append((f"{label}_{i}", items, bxs))
    assert len(out) == 4
    return out


def run_module_D4a():
    t0 = time.time()
    print("[Module D4a] Certifying (4,3,1,1,1) k=4a (hyperplane) on C_8^2 x C_2^3...")
    assert rank_f2([[1, S1_BENT[i]&1, (S1_BENT[i]>>2)&1] for i in [0, 1, 3]]) == 3
    assert rank_f2([[1, S1_BENT[i]&1, (S1_BENT[i]>>1)&1, (S1_BENT[i]>>2)&1, (S1_BENT[i]>>3)&1] for i in [0, 1, 2, 3, 5]]) == 5
    ds_list = _derive_d4a_tuples()
    ord8_2d = [(1, 2*ca) for ca in range(4)] + [(2*ca, 1) for ca in range(4)] + [(1, co) for co in (1, 3, 5, 7)]
    for ds in ds_list:
        m_cp = cp_model.CpModel()
        all_pts_v = []
        for i, u in enumerate(S1_BENT):
            b0, y1, b1, y2 = (u&1), ((u>>1)&1), ((u>>2)&1), ((u>>3)&1)
            d0_i, d1_i = ds[i] & 1, (ds[i] >> 2) & 1
            r0_o = [0] if i in (0, 1, 3) else [0, 1]
            r1_o = [0] if i in (0, 1, 3) else [0, 1]
            a0_o = [0] if i in (0, 1, 2, 3, 5) else [0, 1]
            a1_o = [0] if i in (0, 1, 2, 3, 5) else [0, 1]
            q0_o = [0] if i == 0 else [0, 1]
            q1_o = [0] if i == 0 else [0, 1]
            rp = list(product(r0_o, r1_o))
            rsels = [m_cp.NewConstant(1)] if len(rp) == 1 else [m_cp.NewBoolVar("") for _ in rp]
            if len(rp) > 1: m_cp.Add(sum(rsels) == 1)
            for rsv, (r0, r1) in zip(rsels, rp):
                ps = []
                for a0, a1 in product(a0_o, a1_o):
                    vp = rsv if (len(a0_o) == 1 and len(a1_o) == 1) else m_cp.NewBoolVar("")
                    all_pts_v.append((((b0+2*r0+4*a0)&7, (b1+2*r1+4*a1)&7, y1, y2, 0), vp)); ps.append(vp)
                if not (len(a0_o) == 1 and len(a1_o) == 1): m_cp.Add(sum(ps) == rsv)
                qs = []
                for q0, q1 in product(q0_o, q1_o):
                    vq = rsv if (len(q0_o) == 1 and len(q1_o) == 1) else m_cp.NewBoolVar("")
                    all_pts_v.append((((b0+2*(r0^d0_i)+4*q0)&7, (b1+2*(r1^d1_i)+4*q1)&7, y1, y2, 1), vq)); qs.append(vq)
                if not (len(q0_o) == 1 and len(q1_o) == 1): m_cp.Add(sum(qs) == rsv)
        for c0, c1 in ord8_2d:
            for dy1, dy2, dy3 in product([0, 1], repeat=3):
                slots = [[], [], [], []]
                for (e0, e1, y1, y2, y3), v in all_pts_v:
                    ph = (c0*e0 + c1*e1 + 4*(dy1*y1 + dy2*y2 + dy3*y3)) & 7
                    if ph < 4: slots[ph].append(v)
                    else: slots[ph - 4].append(-v)
                av = [m_cp.NewIntVar(-2, 2, "") for _ in range(4)]
                for k in range(4): m_cp.Add(sum(slots[k]) == 2 * av[k])
                sq = [m_cp.NewIntVar(0, 4, "") for _ in range(4)]
                for k in range(4): m_cp.AddMultiplicationEquality(sq[k], [av[k], av[k]])
                rv = m_cp.NewIntVar(0, 8, ""); m_cp.Add(rv == sum(sq)); m_cp.Add(rv != 1)
                p02 = m_cp.NewIntVar(-4, 4, ""); m_cp.Add(p02 == av[0] + av[2])
                m20 = m_cp.NewIntVar(-4, 4, ""); m_cp.Add(m20 == av[2] - av[0])
                t1 = m_cp.NewIntVar(-8, 8, ""); m_cp.AddMultiplicationEquality(t1, [av[1], p02])
                t2 = m_cp.NewIntVar(-8, 8, ""); m_cp.AddMultiplicationEquality(t2, [av[3], m20])
                m_cp.Add(rv + t1 + t2 <= 8); m_cp.Add(rv - t1 - t2 <= 8)
        assert new_exact_solver().Solve(m_cp) == cp_model.INFEASIBLE
    print(f"[Module D4a] PASS: (4,3,1,1,1) k=4a certified (0/{len(ds_list)} derived tuples, {time.time()-t0:.2f}s).")


def run_module_D4b():
    t0 = time.time()
    print("[Module D4b] Certifying (4,3,1,1,1) k=2 & k=4b (dynamically derived C_2^5 orbits) on C_8^2 x C_2^3...")
    orbits = _derive_d4b_orbits()
    c_0 = [(1, 2*ca) for ca in range(4)]
    c_1 = [(2*ca, 1) for ca in range(4)]
    c_01 = [(1, co) for co in (1, 3, 5, 7)]
    S1_all = np.array(list(product(*([[1]] + [[-1, 1] for _ in range(11)]))), dtype=np.int64)
    for _, items, bxs in orbits:
        m_cp = cp_model.CpModel()
        vlist = []; by_c4 = {}; done = set()
        for x, y, cnt in items:
            b0, b1 = x & 1, (x >> 1) & 1
            grp = []
            for k0, k1 in product([0, 1], repeat=2):
                e0, e1 = b0 + 2*k0, b1 + 2*k1
                v = m_cp.NewIntVar(0, cnt, "")
                vlist.append(((e0, e1, y), v)); grp.append(v)
                by_c4.setdefault((e0, e1), []).append(v)
            m_cp.Add(sum(grp) == cnt)
            if x in bxs and x not in done: m_cp.Add(grp[0] >= 1); done.add(x)
        for vs in by_c4.values(): m_cp.Add(sum(vs) <= 2)
        for c0, c1 in [(1,0), (1,2), (0,1), (2,1), (1,1), (1,3)]:
            for dy in range(8):
                re_t, im_t = [], []
                for (e0, e1, y), v in vlist:
                    ph = (c0*e0 + c1*e1 + 2*dot(dy, y)) & 3
                    if ph == 0: re_t.append(v)
                    elif ph == 2: re_t.append(-v)
                    elif ph == 1: im_t.append(v)
                    else: im_t.append(-v)
                ac = m_cp.NewIntVar(-1, 1, ""); bc = m_cp.NewIntVar(-1, 1, "")
                m_cp.Add(sum(re_t) == 4 * ac); m_cp.Add(sum(im_t) == 4 * bc)
        sols4 = []

        class CB(cp_model.CpSolverSolutionCallback):
            def on_solution_callback(self):
                sols4.append(tuple((e, self.Value(v)) for e, v in vlist if self.Value(v) > 0))

        assert new_exact_solver(enumerate_all=True).Solve(m_cp, CB()) == cp_model.OPTIMAL
        for sol in sols4:
            pts12 = [e for e, m in sol for _ in range(m)]
            by_c4i = {}
            for i, (e0, e1, y) in enumerate(pts12): by_c4i.setdefault((e0, e1), []).append(i)
            fg = []
            for idxs in by_c4i.values():
                if len(idxs) == 1: fg.append((idxs, [[1], [-1]]))
                else:
                    i1, i2 = idxs
                    fg.append(([i1, i2], [[1, -1]] if pts12[i1] == pts12[i2] else [[1, -1], [-1, 1]]))
            og = []; fixed = False
            for idxs, vals in fg:
                if not fixed and len(vals) == 2: og.append([vals[0]]); fixed = True
                else: og.append(vals)
            rows = []
            for combo in product(*og):
                vec = [0] * 12
                for (idxs, _), val in zip(fg, combo):
                    for i, v in zip(idxs, val): vec[i] = v
                rows.append(vec)
            S0 = np.array(rows, dtype=np.int64)

            def make_MT(dirs):
                M = np.zeros((32, 4, 12), dtype=np.int64)
                ci = 0
                for c0, c1 in dirs:
                    for dy in range(8):
                        for i, (e0, e1, y) in enumerate(pts12):
                            ph = (c0*e0 + c1*e1 + 4*dot(dy, y)) & 7
                            M[ci, ph & 3, i] = 1 if ph < 4 else -1
                        ci += 1
                return M.reshape(128, 12).T

            A0 = (S0 @ make_MT(c_0)).reshape(-1, 32, 4) >> 1
            a0, a1, a2, a3 = A0[:, :, 0], A0[:, :, 1], A0[:, :, 2], A0[:, :, 3]
            rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
            L0 = S0[np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1)]
            if len(L0) == 0: continue
            A1 = (S1_all @ make_MT(c_1)).reshape(-1, 32, 4) >> 1
            a0, a1, a2, a3 = A1[:, :, 0], A1[:, :, 1], A1[:, :, 2], A1[:, :, 3]
            rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
            L1 = S1_all[np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1)]
            if len(L1) == 0: continue
            MTd = make_MT(c_01)
            for s0 in L0:
                Ad = ((L1 * s0) @ MTd).reshape(-1, 32, 4) >> 1
                a0, a1, a2, a3 = Ad[:, :, 0], Ad[:, :, 1], Ad[:, :, 2], Ad[:, :, 3]
                rv = a0*a0 + a1*a1 + a2*a2 + a3*a3; sv = a1*(a0 + a2) + a3*(a2 - a0)
                assert not np.any(np.all((rv != 1) & (rv + sv <= 8) & (rv - sv <= 8), axis=1))
    print(f"[Module D4b] PASS: (4,3,1,1,1) k=2 & k=4b certified (0/{len(orbits)} derived orbits, {time.time()-t0:.2f}s).")


# ============================================================================
# MODULE E1, E2, E3: (4, 4, 2) = C_16^2 x C_4 (P2a, P2b, P4)
# ============================================================================
def _run_442_case(prof_dict, basis_pts, c16_anc, c4_coord, ord2_z_even, mode_name, extra_c=None, batch=None):
    t0 = time.time()
    i0, i1 = [k for k in range(3) if k != c4_coord]

    def anc_flt(b, ks):
        return ks[c4_coord] == 0 and ((b not in c16_anc) or (ks[i0] == 0 and ks[i1] == 0))

    sols = enumerate_C4_3_sols(prof_dict, basis_pts, extra_constraints=extra_c, c_anchor_filter=anc_flt)

    def enc(e): return (e[0] << 4) | (e[1] << 2) | e[2]
    def dec(i): return ((i >> 4) & 3, (i >> 2) & 3, i & 3)

    tbls = []
    if mode_name == "P4":
        for a, b, c, d in [(1,0,0,1), (0,1,1,0), (1,1,0,1), (1,0,1,1), (0,1,1,1), (1,1,1,0)]:
            for s0, s1, s2 in product([1, 3], repeat=3):
                tbls.append([enc(((s0*(a*dec(i)[0]+b*dec(i)[1]))&3, (s1*(c*dec(i)[0]+d*dec(i)[1]))&3, (s2*dec(i)[2])&3)) for i in range(64)])
    elif mode_name == "P2a":
        for s0, s1, s2 in product([1, 3], repeat=3):
            for sw in (False, True):
                tbls.append([enc(((s1*dec(i)[1])&3, (s0*dec(i)[0])&3, (s2*dec(i)[2])&3) if sw else ((s0*dec(i)[0])&3, (s1*dec(i)[1])&3, (s2*dec(i)[2])&3)) for i in range(64)])
    else:  # P2b
        for s0, s1, s2 in product([1, 3], repeat=3):
            for sh in (0, 1):
                tbls.append([enc(((s0*dec(i)[0]+sh*dec(i)[2])&3, (s1*dec(i)[1])&3, (s2*dec(i)[2])&3)) for i in range(64)])

    seen = set(); u_sols = []
    for pts in sols:
        pi = [(enc(e), m) for e, m in pts]
        canon = min(tuple(sorted((tbl[p], m) for p, m in pi)) for tbl in tbls)
        if canon not in seen: seen.add(canon); u_sols.append(pts)
    if batch is not None:
        lo, hi = batch
        u_sols = u_sols[lo:hi]

    def make_c(odd_coords):
        res = []
        if odd_coords == (i0,):
            for ca in range(4):
                for cb in range(4):
                    v = [0, 0, 0]; v[i0] = 1; v[i1] = 2*ca; v[c4_coord] = 2*cb; res.append(tuple(v))
        elif odd_coords == (i1,):
            for ca in range(4):
                for cb in range(4):
                    v = [0, 0, 0]; v[i1] = 1; v[i0] = 2*ca; v[c4_coord] = 2*cb; res.append(tuple(v))
        else:
            for co in (1, 3, 5, 7):
                for cb in range(4):
                    v = [0, 0, 0]; v[i0] = 1; v[i1] = co; v[c4_coord] = 2*cb; res.append(tuple(v))
        return res

    ca_16, cb_16, cd_16 = make_c((i0,)), make_c((i1,)), make_c((i0, i1))
    ord4_28 = [(c0, c1, c2) for c0, c1, c2 in product(range(4), repeat=3) if next((c for c in (c0, c1, c2) if c & 1), None) == 1]
    ord8_48 = ca_16 + cb_16 + cd_16
    c16_i0 = []
    for c_other in range(8):
        for c_4 in range(4):
            v = [0, 0, 0]; v[i0] = 1; v[i1] = 2*c_other; v[c4_coord] = 4*c_4; c16_i0.append(tuple(v))
    mods_q = [8, 8, 8]; mods_q[c4_coord] = 4
    thm3_cnt = 0
    for pts in u_sols:
        anc = set()
        for bp in basis_pts:
            for ip, (e, _) in enumerate(pts):
                if (e[0]&1, e[1]&1, e[2]&1) == bp: anc.add(ip); break
        L0 = get_lifts_3d_np(pts, ca_16, anc, False)
        if len(L0) == 0: continue
        L1 = get_lifts_3d_np(pts, cb_16, anc, False)
        if len(L1) == 0: continue
        Ld = get_lifts_3d_np(pts, cd_16, anc, True)
        if len(Ld) == 0: continue
        for vt in compat_2way_all(pts, L0, L1, Ld):
            ok = True; lpts = []
            for (e, _), v_t in zip(pts, vt):
                for (sh0, sh1), cnt in zip([(0,0), (0,4), (4,0), (4,4)], v_t):
                    if cnt > 1: ok = False; break
                    if cnt == 1:
                        el = list(e); el[i0] += sh0; el[i1] += sh1; lpts.append(tuple(el))
                if not ok: break
            if not ok: continue
            if len(set((el[i0], el[i1], el[c4_coord] & 1) for el in lpts)) < 12: continue
            dc = Counter(); ok_d = True
            for u in lpts:
                for v in lpts:
                    if u == v: continue
                    df = ((u[0]-v[0])%mods_q[0], (u[1]-v[1])%mods_q[1], (u[2]-v[2])%mods_q[2])
                    dc[df] += 1
                    if dc[df] > 4: ok_d = False; break
                if not ok_d: break
            if not ok_d: continue
            ze = ord2_z_even; zo = 0
            for c0, c1, c2 in ord4_28:
                re = im = 0
                for el in lpts:
                    ph = (c0*el[0] + c1*el[1] + c2*el[2]) & 3
                    if ph == 0: re += 1
                    elif ph == 2: re -= 1
                    elif ph == 1: im += 1
                    else: im -= 1
                if re == 0 and im == 0:
                    if ((c0, c1, c2)[c4_coord] & 1) == 0: ze += 2
                    else: zo += 2
            for c0, c1, c2 in ord8_48:
                sl0 = sl1 = sl2 = sl3 = 0
                for el in lpts:
                    ph = (c0*el[0] + c1*el[1] + c2*el[2]) & 7
                    if ph == 0: sl0 += 1
                    elif ph == 1: sl1 += 1
                    elif ph == 2: sl2 += 1
                    elif ph == 3: sl3 += 1
                    elif ph == 4: sl0 -= 1
                    elif ph == 5: sl1 -= 1
                    elif ph == 6: sl2 -= 1
                    else: sl3 -= 1
                if sl0 == 0 and sl1 == 0 and sl2 == 0 and sl3 == 0:
                    if ((c0, c1, c2)[c4_coord] & 2) == 0: ze += 4
                    else: zo += 4
            if ze < 40 or zo < 32: continue
            thm3_cnt += 1
            assert check_ord16_lift_np(lpts, c16_i0, basis_pts) == 0
    print(f"  (4,4,2) {mode_name} (batch={batch}): Thm3={thm3_cnt} -> ord16=0 ({time.time()-t0:.2f}s)")


def run_module_E1():
    p2 = {(b0, b1, b2): (4 if (b0, b1, b2) == (0, 0, 0) else (2 if b2 == 1 else 0)) for b0, b1, b2 in product([0, 1], repeat=3)}
    _run_442_case(p2, [(0,0,0), (0,0,1), (0,1,1), (1,0,1)], {(0,0,0), (0,1,1), (1,0,1)}, 2, 0, "P2a")


def run_module_E2():
    p2 = {(b0, b1, b2): (4 if (b0, b1, b2) == (0, 0, 0) else (2 if b2 == 1 else 0)) for b0, b1, b2 in product([0, 1], repeat=3)}
    _run_442_case(p2, [(0,0,0), (0,0,1), (0,1,1), (1,0,1)], {(0,0,0), (0,0,1), (1,0,1)}, 1, 0, "P2b")


def run_module_E3(batch=None):
    p4 = {(b0, b1, b2): (0 if (b0, b1) == (0, 0) else 2) for b0, b1, b2 in product([0, 1], repeat=3)}

    def p4_s3(m, _, by_c):
        m.Add(by_c[(0, 1, 0)][0] >= by_c[(1, 0, 0)][0])
        m.Add(by_c[(1, 0, 0)][0] >= by_c[(1, 1, 0)][0])

    _run_442_case(p4, [(0,1,0), (0,1,1), (1,0,0), (1,1,0)], {(0,1,0), (1,0,0), (1,1,0)}, 2, 4, "P4", extra_c=p4_s3, batch=batch)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--module", default="all",
                    choices=["all", "A", "B", "C", "D1", "D2", "D3", "D4a", "D4b", "E1", "E2", "E3", "E3a", "E3b"])
    args = ap.parse_args()
    dispatch = {
        "A": [run_module_A],
        "B": [run_module_B],
        "C": [run_module_C],
        "D1": [run_module_D1],
        "D2": [run_module_D2],
        "D3": [run_module_D3],
        "D4a": [run_module_D4a],
        "D4b": [run_module_D4b],
        "E1": [run_module_E1],
        "E2": [run_module_E2],
        "E3": [lambda: run_module_E3(None)],
        "E3a": [lambda: run_module_E3((0, 3939))],
        "E3b": [lambda: run_module_E3((3939, 7878))],
        "all": [run_module_A, run_module_B, run_module_C, run_module_D1, run_module_D2,
                run_module_D3, run_module_D4a, run_module_D4b, run_module_E1, run_module_E2,
                lambda: run_module_E3(None)],
    }
    t0 = time.time()
    for fn in dispatch[args.module]:
        fn()
    print(f"=== COMPLETED --module {args.module} IN {time.time()-t0:.2f}s (ZERO FLOAT64) ===")


if __name__ == "__main__":
    main()
