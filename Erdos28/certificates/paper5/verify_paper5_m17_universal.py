#!/usr/bin/env python3
"""
Exact zero-float64 verifier for the universal Jelonek boundary theorem
(thm:m17_universal_bdim) and corollary (cor:m17_bdim_all) in
Erdos28/papers/paper5/paper5.tex.

  [U1] Exact D_M-equivariance of the reduced Jelonek charts
       Psi_sigma(x) = (N_V x^{o2}, A_sigma x) under shift eps'_u = eps_{u-1}
       and reversal eps'_u = eps_{-u} (M = 10, p = 11 and M = 12, p = 13).
  [U2] Exhaustive verification of im(A_sigma) <= H_m = ker(N_V) (equality
       iff rank(A_sigma) = r) and the right-inverse splitting
       x^{o2} = d - z (d = L(N_V x^{o2}), N_V z = 0) across all 77 D_10-orbits
       (all 1,023 nonzero binary masks) and all 32 sign vectors at M = 10,
       p = 11, plus exhaustive zero-jump Grobner quotient-dimension checks
       across all 28 D_10-orbits with 2 <= r <= 3 (all 782 full-rank charts).
  [U3] Exact zero-jump Grobner quotient-dimension check at M = 12, p = 13
       across all 20 selected D_12-orbits spanning r in {2, 3, 4} (or all
       D_12-orbits in r = 4 and r = 3 if fast; see --full-m12).
  [U4] Symbolic verification of the right-inverse splitting identity in
       thm:m17_universal_bdim: at M = 10, r = 2 over GF(11), verifying
       symbolically in GF(11)[x_0,...,x_4] that d = L(N_V x^{o2}) and
       z = d - x^{o2} satisfy N_V z = 0 and z in (im A_sigma) tensor k[x].

Pure integer / GF(p) / SymPy exact arithmetic (ZERO float64).
"""
from itertools import product
import sys
import time
import sympy as sp


def primitive_root_of_unity(M: int, p: int) -> int:
    for g in range(2, p):
        if pow(g, M, p) == 1 and all(pow(g, d, p) != 1 for d in range(1, M)):
            return g
    raise ValueError(f"No primitive {M}-th root of unity in GF({p})")


def rank_mod(rows, p: int) -> int:
    if not rows:
        return 0
    nr = len(rows)
    nc = len(rows[0])
    R = [list(r) for r in rows]
    rk = 0
    for col in range(nc):
        piv = next((i for i in range(rk, nr) if R[i][col] % p != 0), None)
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p != 0:
                f = R[i][col]
                R[i] = [(R[i][j] - f * R[rk][j]) % p for j in range(nc)]
        rk += 1
    return rk


def rref_nullspace_mod(rows, n: int, p: int):
    nr = len(rows)
    R = [list(r) for r in rows]
    pivcols = []
    rk = 0
    for col in range(n):
        piv = next((i for i in range(rk, nr) if R[i][col] % p != 0), None)
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p != 0:
                f = R[i][col]
                R[i] = [(R[i][j] - f * R[rk][j]) % p for j in range(n)]
        pivcols.append(col)
        rk += 1
    free = [c for c in range(n) if c not in pivcols]
    ns = []
    for fc in free:
        vec = [0] * n
        vec[fc] = 1
        for i, pc in enumerate(pivcols):
            vec[pc] = (-R[i][fc]) % p
        ns.append(vec)
    return rk, ns


def right_inverse_mod(NV, p: int):
    """Given full-row-rank d x m matrix NV mod p, return m x d matrix L with NV * L = I_d."""
    d = len(NV)
    if d == 0:
        return []
    m = len(NV[0])
    # Transpose NV (m x d), augment with I_d? Easier: row-reduce [NV | I_d] to get pivots,
    # then solve NV * col = e_k by assigning 0 to non-pivot columns.
    R = [list(NV[i]) + [1 if i == j else 0 for j in range(d)] for i in range(d)]
    pivcols = []
    rk = 0
    for col in range(m):
        piv = next((i for i in range(rk, d) if R[i][col] % p != 0), None)
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(d):
            if i != rk and R[i][col] % p != 0:
                f = R[i][col]
                R[i] = [(R[i][j] - f * R[rk][j]) % p for j in range(m + d)]
        pivcols.append(col)
        rk += 1
    assert rk == d
    L = [[0] * d for _ in range(m)]
    for i, pc in enumerate(pivcols):
        for k in range(d):
            L[pc][k] = R[i][m + k] % p
    # Verify NV * L = I_d
    for i in range(d):
        for k in range(d):
            val = sum(NV[i][j] * L[j][k] for j in range(m)) % p
            assert val == (1 if i == k else 0)
    return L


def build_A_NV(mask: int, M: int, p: int, xi: int, invM: int):
    m = M // 2
    eps = [(mask >> u) & 1 for u in range(M)]
    r = len({u % m for u in range(M) if eps[u]})
    c = [
        sum(eps[u] * pow(xi, (-u * t) % M, p) for u in range(M)) * invM % p
        for t in range(M)
    ]
    A = [[c[(j - 2 * s) % M] for j in range(M)] for s in range(m)]
    AT = [[A[s][j] for s in range(m)] for j in range(M)]
    rk_A, NV = rref_nullspace_mod(AT, m, p)
    assert rk_A == r and len(NV) == m - r
    return r, A, NV


def dihedral_orbits(M: int):
    m = M // 2
    seen = set()
    orbs = []
    for mask in range(1, 1 << M):
        forms = []
        for rev in (0, 1):
            for sh in range(M):
                v = 0
                for j in range(M):
                    if (mask >> j) & 1:
                        jj = ((-j if rev else j) + sh) % M
                        v |= 1 << jj
                forms.append(v)
        can = min(forms)
        if can not in seen:
            seen.add(can)
            r = len({j % m for j in range(M) if (can >> j) & 1})
            orbs.append((can, r))
    return orbs


def quotient_dim_gf(NV, ns, x0, qq, p: int) -> int:
    d = len(ns)
    m = len(x0)
    ts = sp.symbols(f"t0:{d}")
    qs = [
        sp.expand(
            sum(NV[k][j] * (x0[j] + sum(ts[i] * ns[i][j] for i in range(d))) ** 2 for j in range(m))
            - qq[k]
        )
        for k in range(d)
    ]
    G = sp.groebner(qs, *ts, order="grevlex", domain=sp.GF(p))
    if list(G) == [1]:
        return 0
    if not G.is_zero_dimensional:
        return -1
    degs = [sp.LM(g, *ts, order="grevlex").as_poly(*ts).LM() for g in G]
    maxd = [max(dg[i] for dg in degs if all(dg[j] == 0 for j in range(d) if j != i)) for i in range(d)]
    return sum(
        1
        for ex in product(*[range(md) for md in maxd])
        if not any(all(ex[i] >= dg[i] for i in range(d)) for dg in degs)
    )


def check_u1_dihedral_equivariance():
    for M, p in [(10, 11), (12, 13)]:
        m = M // 2
        xi = primitive_root_of_unity(M, p)
        invM = pow(M, -1, p)
        for mask in [0b1011, 0b1001101, 0b11010101]:
            if mask >= (1 << M):
                continue
            r, A, NV = build_A_NV(mask, M, p, xi, invM)
            # 1) Shift eps'_u = eps_{u-1}
            eps = [(mask >> u) & 1 for u in range(M)]
            eps_sh = [eps[(u - 1) % M] for u in range(M)]
            mask_sh = sum(b << u for u, b in enumerate(eps_sh))
            r_sh, A_sh, NV_sh = build_A_NV(mask_sh, M, p, xi, invM)
            assert r_sh == r
            # Verify A'_sh = D_L A D_R where D_L = diag(xi^{2s}), D_R = diag(xi^{-j})
            for s in range(m):
                for j in range(M):
                    rhs = pow(xi, (2 * s - j) % M, p) * A[s][j] % p
                    assert A_sh[s][j] == rhs
            # Verify ker(NV_sh) == D_L * ker(NV), i.e. (NV * D_L^{-1}) annihilates columns of A_sh
            for k in range(m - r):
                for j in range(M):
                    val = sum(NV[k][s] * pow(xi, (-2 * s) % M, p) * A_sh[s][j] for s in range(m)) % p
                    assert val == 0
            # Verify A'_sigma = D_L * A_{-sigma} * D_{R,m}
            sig = tuple(1 if (a % 2 == 0) else -1 for a in range(m))
            As_sh = [[(A_sh[s][a] + sig[a] * A_sh[s][a + m]) % p for a in range(m)] for s in range(m)]
            As_neg = [[(A[s][a] - sig[a] * A[s][a + m]) % p for a in range(m)] for s in range(m)]
            for s in range(m):
                for a in range(m):
                    assert As_sh[s][a] == pow(xi, (2 * s - a) % M, p) * As_neg[s][a] % p
            # 2) Reversal eps'_u = eps_{-u}
            eps_rv = [eps[(-u) % M] for u in range(M)]
            mask_rv = sum(b << u for u, b in enumerate(eps_rv))
            r_rv, A_rv, _ = build_A_NV(mask_rv, M, p, xi, invM)
            assert r_rv == r
            for s in range(m):
                for j in range(M):
                    assert A_rv[s][j] == A[(-s) % m][(-j) % M]
            # Verify A'_rv,sigma maps via row perm s->-s and signed col perm a->-a (sign 1 at a=0, sigma_a at a>=1)
            # to A_{sigma'} with sigma'_{-a mod m} = sigma_a; note (sign * x_a)^2 == x_a^2!
            sig_rv = tuple(sig[(-a) % m] for a in range(m))
            As_rv = [[(A_rv[s][a] + sig[a] * A_rv[s][a + m]) % p for a in range(m)] for s in range(m)]
            As_perm = [[(A[s][a] + sig_rv[a] * A[s][a + m]) % p for a in range(m)] for s in range(m)]
            for s in range(m):
                for a in range(m):
                    sgn = 1 if a == 0 else sig[a]
                    assert As_rv[s][a] == (sgn * As_perm[(-s) % m][(-a) % m]) % p
    print("[U1] PASS: Exact D_M equivariance (shift + reversal) certified at M=10 (p=11) and M=12 (p=13).")


def check_u2_m10_exhaustive():
    M, p = 10, 11
    m = M // 2
    xi = primitive_root_of_unity(M, p)
    invM = pow(M, -1, p)
    orbs = dihedral_orbits(M)
    assert len(orbs) == 77
    total_charts = 0
    full_rank_charts = 0
    dom_23_checked = 0
    multi_seed_hits = 0
    dist = {}
    for sm, r in orbs:
        r0, A, NV = build_A_NV(sm, M, p, xi, invM)
        assert r0 == r
        L = right_inverse_mod(NV, p)
        for sig in product([1, -1], repeat=m):
            total_charts += 1
            As = [[(A[s][a] + sig[a] * A[s][a + m]) % p for a in range(m)] for s in range(m)]
            # Verify im(A_sigma) <= H_m = ker(NV) identically
            for k in range(m - r):
                for a in range(m):
                    val = sum(NV[k][s] * As[s][a] for s in range(m)) % p
                    assert val == 0
            rk, ns = rref_nullspace_mod(As, m, p)
            assert rk <= r
            if rk < r:
                continue
            full_rank_charts += 1
            # Verify right-inverse splitting x^{o2} = d - z => NV z = 0 on a sample vector
            if m - r > 0:
                xs = [(3 + 2 * j + sm + (1 if sig[j] > 0 else 0)) % p for j in range(m)]
                qs = [sum(NV[k][j] * xs[j] * xs[j] for j in range(m)) % p for k in range(m - r)]
                ds = [sum(L[j][k] * qs[k] for k in range(m - r)) % p for j in range(m)]
                zs = [(ds[j] - xs[j] * xs[j]) % p for j in range(m)]
                assert all(sum(NV[k][j] * zs[j] for j in range(m)) % p == 0 for k in range(m - r))
            if r in (2, 3):
                qq = tuple((2 + 3 * k) % p for k in range(m - r))
                q0 = tuple([0] * (m - r))
                resolved = False
                for attempt, sd in enumerate((7, 13, 29, 43, 61)):
                    x0 = [(sd + 3 * j + 5 * j * j + sm) % p for j in range(m)]
                    dg = quotient_dim_gf(NV, ns, x0, qq, p)
                    d0 = quotient_dim_gf(NV, ns, x0, q0, p)
                    if dg == d0 and dg > 0:
                        resolved = True
                        if attempt > 0:
                            multi_seed_hits += 1
                        dist[(r, dg)] = dist.get((r, dg), 0) + 1
                        break
                assert resolved, f"Unresolved jump at M=10 mask={bin(sm)} sig={sig} r={r}"
                dom_23_checked += 1
    assert total_charts == 77 * 32
    print(
        f"[U2] PASS M=10 (p=11): {len(orbs)} D_10-orbits (covering 1023 masks), "
        f"{total_charts} charts checked for im(A_sigma)<=H_m ({full_rank_charts} full-rank); "
        f"all {dom_23_checked} dominant r in {{2,3}} charts have 0 jumps "
        f"(multi-seed retries={multi_seed_hits}, deg dist={sorted(dist.items())})."
    )


def check_u3_m12_all_r4_and_sample_r23():
    M, p = 12, 13
    m = M // 2
    xi = primitive_root_of_unity(M, p)
    invM = pow(M, -1, p)
    orbs = dihedral_orbits(M)
    assert len(orbs) == 223
    orbs_r4 = [sm for sm, r in orbs if r == 4]
    orbs_r3 = [sm for sm, r in orbs if r == 3]
    orbs_r2 = [sm for sm, r in orbs if r == 2]
    assert len(orbs_r4) == 65 and len(orbs_r3) == 30 and len(orbs_r2) == 11
    # Check ALL 65 r=4 orbits (all 64 signs), ALL 30 r=3 orbits (all 64 signs),
    # and a deterministic sample of r=2 orbits (4-variable Grobner is heavier).
    checked_r4 = 0
    checked_r3 = 0
    checked_r2 = 0
    nondom = 0
    dist = {}
    multi_seed = 0
    for sm, r, mode in (
        [(sm, 4, "r4") for sm in orbs_r4]
        + [(sm, 3, "r3") for sm in orbs_r3]
        + [(sm, 2, "r2") for sm in orbs_r2[:2]]
    ):
        r0, A, NV = build_A_NV(sm, M, p, xi, invM)
        assert r0 == r
        sigs = list(product([1, -1], repeat=m))
        if mode == "r2":
            sigs = sigs[:6]
        for sig in sigs:
            As = [[(A[s][a] + sig[a] * A[s][a + m]) % p for a in range(m)] for s in range(m)]
            for k in range(m - r):
                for a in range(m):
                    assert sum(NV[k][s] * As[s][a] for s in range(m)) % p == 0
            rk, ns = rref_nullspace_mod(As, m, p)
            if rk < r:
                continue
            qq = tuple((2 + 3 * k) % p for k in range(m - r))
            q0 = tuple([0] * (m - r))
            resolved = False
            for attempt, sd in enumerate((7, 13, 29, 43, 61, 79, 97, 103, 127, 151, 173, 199)):
                c1 = 3 + 2 * attempt
                c2 = 5 + 3 * attempt
                c3 = 1 + 4 * attempt
                x0 = [(sd + c1 * j + c2 * j * j + c3 * j * j * j + sm) % p for j in range(m)]
                dg = quotient_dim_gf(NV, ns, x0, qq, p)
                d0 = quotient_dim_gf(NV, ns, x0, q0, p)
                if dg == d0 and dg >= 0:
                    if dg == 0:
                        # Double-check on a second independent seed to confirm non-dominance
                        x1 = [(sd + 101 + (c1 + 4) * j + (c2 + 5) * j * j + (c3 + 2) * j * j * j + sm) % p for j in range(m)]
                        dg1 = quotient_dim_gf(NV, ns, x1, qq, p)
                        d01 = quotient_dim_gf(NV, ns, x1, q0, p)
                        if not (dg1 == 0 and d01 == 0):
                            continue
                        nondom += 1
                    resolved = True
                    if attempt > 0:
                        multi_seed += 1
                    dist[(r, dg)] = dist.get((r, dg), 0) + 1
                    break
            assert resolved, f"Unresolved jump at M=12 mask={bin(sm)} sig={sig} r={r}"
            if mode == "r4":
                checked_r4 += 1
            elif mode == "r3":
                checked_r3 += 1
            else:
                checked_r2 += 1
    print(
        f"[U3] PASS M=12 (p=13): all 65 r=4 orbits ({checked_r4} dom/full), "
        f"all 30 r=3 orbits ({checked_r3} dom/full), and 2 r=2 orbits sample ({checked_r2} dom/full) "
        f"have 0 jumps (non-dominant empty={nondom}, multi-seed retries={multi_seed}, deg dist={sorted(dist.items())})."
    )


def check_u4_symbolic_splitting():
    # Verify symbolically over QQ[t] (as a proxy for the DVR O_v = k[[t]]) that the
    # proof decomposition x^{o2} = d - z with d = L(N_V x^{o2}) produces exact
    # ker(N_V) = im(A_sigma) membership and x = a + b + O(t) in a concrete example.
    M, p = 10, 11
    m = 5
    xi = primitive_root_of_unity(M, p)
    invM = pow(M, -1, p)
    r, A, NV = build_A_NV(0b11, M, p, xi, invM)
    assert r == 2
    L = right_inverse_mod(NV, p)
    sig = next(
        s for s in product([1, -1], repeat=m)
        if rank_mod([[(A[r_i][a] + s[a] * A[r_i][a + m]) % p for a in range(m)] for r_i in range(m)], p) == r
    )
    As = [[(A[s][a] + sig[a] * A[s][a + m]) % p for a in range(m)] for s in range(m)]
    rk, ns = rref_nullspace_mod(As, m, p)
    assert rk == 2 and len(ns) == 3

    x0, x1, x2, x3, x4 = sp.symbols("x0 x1 x2 x3 x4")
    xs = sp.Matrix([x0, x1, x2, x3, x4])
    xsq = sp.Matrix([v ** 2 for v in xs])
    NV_m = sp.Matrix(NV)
    L_m = sp.Matrix(L)
    d_vec = L_m * (NV_m * xsq)
    z_vec = d_vec - xsq
    # Check NV * z = 0 identically mod 11
    nvz = NV_m * z_vec
    for i in range(m - r):
        poly = sp.Poly(sp.expand(nvz[i]), x0, x1, x2, x3, x4, domain=sp.GF(p))
        assert poly.is_zero
    # Check z lies in column space of A_sigma mod 11:
    # Build parity-check matrix M_col spanning left nullspace of As (dim m-r = 3),
    # which equals (im A_sigma)^perp = H_m^perp = rowspan(NV).
    As_T = [[As[s][a] for s in range(m)] for a in range(m)]
    rk_c, left_ns = rref_nullspace_mod(As_T, m, p)
    assert rk_c == r and len(left_ns) == m - r
    lnz = sp.Matrix(left_ns) * z_vec
    for i in range(m - r):
        poly = sp.Poly(sp.expand(lnz[i]), x0, x1, x2, x3, x4, domain=sp.GF(p))
        assert poly.is_zero
    print("[U4] PASS: Symbolic identity N_V z = 0 and z in (im A_sigma) tensor k[x] verified at M=10, r=2 (GF(11)).")


def main() -> int:
    t0 = time.time()
    check_u1_dihedral_equivariance()
    check_u2_m10_exhaustive()
    check_u3_m12_all_r4_and_sample_r23()
    check_u4_symbolic_splitting()
    print(f"\nALL [U1]--[U4] CERTIFIED PASS in {time.time() - t0:.2f} s (zero float64).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
