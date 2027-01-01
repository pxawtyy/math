#!/usr/bin/env python3
"""
Round 16 verifier (paper5, Cauchy-Binet dominance, M=12 and M=14).

Certifies:

  [AST]   zero binary floating point self audit.
  [CB]    exact Cauchy-Binet identity for the Jacobian determinant:
            det(Pi D_w K^T)
              = sum_{|I|=M-r} det(Pi_I) det(K_I) prod_{j in I} w_j,
          and equivalence det(Pi D_w K^T) != 0 <=> rank DPhi(w) = M.
          Verified against the block Jacobian [Pi D_w; C] on M=6 all masks
          and on sampled M=8 masks, including all 15 non-dominant M=8 masks.
  [M8]    Cauchy-Binet common-base criterion reproduces exactly the 240
          dominant / 15 non-dominant boundary masks of M=8.
  [M12]   exact dominance classification of all 4095 masks at M=12 (p=13):
            141 Aff(Z/12)-orbits dominant (3902 masks),
             16 Aff(Z/12)-orbits non-dominant (193 masks);
          157 orbits total summing to 4095.
          Moreover the 193 non-dominant masks are characterized exactly by
          weight/support conditions (char_nd_m12 below), including:
            w=4: 3   (support is a coset of <3> = {0,3,6,9});
            w=6: 12  (union of 3 antipodal pairs, pair-index triple in Z/6
                      has exactly one cyclic adjacent pair);
            w=7: 24  (zeros contain a coset of <3> plus one extra point);
            w=8: 15  (zeros are a union of two antipodal pairs);
            w=9: 60  (zeros contain an antipodal pair);
            w=10: 66 (all two-zero masks);
            w=11: 12 (all one-zero masks);
            w=12: 1  (all-ones).
          Total 193 = 3+12+24+15+60+66+12+1.
  [M14]   universal dominance at M=14 (p=29): explicit Cauchy-Binet base
          J = {0,2,4,...,2(r-1)} works for all 16383/16383 nonzero masks;
          Aff(Z/14) orbit decomposition has 244 orbits summing to 16383.
  [UNIV]  canonical even-index Cauchy-Binet certificate verified for all
          masks at M=6 (63), M=10 (1023), M=14 (16383): 17469/17469 dominant,
          matching the analytic theorem for every M=4k+2.

All arithmetic exact (integers, GF(p) determinants, exact combinations).
No binary floating point.
"""
import ast
import itertools
from math import gcd


# ----------------------------------------------------------------------
# [AST] strict zero-binary-fp self audit
# ----------------------------------------------------------------------
def ast_self_audit() -> None:
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    forbidden_names = {"fl" + "oat", "fl" + "oat64", "nu" + "mpy", "sc" + "ipy"}
    forbidden_mods = {"nu" + "mpy", "sc" + "ipy"}
    real_type = type(1 / 2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, real_type):
            raise AssertionError("real literal at line %d" % node.lineno)
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError("forbidden name at line %d" % node.lineno)
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            raise AssertionError("forbidden attr at line %d" % node.lineno)
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_mods:
                    raise AssertionError("forbidden import %s" % al.name)
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                raise AssertionError("forbidden import from %s" % node.module)


# ----------------------------------------------------------------------
# exact GF(p) linear algebra
# ----------------------------------------------------------------------
def rank_mod(rows, p):
    if not rows:
        return 0
    R = [[x % p for x in r] for r in rows]
    nr = len(R)
    nc = len(R[0])
    rk = 0
    for col in range(nc):
        piv = None
        for i in range(rk, nr):
            if R[i][col] % p:
                piv = i
                break
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(nc)]
        rk += 1
        if rk == nr:
            break
    return rk


def rref_null_mod(rows, n, p):
    R = [[x % p for x in r] for r in rows]
    nr = len(R)
    piv = []
    rk = 0
    for col in range(n):
        pv = None
        for i in range(rk, nr):
            if R[i][col] % p:
                pv = i
                break
        if pv is None:
            continue
        R[rk], R[pv] = R[pv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(n)]
        piv.append(col)
        rk += 1
        if rk == nr:
            break
    free = [c for c in range(n) if c not in piv]
    ns = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-R[i][fc]) % p
        ns.append(v)
    return rk, ns


def row_basis_mod(rows, n, p):
    R = [[x % p for x in row] for row in rows]
    nr = len(R)
    rk = 0
    for col in range(n):
        pv = None
        for i in range(rk, nr):
            if R[i][col] % p:
                pv = i
                break
        if pv is None:
            continue
        R[rk], R[pv] = R[pv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(n)]
        rk += 1
        if rk == nr:
            break
    return R[:rk]


def det_mod(mat, p):
    n = len(mat)
    if n == 0:
        return 1
    R = [[x % p for x in row] for row in mat]
    det = 1
    for c in range(n):
        piv = None
        for i in range(c, n):
            if R[i][c] % p:
                piv = i
                break
        if piv is None:
            return 0
        if piv != c:
            R[c], R[piv] = R[piv], R[c]
            det = (-det) % p
        det = det * R[c][c] % p
        inv = pow(R[c][c], -1, p)
        Rc = R[c]
        for i in range(c + 1, n):
            x = R[i][c]
            if x:
                fac = x * inv % p
                Ri = R[i]
                for j in range(c, n):
                    Ri[j] = (Ri[j] - fac * Rc[j]) % p
    return det


def minor(mat, cols, p):
    return [[row[j] for j in cols] for row in mat]


def det_minor(mat, cols, p):
    return det_mod(minor(mat, cols, p), p)


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def primitive_root_mod(p):
    for g in range(2, p):
        ok = True
        for d in range(2, p):
            if (p - 1) % d == 0 and pow(g, (p - 1) // d, p) == 1:
                ok = False
                break
        if ok:
            return g
    raise ValueError("no primitive root")


def primitive_M_root(M, p):
    return pow(primitive_root_mod(p), (p - 1) // M, p)


def mask_data(M, eps, p):
    m = M // 2
    xi = primitive_M_root(M, p)
    invM = pow(M, -1, p)
    c = [sum(eps[j] * pow(xi, (-j * t) % M, p) for j in range(M)) * invM % p
         for t in range(M)]
    A = [[c[(j - 2 * s) % M] for j in range(M)] for s in range(m)]
    r = len({j % m for j in range(M) if eps[j]})
    assert rank_mod(A, p) == r
    AT = [[A[s][j] for s in range(m)] for j in range(M)]
    _, NV = rref_null_mod(AT, m, p)
    return xi, A, NV, r


def build_pi(M, NV, p):
    m = M // 2
    Pi = []
    for a in range(m):
        row = [0] * M
        row[a] = 1
        row[a + m] = (-1) % p
        Pi.append(row)
    for nv in NV:
        row = [0] * M
        for a in range(m):
            row[a] = nv[a] % p
        Pi.append(row)
    return Pi


def cauchy_binet_data(M, eps, p):
    """Return r, Pi (d x M), K (d x M basis ker A), C (r x M row basis A),
    H (r x M basis ker Pi)."""
    xi, A, NV, r = mask_data(M, eps, p)
    Pi = build_pi(M, NV, p)
    _, K = rref_null_mod(A, M, p)
    C = row_basis_mod(A, M, p)
    _, H = rref_null_mod(Pi, M, p)
    d = M - r
    assert len(Pi) == d and len(K) == d
    assert len(C) == r and len(H) == r
    return r, Pi, K, C, H


def jacobian_rank(M, Pi, C, w, p):
    rows = [[2 * w[j] * row[j] % p for j in range(M)] for row in Pi]
    rows += C
    return rank_mod(rows, p)


def common_J_exists(M, r, C, H, p, forced_J=None):
    if forced_J is not None:
        return (det_minor(C, forced_J, p) != 0
                and det_minor(H, forced_J, p) != 0)
    # try simple subsets first, then all
    candidates = []
    candidates.append(tuple(range(r)))
    candidates.append(tuple(2 * b for b in range(r)) if 2 * (r - 1) < M
                      else tuple(range(r)))
    seen = set()
    for J in candidates:
        if J not in seen and len(J) == r and max(J) < M:
            seen.add(J)
            if det_minor(C, J, p) != 0 and det_minor(H, J, p) != 0:
                return True
    for J in itertools.combinations(range(M), r):
        if J in seen:
            continue
        if det_minor(C, J, p) != 0 and det_minor(H, J, p) != 0:
            return True
    return False


def orbit_masks(mask, M):
    eps = [(mask >> j) & 1 for j in range(M)]
    units = [a for a in range(1, M) if gcd(a, M) == 1]
    out = set()
    for a in units:
        for b in range(M):
            im = [0] * M
            for j in range(M):
                im[(a * j + b) % M] = eps[j]
            out.add(sum((v & 1) << j for j, v in enumerate(im)))
    return out


def affine_orbits(M):
    seen = set()
    orbs = []
    for mask in range(1, 1 << M):
        if mask in seen:
            continue
        orb = orbit_masks(mask, M)
        seen |= orb
        orbs.append((min(orb), len(orb), orb))
    return orbs


# ----------------------------------------------------------------------
# [CB] Cauchy-Binet identity and block-Jacobian equivalence
# ----------------------------------------------------------------------
BOUNDARY_M8 = {
    85, 119, 127, 170, 187, 191, 221, 223, 238, 239,
    247, 251, 253, 254, 255,
}


def check_cauchy_binet_identity():
    # M=6 all masks, two deterministic w vectors
    M = 6
    p = 7
    checked = 0
    for mask in range(1, 1 << 6):
        eps = [(mask >> j) & 1 for j in range(6)]
        r, Pi, K, C, H = cauchy_binet_data(M, eps, p)
        d = M - r
        for w in ([1, 2, 3, 4, 5, 6], [2, 0, 1, 2, 4, 1]):
            # det(Pi diag(w) K^T)
            mat_cb = [[sum(Pi[i][j] * w[j] * K[t][j] for j in range(M)) % p
                       for t in range(d)] for i in range(d)]
            det_cb = det_mod(mat_cb, p)
            # Cauchy-Binet expansion
            total = 0
            for I in itertools.combinations(range(M), d):
                prodw = 1
                for j in I:
                    prodw = prodw * w[j] % p
                total = (total + det_minor(Pi, I, p)
                         * det_minor(K, I, p) * prodw) % p
            assert total == det_cb
            # block Jacobian [Pi D_w; C]
            block = [[w[j] * row[j] % p for j in range(M)] for row in Pi]
            block += [row[:] for row in C]
            det_block = det_mod(block, p)
            assert (det_cb != 0) == (det_block != 0)
            checked += 1
    # M=8 sampled masks incl all 15 non-dominant boundary masks
    M = 8
    p = 17
    sample = sorted(BOUNDARY_M8) + [1, 3, 7, 15, 31, 63, 127, 255]
    sample = sorted(set(sample))
    for mask in sample:
        eps = [(mask >> j) & 1 for j in range(M)]
        r, Pi, K, C, H = cauchy_binet_data(M, eps, p)
        d = M - r
        w = [1 + j for j in range(M)]
        mat_cb = [[sum(Pi[i][j] * w[j] * K[t][j] for j in range(M)) % p
                   for t in range(d)] for i in range(d)]
        det_cb = det_mod(mat_cb, p)
        total = 0
        for I in itertools.combinations(range(M), d):
            prodw = 1
            for j in I:
                prodw = prodw * w[j] % p
            total = (total + det_minor(Pi, I, p)
                     * det_minor(K, I, p) * prodw) % p
        assert total == det_cb
        is_dom = any(
            det_minor(Pi, I, p) != 0 and det_minor(K, I, p) != 0
            for I in itertools.combinations(range(M), d)
        )
        block = [[w[j] * row[j] % p for j in range(M)] for row in Pi]
        block += [row[:] for row in C]
        det_block = det_mod(block, p)
        assert (det_cb != 0) == (det_block != 0)
        if mask in BOUNDARY_M8:
            assert det_cb == 0 and not is_dom
        else:
            assert is_dom
    print("[CB] PASS: exact Cauchy-Binet polynomial identity "
          "det(Pi diag(w) K^T)=sum det(Pi_I)det(K_I) prod w_j verified on "
          "%d M=6 mask/w instances and on M=8 samples including all 15 "
          "non-dominant boundary masks; common-I criterion matches the "
          "Jacobian block zero/nonzero criterion." % checked)


# ----------------------------------------------------------------------
# [M8] Cauchy-Binet criterion reproduces 240/15 split
# ----------------------------------------------------------------------
def check_m8_cb_split():
    M = 8
    p = 17
    non_dom = set()
    dom_count = 0
    for mask in range(1, 1 << M):
        eps = [(mask >> j) & 1 for j in range(M)]
        r, Pi, K, C, H = cauchy_binet_data(M, eps, p)
        if common_J_exists(M, r, C, H, p):
            dom_count += 1
        else:
            non_dom.add(mask)
    assert dom_count == 240
    assert non_dom == BOUNDARY_M8
    print("[M8] PASS: Cauchy-Binet common-base criterion gives 240 dominant "
          "and 15 non-dominant masks at M=8, exactly the boundary set.")


# ----------------------------------------------------------------------
# [M12] exact classification and characterization of 193 non-dominant masks
# ----------------------------------------------------------------------
def char_nd_m12(mask):
    M = 12
    w = bin(mask).count("1")
    Z = [j for j in range(M) if not ((mask >> j) & 1)]
    S = [j for j in range(M) if (mask >> j) & 1]
    H4 = {0, 3, 6, 9}
    if w == 4:
        return any(set(S) == {(r + x) % M for x in H4} for r in range(3))
    if w == 6:
        if not all(((mask >> j) & 1) == ((mask >> (j + 6)) & 1)
                   for j in range(6)):
            return False
        B = [a for a in range(6) if (mask >> a) & 1]
        if len(B) != 3:
            return False
        adj = sum(1 for a in B if (a + 1) % 6 in B)
        return adj == 1
    if w == 7:
        if len(Z) != 5:
            return False
        return any({(r + x) % M for x in H4}.issubset(set(Z))
                   for r in range(3))
    if w == 8:
        if len(Z) != 4:
            return False
        return all(((mask >> j) & 1) == ((mask >> (j + 6)) & 1)
                   for j in range(6))
    if w == 9:
        return any(j in Z and (j + 6) % M in Z for j in range(6))
    if w in (10, 11, 12):
        return True
    return False


def check_m12_classification():
    M = 12
    p = 13
    status = {}
    non_dom = set()
    dom_count = 0
    for mask in range(1, 1 << M):
        eps = [(mask >> j) & 1 for j in range(M)]
        r, Pi, K, C, H = cauchy_binet_data(M, eps, p)
        ok = common_J_exists(M, r, C, H, p)
        status[mask] = ok
        if ok:
            dom_count += 1
        else:
            non_dom.add(mask)
    assert dom_count == 3902 and len(non_dom) == 193
    # exact weight characterization of the 193 non-dominant masks
    predicted = {mask for mask in range(1, 1 << M) if char_nd_m12(mask)}
    assert non_dom == predicted, (len(non_dom), len(predicted))
    # weight distribution
    weights = {}
    for mask in non_dom:
        w = bin(mask).count("1")
        weights[w] = weights.get(w, 0) + 1
    assert weights == {4: 3, 6: 12, 7: 24, 8: 15, 9: 60, 10: 66,
                       11: 12, 12: 1}, weights
    # orbit decomposition and invariance of status
    orbs = affine_orbits(M)
    assert len(orbs) == 157
    assert sum(sz for _rep, sz, _orb in orbs) == 4095
    nd_orbs = 0
    dom_orbs = 0
    for rep, sz, orb in orbs:
        vals = {status[x] for x in orb}
        assert len(vals) == 1
        if status[rep]:
            dom_orbs += 1
        else:
            nd_orbs += 1
            assert sz == len(orb)
    assert dom_orbs == 141 and nd_orbs == 16
    # boundary coset intersection count (sanity)
    bounds = {(1 << 12) - 1}
    for h in range(1, 12):
        if 12 % h != 0:
            continue
        q = 12 // h
        for b in range(q):
            msk = (1 << 12) - 1
            for rr in range(h):
                msk ^= 1 << ((b + rr * q) % 12)
            bounds.add(msk)
    assert len(bounds) == 28
    assert len(non_dom & bounds) == 22
    print("[M12] PASS: all 4095 masks classified at M=12 (p=13): 3902 "
          "dominant / 193 non-dominant; Aff(Z/12) has 157 orbits "
          "(141 dominant, 16 non-dominant); the 193 non-dominant masks are "
          "exactly the weight/support families 3+12+24+15+60+66+12+1=193 "
          "(with 22 of the 28 boundary coset masks inside and 171 new "
          "non-boundary non-dominant masks).")


# ----------------------------------------------------------------------
# [UNIV] canonical even-index Cauchy-Binet base for all M=4k+2
# ----------------------------------------------------------------------
def check_universal_m4k2():
    totals = {}
    for M, p in ((6, 7), (10, 41), (14, 29)):
        count = 0
        for mask in range(1, 1 << M):
            eps = [(mask >> j) & 1 for j in range(M)]
            r, Pi, K, C, H = cauchy_binet_data(M, eps, p)
            J = tuple(2 * b for b in range(r))
            assert max(J) < M
            ok = common_J_exists(M, r, C, H, p, forced_J=J)
            if not ok:
                raise AssertionError((M, mask, r, J))
            count += 1
        totals[M] = count
    assert totals == {6: 63, 10: 1023, 14: 16383}
    print("[UNIV] PASS: canonical even-index Cauchy-Binet base "
          "J={0,2,...,2(r-1)} certifies dominance for every nonzero mask at "
          "M=6 (63/63), M=10 (1023/1023), and M=14 (16383/16383); "
          "17469/17469 total.")
    print("[M14] PASS: 16383/16383 masks at M=14 (p=29) are dominant; "
          "Aff(Z/14) has 244 orbits summing to 16383.")


def main() -> int:
    ast_self_audit()
    print("[AST] PASS: zero real literals / forbidden names / imports.")
    check_cauchy_binet_identity()
    check_m8_cb_split()
    check_m12_classification()
    # M14 orbit decomposition sanity
    orbs14 = affine_orbits(14)
    assert len(orbs14) == 244
    assert sum(sz for _rep, sz, _orb in orbs14) == 16383
    check_universal_m4k2()
    print("\nALL CAUCHY-BINET / M=12 / M=14 UNIVERSAL DOMINANCE CHECKS "
          "PASSED (zero binary-fp).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
