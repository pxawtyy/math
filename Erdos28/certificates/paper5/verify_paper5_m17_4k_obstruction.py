#!/usr/bin/env python3
"""
Round 17 verifier (paper5, universal n11 obstruction in M=4k, residual M=12,
M=16 structured check, and M=4k+2 master-corollary mask counts).

Certifies:

  [AST]   zero binary floating point self audit.
  [N11]   universal antipodal-pair obstruction in M=4k=2m:
            n11 = #{(a,a+m): eps_a=eps_{a+m}=1},
            nmix= #{(a,a+m): eps_a+eps_{a+m}=1},
            r=n11+nmix; dominance => n11 <= k=M/4.
          Consequence: every mask of weight >= 3k+1 is non-dominant.
          Verified exhaustively at M=8 (k=2) and M=12 (k=3):
            M=8:  15 non-dominant; n11>2 explains 13, residual 2 (weight 4);
            M=12: 193 non-dominant; n11>3 explains 154, residual 39
                  (weights 4:3, 6:12, 7:24).
          Also checked: all masks with weight >= 3k+1 at M=8,12 are
          non-dominant, and all dominant masks satisfy n11 <= k.
  [RES12] exact description of the 39 residual non-dominant masks at M=12:
          weight 4: support is a coset of <3>={0,3,6,9} (3 masks);
          weight 6: +6-periodic union of 3 antipodal pairs whose pair-index
                    triple in Z/6 has exactly one cyclic adjacent pair (12);
          weight 7: zeros contain a coset of <3> plus one extra point (24).
  [M16]   structured M=16 (p=17) evidence for the second obstruction:
          all 4 cosets of <4> as weight-4 supports are non-dominant;
          among the 70 pair-union weight-8 masks (4 antipodal pairs), exactly
          16 are dominant and 54 non-dominant.
  [ODD]   exact counts of nonzero binary masks with all odd Fourier
          coefficients c_{2j+1} nonzero (hypothesis eq:m15_odd):
            M=6  (p=7):  42 / 63;
            M=10 (p=41): 770 / 1023;
            M=14 (p=29): 10430 / 16383.
  [PROD]  block-product sanity check: a dominant single-copy Jacobian yields
          full rank for |V|=2 block-diagonal product (M=6 sample masks).

All arithmetic exact over GF(p).  No binary floating point.
"""
import ast
import itertools
from math import gcd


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


def det_minor(mat, cols, p):
    return det_mod([[row[j] for j in cols] for row in mat], p)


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
    return xi, c, A, NV, r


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


def pair_counts(M, eps):
    m = M // 2
    n11 = 0
    nmix = 0
    n00 = 0
    for a in range(m):
        x, y = eps[a], eps[a + m]
        if x and y:
            n11 += 1
        elif x or y:
            nmix += 1
        else:
            n00 += 1
    return n11, nmix, n00


def dominance_cauchy(M, eps, p, forced_J=None):
    xi, c, A, NV, r = mask_data(M, eps, p)
    Pi = build_pi(M, NV, p)
    C = row_basis_mod(A, M, p)
    _, H = rref_null_mod(Pi, M, p)
    if forced_J is not None:
        return (det_minor(C, forced_J, p) != 0
                and det_minor(H, forced_J, p) != 0)
    # fast simple guesses
    guesses = [tuple(2 * b for b in range(r))
               if 2 * (r - 1) < M else tuple(range(r)),
               tuple(range(r))]
    for J in guesses:
        if len(J) == r and max(J) < M:
            if det_minor(C, J, p) != 0 and det_minor(H, J, p) != 0:
                return True
    for J in itertools.combinations(range(M), r):
        if J in guesses:
            continue
        if det_minor(C, J, p) != 0 and det_minor(H, J, p) != 0:
            return True
    return False


# ----------------------------------------------------------------------
# [N11] universal obstruction and M=8, M=12 counts
# ----------------------------------------------------------------------
def check_n11_obstruction():
    # M=8
    M = 8
    p = 17
    k = 2
    non_dom = set()
    dom_count = 0
    for mask in range(1, 1 << M):
        eps = [(mask >> j) & 1 for j in range(M)]
        ok = dominance_cauchy(M, eps, p)
        if ok:
            dom_count += 1
            n11, nmix, n00 = pair_counts(M, eps)
            assert n11 <= k
        else:
            non_dom.add(mask)
    assert dom_count == 240 and len(non_dom) == 15
    n11_gt = sum(1 for mask in non_dom
                 if pair_counts(M, [(mask >> j) & 1 for j in range(M)])[0] > k)
    residual = len(non_dom) - n11_gt
    assert n11_gt == 13 and residual == 2
    # weight >= 3k+1 = 7 all non-dominant
    for mask in range(1, 1 << M):
        if bin(mask).count("1") >= 3 * k + 1:
            assert mask in non_dom
    # M=12
    M = 12
    p = 13
    k = 3
    non_dom = set()
    dom_count = 0
    residual_masks = []
    for mask in range(1, 1 << M):
        eps = [(mask >> j) & 1 for j in range(M)]
        ok = dominance_cauchy(M, eps, p)
        n11, nmix, n00 = pair_counts(M, eps)
        if ok:
            dom_count += 1
            assert n11 <= k
        else:
            non_dom.add(mask)
            if n11 <= k:
                residual_masks.append(mask)
    assert dom_count == 3902 and len(non_dom) == 193
    n11_gt = len(non_dom) - len(residual_masks)
    assert n11_gt == 154 and len(residual_masks) == 39
    # all masks weight >= 3k+1 = 10 non-dominant
    for mask in range(1, 1 << M):
        if bin(mask).count("1") >= 3 * k + 1:
            assert mask in non_dom
    print("[N11] PASS: dominance implies n11 <= k in M=4k and all masks of "
          "weight >= 3k+1 are non-dominant. Exhaustive checks: M=8 (15 "
          "non-dominant: 13 via n11>2, 2 residual), M=12 (193 non-dominant: "
          "154 via n11>3, 39 residual; all weight>=10 masks non-dominant).")


# ----------------------------------------------------------------------
# [RES12] exact description of residual 39 masks
# ----------------------------------------------------------------------
def char_res12(mask):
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
        return len(B) == 3 and sum(1 for a in B if (a + 1) % 6 in B) == 1
    if w == 7:
        if len(Z) != 5:
            return False
        return any({(r + x) % M for x in H4}.issubset(set(Z))
                   for r in range(3))
    return False


def check_residual_m12():
    p = 13
    M = 12
    residual_actual = set()
    for mask in range(1, 1 << M):
        eps = [(mask >> j) & 1 for j in range(M)]
        n11, _, _ = pair_counts(M, eps)
        if n11 <= 3 and not dominance_cauchy(M, eps, p):
            residual_actual.add(mask)
    residual_pred = {mask for mask in range(1, 1 << M) if char_res12(mask)}
    assert residual_actual == residual_pred
    assert len(residual_actual) == 39
    weights = {}
    for mask in residual_actual:
        w = bin(mask).count("1")
        weights[w] = weights.get(w, 0) + 1
    assert weights == {4: 3, 6: 12, 7: 24}
    print("[RES12] PASS: residual 39 non-dominant M=12 masks (n11<=3) "
          "match exactly: weight4 coset <3> supports (3), weight6 "
          "+6-periodic pair-union triples with one adjacent pair (12), "
          "weight7 zeros containing a <3>-coset plus extra point (24).")


# ----------------------------------------------------------------------
# [M16] structured M=16 second-obstruction checks
# ----------------------------------------------------------------------
def check_m16_structured():
    M = 16
    p = 17
    m = 8
    # 4 cosets of <4> = {0,4,8,12} as weight-4 supports
    coset_nd = 0
    for b in range(4):
        mask = 0
        for rr in range(4):
            mask |= 1 << ((b + 4 * rr) % M)
        eps = [(mask >> j) & 1 for j in range(M)]
        assert pair_counts(M, eps)[0] <= 4
        if not dominance_cauchy(M, eps, p):
            coset_nd += 1
    assert coset_nd == 4
    # pair-union weight-8 masks (choose 4 of 8 antipodal pairs)
    dom = 0
    nd = 0
    for B in itertools.combinations(range(m), 4):
        mask = 0
        for a in B:
            mask |= (1 << a) | (1 << (a + m))
        eps = [(mask >> j) & 1 for j in range(M)]
        assert pair_counts(M, eps)[0] == 4
        if dominance_cauchy(M, eps, p):
            dom += 1
        else:
            nd += 1
    assert dom == 16 and nd == 54
    print("[M16] PASS: structured M=16 (p=17) check: all 4 weight-4 "
          "coset supports of <4> are non-dominant; among 70 pair-union "
          "weight-8 masks (four antipodal pairs), 16 are dominant and 54 "
          "non-dominant (second obstruction persists beyond n11).")


# ----------------------------------------------------------------------
# [ODD] counts of masks satisfying eq:m15_odd
# ----------------------------------------------------------------------
def check_odd_fourier_counts():
    specs = [(6, 7, 42), (10, 41, 770), (14, 29, 10430)]
    out = {}
    for M, p, expected in specs:
        cnt = 0
        for mask in range(1, 1 << M):
            eps = [(mask >> j) & 1 for j in range(M)]
            xi, c, A, NV, r = mask_data(M, eps, p)
            m = M // 2
            if all(c[(2 * j + 1) % M] % p != 0 for j in range(m)):
                cnt += 1
        assert cnt == expected, (M, cnt, expected)
        out[M] = cnt
    print("[ODD] PASS: masks with all odd Fourier coefficients c_{2j+1} "
          "nonzero: M=6 42/63, M=10 770/1023, M=14 10430/16383.")


# ----------------------------------------------------------------------
# [PROD] block-product dominance sanity check for |V|=2
# ----------------------------------------------------------------------
def check_product_dominance():
    # Any full-rank Jacobian block for two copies yields full rank 2M.
    M = 6
    p = 7
    masks = [1, 5, 7, 15, 21, 63]
    for mask in masks:
        eps = [(mask >> j) & 1 for j in range(M)]
        xi, c, A, NV, r = mask_data(M, eps, p)
        Pi = build_pi(M, NV, p)
        C = row_basis_mod(A, M, p)
        # choose a witness from deterministic list
        witness = None
        cands = [[1] * M]
        for j in range(M):
            w = [0] * M
            w[j] = 1
            cands.append(w)
        cands.append([(j + 1) % p for j in range(M)])
        for w in cands:
            block = [[2 * w[j] * row[j] % p for j in range(M)] for row in Pi]
            block += C
            if det_mod(block, p) != 0:
                witness = w
                break
        assert witness is not None
        # Directly verify rank of concatenated 2M rows for block diagonal of
        # the reduced Jacobian blocks is 2M.
        block = [[2 * witness[j] * row[j] % p for j in range(M)]
                 for row in Pi] + C
        rows2 = []
        for rr in block:
            rows2.append(rr + [0] * M)
        for rr in block:
            rows2.append([0] * M + rr)
        assert rank_mod(rows2, p) == 2 * M
    print("[PROD] PASS: block-product sanity check on %d M=6 masks: "
          "full single-copy Jacobian yields full rank 2M for |V|=2." % len(masks))


def main() -> int:
    ast_self_audit()
    print("[AST] PASS: zero real literals / forbidden names / imports.")
    check_n11_obstruction()
    check_residual_m12()
    check_m16_structured()
    check_odd_fourier_counts()
    check_product_dominance()
    print("\nALL M=4k OBSTRUCTION / M=12 RESIDUAL / MASTER-COROLLARY "
          "CHECKS PASSED (zero binary-fp).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
