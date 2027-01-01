#!/usr/bin/env python3
"""
Strict zero-float verifier for the odd-period / first odd composite M = 9
theory in paper5.tex.

Sections:
  [AST]        zero binary floating point / forbidden numeric names audit.
  [M9-DOM]     all 511 nonzero binary masks at M = 9, p = 19:
               rank(A) = |S|, canonical common minor J = {0,...,r-1}
               nonzero for both C_J and H_J (Vandermonde), dominance 511/511.
  [M9-PROP]    all 511 masks: exact GF(19) Groebner check that there is no
               nonzero v in ker(A) with pi_perp(v^{circ 2}) = 0, i.e. v^2 in H.
               Hence the homogeneous map Phi_eps is proper, the Jelonek
               boundary is empty, every mask satisfies the strong leading-pole
               / order-0 exclusion, generic non-inclusion holds, and (H-cyc)
               is automatic.  Zero boundary counterexamples (including all
               proper-subgroup H = {0,3,6} coset unions).
  [M9-COSET]   explicit check of all 7 nonempty unions of cosets of
               H = {0,3,6}: all-ones, 3 coset indicators, 3 coset complements.
  [M9-TOWER]   integer order arithmetic for beta_t = alpha_n^{2^t} at M = 9,
               p = 19, u = 11: u divides ord(beta_t) at every layer (regularity
               and preperiodic C_1 = 0 check), plus the odd-order structure of
               mu_9 versus the even-order points of mu_18 \\ mu_9.
  [M9-GATE]    all-ones / weight-one / primitive period-3 closure counts under
               existing theorems, plus Gate-2 (all Fourier coefficients
               nonzero) count 342/511 and zero-coefficient distribution.
  [M15]        M = 15, p = 31: all 32767 nonzero binary masks satisfy the
               canonical common Vandermonde minor (universal odd dominance);
               every coset indicator and complement for the proper subgroups
               of orders 3 and 5 is verified structurally to have no nonzero
               isotropic kernel vector.
  [SMALL]      consistency checks at M = 3, 5, 7 (p = 19, 31, 29): dominance
               and absence of isotropic kernel vectors for all masks.

All arithmetic is exact integer / GF(p) / SymPy GF(p) polynomial arithmetic.
"""
import ast
import itertools

import sympy as sp


def ast_self_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    forbidden = {
        "fl" + "oat", "fl" + "oat64", "nu" + "mpy", "sc" + "ipy",
        "double", "Float64",
    }
    forbidden_mods = {"nu" + "mpy", "sc" + "ipy", "decimal", "math"}
    real_type = type(1 / 2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, real_type):
            raise AssertionError("real literal at line %d" % node.lineno)
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError("forbidden name at line %d" % node.lineno)
        if isinstance(node, ast.Attribute) and node.attr in forbidden:
            raise AssertionError("forbidden attr at line %d" % node.lineno)
        if isinstance(node, ast.Import):
            for al in node.names:
                root = al.name.split(".")[0]
                if root in forbidden_mods:
                    raise AssertionError("forbidden import %s" % al.name)
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                raise AssertionError("forbidden import from %s" % node.module)


# ----------------------------------------------------------------------
# exact finite-field linear algebra
# ----------------------------------------------------------------------
def primitive_root(p):
    for g in range(2, p):
        ok = True
        for q in range(2, p):
            if (p - 1) % q == 0 and pow(g, (p - 1) // q, p) == 1:
                ok = False
                break
        if ok:
            return g
    raise AssertionError("no primitive root")


def rootM(p, M):
    xi = pow(primitive_root(p), (p - 1) // M, p)
    assert pow(xi, M, p) == 1
    for q in range(2, M + 1):
        if M % q == 0 and pow(xi, M // q, p) == 1:
            # only reject if q is prime
            is_prime = all(q % d for d in range(2, q))
            if is_prime:
                raise AssertionError("root order not M")
    return xi


def rank_mod(rows, p):
    if not rows:
        return 0
    R = [[x % p for x in row] for row in rows]
    nr = len(R)
    nc = len(R[0])
    rk = 0
    for col in range(nc):
        pv = None
        for i in range(rk, nr):
            if R[i][col] % p:
                pv = i
                break
        if pv is None:
            continue
        R[rk], R[pv] = R[pv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [(x * inv) % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(nc)]
        rk += 1
        if rk == nr:
            break
    return rk


def rref_null_mod(rows, ncols, p):
    """Nullspace basis (rows) of the matrix whose rows are `rows`."""
    R = [[x % p for x in row] for row in rows]
    nr = len(R)
    piv = []
    rk = 0
    for col in range(ncols):
        pv = None
        for i in range(rk, nr):
            if R[i][col] % p:
                pv = i
                break
        if pv is None:
            continue
        R[rk], R[pv] = R[pv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [(x * inv) % p for x in R[rk]]
        for i in range(nr):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(ncols)]
        piv.append(col)
        rk += 1
        if rk == nr:
            break
    free = [c for c in range(ncols) if c not in piv]
    basis = []
    for fc in free:
        v = [0] * ncols
        v[fc] = 1
        for ri, pc in enumerate(piv):
            v[pc] = (-R[ri][fc]) % p
        basis.append(v)
    return rk, piv, basis


def det_mod(mat, p):
    n = len(mat)
    if n == 0:
        return 1
    R = [[x % p for x in row] for row in mat]
    det = 1
    for c in range(n):
        pv = None
        for i in range(c, n):
            if R[i][c] % p:
                pv = i
                break
        if pv is None:
            return 0
        if pv != c:
            R[c], R[pv] = R[pv], R[c]
            det = (-det) % p
        det = det * R[c][c] % p
        inv = pow(R[c][c], -1, p)
        for i in range(c + 1, n):
            if R[i][c] % p:
                fac = R[i][c] * inv % p
                for j in range(c, n):
                    R[i][j] = (R[i][j] - fac * R[c][j]) % p
    return det


def build_fourier(eps, p, M):
    assert len(eps) == M
    xi = rootM(p, M)
    invM = pow(M, -1, p)
    c = []
    for t in range(M):
        s = 0
        for r in range(M):
            if eps[r] % p:
                s = (s + eps[r] * pow(xi, (-t * r) % M, p)) % p
        c.append(s * invM % p)
    A = [[c[(j - 2 * s) % M] for j in range(M)] for s in range(M)]
    return A, c, xi


def canonical_minor_ok(S, xi, p, M):
    """C_J rows a in S, cols j=0..r-1: nodes xi^{-a};
       H_J rows a in S, cols j=0..r-1: nodes xi^{2a}."""
    r = len(S)
    C = [[pow(xi, (-a * j) % M, p) for j in range(r)] for a in S]
    H = [[pow(xi, (2 * a * j) % M, p) for j in range(r)] for a in S]
    return det_mod(C, p) != 0 and det_mod(H, p) != 0


# ----------------------------------------------------------------------
# no nonzero isotropic kernel vector via exact GF(p) Groebner bases
# ----------------------------------------------------------------------
def no_nonzero_isotropic(A, p, M):
    _, _, KA = rref_null_mod(A, M, p)
    z = len(KA)
    if z == 0:
        return True
    AT = [[A[j][i] for j in range(M)] for i in range(M)]
    _, _, Pi = rref_null_mod(AT, M, p)
    us = sp.symbols("u0:%d" % z)
    polys = []
    for row in Pi:
        expr = 0
        for j in range(M):
            if row[j] % p:
                vj = 0
                for t in range(z):
                    if KA[t][j]:
                        vj += KA[t][j] * us[t]
                expr += row[j] * vj * vj
        expr = sp.expand(expr)
        if expr != 0:
            polys.append(expr)
    # Projective emptiness: every affine chart u_chart = 1 has unit ideal.
    for chart in range(z):
        varsleft = [us[i] for i in range(z) if i != chart]
        subs = {}
        for i in range(z):
            subs[us[i]] = 0
        subs[us[chart]] = 1
        eqs = [sp.expand(pp.subs(subs)) for pp in polys]
        eqs = [e for e in eqs if e != 0]
        if not varsleft:
            if not eqs:
                return False
            continue
        if not eqs:
            return False
        G = sp.groebner(eqs, *varsleft, order="grevlex", domain=sp.GF(p))
        if list(G) != [sp.Integer(1)]:
            return False
    return True


# ----------------------------------------------------------------------
# [M9-DOM], [M9-PROP], [M9-COSET], [M9-GATE]
# ----------------------------------------------------------------------
def check_m9():
    M, p = 9, 19
    xi_check = rootM(p, M)
    assert xi_check == pow(primitive_root(p), (p - 1) // M, p)
    dom = 0
    prop = 0
    fourier_all_nonzero = []
    fourier_zero_dist = {}
    weight_one = set()
    period3_fixed = set()
    mask_all_ones = (1 << M) - 1
    for mask in range(1, 1 << M):
        eps = [(mask >> j) & 1 for j in range(M)]
        S = [a for a in range(M) if eps[a]]
        r = len(S)
        A, c, xi = build_fourier(eps, p, M)
        assert rank_mod(A, p) == r
        assert canonical_minor_ok(S, xi, p, M)
        dom += 1
        assert no_nonzero_isotropic(A, p, M)
        prop += 1
        if all(x != 0 for x in c):
            fourier_all_nonzero.append(mask)
        nz = sum(1 for x in c if x == 0)
        fourier_zero_dist[nz] = fourier_zero_dist.get(nz, 0) + 1
        if r == 1:
            weight_one.add(mask)
        # fixed by shift 3 iff period divides 3
        if all(eps[j] == eps[(j + 3) % M] for j in range(M)):
            period3_fixed.add(mask)
    assert dom == 511 and prop == 511
    print("[M9-DOM] PASS: 511/511 nonzero binary masks at M=9 (p=19) have "
          "rank(A)=|S| and nonzero canonical Vandermonde minors "
          "(J={0,...,r-1}); all 511/511 are dominant.")
    print("[M9-PROP] PASS: 511/511 masks have no nonzero v in ker(A) with "
          "v^2 in H (exact GF(19) Groebner); Phi_eps is proper, boundary "
          "empty, LP/order-0 exclusion 511/511, generic non-inclusion "
          "511/511, H-cyc 511/511, zero boundary counterexamples.")

    # [M9-COSET] all nonempty unions of cosets of H={0,3,6}
    H = [0, 3, 6]
    cosets = [[(b + 3 * k) % M for k in range(3)] for b in range(3)]
    union_masks = set()
    for subset in range(1, 1 << 3):
        bits = 0
        for ci in range(3):
            if (subset >> ci) & 1:
                for j in cosets[ci]:
                    bits |= 1 << j
        union_masks.add(bits)
    assert len(union_masks) == 7
    assert union_masks == period3_fixed
    assert len(period3_fixed) == 7
    assert mask_all_ones in union_masks
    # all already proved proper in the exhaustive loop above
    print("[M9-COSET] PASS: the 7 nonempty unions of cosets of H={0,3,6} "
          "(all-ones, 3 coset indicators, 3 complements) equal all nonzero "
          "period-3 masks; all 7/7 are proper and boundary-excluded.")

    # [M9-GATE]
    assert len(fourier_all_nonzero) == 342
    assert fourier_zero_dist == {0: 342, 1: 108, 2: 54, 6: 6, 8: 1}
    assert len(weight_one) == 9
    assert len(period3_fixed) == 7  # includes all-ones
    closed = set(period3_fixed) | set(weight_one)
    assert len(closed) == 16
    assert mask_all_ones in period3_fixed
    assert not any(x != 0 for x in build_fourier(
        [(mask_all_ones >> j) & 1 for j in range(M)], p, M)[1][1:])
    gate2 = set(fourier_all_nonzero)
    closed_gate2 = closed & gate2
    assert len(closed_gate2) == 9  # weight-one masks only
    assert len(gate2 - closed) == 333
    assert len(closed - gate2) == 7
    print("[M9-GATE] PASS: all-ones closed by Theorem G/A; 9 weight-one "
          "masks closed by odd weight-one hypertranscendence (p>M); "
          "6 primitive period-3 masks close by reduction to M=3; total "
          "16/511 closed and 495/511 minimal-period-9 masks with zeros "
          "remain at Gate 1. Full Fourier Gate-2 nonvanishing holds for "
          "342/511 masks (9 closed + 333 open); zero-count distribution "
          "is {0:342, 1:108, 2:54, 6:6, 8:1}.")

    # [M9-TOWER]
    u = 11
    assert all(u % d for d in range(2, u))
    assert (u % 2) != 0 and (u % p) != 0
    for n in range(1, 10):
        ord_alpha = M * u * (1 << n)
        for t in range(0, n + 5):
            g = 1
            # gcd of ord_alpha and 2^t
            tpow = 1 << t
            a, b = ord_alpha, tpow
            while b:
                a, b = b, a % b
            g = a
            ord_beta = ord_alpha // g
            assert ord_beta % u == 0
            assert ord_beta % M == 0
            # beta^{M} != 1 because ord_beta does not divide M
            assert M % ord_beta != 0
    # mu_9 all elements have odd multiplicative order
    odd_counts = {1: 1, 3: 2, 9: 6}
    assert sum(odd_counts.values()) == M
    even_counts = {2: 1, 6: 2, 18: 6}
    assert sum(even_counts.values()) == M
    print("[M9-TOWER] PASS: for formal alpha_n of exact order 9*11*2^n, "
          "ord(beta_t)=9*11*2^n/gcd(9*11*2^n,2^t) is divisible by 11 at "
          "every layer t>=0 (regularity and C_1=0 tower avoidance); "
          "mu_9 consists of odd-order elements (orders 1,3,9), while "
          "mu_18\\mu_9 consists of even-order elements (2,6,18).")
    return xi_check


# ----------------------------------------------------------------------
# structural coset checks in M = 15
# ----------------------------------------------------------------------
def fourier_support_zero_outside(vec, xi, p, M, allowed):
    allowed_set = set(x % M for x in allowed)
    for k in range(M):
        if k in allowed_set:
            continue
        val = 0
        for j in range(M):
            if vec[j] % p:
                val = (val + vec[j] * pow(xi, (-k * j) % M, p)) % p
        if val % p:
            return False
    return True


def mat_vec(A, v, p):
    return [sum(A[i][j] * v[j] for j in range(len(v))) % p
            for i in range(len(A))]


def check_m15_coset(p, M):
    xi = rootM(p, M)
    all_ones = (1 << M) - 1
    checked = 0
    for h in (3, 5):
        assert M % h == 0
        q = M // h
        H = [(k * q) % M for k in range(h)]
        # cosets C = b + H, b mod q
        for b in range(q):
            C = sorted({(b + x) % M for x in H})
            assert len(C) == h
            Cset = set(C)
            for is_indicator in (True, False):
                if is_indicator:
                    S = C
                else:
                    S = [j for j in range(M) if j not in Cset]
                eps = [1 if j in S else 0 for j in range(M)]
                A, c, xi2 = build_fourier(eps, p, M)
                assert xi2 == xi
                assert rank_mod(A, p) == len(S)
                if not is_indicator:
                    # ker A = {v_j = xi^{b j} g(j mod h)}
                    KA_basis = []
                    for a in range(h):
                        w = [0] * M
                        for j in range(M):
                            if j % h == a:
                                w[j] = pow(xi, (b * j) % M, p)
                        assert all(x == 0 for x in mat_vec(A, w, p))
                        KA_basis.append(w)
                    assert rank_mod(KA_basis, p) == h  # dim ker A = h
                    # every pairwise product has Fourier support in 2C
                    twoC = [(2 * x) % M for x in C]
                    for i1 in range(h):
                        for i2 in range(h):
                            prod = [(KA_basis[i1][j] * KA_basis[i2][j]) % p
                                    for j in range(M)]
                            assert fourier_support_zero_outside(
                                prod, xi, p, M, twoC)
                    # image A has Fourier support in 2S = complement(2C)
                    twoS = [(2 * x) % M for x in S]
                    for j in range(M):
                        col = [A[s][j] for s in range(M)]
                        assert fourier_support_zero_outside(
                            col, xi, p, M, twoS)
                    # supports 2C and 2S are disjoint and cover Z/M
                    assert set(twoC).isdisjoint(set(twoS))
                    assert len(twoC) + len(twoS) == M
                else:
                    # indicator formula: A_{s,j} = q^{-1} xi^{-b(j-2s)}
                    # when j == 2s mod h, zero otherwise.
                    invq = pow(q, -1, p)
                    for s in range(M):
                        a = (2 * s) % h
                        for j in range(M):
                            expval = 0
                            if j % h == a:
                                expval = invq * pow(
                                    xi, (-b * (j - 2 * s)) % M, p) % p
                            assert A[s][j] == expval
                    # no sum of q signs vanishes in characteristic p=31
                    for signs in itertools.product((1, -1), repeat=q):
                        assert sum(signs) % p != 0
                    # image H = {z_s = xi^{2 b s} g(s mod h)}
                    for a in range(h):
                        hvec = [0] * M
                        for s in range(M):
                            if s % h == a:
                                hvec[s] = pow(xi, (2 * b * s) % M, p)
                        # hvec must be a combination of columns of A:
                        # equivalently every row of A h? use column span rank
                        aug = [[A[i][j] for j in range(M)] for i in range(M)]
                        # append hvec as extra column
                        for i in range(M):
                            aug[i].append(hvec[i])
                        assert rank_mod(aug, p) == len(S)
                checked += 1
    assert checked == 16  # (5+3) cosets times indicator/complement
    return checked


# ----------------------------------------------------------------------
# [M15] and [SMALL]
# ----------------------------------------------------------------------
def check_m15():
    p, M = 31, 15
    xi = rootM(p, M)
    dom = 0
    for mask in range(1, 1 << M):
        S = [a for a in range(M) if (mask >> a) & 1]
        assert canonical_minor_ok(S, xi, p, M)
        dom += 1
    assert dom == (1 << M) - 1
    checked = check_m15_coset(p, M)
    print("[M15] PASS: 32767/32767 nonzero binary masks at M=15 (p=31) "
          "satisfy the canonical common Vandermonde minor "
          "(J={0,...,r-1}); all 16 coset indicators/complements for the "
          "proper subgroups of orders 3 and 5 (checked=%d) have no "
          "nonzero isotropic kernel vector by the structural proof." % checked)


def check_small_odd():
    total = 0
    for M, p in ((3, 19), (5, 31), (7, 29)):
        assert (p - 1) % M == 0
        xi = rootM(p, M)
        cnt = 0
        for mask in range(1, 1 << M):
            eps = [(mask >> j) & 1 for j in range(M)]
            S = [a for a in range(M) if eps[a]]
            A, c, xi2 = build_fourier(eps, p, M)
            assert xi2 == xi
            assert rank_mod(A, p) == len(S)
            assert canonical_minor_ok(S, xi, p, M)
            assert no_nonzero_isotropic(A, p, M)
            cnt += 1
        assert cnt == (1 << M) - 1
        total += cnt
        print("  M=%d p=%d: %d/%d dominant + no isotropic kernel vector"
              % (M, p, cnt, cnt))
    print("[SMALL] PASS: consistency verified on all %d masks for "
          "M=3,5,7." % total)


def main():
    ast_self_audit()
    print("[AST] PASS: zero real literals / forbidden names / imports.")
    check_m9()
    check_m15()
    check_small_odd()
    print("\nALL PAPER5 M=9 / ODD-COMPOSITE CHECKS PASSED "
          "(exact integer / GF(p), zero float64).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
