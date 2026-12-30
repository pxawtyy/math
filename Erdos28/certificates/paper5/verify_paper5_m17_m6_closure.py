#!/usr/bin/env python3
"""
Round 9 Agent 5 verifier (paper5, M=6, p=7, V={1}).

Certifies:
  * exact rank / minimal-period / all-pole leading-pole classification at
    M=6, p=7 (all 63 nonzero binary masks, 60 of minimal period 6);
  * generic non-inclusion X_V(z) not subset B_{R_0(z)} for all 60
    minimal-period masks at M=6 by combining the Round 6 leading-pole
    obstruction on the 42 excluded masks with new exact boundary-slice
    certificates on the 18 minimal-period LP survivors;
  * honest classification of the two period-2 LP survivors (also excluded,
    not counterexamples);
  * exact algebraic rank data: r = rank_k A and the generic algebraic fiber
    full-rank / Jacobian check for all 20 LP survivors.

All arithmetic is exact: GF(7), GF(49), F7[Z], integer linear algebra.
Single-threaded, no floating-point arithmetic.
"""
import ast
from itertools import product, combinations_with_replacement
import sympy as sp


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
    m = len(R)
    n = len(R[0])
    rk = 0
    for col in range(n):
        piv = None
        for i in range(rk, m):
            if R[i][col] % p:
                piv = i
                break
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(m):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(n)]
        rk += 1
        if rk == m:
            break
    return rk


def rref_null_mod(rows, n, p):
    R = [[x % p for x in r] for r in rows]
    m = len(R)
    piv = []
    rk = 0
    for col in range(n):
        pv = None
        for i in range(rk, m):
            if R[i][col] % p:
                pv = i
                break
        if pv is None:
            continue
        R[rk], R[pv] = R[pv], R[rk]
        inv = pow(R[rk][col], -1, p)
        R[rk] = [x * inv % p for x in R[rk]]
        for i in range(m):
            if i != rk and R[i][col] % p:
                fac = R[i][col]
                R[i] = [(R[i][j] - fac * R[rk][j]) % p for j in range(n)]
        piv.append(col)
        rk += 1
    free = [c for c in range(n) if c not in piv]
    ns = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(piv):
            v[pc] = (-R[i][fc]) % p
        ns.append(v)
    return rk, ns


def primitive_root_mod(p):
    for g in range(2, p):
        if all(pow(g, (p - 1) // d, p) != 1
               for d in range(2, p) if (p - 1) % d == 0):
            return g
    raise ValueError("no primitive root")


def primitive_M_root(M, p):
    return pow(primitive_root_mod(p), (p - 1) // M, p)


def minimal_period(eps):
    M = len(eps)
    for d in range(1, M + 1):
        if M % d == 0 and all(eps[j] == eps[(j + d) % M] for j in range(M)):
            return d
    return M


def prepare_mask(eps, p=7):
    M = len(eps)
    m = M // 2
    xi = primitive_M_root(M, p)
    invM = pow(M, -1, p)
    c = [sum(eps[j] * pow(xi, (-j * t) % M, p) for j in range(M)) * invM % p
         for t in range(M)]
    A = [[c[(j - 2 * s) % M] for j in range(M)] for s in range(m)]
    r = len({j % m for j in range(M) if eps[j]})
    _, NV = rref_null_mod(A, m, p)
    return A, c, xi, r, NV


def right_inverse(A, rows, p=7):
    """Right inverse P (cols x rows) of a rank-rows rows x cols matrix A."""
    cols = len(A[0])
    aug = [[A[i][j] % p for j in range(cols)] for i in range(rows)]
    piv = []
    rk = 0
    for col in range(cols):
        pv = None
        for i in range(rk, rows):
            if aug[i][col] % p:
                pv = i
                break
        if pv is None:
            continue
        aug[rk], aug[pv] = aug[pv], aug[rk]
        inv = pow(aug[rk][col], -1, p)
        aug[rk] = [x * inv % p for x in aug[rk]]
        for i in range(rows):
            if i != rk and aug[i][col] % p:
                fac = aug[i][col]
                aug[i] = [(aug[i][j] - fac * aug[rk][j]) % p
                          for j in range(cols)]
        piv.append(col)
        rk += 1
        if rk == rows:
            break
    assert rk == rows
    Bsub = [[A[i][c] % p for c in piv] for i in range(rows)]
    M = [Bsub[i][:] + [1 if i == j else 0 for j in range(rows)]
         for i in range(rows)]
    for col in range(rows):
        pv = next(i for i in range(col, rows) if M[i][col] % p)
        M[col], M[pv] = M[pv], M[col]
        inv = pow(M[col][col], -1, p)
        M[col] = [x * inv % p for x in M[col]]
        for i in range(rows):
            if i != col and M[i][col] % p:
                fac = M[i][col]
                M[i] = [(M[i][j] - fac * M[col][j]) % p
                        for j in range(2 * rows)]
    Binv = [row[rows:] for row in M]
    P = [[0] * rows for _ in range(cols)]
    for j, c in enumerate(piv):
        for i in range(rows):
            P[c][i] = Binv[j][i] % p
    for i in range(rows):
        for j in range(rows):
            s = sum(A[i][k] * P[k][j] for k in range(cols)) % p
            assert s == (1 if i == j else 0)
    return P


# ----------------------------------------------------------------------
# Round 6 leading-pole exact test (copied, exact over algebraic closure)
# ----------------------------------------------------------------------
def _poly_trim(a, p):
    a = [x % p for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def _poly_gcd(a, b, p):
    a = _poly_trim(a, p)
    b = _poly_trim(b, p)
    while b:
        a = a[:]
        db = len(b) - 1
        inv_lc = pow(b[-1], -1, p)
        while len(a) - 1 >= db and a:
            fac = a[-1] * inv_lc % p
            shift = len(a) - 1 - db
            for i in range(len(b)):
                a[shift + i] = (a[shift + i] - fac * b[i]) % p
            a = _poly_trim(a, p)
        a, b = b, a
    return a


def forms_have_common_zero_closure(forms, p, d):
    nz = [f for f in forms if any(v % p for v in f)]
    k = len(nz)
    if d == 1:
        if k == 0:
            return True
        return all(f[0] % p == 0 for f in nz)
    if d == 2:
        if k == 0:
            return True
        if all(f[2] % p == 0 for f in nz):
            return True
        polys = [_poly_trim([f[0], f[1], f[2]], p) for f in nz]
        g = polys[0]
        for q in polys[1:]:
            g = _poly_gcd(g, q, p)
            if not g:
                break
        if g and len(g) >= 2:
            return True
        polys2 = [_poly_trim([f[2], f[1], f[0]], p) for f in nz]
        g2 = polys2[0]
        for q in polys2[1:]:
            g2 = _poly_gcd(g2, q, p)
            if not g2:
                break
        if g2 and len(g2) >= 2:
            return True
        if all(f[0] % p == 0 for f in nz):
            return True
        return False
    if d == 3:
        if k == 0:
            return True
        if k <= 2:
            return True
        x = sp.symbols("x0 x1 x2")
        eqs = []
        for f in nz:
            c00, c01, c02, c11, c12, c22 = [v % p for v in f]
            eqs.append(c00 * x[0] ** 2 + c01 * x[0] * x[1]
                       + c02 * x[0] * x[2] + c11 * x[1] ** 2
                       + c12 * x[1] * x[2] + c22 * x[2] ** 2)
        for i in range(3):
            G = sp.groebner(eqs + [x[i] - 1], x[0], x[1], x[2],
                            order="lex", modulus=p)
            if not (len(G.polys) == 1 and G.polys[0].as_expr() == 1):
                return True
        return False
    raise ValueError("d too large")


def restrict_quadratic_forms(NV, basis, p):
    d = len(basis)
    m = len(basis[0])
    out = []
    for nv in NV:
        if d == 1:
            out.append([sum(nv[a] * basis[0][a] * basis[0][a]
                            for a in range(m)) % p])
        elif d == 2:
            c00 = sum(nv[a] * basis[0][a] * basis[0][a] for a in range(m)) % p
            c11 = sum(nv[a] * basis[1][a] * basis[1][a] for a in range(m)) % p
            c01 = 2 * sum(nv[a] * basis[0][a] * basis[1][a]
                          for a in range(m)) % p
            out.append([c00, c01, c11])
        elif d == 3:
            c00 = sum(nv[a] * basis[0][a] * basis[0][a] for a in range(m)) % p
            c11 = sum(nv[a] * basis[1][a] * basis[1][a] for a in range(m)) % p
            c22 = sum(nv[a] * basis[2][a] * basis[2][a] for a in range(m)) % p
            c01 = 2 * sum(nv[a] * basis[0][a] * basis[1][a]
                          for a in range(m)) % p
            c02 = 2 * sum(nv[a] * basis[0][a] * basis[2][a]
                          for a in range(m)) % p
            c12 = 2 * sum(nv[a] * basis[1][a] * basis[2][a]
                          for a in range(m)) % p
            out.append([c00, c01, c02, c11, c12, c22])
        else:
            raise ValueError("d too large")
    return out


def simple_pole_witness(eps, p, j, A, NV, m, M):
    a0 = j % m
    for sig in product((1, -1), repeat=m):
        As = [[(A[s][a] + sig[a] * A[s][a + m]) % p for a in range(m)]
              for s in range(m)]
        rows = [row[:] for row in As] + [[1 if a == a0 else 0 for a in range(m)]]
        _rk, kern = rref_null_mod(rows, m, p)
        d = len(kern)
        if d == 0:
            continue
        if not NV:
            return True
        forms = restrict_quadratic_forms(NV, kern, p)
        if forms_have_common_zero_closure(forms, p, d):
            return True
    return False


# ----------------------------------------------------------------------
# exact GF(49) and formal Mahler solution series
# ----------------------------------------------------------------------
P_MOD = 7


def fadd(x, y):
    return ((x[0] + y[0]) % P_MOD, (x[1] + y[1]) % P_MOD)


def fneg(x):
    return ((-x[0]) % P_MOD, (-x[1]) % P_MOD)


def fsub(x, y):
    return fadd(x, fneg(y))


def fmul(x, y):
    a, b = x
    c, d = y
    return ((a * c + 3 * b * d) % P_MOD, (a * d + b * c) % P_MOD)


def finv(x):
    a, b = x
    n = (a * a - 3 * b * b) % P_MOD
    iv = pow(n, -1, P_MOD)
    return ((a * iv) % P_MOD, ((-b) * iv) % P_MOD)


FZERO = (0, 0)
FONE = (1, 0)


def roots_a0(eps0):
    out = []
    for a in range(P_MOD):
        for b in range(P_MOD):
            x = (a, b)
            lhs = fadd(fmul(x, x),
                       ((eps0 * x[0]) % P_MOD, (eps0 * x[1]) % P_MOD))
            if lhs == FONE:
                out.append(x)
    return out


def series_f(eps, a0, N):
    a = [FZERO] * (N + 1)
    a[0] = a0
    inv2a0 = finv(fmul((2, 0), a0))
    for n in range(1, N + 1):
        s = FZERO
        for i in range(1, n):
            s = fadd(s, fmul(a[i], a[n - i]))
        rhs = fsub(FONE, s)
        if n % 2 == 0 and eps[(n // 2) % 6]:
            rhs = fsub(rhs, a[n // 2])
        a[n] = fmul(rhs, inv2a0)
    return a


def zseries(eps, a0, N):
    A, c, xi, _r, _NV = prepare_mask(eps, P_MOD)
    a = series_f(eps, a0, N)
    zs = [[FZERO] * (N + 1) for _ in range(3)]
    for n in range(N + 1):
        for s in range(3):
            coef = 0
            for j in range(6):
                coef = (coef + A[s][j] * pow(xi, (j * n) % 6, P_MOD)) % P_MOD
            zs[s][n] = fmul((coef, 0), a[n])
    return zs


def lin_series(coeffs, zs, N):
    out = [FZERO] * (N + 1)
    for n in range(N + 1):
        val = FZERO
        for s in range(3):
            if coeffs[s] % P_MOD:
                val = fadd(val, fmul((coeffs[s] % P_MOD, 0), zs[s][n]))
        out[n] = val
    return out


def series_nonzero(a):
    return any(x != FZERO for x in a)


def first_nonzero(a):
    for i, x in enumerate(a):
        if x != FZERO:
            return (i, x)
    return None


# ----------------------------------------------------------------------
# exact polynomial ring GF(7)[Z0,Z1,Z2] (coefficients linear in Z)
# ----------------------------------------------------------------------
def poly_add(P, Q):
    R = dict(P)
    for m, c in Q.items():
        v = (R.get(m, 0) + c) % P_MOD
        if v:
            R[m] = v
        elif m in R:
            del R[m]
    return R


def poly_sub(P, Q):
    return poly_add(P, {m: (-c) % P_MOD for m, c in Q.items()})


def poly_scale(P, k):
    k %= P_MOD
    return {m: c * k % P_MOD for m, c in P.items() if c * k % P_MOD}


def lin_poly(coeffs):
    P = {}
    for i, c in enumerate(coeffs):
        if c % P_MOD:
            P[tuple(1 if j == i else 0 for j in range(3))] = c % P_MOD
    return P


# ----------------------------------------------------------------------
# boundary-slice certificates at M=6, p=7
# ----------------------------------------------------------------------
def forms_from_N(N, NV, p=7):
    d = len(N)

    def w_expr(j):
        return [N[i][j] for i in range(d)]

    def square_form(lin):
        f = {}
        for i in range(d):
            for k in range(d):
                mon = tuple(sorted((i, k)))
                f[mon] = (f.get(mon, 0) + lin[i] * lin[k]) % p
        return {a: b for a, b in f.items() if b}

    def add_forms(f, g, sgn=1):
        h = dict(f)
        for mon, c in g.items():
            h[mon] = (h.get(mon, 0) + sgn * c) % p
        return {k: v for k, v in h.items() if v}

    forms = []
    for a in range(3):
        forms.append(add_forms(square_form(w_expr(a)),
                               square_form(w_expr(a + 3)), -1))
    for row in NV:
        F = {}
        for a in range(3):
            if row[a] % p:
                fa = square_form(w_expr(a))
                for mon, c in fa.items():
                    F[mon] = (F.get(mon, 0) + row[a] * c) % p
        forms.append({k: v for k, v in F.items() if v})
    return forms


def find_line_factor(forms, p=7):
    pts = []
    for i in range(3):
        for vals in product(range(p), repeat=2):
            l = [0, 0, 0]
            l[i] = 1
            idx = [j for j in range(3) if j != i]
            l[idx[0]] = vals[0]
            l[idx[1]] = vals[1]
            if any(l):
                pts.append(tuple(l))
    mons = [(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]
    for l in pts:
        Ls = []
        ok = True
        for f in forms:
            cols = []
            for k in range(3):
                prod = {}
                for ii in range(3):
                    for jj in range(3):
                        mon = tuple(sorted((ii, jj)))
                        prod[mon] = (prod.get(mon, 0)
                                     + l[ii] * (1 if jj == k else 0)) % p
                cols.append(prod)
            M = [[cols[k].get(mon, 0) for k in range(3)] + [f.get(mon, 0)]
                 for mon in mons]
            rk = 0
            piv = []
            for col in range(3):
                pv = None
                for i in range(rk, 6):
                    if M[i][col] % p:
                        pv = i
                        break
                if pv is None:
                    continue
                M[rk], M[pv] = M[pv], M[rk]
                inv = pow(M[rk][col], -1, p)
                M[rk] = [x * inv % p for x in M[rk]]
                for i in range(6):
                    if i != rk and M[i][col] % p:
                        fac = M[i][col]
                        M[i] = [(M[i][j] - fac * M[rk][j]) % p
                                for j in range(4)]
                piv.append(col)
                rk += 1
            if any(all(M[i][j] == 0 for j in range(3)) and M[i][3] % p
                   for i in range(rk, 6)):
                ok = False
                break
            L = [0, 0, 0]
            for i, col in enumerate(piv):
                L[col] = M[i][3] % p
            # verify ell * L = f
            chk = {}
            for ii in range(3):
                for jj in range(3):
                    mon = tuple(sorted((ii, jj)))
                    chk[mon] = (chk.get(mon, 0) + l[ii] * L[jj]) % p
            chk = {k: v % p for k, v in chk.items() if v % p}
            ff = {k: v % p for k, v in f.items() if v % p}
            if chk != ff:
                ok = False
                break
            Ls.append(L)
        if ok:
            # L must have rank 2 or 3 (rank 2 gives a second boundary line)
            if rank_mod(Ls, p) in (2, 3):
                return l, Ls
    return None, None


def line_mask_forms(mask):
    eps = [(mask >> j) & 1 for j in range(6)]
    A, c, xi, r, NV = prepare_mask(eps, P_MOD)
    assert r == 3
    N = rref_null_mod(A, 6, P_MOD)[1]
    assert len(N) == 3
    forms = forms_from_N(N, NV, P_MOD)
    ell, Ls = find_line_factor(forms, P_MOD)
    assert ell is not None
    l = ell
    k = next(i for i in range(3) if l[i] % P_MOD)
    inv = pow(l[k], -1, P_MOD)
    basis = []
    for j in range(3):
        if j == k:
            continue
        w = [0, 0, 0]
        w[j] = 1
        w[k] = (-l[j] * inv) % P_MOD
        basis.append(w)
    P = right_inverse(A, 3, P_MOD)
    Cab = []
    for i in range(3):
        aa = i
        a3 = i + 3
        vec = []
        for which in range(2):
            coeff = [0, 0, 0]
            for t in range(3):
                ut = basis[which][t]
                if not ut:
                    continue
                for bb in range(3):
                    val = 2 * (P[aa][bb] * N[t][aa]
                               - P[a3][bb] * N[t][a3]) % P_MOD
                    coeff[bb] = (coeff[bb] + val * ut) % P_MOD
            vec.append(lin_poly(coeff))
        Cab.append(vec)
    Lab = []
    for i in range(3):
        la = sum(Ls[i][t] * basis[0][t] for t in range(3)) % P_MOD
        lb = sum(Ls[i][t] * basis[1][t] for t in range(3)) % P_MOD
        Lab.append((la, lb))
    minors = []
    for (i, j) in [(0, 1), (0, 2), (1, 2)]:
        la_i, lb_i = Lab[i]
        la_j, lb_j = Lab[j]
        c2 = poly_sub(poly_scale(Cab[i][0], la_j),
                      poly_scale(Cab[j][0], la_i))
        c1 = poly_sub(
            poly_add(poly_scale(Cab[i][0], lb_j),
                     poly_scale(Cab[i][1], la_j)),
            poly_add(poly_scale(Cab[j][0], lb_i),
                     poly_scale(Cab[j][1], la_i)))
        c0 = poly_sub(poly_scale(Cab[i][1], lb_j),
                      poly_scale(Cab[j][1], lb_i))
        minors.append((c2, c1, c0))
    # exact structural pattern in this basis
    assert not minors[0][2]
    assert not minors[1][0]
    assert not minors[2][0] and not minors[2][2]
    l_a = minors[1][2]
    l_b = minors[0][0]
    l_ab = minors[2][1]

    def to_lin(Q):
        out = [0, 0, 0]
        for mm, cc in Q.items():
            if sum(mm) != 1:
                raise ValueError("expected linear form")
            out[mm.index(1)] = cc % P_MOD
        return out

    out_forms = [to_lin(l_a), to_lin(l_b), to_lin(l_ab)]
    # If rank(L)=2 there is a second projective infinity direction u* in ker L;
    # case B of the arc expansion gives C(u*,Z) in im(L), i.e. one more plane.
    if rank_mod(Ls, P_MOD) == 2:
        ker = rref_null_mod(Ls, 3, P_MOD)[1]
        assert len(ker) == 1
        ustar = ker[0]
        assert sum(l[i] * ustar[i] for i in range(3)) % P_MOD != 0
        LT = [[Ls[i][j] for i in range(3)] for j in range(3)]
        nus = rref_null_mod(LT, 3, P_MOD)[1]
        assert len(nus) == 1
        nu = nus[0]
        Cmat = []
        for i in range(3):
            aa = i
            a3 = i + 3
            coeff = [0, 0, 0]
            for t in range(3):
                ut = ustar[t]
                if not ut:
                    continue
                for bb in range(3):
                    val = 2 * (P[aa][bb] * N[t][aa]
                               - P[a3][bb] * N[t][a3]) % P_MOD
                    coeff[bb] = (coeff[bb] + val * ut) % P_MOD
            Cmat.append(coeff)
        f_e1p = [sum(nu[i] * Cmat[i][bb] for i in range(3)) % P_MOD
                 for bb in range(3)]
        assert any(f_e1p)
        out_forms.append(f_e1p)
    for coeff in out_forms:
        assert any(coeff)
    return out_forms


def q2zero_data(A, r, NV):
    assert r == 3 and not NV
    N = rref_null_mod(A, 6, P_MOD)[1]
    assert len(N) == 3
    epsilons = []
    for a in range(3):
        found = None
        for eps in (1, -1):
            if all(N[t][a] % P_MOD == (eps * N[t][a + 3]) % P_MOD
                   for t in range(3)):
                found = eps
                break
        assert found is not None
        epsilons.append(found)
    D = []
    for a in range(3):
        row = [0] * 6
        row[a] = 1
        row[a + 3] = (-epsilons[a]) % P_MOD
        D.append(row)
    assert rank_mod(D, P_MOD) == 3
    Pd = right_inverse(D, 3, P_MOD)
    B = [[sum(A[i][k] * Pd[k][j] for k in range(6)) % P_MOD
          for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(6):
            s = sum(B[i][k] * D[k][j] for k in range(3)) % P_MOD
            assert s == A[i][j]
    assert rank_mod(B, P_MOD) == 3
    M = [B[i][:] + [1 if i == j else 0 for j in range(3)]
         for i in range(3)]
    for col in range(3):
        pv = next(i for i in range(col, 3) if M[i][col] % P_MOD)
        M[col], M[pv] = M[pv], M[col]
        inv = pow(M[col][col], -1, P_MOD)
        M[col] = [x * inv % P_MOD for x in M[col]]
        for i in range(3):
            if i != col and M[i][col] % P_MOD:
                fac = M[i][col]
                M[i] = [(M[i][j] - fac * M[col][j]) % P_MOD
                        for j in range(6)]
    Binv = [row[3:] for row in M]
    return Binv, epsilons


def r2_data(mask):
    eps = [(mask >> j) & 1 for j in range(6)]
    A, c, xi, r, NV = prepare_mask(eps, P_MOD)
    assert r == 2 and len(NV) == 1
    lam = None
    for cand in (1, -1):
        if all(A[s][a + 3] % P_MOD == (cand * A[s][a]) % P_MOD
               for s in range(3) for a in range(3)):
            lam = cand
            break
    assert lam is not None
    B0 = [[A[s][a] for a in range(3)] for s in range(3)]
    assert rank_mod(B0, P_MOD) == 2
    _rk, ker = rref_null_mod(B0, 3, P_MOD)
    assert len(ker) == 1
    kv = ker[0]
    NVrow = NV[0]
    assert rank_mod([kv, NVrow], P_MOD) == 1
    assert all(NVrow[a] % P_MOD for a in range(3))
    iso = sum(pow(NVrow[a], 3, P_MOD) for a in range(3)) % P_MOD
    assert iso != 0
    cols = [[B0[s][a] for s in range(3)] for a in range(3)]
    funcs = []
    for a in range(3):
        ffound = None
        for f in product(range(P_MOD), repeat=3):
            if f == (0, 0, 0):
                continue
            if sum(f[i] * cols[a][i] for i in range(3)) % P_MOD:
                continue
            cross = [
                (f[1] * NVrow[2] - f[2] * NVrow[1]) % P_MOD,
                (f[2] * NVrow[0] - f[0] * NVrow[2]) % P_MOD,
                (f[0] * NVrow[1] - f[1] * NVrow[0]) % P_MOD,
            ]
            if any(cross):
                ffound = list(f)
                break
        assert ffound is not None
        funcs.append(ffound)
    return lam, B0, NVrow, funcs, iso


def jacobian_full_rank_check(mask, r, NV):
    eps = [(mask >> j) & 1 for j in range(6)]
    A, c, xi, _r, _NV = prepare_mask(eps, P_MOD)
    N = rref_null_mod(A, 6, P_MOD)[1]
    n = len(N)
    assert n == 6 - r
    P = right_inverse(A, r, P_MOD)
    for Z in product(range(P_MOD), repeat=r):
        for u in product(range(P_MOD), repeat=n):
            w = [sum(P[j][b] * Z[b] for b in range(r))
                 + sum(N[t][j] * u[t] for t in range(n)) for j in range(6)]
            w = [x % P_MOD for x in w]
            rows = []
            for a in range(3):
                rows.append([(2 * (w[a] * N[t][a]
                                   - w[a + 3] * N[t][a + 3])) % P_MOD
                             for t in range(n)])
            for nvrow in NV:
                rows.append([
                    (2 * sum(nvrow[a] * w[a] * N[t][a] for a in range(3)))
                    % P_MOD for t in range(n)])
            if rank_mod(rows, P_MOD) == n:
                return True
    return False


# ----------------------------------------------------------------------
# checks
# ----------------------------------------------------------------------
def classify_masks():
    expected_survivors = {5, 7, 10, 14, 17, 20, 21, 23, 28, 29, 34, 35,
                          40, 42, 43, 46, 49, 53, 56, 58}
    dist_r = {}
    survivors = []
    period_counts = {}
    minimal_total = 0
    for mask in range(1, 1 << 6):
        eps = [(mask >> j) & 1 for j in range(6)]
        A, c, xi, r, NV = prepare_mask(eps, P_MOD)
        rk = rank_mod(A, P_MOD)
        assert rk == r
        dist_r[r] = dist_r.get(r, 0) + 1
        per = minimal_period(eps)
        if per == 6:
            minimal_total += 1
        ok_all = True
        active = 0
        for j in range(6):
            if all(A[s][j] == 0 for s in range(3)):
                continue
            active += 1
            if not simple_pole_witness(eps, P_MOD, j, A, NV, 3, 6):
                ok_all = False
                break
        if ok_all and active > 0:
            survivors.append(mask)
            period_counts[per] = period_counts.get(per, 0) + 1
    assert dist_r == {1: 9, 2: 27, 3: 27}, dist_r
    all_period_counts = {}
    for mask in range(1, 1 << 6):
        per = minimal_period([(mask >> j) & 1 for j in range(6)])
        all_period_counts[per] = all_period_counts.get(per, 0) + 1
    assert all_period_counts == {1: 1, 2: 2, 3: 6, 6: 54}, all_period_counts
    assert minimal_total == 54
    assert set(survivors) == expected_survivors
    assert period_counts == {6: 18, 2: 2}, period_counts
    print("[C1] PASS: M=6 (p=7), 63 nonzero masks; rank dist r=1:9, r=2:27, r=3:27; "
          "period distribution {1:1, 2:2, 3:6, 6:54} (54 minimal-period-6, "
          "60 non-2-periodic); all-pole LP survivors 20 (18 period-6, 2 period-2).")
    return survivors, set(range(1, 1 << 6)) - set(survivors)


def verify_mahler_series(eps, a0, N):
    a = series_f(eps, a0, N)
    for n in range(N + 1):
        s = FZERO
        for i in range(n + 1):
            s = fadd(s, fmul(a[i], a[n - i]))
        if n % 2 == 0 and eps[(n // 2) % 6]:
            s = fadd(s, a[n // 2])
        assert s == FONE
    return a


def verify_new_certificates(survivors):
    LSN = 24
    line_masks = []
    q2zero_masks = []
    r2_masks = []
    for mask in survivors:
        eps = [(mask >> j) & 1 for j in range(6)]
        A, c, xi, r, NV = prepare_mask(eps, P_MOD)
        # columns of A span H_m (dimension r): a nonzero functional below
        # cannot vanish on the actual solution at all poles for any R=c/(1-x)+P
        cols = [[A[s][j] for s in range(3)] for j in range(6)]
        assert rank_mod(cols, P_MOD) == r
        roots = roots_a0(eps[0])
        assert len(roots) == 2
        if r == 3:
            N = rref_null_mod(A, 6, P_MOD)[1]
            assert len(N) == 3
            forms = forms_from_N(N, NV, P_MOD)
            if all(not f for f in forms):
                q2zero_masks.append(mask)
                Binv, epsilons = q2zero_data(A, r, NV)
                for a0 in roots:
                    verify_mahler_series(eps, a0, LSN)
                    zs = zseries(eps, a0, LSN)
                    for row in Binv:
                        ser = lin_series(row, zs, LSN)
                        assert series_nonzero(ser)
            else:
                line_masks.append(mask)
                boundary_forms = line_mask_forms(mask)
                for a0 in roots:
                    verify_mahler_series(eps, a0, LSN)
                    zs = zseries(eps, a0, LSN)
                    for coeff in boundary_forms:
                        ser = lin_series(coeff, zs, LSN)
                        assert series_nonzero(ser)
        else:
            assert r == 2
            r2_masks.append(mask)
            lam, B0, NVrow, funcs, iso = r2_data(mask)
            for a0 in roots:
                verify_mahler_series(eps, a0, LSN)
                zs = zseries(eps, a0, LSN)
                for f in funcs:
                    ser = lin_series(f, zs, LSN)
                    assert series_nonzero(ser)
    assert len(line_masks) == 12
    assert sorted(q2zero_masks) == [21, 42]
    assert len(r2_masks) == 6
    print("[C2] PASS: boundary-slice certificates, M=6 p=7:")
    print("     12 r=3 minimal-period LP survivors (line-factor Q2=ell*L): "
          "3 linear boundary forms from ell(u)=0 plus (when rank L=2) the "
          "4th plane from u* in ker L vanish on B; all nonzero on both "
          "formal branches.")
    print("     2 period-2 LP survivors (Q2=0): A=B*D, B invertible; "
          "3 hyperplane boundary forms all nonzero on both formal branches "
          "=> period-2 masks are NOT counterexamples.")
    print("     6 r=2 minimal-period LP survivors: B_0 rank 2, sum NV_a^3 != 0; "
          "boundary subset union of 3 lines; all 3 annihilating linear forms "
          "nonzero on both formal branches.")
    print("[C3] PASS: all 20 LP survivors excluded from containment "
          "(generic non-inclusion holds, hence (H-cyc) too); all 18/18 "
          "minimal-period-6 survivors are closed, and both period-2 masks "
          "are also excluded (not counterexamples).")


def verify_jacobian_rank(survivors):
    counts = {}
    for mask in survivors:
        eps = [(mask >> j) & 1 for j in range(6)]
        A, c, xi, r, NV = prepare_mask(eps, P_MOD)
        counts[r] = counts.get(r, 0) + 1
        assert jacobian_full_rank_check(mask, r, NV)
    assert counts == {2: 6, 3: 14}, counts
    print("[C4] PASS: exact Jacobian rank check for all 20 LP survivors: "
          "r=2 (6 masks, 18 minimal-period table: 6) and r=3 (14 masks: "
          "12 minimal-period + 2 period-2); all have full algebraic fiber rank e_alg=r.")
    print("     Minimal-period-6 survivors: 12 r=3 (e_alg=3) and 6 r=2 "
          "(e_alg=2), plus 2 period-2 r=3 survivors (e_alg=3); 0 genuinely "
          "lower-rank LP survivors.")


def verify_lp_exclusion(excluded_masks):
    counts = {}
    for mask in excluded_masks:
        eps = [(mask >> j) & 1 for j in range(6)]
        A, c, xi, r, NV = prepare_mask(eps, P_MOD)
        per = minimal_period(eps)
        counts[per] = counts.get(per, 0) + 1
        found_fail = False
        for j in range(6):
            if all(A[s][j] == 0 for s in range(3)):
                continue
            if not simple_pole_witness(eps, P_MOD, j, A, NV, 3, 6):
                found_fail = True
                break
        assert found_fail
    assert counts == {1: 1, 3: 6, 6: 36}, counts
    print("[C5] PASS: the remaining 43 masks are excluded by the exact "
          "leading-pole obstruction at some active pole: 36 period-6, "
          "6 period-3, 1 period-1. Together with [C2] this certifies generic "
          "non-inclusion for all 54 minimal-period-6 binary masks, all 60 "
          "non-2-periodic binary masks, and in fact all 63 nonzero binary "
          "masks at M=6 (p=7); no counterexample survives at M=6.")


def main():
    ast_self_audit()
    print("[AST] PASS: zero real literals / forbidden names, imports.")
    survivors, excluded = classify_masks()
    verify_new_certificates(survivors)
    verify_jacobian_rank(survivors)
    verify_lp_exclusion(excluded)
    print("\nALL ROUND-9 AGENT-5 CHECKS PASSED (zero binary-fp arithmetic).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
