import ast, sys
FORBIDDEN = {'float', 'float64', 'numpy', 'scipy'}
def assert_ast():
    t = ast.parse(open(__file__, encoding='utf-8').read())
    for n in ast.walk(t):
        if isinstance(n, ast.Constant) and type(n.value).__name__ == 'float':
            raise AssertionError('float literal')
        if isinstance(n, ast.Name) and n.id in FORBIDDEN:
            raise AssertionError(n.id)
        if isinstance(n, ast.Attribute) and n.attr in FORBIDDEN:
            raise AssertionError(n.attr)
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in n.names] if isinstance(n, ast.Import) else [n.module or '']
            for x in names:
                if set(x.split('.')) & FORBIDDEN:
                    raise AssertionError(x)
    print('[AST] PASS')

import gzip, json, math, os, itertools
from fractions import Fraction as F
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
H = F(1, 100000)

def padd(p, mo, v):
    if not v:
        return
    mo = tuple(sorted(mo))
    nv = p.get(mo, 0) + v
    if nv:
        p[mo] = nv
    elif mo in p:
        del p[mo]

def pmul(p1, p2):
    out = {}
    for m1, c1 in p1.items():
        for m2, c2 in p2.items():
            padd(out, m1 + m2, c1 * c2)
    return out

def poly_add_scalar(p, v):
    padd(p, (), v)

def build_critical_ms2():
    p, q, d = 2, 5, 8
    Ip = [1, 3, 4, 5, 6, 7]
    Iq = [0, 2]
    e = {1: 0, 3: 0, 4: 1, 5: 0, 6: 0, 7: 1}
    f = {0: 0, 2: 0}
    t = F(4)
    coef = F(2 * q) * t / d
    free = [(c, b) for c in Ip for b in range(q - 1)]
    vid = {x: i for i, x in enumerate(free)}
    m = len(free)
    def linpi(c, b):
        if b < q - 1:
            return {(vid[(c, b)],): 1}
        pol = {(): 1}
        for bb in range(q - 1):
            pol[(vid[(c, bb)],)] = -1
        return pol
    pil = {(c, b): linpi(c, b) for c in Ip for b in range(q)}
    cntq = Counter(((c1 + c2) % d, (f[c1] + f[c2]) % q) for c1 in Iq for c2 in Iq)
    Ms2 = {}
    for r in range(d):
        for a in range(2):
            for b in range(q):
                pol = {}
                for c1 in Ip:
                    for c2 in Ip:
                        if (c1 + c2) % d != r or (e[c1] + e[c2]) % 2 != a:
                            continue
                        for b1 in range(q):
                            b2 = (b - b1) % q
                            for mo, co in pmul(pil[(c1, b1)], pil[(c2, b2)]).items():
                                padd(pol, mo, 2 * coef * co)
                padd(pol, (), coef * cntq.get((r, b), 0))
                for c1 in Ip:
                    for c2 in Iq:
                        if (c1 + c2) % d == r:
                            bb = (b - f[c2]) % q
                            for mo, co in pil[(c1, bb)].items():
                                padd(pol, mo, 2 * coef * co)
                if r == 1:
                    padd(pol, (), 4)
                # all coefficients must be integers
                for mo, co in pol.items():
                    assert F(co).denominator == 1
                Ms2[(r, a, b)] = {mo: int(co) for mo, co in pol.items() if co}
    return Ms2, free, m

def build_critical_rows_and_cert(cert):
    Ms2, free, m = build_critical_ms2()
    L = F(199999, 100000)
    U = F(600001, 100000)
    G = []
    for s in sorted(Ms2.keys()):
        M = Ms2[s]
        gl = dict(M); padd(gl, (), -2 * L)
        gu = {mo: -co for mo, co in M.items()}; padd(gu, (), 2 * U)
        G.append(gl); G.append(gu)
    D = 1
    for pol in G:
        for co in pol.values():
            D = math.lcm(D, F(co).denominator)
    Gint = []
    for pol in G:
        pi = {}
        for mo, co in pol.items():
            v = F(co) * D
            assert v.denominator == 1
            if v:
                pi[mo] = int(v)
        Gint.append(pi)
    Q1 = []
    for c in [1, 3, 4, 5, 6, 7]:
        for b in range(5):
            if b < 4:
                Q1.append({(free.index((c, b)),): 1})
            else:
                pol = {(): 1}
                for bb in range(4):
                    pol[(free.index((c, bb)),)] = -1
                Q1.append(pol)
    B3 = []
    for deg in range(4):
        for comb in itertools.combinations_with_replacement(range(m), deg):
            B3.append(comb)
    nvar = len(B3) - 1
    # row index decoder
    nbase = len(Gint)
    nq1 = len(Q1)
    b3map = {mo: bidx - 1 for bidx, mo in enumerate(B3) if bidx > 0}
    def row_primitive_fast(idx):
        if idx < nbase:
            poly = Gint[idx]
        else:
            t = idx - nbase
            gi = t // nq1
            qj = t % nq1
            poly = pmul(Gint[gi], Q1[qj])
        c0 = poly.get((), 0)
        a = {}
        for mo, co in poly.items():
            if mo and co:
                a[b3map[mo]] = -co
        g = 0
        for v in a.values():
            g = math.gcd(g, abs(v))
        g = math.gcd(g, abs(c0))
        if g > 1:
            a = {j: v // g for j, v in a.items()}
            c0 = c0 // g
        return a, c0
    scale = cert['scale']
    pc = 0
    coeff = {}
    for idx, n in cert['entries']:
        assert n >= 0
        a, c0 = row_primitive_fast(idx)
        pc += n * c0
        for j, v in a.items():
            mo = B3[j + 1]
            coeff[mo] = coeff.get(mo, 0) - n * v
    Cval = pc + sum(v for v in coeff.values() if v > 0)
    assert Cval < 0, Cval
    return Cval

def verify_cp_witness(raw):
    P = raw['problem']
    p, q, d = P['p'], P['q'], P['d']
    Ip, Iq = P['Ip'], P['Iq']
    e = {int(k): int(v) for k, v in P['e']}
    f = {int(k): int(v) for k, v in P['f']}
    t = F(P['t'][0], P['t'][1])
    supp = []
    for vert, ln, ld in raw['support']:
        lam = F(ln, ld)
        assert lam > 0
        supp.append((tuple(vert), lam))
    assert sum(lam for _, lam in supp) == 1
    ss = [(r, a, b) for r in range(d) for a in range(2) for b in range(q)]
    cntq = Counter()
    for c1 in Iq:
        for c2 in Iq:
            cntq[((c1 + c2) % d, (f[c1] + f[c2]) % q)] += 1
    coef = F(2 * q) * t / d
    def Mvert(vert):
        bm = dict(zip(Ip, vert))
        out = {}
        for r, a, b in ss:
            Pv = 0
            for c1 in Ip:
                for c2 in Ip:
                    if (c1 + c2) % d == r and (e[c1] + e[c2]) % 2 == a and (bm[c1] + bm[c2]) % q == b:
                        Pv += 1
            Wv = 0
            for c1 in Ip:
                for c2 in Iq:
                    if (c1 + c2) % d == r and (bm[c1] + f[c2]) % q == b:
                        Wv += 1
            out[(r, a, b)] = coef * F(Pv) + coef * F(cntq.get((r, b), 0), 2) + coef * F(Wv) + (F(2) if r == 1 else F(0))
        return out
    Mlin = {s: F(0) for s in ss}
    MV = []
    for vert, lam in supp:
        mv = Mvert(vert)
        MV.append((vert, lam, mv))
        for s in ss:
            Mlin[s] += lam * mv[s]
    mint = min(Mlin.values()); maxt = max(Mlin.values())
    assert F(2) <= mint and maxt <= F(6)
    assert F(1) < mint and maxt < F(7)
    m = len(Ip) * q
    pi = [F(0)] * m
    Z = [[F(0)] * m for _ in range(m)]
    for vert, lam in supp:
        v = [0] * m
        for ci, c in enumerate(Ip):
            v[ci * q + vert[ci]] = 1
        for i in range(m):
            pi[i] += lam * v[i]
            for j in range(m):
                if v[i] and v[j]:
                    Z[i][j] += lam
    # diagonal blocks are diag(pi_c)
    for ci in range(len(Ip)):
        for b in range(q):
            for b2 in range(q):
                assert Z[ci * q + b][ci * q + b2] == (pi[ci * q + b] if b == b2 else F(0))
    # full moment matrix over pi + rho (u=0) is a convex combination of rank-one PSD matrices
    r_dim = 2 * len(Iq)
    Cmat = [[F(0)] * (m + r_dim) for _ in range(m + r_dim)]
    for vert, lam in supp:
        u = [F(0)] * (m + r_dim)
        for ci, c in enumerate(Ip):
            u[ci * q + vert[ci]] = F(1)
        for k in range(r_dim):
            u[m + k] = F(1, 2)
        for i in range(m + r_dim):
            for j in range(m + r_dim):
                Cmat[i][j] += lam * u[i] * u[j]
    for i in range(m):
        for j in range(m):
            assert Cmat[i][j] == Z[i][j]
        for k in range(r_dim):
            assert Cmat[i][m + k] == pi[i] * F(1, 2)
    for k in range(r_dim):
        for l in range(r_dim):
            assert Cmat[m + k][m + l] == F(1, 4)
    # RLT-1 constraints on Z
    for ci in range(len(Ip)):
        for ci2 in range(len(Ip)):
            for b in range(q):
                for b2 in range(q):
                    z = Z[ci * q + b][ci2 * q + b2]
                    p1 = pi[ci * q + b]
                    p2 = pi[ci2 * q + b2]
                    assert z >= 0 and z <= 1
                    assert z >= p1 + p2 - 1
                    assert z <= F(1, 2) * (p1 + p2)
        assert sum(pi[ci * q + b] for b in range(q)) == 1
        assert sum(Z[ci * q + b][ci * q + b] for b in range(q)) == 1
        assert sum(Z[ci * q + b][ci * q + b] for b in range(q)) >= F(1, q)
    # linearized class means from Z, W=pi/2, Q constant (u=0)
    def Mlin_from_Z(s):
        r, a, b = s
        Pv = F(0)
        for ii, c1 in enumerate(Ip):
            for jj in range(ii, len(Ip)):
                c2 = Ip[jj]
                if (c1 + c2) % d != r or (e[c1] + e[c2]) % 2 != a:
                    continue
                mult = 1 if c1 == c2 else 2
                for b1 in range(q):
                    b2 = (b - b1) % q
                    Pv += F(mult) * Z[ii * q + b1][jj * q + b2]
        Qv = F(cntq.get((r, b), 0), 2)
        Wv = F(0)
        for ii, c1 in enumerate(Ip):
            for c2 in Iq:
                if (c1 + c2) % d == r:
                    Wv += pi[ii * q + ((b - f[c2]) % q)] * F(1, 2)
        return coef * (Pv + Qv + 2 * Wv) + (F(2) if r == 1 else F(0))
    for s in ss:
        assert Mlin_from_Z(s) == Mlin[s]
    # degree-4 violations
    s17 = tuple(raw['degree4_witness']['prod17_s'])
    Eprod = sum(lam * (mv[s17] - 1) * (7 - mv[s17]) for _, lam, mv in MV)
    assert Eprod < 0
    sn = tuple(raw['degree4_witness']['nonlin_s'])
    pimap = {(c, bb): pi[ci * q + bb] for ci, c in enumerate(Ip) for bb in range(q)}
    r, a, b = sn
    Pv = F(0)
    for c1 in Ip:
        for c2 in Ip:
            if (c1 + c2) % d == r and (e[c1] + e[c2]) % 2 == a:
                for b1 in range(q):
                    Pv += pimap[(c1, b1)] * pimap[(c2, (b - b1) % q)]
    Qv = F(cntq.get((r, b), 0), 2)
    Wv = sum(pimap[(c1, (b - f[c2]) % q)] for c1 in Ip for c2 in Iq if (c1 + c2) % d == r)
    Mn = coef * (Pv + Qv + Wv) + (F(2) if r == 1 else F(0))
    diff = Mn - Mlin[sn]
    assert Mn > 7 and (Mn - 1) * (7 - Mn) < 0 and diff > F(0)
    print('[CP] PASS: Mlin in [%s,%s]; E[(M_{%s}-1)(7-M_{%s})]=%s<0; M_nonlin(%s)=%s>7, diff=%s>0' %
          (mint, maxt, s17, s17, Eprod, sn, Mn, diff))

def build_bracket_general(p, q, d, Ip, Iq, e, f):
    Ip = list(sorted(Ip)); Iq = list(sorted(Iq))
    free_names = []
    for c in Ip:
        for b in range(q - 1):
            free_names.append(('x', c, b))
    for c in Iq:
        free_names.append(('y', c))
    vid = {nm: i for i, nm in enumerate(free_names)}
    m = len(free_names)
    def lin_pi(c, b):
        if b < q - 1:
            return {(vid[('x', c, b)],): F(1)}
        pol = {(): F(1)}
        for bb in range(q - 1):
            pol[(vid[('x', c, bb)],)] = F(-1)
        return pol
    def lin_rho(c, a):
        if a == 0:
            return {(vid[('y', c)],): F(1)}
        pol = {(): F(1)}
        pol[(vid[('y', c)],)] = F(-1)
        return pol
    pil = {(c, b): lin_pi(c, b) for c in Ip for b in range(q)}
    rhol = {(c, a): lin_rho(c, a) for c in Iq for a in range(2)}
    Bp = {}
    for r in range(d):
        for a in range(p):
            for b in range(q):
                pol = {}
                for c1 in Ip:
                    for c2 in Ip:
                        if (c1 + c2) % d != r or (e[c1] + e[c2]) % p != a:
                            continue
                        for b1 in range(q):
                            b2 = (b - b1) % q
                            for mo, co in pmul(pil[(c1, b1)], pil[(c2, b2)]).items():
                                padd(pol, mo, co)
                for c1 in Iq:
                    for c2 in Iq:
                        if (c1 + c2) % d != r or (f[c1] + f[c2]) % q != b:
                            continue
                        for a1 in range(p):
                            a2 = (a - a1) % p
                            for mo, co in pmul(rhol[(c1, a1)], rhol[(c2, a2)]).items():
                                padd(pol, mo, co)
                for c1 in Ip:
                    for c2 in Iq:
                        if (c1 + c2) % d != r:
                            continue
                        aa = (a - e[c1]) % p
                        bb = (b - f[c2]) % q
                        for mo, co in pmul(rhol[(c2, aa)], pil[(c1, bb)]).items():
                            padd(pol, mo, 2 * co)
                Bp[(r, a, b)] = pol
    nonneg = []
    for c in Ip:
        for b in range(q):
            nonneg.append({mo: int(co) for mo, co in pil[(c, b)].items() if co})
    for c in Iq:
        for a in range(2):
            nonneg.append({mo: int(co) for mo, co in rhol[(c, a)].items() if co})
    return Bp, m, nonneg

def parse_task(task):
    d, Iqt, et, ft = task
    Iq = frozenset(Iqt)
    Ip = frozenset(range(d)) - Iq
    e = {int(k): int(v) for k, v in et}
    f = {int(k): int(v) for k, v in ft}
    return d, Ip, Iq, e, f

def primitive_row_pure(poly, b3map):
    c0 = poly.get((), 0)
    a = {}
    for mo, co in poly.items():
        if mo and co:
            a[b3map[mo]] = -co
    g = 0
    for v in a.values():
        g = math.gcd(g, abs(v))
    g = math.gcd(g, abs(c0))
    if g > 1:
        a = {j: v // g for j, v in a.items()}
        c0 = c0 // g
    mx = max([abs(c0)] + [abs(v) for v in a.values()]) if (a or c0) else 0
    return a, c0, mx

def build_interval_verify(task, qval, tlo, thi):
    d, Ip, Iq, e, f = parse_task(task)
    q = qval
    Bp, m, nonneg_int = build_bracket_general(2, q, d, Ip, Iq, e, f)
    coef_lo = F(2 * q) * tlo / d
    coef_hi = F(2 * q) * thi / d
    L = F(2) - H
    U = F(6) + H
    G = []
    for s in sorted(Bp.keys()):
        Bp_s = Bp[s]
        r = s[0]
        blo = F(d) / thi if r == 1 else F(0)
        bhi = F(d) / tlo if r == 1 else F(0)
        gl = {mo: coef_hi * co for mo, co in Bp_s.items()}
        padd(gl, (), bhi - L)
        gu = {mo: -coef_lo * co for mo, co in Bp_s.items()}
        padd(gu, (), U - blo)
        G.append(gl); G.append(gu)
    D = 1
    for pol in G:
        for co in pol.values():
            D = math.lcm(D, F(co).denominator)
    Gint = []
    for pol in G:
        pi = {}
        for mo, co in pol.items():
            v = F(co) * D
            assert v.denominator == 1
            if v:
                pi[mo] = int(v)
        Gint.append(pi)
    B3 = []
    for deg in range(4):
        for comb in itertools.combinations_with_replacement(range(m), deg):
            B3.append(comb)
    b3map = {mo: bidx - 1 for bidx, mo in enumerate(B3) if bidx > 0}
    nvar = len(B3) - 1
    polys = list(Gint)
    for g in Gint:
        for qp in nonneg_int:
            polys.append(pmul(g, qp))
    rows = [primitive_row_pure(poly, b3map) for poly in polys]
    return rows, m, B3, nvar

def build_tmoment_verify(task, qval, tlo, thi):
    d, Ip, Iq, e, f = parse_task(task)
    q = qval
    Bp, m, nonneg_int = build_bracket_general(2, q, d, Ip, Iq, e, f)
    widx = m
    m2 = m + 1
    Dlt = thi - tlo
    T = {(): tlo, (widx,): Dlt}
    T2 = pmul(T, T)
    L = F(2) - H
    U = F(6) + H
    A = F(2 * q, d)
    G = []
    for s in sorted(Bp.keys()):
        r = s[0]
        B = Bp[s]
        if r == 1:
            t2B = pmul(T2, B)
            gl = {mo: A * co for mo, co in t2B.items()}
            padd(gl, (), F(d))
            for mo, co in T.items():
                padd(gl, mo, -L * co)
            gu = {mo: -A * co for mo, co in t2B.items()}
            padd(gu, (), -F(d))
            for mo, co in T.items():
                padd(gu, mo, U * co)
        else:
            tB = pmul(T, B)
            gl = {mo: A * co for mo, co in tB.items()}
            padd(gl, (), -L)
            gu = {mo: -A * co for mo, co in tB.items()}
            padd(gu, (), U)
        G.append((s, gl)); G.append((s, gu))
    DD = 1
    for _, pol in G:
        for co in pol.values():
            DD = math.lcm(DD, F(co).denominator)
    Gint = []
    for s, pol in G:
        pi = {}
        for mo, co in pol.items():
            v = F(co) * DD
            assert v.denominator == 1
            if v:
                pi[mo] = int(v)
        Gint.append((s, pi))
    polys = []
    for s, g in Gint:
        polys.append(g)
        if s[0] != 1:
            for qp in nonneg_int:
                polys.append(pmul(g, qp))
    B4 = []
    for deg in range(5):
        for comb in itertools.combinations_with_replacement(range(m2), deg):
            B4.append(comb)
    bidx = {mo: i - 1 for i, mo in enumerate(B4) if i > 0}
    nvar = len(B4) - 1
    rows = []
    for poly in polys:
        c0 = poly.get((), 0)
        a = {}
        for mo, co in poly.items():
            if mo and co:
                a[bidx[mo]] = -co
        g = 0
        for v in a.values():
            g = math.gcd(g, abs(v))
        g = math.gcd(g, abs(c0))
        if g > 1:
            a = {j: v // g for j, v in a.items()}
            c0 = c0 // g
        mx = max([abs(c0)] + [abs(v) for v in a.values()]) if (a or c0) else 0
        rows.append((a, c0, mx))
    return rows, nvar

def exact_psd_ldl(Qint):
    n = len(Qint)
    A = [[F(int(Qint[i][j])) for j in range(n)] for i in range(n)]
    L = [[F(0)] * n for _ in range(n)]
    D = [F(0)] * n
    for j in range(n):
        s = A[j][j]
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False
        D[j] = s
        L[j][j] = F(1)
        for i in range(j + 1, n):
            t = A[i][j]
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t / s
    return True

def verify_sdp_exact(cert, rows, B3, m):
    Qint = cert['Q']
    N = len(Qint)
    if N != m + 1:
        return False
    for i in range(N):
        for j in range(N):
            if Qint[i][j] != Qint[j][i]:
                return False
    if not exact_psd_ldl(Qint):
        return False
    pc = 0
    coeff = {}
    for idx, n in cert['mu']:
        if n < 0:
            return False
        a, c0, mx = rows[idx]
        pc += n * c0
        for j, v in a.items():
            mo = B3[j + 1]
            coeff[mo] = coeff.get(mo, 0) - n * v
    B1 = [()] + [(i,) for i in range(m)]
    for i in range(N):
        for j in range(N):
            qij = Qint[i][j]
            if not qij:
                continue
            mo = tuple(sorted(B1[i] + B1[j]))
            if mo == ():
                pc += qij
            else:
                coeff[mo] = coeff.get(mo, 0) + qij
    C = pc + sum(v for v in coeff.values() if v > 0)
    return C < 0

def verify_tmoment_exact(cert, rows, nvar):
    pc = 0
    coeff = [0] * nvar
    for idx, n in cert['entries']:
        if n < 0:
            return False
        a, c0, mx = rows[idx]
        pc += n * c0
        for j, v in a.items():
            coeff[j] -= n * v
    C = pc + sum(v for v in coeff if v > 0)
    return C < 0

def task_from_json(t):
    d, Iqt, et, ft = t
    return (int(d), tuple(int(x) for x in Iqt),
            tuple((int(k), int(v)) for k, v in et),
            tuple((int(k), int(v)) for k, v in ft))

def units(d):
    return [u for u in range(1, d) if math.gcd(u, d) == 1]

def canon_partitions_even(d):
    us = units(d)
    maps = [[(u * c + ((1 - u) // 2)) % d for c in range(d)] for u in us]
    seen = set(); out = []
    for mask in range(1, (1 << d) - 1):
        S = frozenset(c for c in range(d) if (mask >> c) & 1)
        if not S or len(S) == d:
            continue
        key = min(tuple(sorted(mp[c] for c in S)) for mp in maps)
        if key in seen:
            continue
        seen.add(key); out.append(frozenset(key))
    return out

def lift_reps_even(Iset, mod):
    dom = sorted(Iset)
    rest = dom[1:]
    us = units(mod)
    seen = set(); out = []
    for vals in itertools.product(range(mod), repeat=len(rest)):
        arr = (0,) + vals
        key = min(tuple((u * x) % mod for x in arr) for u in us)
        if key in seen:
            continue
        seen.add(key); out.append(dict(zip(dom, key)))
    return out

LB = F(1999, 1000)
UB = F(6001, 1000)
ENV_GEN = {2: (LB, F(6)), 3: (LB, F(11, 2)), 4: (LB, F(6)),
           5: (LB, F(2501, 500)), 6: (LB, F(5)), 7: (LB, F(221, 50)),
           8: (LB, F(41, 10)), 9: (F(147, 50), F(153, 50))}
ENV_TIGHT = {2: (LB, F(113, 20)), 3: (LB, F(11, 2)), 4: (LB, F(21, 4)),
             5: (LB, F(2501, 500)), 6: (LB, F(19, 4)), 7: (LB, F(221, 50)),
             8: (LB, F(4003, 1000)), 9: (F(147, 50), F(153, 50))}

def pmax(A, B, C, a, b):
    if A > 0:
        va = A * a * a + B * a + C
        vb = A * b * b + B * b + C
        return va if va >= vb else vb
    if A < 0:
        tv = -B / (2 * A)
        if a <= tv <= b:
            return A * tv * tv + B * tv + C
        va = A * a * a + B * a + C
        vb = A * b * b + B * b + C
        return va if va >= vb else vb
    va = B * a + C
    vb = B * b + C
    return va if va >= vb else vb

def partition_simple(d, p, q, Iq):
    Ip = frozenset(range(d)) - Iq
    polys = [(F(-1), UB, F(-d))]
    for modulus, Fset in ((p, Ip), (q, Iq)):
        ordc = Counter((c1 + c2) % d for c1 in Fset for c2 in Fset)
        distinct = {(c1 + c2) % d for c1 in Fset for c2 in Fset if c1 != c2}
        for r, n in ordc.items():
            low = max((n + modulus - 1) // modulus, 2 if r in distinct else 1)
            coef = F(modulus * low, d)
            if r == 1:
                polys.append((-coef, UB, F(-d)))
            else:
                polys.append((F(0), -coef, UB))
    for modulus, Fset, otherSet in ((q, Iq, Ip), (p, Ip, Iq)):
        for r in range(d):
            n_other = sum(1 for c1 in otherSet for c2 in otherSet if (c1 + c2) % d == r)
            npq = sum(1 for c1 in Ip for c2 in Iq if (c1 + c2) % d == r)
            m = sum(1 for i, c1 in enumerate(sorted(Fset)) for c2 in sorted(Fset)[i:]
                    if (c1 + c2) % d == r)
            zm = modulus - m
            if zm <= 0:
                continue
            T = n_other + 2 * npq
            if r != 1:
                if T == 0:
                    return False
                polys.append((F(0), F(T * modulus), -F(zm) * LB * d))
            else:
                polys.append((F(T * modulus), -F(zm) * LB * d, F(zm * d * d)))
    a, b = ENV_GEN[d]
    return all(pmax(A, B, C, a, b) >= 0 for A, B, C in polys)

def simple_keep(d, p, q, Iq, e, f):
    Ip = frozenset(range(d)) - Iq
    polys = [(F(-1), UB, F(-d))]
    for modulus, Fset in ((p, Ip), (q, Iq)):
        ordc = Counter((c1 + c2) % d for c1 in Fset for c2 in Fset)
        distinct = {(c1 + c2) % d for c1 in Fset for c2 in Fset if c1 != c2}
        for r, n in ordc.items():
            low = max((n + modulus - 1) // modulus, 2 if r in distinct else 1)
            coef = F(modulus * low, d)
            if r == 1:
                polys.append((-coef, UB, F(-d)))
            else:
                polys.append((F(0), -coef, UB))
    for side, modulus, Fset, otherSet in (('q', q, Iq, Ip), ('p', p, Ip, Iq)):
        for r in range(d):
            n_other = sum(1 for c1 in otherSet for c2 in otherSet if (c1 + c2) % d == r)
            npq = sum(1 for c1 in Ip for c2 in Iq if (c1 + c2) % d == r)
            m = sum(1 for i, c1 in enumerate(sorted(Fset)) for c2 in sorted(Fset)[i:]
                    if (c1 + c2) % d == r)
            zm = modulus - m
            if zm <= 0:
                continue
            T = n_other + 2 * npq
            if r != 1:
                if T == 0:
                    return False
                polys.append((F(0), F(T * modulus), -F(zm) * LB * d))
            else:
                polys.append((F(T * modulus), -F(zm) * LB * d, F(zm * d * d)))
    for r in range(d):
        npp = Counter()
        for c1 in Ip:
            for c2 in Ip:
                if (c1 + c2) % d == r:
                    npp[(e[c1] + e[c2]) % p] += 1
        nqq = Counter()
        for c1 in Iq:
            for c2 in Iq:
                if (c1 + c2) % d == r:
                    nqq[(f[c1] + f[c2]) % q] += 1
        zrow = sum(1 for a in range(p) if npp.get(a, 0) == 0)
        zcol = sum(1 for b in range(q) if nqq.get(b, 0) == 0)
        Z = zrow * zcol
        if Z == 0:
            continue
        npq = sum(1 for c1 in Ip for c2 in Iq if (c1 + c2) % d == r)
        if r != 1:
            if npq == 0:
                return False
            polys.append((F(0), F(2 * p * q * npq), -F(Z) * LB * d))
        else:
            polys.append((F(2 * p * q * npq), -F(Z) * LB * d, F(Z * d * d)))
    a, b = ENV_GEN[d]
    return all(pmax(A, B, C, a, b) >= 0 for A, B, C in polys)

def gen_candidates_even(p, q, ds):
    out = []
    for d in ds:
        for Iq in canon_partitions_even(d):
            if not partition_simple(d, p, q, Iq):
                continue
            Ip = frozenset(range(d)) - Iq
            for e in lift_reps_even(Ip, p):
                for f in lift_reps_even(Iq, q):
                    if simple_keep(d, p, q, Iq, e, f):
                        out.append((d, tuple(sorted(Iq)),
                                    tuple(sorted(e.items())), tuple(sorted(f.items()))))
    return out

def pure1_ok(p, d):
    # exact copy of the pure-fibre interval elimination (LB, UB from this file)
    for e_rest in itertools.product(range(p), repeat=d - 1):
        es = (0,) + e_rest
        mod = d * p
        u = [(c + d * es[c]) % mod for c in range(d)]
        n0 = [0] * mod
        for a in u:
            for b in u:
                n0[(a + b) % mod] += 1
        if any(n0[y] == 0 for y in range(mod) if y % d != 1):
            continue
        nz = [n0[y] for y in range(mod) if y % d != 1]
        lo = LB / min(nz)
        hi = UB / max(nz)
        if lo > hi:
            continue
        targets = [n0[y] for y in range(mod) if y % d == 1]
        stack = [(lo, hi, 0)]
        killed = True
        while stack:
            a, b, dep = stack.pop()
            bad = False
            for coef in targets:
                if coef == 0:
                    gmin = F(p) / b
                    gmax = F(p) / a
                else:
                    gmax = max(F(coef) * a + F(p) / a, F(coef) * b + F(p) / b)
                    qq = math.isqrt(4 * coef * p)
                    gmin = F(qq)
                if gmax < LB or gmin > UB:
                    bad = True
                    break
            if bad:
                continue
            if dep > 60:
                killed = False
                break
            mid = (a + b) / 2
            stack.append((a, mid, dep + 1))
            stack.append((mid, b, dep + 1))
        if not killed:
            return False
    return True

def verify_p27():
    ds = [2, 4, 7, 8]
    cands = gen_candidates_even(2, 7, ds)
    cset = set(cands)
    assert len(cset) == 4780, len(cset)
    path = os.path.join(HERE, 'even_p27_rlt2_certs.json.gz')
    with gzip.open(path, 'rt', encoding='utf-8') as fh:
        data = json.load(fh)
    assert data['q'] == 7
    okmap = {}
    for rec in data['ok']:
        t = task_from_json(rec['task'])
        okmap[t] = rec['leaves']
    admap = {}
    for rec in data['adaptive']:
        t = task_from_json(rec['task'])
        admap[t] = rec['leaves']
    assert set(okmap.keys()) | set(admap.keys()) == cset
    assert not (set(okmap.keys()) & set(admap.keys()))
    # import exact 3D builder/checker from the odd verifier in the same certificates directory
    import importlib.util
    p_odd = os.path.join(HERE, 'verify_barriers_nonhajos_odd_paqb.py')
    spec = importlib.util.spec_from_file_location('oddv', p_odd)
    oddv = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(oddv)
    def check_leaves(task, leaves, tmode):
        d, Ip, Iq, e, f = parse_task(task)
        lo0, hi0 = ENV_TIGHT[d]
        ivs = []
        for lf in leaves:
            if tmode == 'ok':
                assert len(lf) == 6
                ln, ld, hn, hd, ub, eq = lf
                typ = 'D'
                payload = None
            else:
                typ = lf[0]
                ln, ld, hn, hd = lf[1:5]
                payload = lf[5] if len(lf) > 5 else None
            lo = F(ln, ld); hi = F(hn, hd)
            assert lo < hi
            ivs.append((lo, hi))
            if typ == 'D':
                if tmode == 'ok':
                    leaf3 = lf
                else:
                    ub, eq = payload
                    leaf3 = [ln, ld, hn, hd, ub, eq]
                model = oddv.build_3d_interval(2, 7, d, lo, hi, Ip, Iq, e, f)
                dc = oddv.check_cert(model, leaf3)
                assert dc > 0
            elif typ == 'S':
                assert payload['kind'] == 'sdp_m1'
                assert payload['iv'] == [lo.numerator, lo.denominator, hi.numerator, hi.denominator]
                rows, m, B3, nvar = build_interval_verify(task, 7, lo, hi)
                assert verify_sdp_exact(payload, rows, B3, m)
            elif typ == 'T':
                assert payload['kind'] == 'tmoment'
                assert payload['iv'] == [lo.numerator, lo.denominator, hi.numerator, hi.denominator]
                rows, nvar = build_tmoment_verify(task, 7, lo, hi)
                assert verify_tmoment_exact(payload, rows, nvar)
            else:
                raise AssertionError(typ)
        ivs.sort()
        assert ivs[0][0] == lo0, (ivs[0], lo0)
        prev = ivs[0][1]
        for lo, hi in ivs[1:]:
            assert lo == prev, (lo, prev)
            prev = hi
        assert prev == hi0, (prev, hi0)
    for task, leaves in okmap.items():
        check_leaves(task, leaves, 'ok')
    for task, leaves in admap.items():
        check_leaves(task, leaves, 'adaptive')
    print('[P27-3D/RLT2] PASS: candidates=%d (3D=%d, adaptive=%d) exact covers and certificates' %
          (len(cset), len(okmap), len(admap)))
    # pure fibres for (2,7)
    for d in ds:
        assert pure1_ok(2, d)
        assert F(d * (d + 1), 2) < (d - 1) * 7
    # threshold: diagonal error <= pq(sqrt(t)+d/sqrt(t))/sqrt(N)
    # verify pq^2*(t + d^2/t + 2d) <= 100^2 on ENV_TIGHT endpoints for d in ds
    for d in ds:
        lo, hi = ENV_TIGHT[d]
        gmax = max(lo + F(d * d) / lo, hi + F(d * d) / hi)
        assert 14 * 14 * (gmax + 2 * d) <= 100 * 100
    assert 10 ** 7 * 10 ** 7 == 10 ** 14
    print('[P27-PURE/THR] PASS: pure fibres eliminated; N>10^14 gives diagonal error <10^-5')

def main():
    assert_ast()
    path = os.path.join(HERE, 'cp_relaxation_barrier_cert.json.gz')
    with gzip.open(path, 'rt', encoding='utf-8') as fh:
        raw = json.load(fh)
    verify_cp_witness(raw)
    Cval = build_critical_rows_and_cert(raw['critical_rlt2_cert'])
    print('[RLT2-CRIT] PASS: exact rational Farkas certificate, C=%s<0' % Cval)
    p27path = os.path.join(HERE, 'even_p27_rlt2_certs.json.gz')
    if os.path.exists(p27path):
        verify_p27()
    else:
        print('[P27] not present in this certificate bundle')
    print('ALL CP-RELAXATION BARRIER CHECKS PASS (zero float literals/imports).')

if __name__ == '__main__':
    main()
