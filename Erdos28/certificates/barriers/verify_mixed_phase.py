"""Exact checks for the mixed integer bounds in barriers.tex. Run with python -B."""
import ast
from fractions import Fraction as F
from itertools import combinations
from math import gcd, isqrt
from pathlib import Path

import sympy as sp
from mpmath import iv

iv.dps = 50
HERE = Path(__file__).resolve().parent


def symbolic():
    a, j, b, r, t = sp.symbols("a j b r t")
    # r=Re(e), t=|e|^2. Subtract (b-2j) <2r+t>=0 before factoring.
    lhs = (b*(a**2-1)+2*j)*(2*r+t)-2*j*((a+a**3)*(1+r)-2)
    rhs = (b*(a**2-1)+2*j)*t-2*j*a*(a-1)**2+2*(a**2-1)*(b-j*(a+2/(a+1)))*r
    assert sp.cancel(lhs-rhs+4*j*(a**2-1)) == 0  # <a^2-1>=0
    q, u, R, d, g, f, beta = sp.symbols("q u R d g f beta")
    C = q-R+beta*d-f*d**2
    H = R+q-2*u
    for J in (4, 3):
        test = J*C+(J+1)*H-2*(R-u)
        result = (2*J+1)*(q-1)-2*J*(u-1-d)-(R-1)-J*(f*d**2-(beta-2)*d)
        assert sp.expand(test-result) == 0
    ell = 1+g/2
    assert sp.expand(ell*C+H-g*d-((1+ell)*(q-1)-2*(u-1-d)
                                 -g*(R-1)/2-ell*(f*d**2-(beta-2)*d))) == 0
    for z in range(1, 8):
        # On |y|>=2 the quadratic dominates 6|y|, so only 0,+-1 remain.
        for y in range(-2, 3):
            assert 2*(z-4)*y <= 5*y*y + int(z in (1, 7))
            assert 2*(z-4)*y <= 4*y*y + 2*int(z in (1, 7))*abs(y)
    assert 7*F(1, 49)+6*F(1, 7) == 1
    assert (7-4*iv.sqrt(3))*7/120 > iv.mpf("0.00418")
    # Extrema of a+2/(a+1) and a/(a+1)^2 occur at endpoints,
    # sqrt(2)-1 and 1 respectively (derivatives have a single positive zero).
    tenth, one = iv.mpf(1)/10, iv.mpf(1)
    for low, high, nodes in [(iv.mpf(0), tenth, []), (tenth, one, [iv.sqrt(2)-1]),
                             (one, iv.sqrt(2), [])]:
        left = max(((7-3*z-6/(1+z))**2).b for z in [low, high]+nodes)
        right = (16-7*high**2)*(one/8+min((6*z/(1+z)**2).a for z in [low, high]))
        assert left < right.a
    rp, rm = sp.symbols("rp rm")
    poly = (a-rp)*(a-rm)*(a+rp+rm)
    assert sp.expand(poly-(a**3-(rp**2+rm**2+rp*rm)*a+rp*rm*(rp+rm))) == 0
    assert 96 < (14-4)**2
    assert 2-iv.sqrt(1+1/iv.sqrt(14))-iv.sqrt(1-1/iv.sqrt(14)) > iv.mpf("0.01827")
    k = a+8
    prod = (k-sp.Rational(7, 2))**2-(1+2*k*(k-1)/7)/4
    assert all(v > 0 for v in sp.Poly(prod-9, a, domain=sp.QQ).all_coeffs())
    print("PASS symbolic mixed slacks, expansion, constants and Paley gap")


def counts(m, A, S, sign=1):
    out = [0]*m
    for a in A:
        for s in S:
            out[(a+sign*s) % m] += 1
    return out


def incidence(m, A, T):
    return counts(m, T, A, -1)


def breaks_cells(A, I):
    return any(len({i for x, i in enumerate(I) if (x in A) == flag}) > 1
               for flag in (True, False))


def tiny():
    number = 0
    for m in (5, 7, 9, 11):
        Tsets = [set(t) for j in range(1, m//2+1) for t in combinations(range(m), j)]
        for k in range(2, m):
            if gcd(k, m) != 1:
                continue
            for tail in combinations(range(1, m), k-1):
                A = {0, *tail}
                if max(counts(m, A, A)) >= k:
                    continue
                for T in Tsets:
                    assert breaks_cells(A, incidence(m, A, T))
                    number += 1
    print("PASS coprime two-row tests, normalized small pairs:", number)


def adversaries():
    # Both signs of the exceptional non-coprime cellwise identity.
    for m, A, T, v, b in [
        (21, {0, 1, 2, 7, 14, 15, 20}, {0, 1, 4, 14, 16}, 1, 2),
        (15, {0, 1, 2, 3, 6}, {0, 5, 7, 10, 11, 13, 14}, 3, -2),
    ]:
        assert gcd(m, len(A)) > 1 and (len(T)-b) % (m//gcd(m, len(A))) == 0
        assert incidence(m, A, T) == [v+b*(x in A) for x in range(m)]
        assert len(set(counts(m, T, T, -1)[1:])) == 1
    for s in (2, 3, 4, 5, 7):
        m, h = s**4+s*s+1, s*s+s+1
        assert gcd(m, 2*h) > 1 and (2*h)**2 > 4*m
    for r in (1, 2, 3):
        m, k = (4**(2*r+2)-1)//3, 4**(r+1)-1
        assert gcd(m, k) > 1 and k*k < 3*m
    for p in (307, 1019):
        k = isqrt(7*p//2)
        assert pow(2, (p-1)//2, p) == p-1
        # Exact flat normalization includes sqrt(p/(p-1)) in the folding term.
        assert F(k*k, p)**2 < F(k*(p-k)**3, 2*p*p*(p-1))
    # The real even Paley square in F_401 forces r=r^-, hence A=-A by parity.
    p = 401
    chi = [0 if x == 0 else (1 if pow(x, 200, p) == 1 else -1) for x in range(p)]
    assert all(chi[x] == chi[-x] for x in range(p))
    for D, val in [
        ({x for x in range(1, p) if chi[x-1]*chi[(x+1) % p] == 1}, F(60824081,29917734)),
        (set(range(1, p))-{sgn*pow(t,5,p) % p for t in range(1,11) for sgn in (-1,1)},
         F(4407391,1768900)),
    ]:
        num = sum(sum(chi[(x+y) % p] for y in D)**4 for x in range(p))
        assert F(p*num, (len(D)*(p-len(D)))**2) == val < 3
    ds = 2-4*iv.sqrt(2)/iv.pi
    assert iv.mpf("0.19936") < ds < iv.mpf("0.19937")
    print("PASS Baer, twin primes, PG cosets, odd Paley, F_401 and Double Singer")


def table(filename, name):
    # Reuse the three existing scripts without executing their expensive suites.
    mod = ast.parse((HERE/filename).read_text(encoding="utf-8-sig"))
    for node in ast.walk(mod):
        if isinstance(node, ast.Assign) and any(isinstance(t, ast.Name) and t.id == name
                                               for t in node.targets):
            return ast.literal_eval(node.value)
    raise KeyError(name)


def signals(m, A):
    cos = [iv.cos(2*iv.pi*j/m) for j in range(m)]
    sin = [iv.sin(2*iv.pi*j/m) for j in range(m)]
    h1, h2 = [iv.mpf(0)]*m, [iv.mpf(0)]*m
    peaks = []
    for j in range(1, (m+1)//2):
        re = sum(cos[j*a % m] for a in A)
        im = -sum(sin[j*a % m] for a in A)
        z = re**2+im**2
        peaks.append(z)
        if z.a > 0:
            re, im = re/iv.sqrt(z), im/iv.sqrt(z)
        else:
            X = sp.Symbol("X")
            assert sp.rem(sum(X**a for a in A), sp.cyclotomic_poly(m//gcd(m,j), X), X) == 0
            re, im = iv.mpf(1), iv.mpf(0)
        r2, i2 = re**2-im**2, 2*re*im
        for n in range(m):
            c, s = cos[j*n % m], sin[j*n % m]
            h1[n] += re*c-im*s
            h2[n] += r2*c-i2*s
    return [2*x/iv.sqrt(m) for x in h1], [2*x/iv.sqrt(m) for x in h2], peaks


def top_sums(h):
    # The i-th largest lower and upper endpoints enclose the i-th order
    # statistic even if there are exact ties. No point estimates.
    lo, hi = iv.mpf(0), iv.mpf(0)
    for x, y in zip(sorted((v.a for v in h), reverse=True),
                    sorted((v.b for v in h), reverse=True)):
        lo, hi = lo+x, hi+y
        yield iv.mpf([lo.a, hi.b])


def part(v):
    return iv.mpf([max(0, v.a), max(0, v.b)])


def enclose(value):
    return iv.mpf(value.numerator)/value.denominator


def audit(m, A, label):
    k = len(A)
    r = counts(m, A, A)
    assert 1 <= min(r) <= max(r) <= 7
    ed = sum((z-3)*(z-4) for z in counts(m, A, A, -1)[1:])
    n17 = r.count(1)+r.count(7)
    assert ed+4*r.count(4) == 4*k-12+8*n17
    if label == "103-19":
        assert ed == 0
    if label == "133-ram":
        assert ed == 12
    h1, h2, peaks = signals(m, A)
    peak = iv.mpf([max(v.a for v in peaks), max(v.b for v in peaks)])
    f = F(m-1,m)
    L = F(k*(m-k),m-1)
    B, N = f*L, f*L**2
    M = peak/enclose(L)
    fi = enclose(f)
    Dk = 1+fi-2*list(top_sums(h1))[k-1]/iv.sqrt(k*(m-k))
    x = (Dk-(1-iv.sqrt(fi))**2)/iv.sqrt(fi)
    assert x.a > 0
    # Exhaust all cardinalities, using complements for negative correlations.
    DT = [fi-u**2/(t*(m-t)) for t, u in enumerate(list(top_sums(h2))[:-1], 1)]
    db = iv.mpf([min(z.a for z in DT), min(z.b for z in DT)])
    assert db.a > 0
    if gcd(k,m) == 1:
        assert all(v.a > enclose(F(m-1, 2*k*t*(m-t))) for t,v in enumerate(DT,1))
        assert db.a > enclose(F(2,k*(m+1)))
    # Exact integral slacks for an actual top-k set and a deliberately different set.
    order = sorted(range(m), key=lambda i: h1[i].a, reverse=True)
    assert h1[order[k-1]].a > h1[order[k]].b
    beta = (2*k-7)/L
    R = (sum(z*z for z in r)-F(k**4,m))/N
    w = enclose(R-1)
    # Weighted interpolation check (finite form, before H <= 14d is used).
    zeta = [z/enclose(L) for z in peaks]
    assert 0 in sum(zeta)/len(zeta)-1
    assert 0 in sum(z*z for z in zeta)/len(zeta)-enclose(R)
    rp, rm = iv.sqrt(1+1/iv.sqrt(14)), iv.sqrt(1-1/iv.sqrt(14))
    U, P = 2+rp*rm, rp*rm*(rp+rm)
    sigma2 = sum((P-(U-z)*iv.sqrt(z))**2/(1+z) for z in zeta)/len(zeta)
    for S in [set(order[:k]), set(order[-k:])]:
        Y = [z-v for z,v in zip(r,counts(m,A,S))]
        C = counts(m,A,S,-1)
        d = (k-len(A & S))/B
        H = sum(y*y for y in Y)/N
        q = (sum(z*z for z in C)-F(k**4,m))/N
        u = (R+q-H)/2
        assert sum(Y) == 0 and sum((z-4)*y for z,y in zip(r,Y)) == N*(R-u)
        assert sum((z-3)*(z-4) for z in C[1:]) == N*(q-R+beta*d-f*d*d)+ed
        assert 5*H-2*(R-u)+n17/N >= 0
        l = k-len(A & S)
        xx = (1+fi-2*sum(h1[i] for i in S)/iv.sqrt(k*(m-k))-(1-iv.sqrt(fi))**2)/iv.sqrt(fi)
        ymean = sum(iv.sqrt(z) for z in zeta)/len(zeta)-sum(h1[i] for i in S)/iv.sqrt(m*enclose(B*f))
        assert 0 in xx-sum((iv.sqrt(z)-1)**2 for z in zeta)/len(zeta)-2*ymean
        if l:
            assert N*H <= 2*k*l+2*l*l+isqrt(ed*(2*l)**3)
            assert enclose(N*(R-u)) <= (2*k-4)*l+iv.sqrt(enclose(ed*N*H))
            assert P*ymean > ((U-enclose((2*k-4)/L))*enclose(d)
                              -iv.sqrt(enclose(ed*H/N))-iv.sqrt(sigma2*enclose(2*d+H)))
        assert 0 in sum(y*z for y,z in zip(Y,h2))-iv.sqrt(m)*enclose(B*d)
        assert (9*M-1)*xx+8*iv.sqrt(M*w*xx) > w-enclose((4*ed+n17)/N+max(0,beta-2)**2/f)
        for t, v in enumerate(DT, 1):
            gam = 2*iv.sqrt(enclose(F(t*(m-t),m)))/(iv.sqrt(fi)*enclose(L))
            if H:
                assert enclose(H)+gam*iv.sqrt(enclose(H)*v/fi) > gam*enclose(d)
            else:
                assert d == 0
            # eta=1, max over endpoints and the unique stationary point.
            ell = 1+gam/4
            b = 1+ell
            K = max(abs(b-z-2/(1+z)).b for z in (iv.mpf(0),iv.sqrt(2)-1,iv.sqrt(M)))
            assert (b*(M-1)+2)*xx+2*K*iv.sqrt(w*xx)+gam**2*v/(8*fi) > (
                gam*w/4-ell*enclose(ed/N+max(0,beta-2)**2/(4*f)))
    print("PASS", label, "J in", Dk+db, "swaps", k-len(A & set(order[:k])))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    symbolic()
    adversaries()
    W = table("verify_barriers_conservation.py","WIT_5")
    W.update(table("verify_barriers_r11_r18.py","WITNESSES"))
    for m, values in W.items():
        audit(m, set(values), str(m))
    for m, label in [(103,"103-19"),(133,"133-ram")]:
        audit(m, set(table("verify_barriers_closure.py","A"+str(m))), label)
    tiny()
    print("ALL MIXED PHASE CHECKS PASS")
