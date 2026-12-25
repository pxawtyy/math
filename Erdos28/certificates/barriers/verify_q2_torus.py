"""Run python -B verify_q2_torus.py. No floating point optimizer needed.
Each JSON row is [p, k, variant, pivot (one-based), phase numerators].
The phases are in 10^-12 radians, with +/-32 units at the pivot.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import isqrt
from pathlib import Path
import json

import sympy as sp
from mpmath import iv
import verify_mixed_phase as old

iv.dps = 50
I = old.enclose
B = 10**15
UNIT = 10**12
PAIRS = [(233, 29), (673, 49), (881, 56), (1153, 64)]
FLOORS = [
    (52676, 910, 1120719), (58708, 912, 1167920),
    (64354, 1560, 1113292), (63473, 1556, 1094451),
    (46893, 3899, 1922364), (47310, 3899, 1927565),
    (50063, 4463, 1876264), (48592, 4463, 1945846),
]


def regression():
    for r in range(1, 8):
        q = (r-2)*(r-6)
        assert q*(q+4) == 45*(r % 2)-48*(r in (3,5))
        assert max(q,0) == 5*(r in (1,7))
    u, c, lam, t, b, a, h, x = sp.symbols("u c lam t b a h x")
    V = (u-2)*(6-u)
    assert sp.expand(V-u-(u-3)*(4-u)) == 0
    assert sp.expand((8-2*u)**2+4*V-16) == 0
    y = x+c*h
    test = y*y-(t+c*c)-b*y-(x*x-t-(b*c-c*c*lam)*h-(b-2*c*h)*x)
    assert sp.expand(test-c*c*(h*h-1-lam*h)) == 0
    fourth = t*t+a*a+(b*b+4*c*c)*t+4*c*(c*lam-b)*a
    assert sp.expand((fourth-(16*t-3*t*t-3*a*a)
                      -(b*b+4*c*c+4*t-16)*t).subs(a,b*c-c*c*lam)) == 0
    assert iv.sqrt(3)*iv.sqrt(I(Q(255,256)))-I(Q(1,32)) > I(Q(5,3))
    assert 3+3*Q(9,5)**2 < 13 and 16-26*Q(25,64) > 0
    assert Q(9,16)*(16-13*Q(9,64)) > Q(15,2)
    s = iv.sqrt(I(Q(15,2)))
    assert s-iv.sqrt(s) > I(Q(17,16))
    assert 16*4-12 == 52 and (1+Q(3,16))/6 == Q(19,96)
    assert 4-Q(25,64)-2 == Q(103,64)
    assert Q(9,256)-Q(64,103)**2/16 > Q(1,100)
    assert Q(1,4)/(4*Q(3,2)) == Q(1,24) and 4*(1-Q(1,24)) == Q(23,6)
    p = sp.Symbol("p")
    assert sp.expand(p*(4*(1-p))**2+(1-p)*(4*p)**2-16*p*(1-p)) == 0
    d = 2-iv.sqrt(1+1/iv.sqrt(14))-iv.sqrt(1-1/iv.sqrt(14))
    assert d+I(Q(1,256)) > iv.mpf("0.02217")
    print("PASS quadratic regression, transfer constants, unsigned tail")


def fixed(x):
    # The conversions only propose endpoints. Check containment outwards.
    lo, hi = int((B*x).a)-2, int((B*x).b)+2
    assert iv.mpf(lo)/B < x and x < iv.mpf(hi)/B
    return (lo+hi)//2, (hi-lo+1)//2


@lru_cache(None)
def roots(p):
    def row(fn):
        centers, radii = zip(*(fixed(fn(2*iv.pi*i/p)) for i in range(p)))
        return centers, max(radii)
    return row(iv.cos), row(iv.sin)


def synthesis(p, coeff):
    # Real, unnormalized sum over conjugate pairs. The exact trig functions
    # have modulus <= 1, so |da * cos| <= |da|, similarly for sin.
    (co, dc), (si, ds) = roots(p)
    pairs, err = [], 0
    for x, y in coeff:
        a, da = fixed(x)
        b, db = fixed(y)
        pairs.append((a, b))
        err += (da+db)*B+abs(a)*dc+abs(b)*ds
    for n in range(p):
        u = sum(a*co[i*n % p]-b*si[i*n % p]
                for i, (a, b) in enumerate(pairs, 1))
        yield iv.mpf([2*(u-err), 2*(u+err)])/(B*B)


def box(x, scale=10**6):
    a = int((x*scale).a)
    assert iv.mpf(a)/scale < x and x < iv.mpf(a+1)/scale
    return a


def check(row, grid=False):
    p, k, variant, pivot, nums = row
    assert (p, k) in PAIRS and variant in (0, 1)
    assert all(p % u for u in range(2, isqrt(p)+1))
    assert p % 4 == 1 and 7*(p-1) == 2*k*(k-1)
    N = (p-1)//2
    assert len(nums) == N and 1 <= pivot <= N and all(type(x) is int for x in nums)
    L, mu = I(Q(k*(p-k), p-1)), I(Q(k*k, p))
    tau = iv.sqrt(p)/(2*L) if variant else 1/iv.sqrt(14)
    z = [1+tau*(1 if pow(i, N, p) == 1 else -1) for i in range(1, N+1)]
    assert (k*k-L)/p == I(Q(7, 2))
    assert 0 < tau < 1
    if variant:
        assert I(Q(1, 2)) in L*tau/iv.sqrt(p)
    t = [iv.mpf(u)/UNIT for u in nums]
    base = nums[pivot-1]

    def folding(offset):
        t[pivot-1] = iv.mpf(base+offset)/UNIT
        total = iv.mpf(0)
        for i in range(1, N+1):
            j, sign = (2*i, 1) if 2*i <= N else (p-2*i, -1)
            total += z[i-1]*iv.sqrt(z[j-1])*iv.cos(t[i-1]-sign*t[j-1]/2)
        if grid:
            assert (p, k, variant) == (1153, 64, 1)
            assert abs(228-k*mu) < 1
            return 2*L*iv.sqrt(L)*total/p+k*mu-228
        return total

    assert folding(-32)*folding(32) < 0
    t[pivot-1] = iv.mpf([base-32, base+32])/UNIT
    psi = [(iv.cos(u), iv.sin(u)) for u in t]
    h = [x/iv.sqrt(p) for x in synthesis(p, psi)]
    r = [mu+L*x/p for x in synthesis(p, [(v*a, v*b) for v, (a,b) in zip(z, psi)])]
    amp = [iv.sqrt(L*v) for v in z]
    F = [(k+x)/p for x in synthesis(p, [(v*iv.cos(u/2), v*iv.sin(u/2))
                                         for u, v in zip(t, amp)])]
    assert k in sum(F) and k in sum(x*x for x in F)
    assert k*k in sum(r) and p-1 in sum(x*x for x in h)
    assert all(1 < x < 7 for x in r)
    assert any(x < 0 for x in F)
    scores = [I(Q(p-1,p))-s*s/(j*(p-j))
              for j, s in enumerate(list(old.top_sums(h))[:-1], 1)]
    d = iv.mpf([min(x.a for x in scores), min(x.b for x in scores)])
    q = [(x-2)*(x-6) for x in r]
    assert all(0 not in v*(x-4) for x,v in zip(r,q))
    energy = sum(x*x for x in q)
    penalty = sum((v*(v+4)-45*F[(n*((p+1)//2)) % p])**2
                  for n, v in enumerate(q))/48
    ed = (p-1)*((L*tau)**2/p-I(Q(1,4)))
    cap = 73*k-48
    ratio = (energy+penalty+4*ed)/cap
    pos = sum(old.part(x) for x in q)
    assert energy < cap and ratio > 1
    if grid:
        cubic = sum((v*(x-4))**2 for x,v in zip(r,q))
        assert cubic < 225*k and pos < 5*k and sum(map(abs,q)) < 17*k-12
        assert d < I(Q(82,1000)) and box(energy,1) == 2360
        assert ratio > I(Q(6,5))
        print("PASS parity grid: micro D, floor positive, L1, cubic squared, micro ratio",
              box(d), box(pos,1), box(sum(map(abs,q)),1), box(cubic,1), box(ratio))
        return
    assert d < I(Q(65,1000))
    assert (pos < 5*k if p <= 673 else pos > 10*k)
    print(p, variant, "micro D, floor energy, micro ratio, micro positive/k:",
          box(d), box(energy,1), box(ratio), box(pos/k))
    return box(d), box(energy,1), box(ratio)


def quartic():
    m, k = 1153, 64
    powers = [pow(5,i,m) for i in range(m-1)]
    assert len(set(powers)) == m-1 and pow(5,576,m) == m-1
    c = [sum(iv.cos(2*iv.pi*v/m) for v in powers[j::4]) for j in range(4)]
    h = [sum(c[(j+l)%4]*s for l,s in enumerate((1,1,-1,-1)))/iv.sqrt(m)
         for j in range(4)]
    mu, L = I(Q(k*k,m)), I(Q(121,2))
    refs = [[9663,14,4818,4830,185,5792,3685,2880,6783,955,4818,3863,11],
            [10086,14,4965,5107,164,6064,3857,2850,7236,1038,5103,3926,4]]
    # Square roots as powers of i in the four classes, conjugated at -v.
    phase = {}
    for j, v in enumerate(powers[:576]):
        phase[v] = (int(j % 4 >= 2)+2*((j//4) % 2)) % 4
        phase[m-v] = -phase[v] % 4
    for j in range(4):
        block = [phase[2*v % m] for v in powers[j::4]]
        assert block.count(0) == block.count(2) and block.count(1) == block.count(3)
    for ref, tau in zip(refs, (1/iv.sqrt(14), iv.sqrt(m)/(2*L))):
        r = [mu+L*(h[j]+tau*h[j-1])/iv.sqrt(m) for j in range(4)]
        u = (mu-2)*(mu-6)
        q = [(x-2)*(x-6) for x in r]
        ft = [u+sum(c[(j+l)%4]*q[l] for l in range(4)) for j in range(4)]
        pieces = lambda v: [288*sum(x*x for x in v[j::2]) for j in range(2)]
        space = [u*u]+pieces(q)
        freq = [(u+288*sum(q))**2/m]+[x/m for x in pieces(ft)]
        assert 0 in sum(space)-sum(freq)
        proj = (288*sum(q[2:]))**2/576+(u+288*sum(q[:2]))**2/577
        actual = [box(v,1) for v in [sum(space),*space,*freq,proj,sum(space)-proj,
                                      *(288*x*x for x in q)]]
        assert actual == ref
        print("quartic floors: total, physical, frequency, projection, residual, cells", actual)


def witnesses():
    sets = old.table("verify_barriers_conservation.py","WIT_5")
    sets.update(old.table("verify_barriers_r11_r18.py","WITNESSES"))
    rows = list(sets.items())+[(m, old.table("verify_barriers_closure.py","A"+str(m)))
                               for m in (103,133)]
    assert len(rows) == 10
    ratios = []
    for m, A in rows:
        k = len(A)
        r = old.counts(m,A,A)
        assert min(r) >= 1 and max(r) <= 7
        b = {2*a % m for a in A}
        e = sum((x-3)*(x-4) for x in old.counts(m,A,A,-1)[1:])
        q = [(x-2)*(x-6) for x in r]
        g = [v*(v+4)-45*(n in b) for n,v in enumerate(q)]
        assert g == [-48*(x in (3,5)) for x in r]
        energy = sum(v*v for v in q)
        assert 48*(73*k-48-energy-4*e) == sum(v*v for v in g)
        assert sum(max(0,v) for v in q) == 5*(k-r.count(3)-r.count(5))
        ratio = Q(energy,73*k-48)
        ratios.append(ratio)
        print(m,k,energy,73*k-48,ratio)
    assert max(ratios) == Q(497,633) and min(ratios) == Q(179,779)
    assert ratios == [Q(215,487), Q(497,633), Q(21,37), Q(929,1777), Q(517,925),
                      Q(371,779), Q(179,779), Q(443,779), Q(907,1339), Q(467,779)]


if __name__ == "__main__":
    assert __debug__
    regression()
    witnesses()
    old.adversaries()
    quartic()
    rows = json.loads(Path(__file__).with_name("q2_torus.json").read_text("ascii"))
    check(rows.pop(), grid=True)
    assert [(v[0],v[1],v[2]) for v in rows] == [(p,k,j) for p,k in PAIRS for j in (0,1)]
    for row, expected in zip(rows, FLOORS):
        assert check(row) == expected
    print("PASS interval boxes, exact folding roots and coupled budgets")
