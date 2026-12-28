"""Exact finite checks for Erdos28-Shared-Summands.tex.
Python 3.10+, standard library. Run with assertions enabled.
The accompanying paper proves the asymptotic estimates separately.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from pathlib import Path

C, B = Q(2187, 2000), Q(3, 5)
X = Q(19, 25)
LAM = (8-C)*Q(1, 2)


def exact():
    assert __debug__
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    for x in ast.walk(tree):
        assert not isinstance(x, ast.Div)
        if isinstance(x, ast.Constant):
            assert type(x.value).__name__ != "float"
        assert getattr(x, "id", "") != "float"
    print("[AST] no floating-point constants, casts or true division")


def profile(p, h, q):
    # p,h,q count UNORDERED PP, PQ and QQ pairs.
    z = 2*(p+h*X+q*X*X)
    y = 2*(p+h*X*X+q*X**4)
    v = 2*h*X*(1-X)**2
    return z, C*y-(z-LAM)**2-v


def profiles():
    total = 0
    low = 1
    for k in range(1,5):
        data = {}
        for p in range(k+1):
            for h in range(k+1-p):
                q = k-p-h
                if k==1 and p!=1:
                    continue
                if k==4 and 2*p+h>2:
                    continue
                z,g = profile(p,h,q)
                assert 2 <= z <= 6 and g >= Q(3,40)
                data[p,h,q] = g
        total += len(data)
        low = min(low,min(data.values()))
        print("[Profile]",2*k,"cases",len(data),"minimum",min(data.values()))
    assert low == Q(1201031,16000000)
    # Check that the same weights do not force four endpoints.
    assert all(profile(*z)[1] < 0 for z in [(0,3,1),(1,1,2)])
    print("[Profile] total",total,"minimum",low)


def derivatives():
    # b R/(R-b) decreases for R>b. Here R=4 z^2, z^2>=1/2.
    coeff = B*2*(2-B)**(-1)*Q(3,2)
    assert coeff == Q(9,7) < 2
    assert C > 3*B*Q(1,4)
    for R,d,e,r in product(range(2,14),range(-4,5),range(-4,5),range(6)):
        rho = Q(r,5)
        denom = R-B*rho**2
        gap = R*d*d-B*(rho*d+e)**2+B*R*e*e*denom**(-1)
        assert gap*denom == (denom*d-B*rho*e)**2
    print("[Derivative] limiting cost",coeff,"reward",2)


def exact_edges(K):
    # sqrt(v)-sqrt(u) > sqrt(C) iff (u+v-C)^2 > 4uv.
    edges = []
    for u,v in combinations_with_replacement(range(2,K+1,2),2):
        assert u+v-C > 0 and (u+v-C)**2 != 4*u*v
        if (u+v-C)**2 > 4*u*v:
            edges.append((u,v))
        else:
            assert v <= 3*u
    return edges


def bands():
    assert exact_edges(9) == [(2,8)]
    expect = {8:[2],10:[2,4],12:[2,4],14:[2,4,6],
              16:[2,4,6,8],18:[2,4,6,8,10]}
    assert set(exact_edges(19)) == {(a,b) for b,low in expect.items() for a in low}
    _ = exact_edges(400)
    assert C.denominator>1 and (4-C)**2>0
    # The lower endpoint l>=4 gives 1+sqrt(c/l)<sqrt(3).
    assert (8-C)**2 > 16*C
    # Algebraic identities for the weighted interpolation. g_i=a^2,
    # g_j=b^2 and z=ab, with weights 1/a and 1/b.
    n = 0
    for a,b in combinations_with_replacement([Q(i,4) for i in range(5,33)],2):
        v, w, t = a*a, b*b, a*b
        for r in (2,4,6,8,12,20,40):
            n += 1
            f = lambda s: C*r-(r-s)**2
            assert (v==w or (w-v)*f(t) == (w-t)*f(v)+(t-v)*f(w)+(w-v)*(t-v)*(w-t))
            x,y = a**(-1),b**(-1)
            assert (x*y)**2*(t-v)*(w-t)*Q(1,r) == (x-y)**2*(r*x*y)**(-1)
            if v*v >= 2*r and w*w >= 2*r:
                assert (r*x*y)**(-1) >= 2*x*y
    print("[Intervals] pairs at 19",len(exact_edges(19)),"interpolations",n)


def finite_sets():
    # Endpoint multiplicity, displacement degrees and the energy identity.
    rectangles, count = 0,0
    for mask in range(1,1<<10):
        a = [i for i in range(10) if mask >> i & 1]
        r = Counter(x+y for x,y in product(a,repeat=2))
        D = Counter(x-y for x,y in product(a,repeat=2))
        assert sum(v*v for v in r.values()) == sum(v*v for v in D.values())
        pairs = Counter((b,c) for x,b,c in product(a,repeat=3)
                        if r[x+b]==2 and r[x+c]==8)
        assert sum(pairs.values()) == sum(
            sum(r[x+b]==2 for b in a)*sum(r[x+c]==8 for c in a) for x in a)
        for b,c in pairs:
            assert b!=c and pairs[b,c] <= len(a)
        for n,v in r.items():
            e = [x for x in a if n-x in a]
            assert len(e)==v
            if v != 8:
                continue
            assert len({min(x,n-x) for x in e})==4
            for x in e:
                for b in a:
                    if b in e or r[x+b]!=2:
                        continue
                    d = x+b-n
                    assert [z for z in e if z+d in a] == [n-x]
                    rectangles += 1
        count += 1
    print("[Sets] subsets",count,"single returns",rectangles)
    assert rectangles>0


if __name__ == "__main__":
    exact()
    profiles()
    derivatives()
    bands()
    finite_sets()
    print("PASS")
