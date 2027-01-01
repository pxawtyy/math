"""Exact checks for ternary_defects.tex. No numerical optimization."""
import ast
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable assertions")

def audit():
    banned = {"float","float64","numpy","scipy"}
    for n in ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))):
        if isinstance(n,ast.Constant):
            assert type(n.value).__name__ not in banned
        if isinstance(n,(ast.Name,ast.Attribute)):
            assert getattr(n,"id",getattr(n,"attr","")) not in banned
        if isinstance(n,ast.alias):
            assert n.name.split(".")[0] not in banned
        if isinstance(n,ast.ImportFrom):
            assert n.module.split(".")[0] not in banned

def digits(n):
    while n:
        n,d=divmod(n,3)
        yield d

def choose_mod(n,k):
    p=1
    while k:
        p=p*comb(n%3,k%3)%3
        n//=3
        k//=3
    return p

def bounds(x):
    d=10**8
    k=isqrt(x.numerator*d*d//x.denominator)
    assert F(k*k,d*d)<=x<F((k+1)**2,d*d)
    return F(k,d),F(k+1,d)

def verify_tangents(j,w,L2,t,a,s):
    D=3**j
    assert L2==sum(2*3**i*v*v for i,v in enumerate(w))
    L0,L1=bounds(F(L2))
    M2=F(9*4**(j-1),D)
    M0,M1=bounds(M2)
    T=5*2**(j-1)
    w=w+[0]
    intercept=slope=F(0)
    for l in range(1,j+1):
        weight=w[l-1]-w[l]
        assert weight>=0
        if l<j:
            p=F(2,3)**l
            assert M0>p*t
            intercept+=weight*(M2-p*p*t*t)/(p*(1-p))
            slope+=weight*2*(M1-p*t)/(1-p)
        else:
            assert T>M1*t and T>M2
            intercept+=weight*(T*T-M2*t*t)/(T-M2)
            slope+=weight*2*(M1*T-M2*t)/(T-M2)
    assert intercept/L1>a and slope/L0<s
    print(j,"intercept slack",intercept/L1-a,"slope slack",s-slope/L0)

def masks():
    for j in (7,8):
        D=3**j
        m=(D+1)//2
        support={k for k in range(1,m+1) if choose_mod(m,k)}
        assert len(support)==3*2**(j-1)-1
        for k in support:
            assert sum(digits(k))<=8 or (k==m and j==8)
        assert list(digits(m-1))==[1]*j
        d=1 if j==7 else 2
        for l in range(1,j+1):
            centers={k for k in range(2*D) if k*d*3**l%(2*D)==0 and k*d%(2*D)}
            expected=set()
            for i in range(1,l+1):
                layer={2*k*(D//3**i) for k in range(3**i) if k%3}
                assert len(layer)==2*3**(i-1)
                for bit in range(d):
                    new={(x+bit*D)%(2*D) for x in layer}
                    assert not (expected&new)
                    expected.update(new)
            assert expected==centers

def trees():
    n=0
    for j in (1,2,3):
        D=3**j
        h=(D-1)//2
        # All polynomials for one and two digits, test family for three.
        lows=product(range(3),repeat=h) if j<3 else (
          tuple((a*i*i+b*i+c)%3 for i in range(h)) for a,b,c in product(range(3),repeat=3))
        for low in lows:
            for lead in (1,2):
                y=[sum(v*choose_mod(k,i) for i,v in enumerate(low+(lead,)))%3
                   for k in range(D)]
                for l in range(1,j):
                    assert sum(sum(y[i::3**l])>=3*2**(j-l-1)
                               for i in range(3**l))>=2**l
                triples=[y[i::D//3] for i in range(D//3)]
                chosen=[g for g in triples if len(set(g))==3][:2**(j-1)]
                assert len(chosen)==2**(j-1)
                assert sum(sum(g) for g in chosen)==3*2**(j-1)
                assert sum(sum(x*x for x in g) for g in chosen)==5*2**(j-1)
                n+=1
    print(n,"digit trees PASS")

def conclusion():
    a7,s7=F(78,5),F(123,100)
    a8,s8=F(423,20),F(143,100)
    verify_tangents(7,[36,36,22,12,6,3,2],42894,F(53,10),a7,s7)
    verify_tangents(8,[75,75,48,24,12,6,3,2],189018,F(6),a8,s8)
    h,r,g=F(29,4),F(7,2),F(2187,2000)
    p=(r+F(12,11))**2/(4*h)
    q=144/(4*h)
    assert p==F(10201,14036) and q==F(144,29)
    assert h>q>p and 3*h/5-8*(h-p)<0
    top=-16*h+((10-g)*h+r*s7+s8)**2/(4*(h-p))+s8*s8/(4*(h-q))
    assert top==F(3268356100897039,44367360000000)
    assert r*a7+a8-top>2
    print("combined margin",r*a7+a8-top)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    audit()
    masks()
    trees()
    conclusion()
    print("AST, masks, grids and rational certificate PASS")
