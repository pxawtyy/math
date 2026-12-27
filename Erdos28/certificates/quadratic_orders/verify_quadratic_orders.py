"""Finite checks for Erdos28-Quadratic-Orders.tex.
Python 3.10 or newer. Run with assertions enabled.
The checks are separate from the companion variance certificate.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import gcd, isqrt
from pathlib import Path


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    banned = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in banned
        if isinstance(node, ast.ImportFrom):
            assert node.module not in banned
        if isinstance(node, (ast.Name, ast.alias, ast.Attribute)):
            word = getattr(node, "id", getattr(node, "name", getattr(node, "attr", "")))
            assert not set(word.split(".")) & banned
    print("[AST] exact arithmetic only")


def margins():
    c,b = Q(2187,2000),Q(3,5)
    for u,v in ((4,8),(8,14)):
        x,y = (8-c)*Q(1,2),(u+v-c)*Q(1,2)
        g,h = 12-x*x,u*v-y*y
        A = (8-b)*g
        B = 4*(u-2)*g+(8-b)*(h-g)-b*(x-y)**2
        C = 4*(u-2)*(h-g)+b*(x-y)**2
        assert C>0
        p = min(Q(1),max(Q(0),-B*Q(1,2)*C**(-1)))
        low = A+B*p+C*p*p
        assert low > Q(3,8)
        print("[Labels]",(u,v),"minimum",low)
    # Integer-root identity. Four times the gap equals 4k-1
    # plus the concave remainder 4*(r-k^2)*(k^2+2k-r).
    for r in range(1,100001):
        k = isqrt(r)
        predicted_twice = 2*k*(k+1)-1
        left = 4*r-(2*r-predicted_twice)**2
        assert left == 4*k-1+4*(r-k*k)*(k*k+2*k-r) >= 3
    print("[Root predictor] 100000 counts")


def exponents():
    alpha = Q(1,5)
    assert Q(5,4)*alpha==Q(1,4)
    assert 4*alpha<1 and 3*alpha<1
    common = Q(4,5)
    assert (1-common)*Q(1,2)==common*Q(1,8)==Q(1,10)
    # For H ~ J B^a, compute the B exponents after substitution.
    a=Q(10,3)
    b0=15+2*a
    b1=5+Q(3,4)+a*Q(5,4)
    b2=8+3+3*a
    assert (b0,b1,b2)==(Q(65,3),Q(119,12),21)
    assert b0<4*8 and b1<8*Q(5,4) and b2<8*3
    assert 5*Q(1,3)>Q(3,2)
    assert alpha*Q(1,8)==Q(1,40)
    print("[Growth] B powers",b0,b1,b2,"critical exponent",alpha)


def harmonic_tests():
    checked=0
    for mask in range(1,1<<8):
        A=[i for i in range(8) if (mask>>i)&1]
        r=Counter(a+b for a in A for b in A)
        d=Counter(a-b for a in A for b in A)
        assert sum(v*v for v in r.values())==sum(v*v for v in d.values())
        # The whole box phase identity before evaluation at a root of unity.
        lhs=Counter((a+y)**2-(a+z)**2-(b+y)**2+(b+z)**2
                    for a,b,y,z in product(A,repeat=4))
        rhs=Counter()
        for h,k in product(d,repeat=2):
            rhs[2*h*k]+=d[h]*d[k]
        assert lhs==rhs
        H=5
        grouped=Counter()
        for j in range(1,H+1):
            for h in d:
                if h:
                    grouped[j*h]+=d[h]
        res=Counter()
        for u,k in product(grouped,d):
            res[2*u*k]+=grouped[u]*d[k]
        res[0]+=H*d[0]*sum(d.values())
        direct=Counter()
        for j in range(1,H+1):
            for a,v in lhs.items():
                direct[j*a]+=v
        assert res==direct
        checked+=1
    print("[Bilinear and multiplicative grouping] subsets",checked)


def rational_phases():
    def dist(k,m):
        return min(k%m,(-k)%m)
    def L(a,m,T,H):
        return min((q*m+H*T*T*dist(a*q,m),q) for q in range(1,m+1))
    counts=orders=0
    for m in range(1,33):
        for a in range(m):
            for T in (3,7,16,43):
                for H in (1,2,T):
                    D,_ = L(a,m,T,H)
                    for j in range(1,H+1):
                        ell,q=L(a*j,m,T,1)
                        assert D<=H*ell and ell<=D and ell<=2*T*m
                        assert gcd(q,(2*j*a*q+m)//(2*m))==1
                        counts+=1
            T=41
            for b in range(m):
                # Exact tie break by adding n/(m*(T+1)).
                x=[(a*n*n+b*n)%m for n in range(T)]
                y=[(v*(T+1)+n)%(m*(T+1)) for n,v in enumerate(x)]
                assert len(set(y))==T
                seq=sorted(range(T),key=lambda n:(x[n],n))
                assert seq==sorted(range(T),key=y.__getitem__)
                orders+=1
    print("[Rational denominators]",counts,"[Tied orders]",orders)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    audit()
    margins()
    exponents()
    harmonic_tests()
    rational_phases()
    print("PASS")
