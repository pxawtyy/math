"""Exact checks for even hole blocks and the prescribed forcing."""
from itertools import product
from math import gcd
from sympy import Poly, QQ, factorint, invert, symbols

def signature(m,h,j,T):
    x=j
    for _ in range(T):
        yield (2*x//m) ^ (2*(h*x%m)//m)
        x=2*x%m

def check_carries(m,h):
    T=1
    while pow(2,T,m)!=1:
        T+=1
    states=set()
    sigs={}
    for j in range(1,m):
        c0=h*j//m
        bits=tuple(signature(m,h,j,T))
        assert (c0,bits) not in states
        states.add((c0,bits))
        sigs[bits]=sigs.get(bits,0)+1
        reverse=[]
        c=c0
        for e in reversed(bits):
            d=c%2
            b=e^d
            reverse.append(b)
            c=(c-d+h*b)//2
        assert c==c0
        x=j
        for b in reversed(reverse):
            assert b==2*x//m
            x=2*x%m
    assert max(sigs.values())<=h

def forcing(m,h):
    z=symbols("z")
    G=Poly(sum(z**j for j in range(m)),z,domain=QQ)
    Z=Poly(z,z,domain=QQ)
    D=Poly(sum(z**((-j)%m) for j in range(h)),z,domain=QQ)%G
    Q=(-invert(1-Z,G)-Z**((m-1)//2)*D/2)%G
    assert ((1+Q*(1-Z)+Z**((m-1)//2)*D*(1-Z)/2)%G).is_zero
    assert Q.degree()<=m-2
    assert all((2*m*coef).q==1 for coef in Q.all_coeffs())
    return Q

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    count=0
    for h in range(2,17,2):
        for m in range(3,102,2):
            check_carries(m,h)
            count+=1
    print("PASS:",count,"signature and carry tables")
    for m,h in ((67,4),(79,6),(131,8),(211,10),(307,12)):
        assert len(factorint(m))==1 and gcd(m,h)==1 and m-1>2*h*h
        # Construct Q at all noncentral pole-neighbor phases.
        Q=forcing(m,h)
        print("PASS: period",2*m,"holes",h,"degree P",2*Q.degree()+1)
