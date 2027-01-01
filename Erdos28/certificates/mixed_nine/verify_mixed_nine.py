"""Exact finite checks for mixed_nine.tex. Run without -O."""
import ast
from collections import Counter
from itertools import product
from math import comb
from pathlib import Path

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

def table():
    assert 8*4**4%3==2
    assert [(-1)**i*comb(4,i)%3 for i in range(5)]==[1,2,0,2,1]
    sols=[]
    for q in product(range(3),repeat=9):
        if any((q[i]-q[i-1]-q[i-3]+q[i-4])%3!=2 for i in range(4,9)):
            continue
        assert sorted(len(set(q[j::3])) for j in range(3))==[1,3,3]
        assert sum(q)>=6 and sum(x!=0 for x in q)>=4
        sols.append(q)
    assert len(sols)==81
    assert set(sols)=={tuple(sum(c*comb(k,i) for i,c in enumerate(a+(2,)))%3
                             for k in range(9)) for a in product(range(3),repeat=4)}

def incidence():
    for bits in product(range(2),repeat=10):
        s=[i for i,x in enumerate(bits) if x]
        r=Counter(a+b for a,b in product(s,repeat=2))
        for a in s:
            assert r[2*a]==1+2*sum(2*a-b in s for b in s if b<a)
        for d in (3,9):
            q=Counter(a+d*b for a,b in product(s,repeat=2))
            assert sum(q.values())==len(s)**2
            assert sum(v for n,v in q.items() if n%2)==2*sum(
                a%2==0 and b%2==1 for a,b in product(s,repeat=2))

def symbolic():
    import sympy as sp
    z,f=sp.symbols("z f")
    def zero(x):
        numerator=sp.fraction(sp.cancel(x))[0]
        assert sp.Poly(numerator,z,f,modulus=3).is_zero
    h=1/(1-z)
    h2=1/(1-z**2)
    h4=1/(1-z**4)
    zero((1-z**4)**4*8*h**5-8*(1+z+z**2+z**3)**4*h)
    zero(h**3-1/(1-z**3))
    # Abstract at a single scale. Repeat the identity after replacing z by z^2.
    g=sp.symbols("g")
    for c in range(3):
        E=f**2-2*h
        E2=g**2-2*h2
        L=E-c*g
        V=c*c*E2+2*c*g*L+L*L
        for x in (f**4-(4*h*h+4*h*E+2*c*c*h2+V),
                  E*E**3-(c*c*g**4+c*g*L**3+c*g**3*L+L*L**3),
                  f**10-f**4*(2*h**3+E**3)):
            assert sp.Poly(sp.fraction(sp.cancel(x))[0],f,g,z,modulus=3).is_zero
    for i,j,k in product(range(5),repeat=3):
        if i+j+k<=4:
            x=sp.cancel((1-z**4)**4*h**i*h2**j*h4**k)
            assert sp.Poly(x,z,domain=sp.ZZ).degree()<=16

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for check in (audit,table,incidence,symbolic):
        check()
        print(check.__name__,"PASS")
