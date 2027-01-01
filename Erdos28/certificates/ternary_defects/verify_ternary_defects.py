"""Exact checks for ternary_defects.tex. No numerical optimization."""
import ast
from itertools import product
from math import comb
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

def threshold():
    D=3**11
    m=(D+1)//2
    assert D==177147 and list(digits(m))==[2]+[1]*10
    assert all(9*2**(2*j-2)<=49*3**j for j in range(1,11))
    assert 9*2**20>49*D
    mask={k for k in range(m+1) if choose_mod(m,k)}
    allowed={sum(d*3**i for i,d in enumerate(t))
             for t in product(range(3),*([range(2)]*10))}
    assert mask==allowed and len(mask)==3072
    assert max(sum(digits(k)) for k in mask if k<m)==11
    assert len({n%D for n in range(1,2*D,2)})==D
    print("D",D,"margin",9*2**20-49*D,"masks",len(mask))

def code():
    for n in range(80):
        for k in range(n+1):
            assert choose_mod(n,k)==comb(n,k)%3
    for j in (1,2,3):
        D=3**j
        d=(D-1)//2
        base=[choose_mod(n,d) for n in range(D)]
        assert sum(v!=0 for v in base)==2**j
        assert sum(base)==3*2**(j-1)
        if j>2:
            continue
        for low in product(range(3),repeat=d):
            for lead in (1,2):
                vec=[sum(x*comb(n,i) for i,x in enumerate(low+(lead,)))%3
                     for n in range(D)]
                assert sum(v!=0 for v in vec)>=2**j
                assert sum(vec)>=3*2**(j-1)

def multiply(a,b,n):
    return [sum(a[i]*b[k-i] for i in range(k+1))%3 for k in range(n)]

def blocks():
    count=0
    for j in (1,2,3):
        D=3**j
        m=(D+1)//2
        N=6*D
        for terms in ((),(0,),(1,),(2,3),(5,8,12),(2*D,2*D+2)):
            B=[int(i in terms)*(1+i%2) for i in range(N)]
            P=[1]+[0]*(N-1)
            Q=P.copy()
            avoid=set()
            for ell in range(1,m+1):
                P=multiply(P,B,N)
                Q=multiply(Q,[(2+b)%3 for b in B],N)
                if comb(m,ell)%3:
                    avoid.update(i for i,v in enumerate(P) if v and
                                 (ell<m or i%2==1))
            for b in range(0,N,2*D):
                if avoid.isdisjoint(range(b,b+2*D)):
                    assert sum(Q[b+1:b+2*D:2])>=3*2**(j-1)
                    count+=1
        for bits in product(range(2),repeat=5):
            a=list(bits)+[0]*(N-5)
            target=multiply(a,[a[i//D] if i%D==0 else 0 for i in range(N)],N)
            square=multiply(a,a,N)
            y=[1]+[0]*(N-1)
            for _ in range(m):
                y=multiply(y,square,N)
            assert y==target
    assert count>0
    print("clean blocks",count,"and 96 Frobenius tests PASS")

if __name__=="__main__":
    audit()
    threshold()
    code()
    blocks()
    print("AST, threshold and ternary code PASS")
