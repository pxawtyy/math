"""Exact certificates for common-scale separation and two-step pole reset."""
from itertools import product
from math import gcd
from sympy import primitive_root

CASES = ((6,7,(0,1)), (12,13,(0,1,3)),
         (14,29,(0,1)), (16,17,(0,1,11)))

def det(A,p):
    a = [row[:] for row in A]
    value = 1
    for j in range(len(a)):
        pivot = next((i for i in range(j,len(a)) if a[i][j]%p),None)
        if pivot is None:
            return 0
        if pivot!=j:
            a[j],a[pivot]=a[pivot],a[j]
            value=-value
        x=a[j][j]%p
        value=value*x%p
        for i in range(j+1,len(a)):
            scale=a[i][j]*pow(x,-1,p)%p
            a[i]=[(u-scale*w)%p for u,w in zip(a[i],a[j])]
    return value%p

def audit_mask(M,p,support):
    xi=pow(int(primitive_root(p)),(p-1)//M,p)
    assert pow(xi,M,p)==1 and all(pow(xi,j,p)!=1 for j in range(1,M))
    eps=[1+(r in support) for r in range(M)]
    assert all(eps)
    assert all(any(eps[j]!=eps[(j+t)%M] for j in range(M)) for t in range(1,M))
    c=[sum(eps[r]*pow(xi,-r*s,p) for r in range(M))*pow(M,-1,p)%p
       for s in range(M)]
    assert not all(c[1::2])
    assert all(sum(c[s]*pow(xi,r*s,p) for s in range(M))%p==eps[r] for r in range(M))
    # Pairs encode elements of F_p[sqrt(d)], d a nonsquare.
    d=next(z for z in range(1,p) if pow(z,(p-1)//2,p)==p-1)
    roots={x*x%p:(x,0) for x in range(p)}
    roots.update({d*x*x%p:(0,x) for x in range(p)})
    assert all((a*a+d*b*b)%p==u and 2*a*b%p==0 for u,(a,b) in roots.items())
    assert len(roots)==p
    A=[[c[(j-2*i)%M] for j in range(M)] for i in range(M//2)]
    # v_0=e_1, then v_1^2=-A v_0. Check every root sign.
    first=[roots[-c[(1-2*j)%M]%p] for j in range(M)]
    for row in A:
        residues={(0,0)}
        for coeff,(a,b) in zip(row,first):
            residues={((x+sign*coeff*a)%p,(y+sign*coeff*b)%p)
                      for x,y in residues for sign in (-1,1)}
        assert (0,0) not in residues
    m=M//2
    assert any(det([[row[j]+signs[j]*row[j+m] for j in range(m)]
                    for row in A],p)==0 for signs in product((-1,1),repeat=m))
    print("PASS",M,p,"xi",xi,"Fourier",c)

def audit_common_scale():
    for M in range(2,35,2):
        h=M//(M&-M)
        for a in range(1,25):
            for b in range(1,30,2):
                for n in range(1,6):
                    N=M*b*2**n
                    for t in range(n+4):
                        order=N//gcd(N,2**t)
                        lower_order=order//gcd(order,a)
                        assert lower_order%(b//gcd(a,b))==0
                        assert (M*b%order==0)==(t>=n)
    # Clearing denominators in a rational geometric progression
    # leaves a fixed lower list times a single common factor.
    for u,v in product(range(1,16,2),repeat=2):
        if not u>v or gcd(u,v)!=1:
            continue
        for D in range(1,8):
            fixed=[v**(D-1-j)*u**j for j in range(D)]
            for N in range(D,D+10):
                a=v**(N-D+1)
                assert [a*j for j in fixed]==[v**(N-j)*u**j for j in range(D)]
                assert gcd(a,u**N)==1

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    for case in CASES:
        audit_mask(*case)
    audit_common_scale()
    print("PASS: two-step reset and common-scale arithmetic")
