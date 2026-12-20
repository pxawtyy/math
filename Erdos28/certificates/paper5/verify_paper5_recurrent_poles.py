"""Exact checks for recurrent pole profiles and approximation gains."""
from fractions import Fraction
from itertools import product
from sympy import primitive_root

def check_profiles(m,p):
    M=2*m
    xi=pow(int(primitive_root(p)),(p-1)//M,p)
    table=[[pow(xi,-r*j,p) for r in range(M)] for j in range(M)]
    count=0
    for eps in product((0,1),repeat=M):
        if not any(eps) or all(eps[j]==eps[j%2] for j in range(M)):
            continue
        if eps[:m]==eps[m:]:
            assert eps[:m] == (1,)*m or all(
                sum(eps[r]*pow(xi,-2*r*j,p) for r in range(m))%p
                for j in range(m))
            continue
        c=[sum(e*a for e,a in zip(eps,row))%p for row in table]
        mixed=all(c[::2])
        folded=c[0]!=0 and not any(c[2::2]) and all(c[1::2])
        assert mixed or folded
        b=[Fraction(1,2)]+[Fraction(1,4)]*(M-1)
        if folded:
            b=[Fraction(1,8)]*M
            b[0],b[m]=Fraction(1,2),Fraction(1,4)
        for r in range(1,M):
            values=[b[j] for j in range(M) if c[(j-2*r)%M]]
            largest=max(values)
            assert values.count(largest)==1 and largest==2*b[r]
        count+=1
    print("PASS: recurrent profiles",M,p,count)

def check_gains():
    for s in (2,3):
        q=Fraction(1,2**s)
        error=-Fraction(1,2)
        while error<=-2*q:
            error/=2
        for bound in range(1,50):
            steps=0
            e=error
            while e<=bound:
                e+=q
                steps+=1
            assert e>bound and steps>(bound-1)*2**s
    print("PASS: arbitrary approximation gains")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    check_gains()
    for m,p in ((3,1009),(5,1021),(7,1009)):
        check_profiles(m,p)
