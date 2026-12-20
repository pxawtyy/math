"""Exact Paper 5 checks for cyclotomic classes and the two-step condition."""
from math import gcd
from sympy import primerange, primitive_root

def check_signatures(m):
    exponents = [pow(2,j,m) for j in range(m.bit_length())]
    width = len(exponents)
    signatures = [
        sum((2*(a*k%m)<m)<<j for j,a in enumerate(exponents))
        for k in range(1,m)
    ]
    mask = (1<<width)-1
    assert len(set(signatures))==m-1
    for k,s in enumerate(signatures,1):
        assert s^mask==signatures[m-k-1]

def signed_reset(M,p,r0,r1,B):
    xi = pow(int(primitive_root(p)),(p-1)//M,p)
    assert (r1-r0)%2==1 and (r1-r0)%M!=M//2
    kap = [(M*B*(j==0)+pow(xi,-r0*j,p)+pow(xi,-r1*j,p))%p
           for j in range(M)]
    assert kap[M//2]==0
    d = next(j for j in range(1,p) if pow(j,(p-1)//2,p)==p-1)
    roots = {x*x%p:(x,0) for x in range(p)}
    roots.update({d*x*x%p:(0,x) for x in range(p)})
    m = M//2
    for s in range(m):
        totals = {(0,0)}
        for j in range(m):
            a,b = roots[-kap[(1-2*j)%M]%p]
            c,e = kap[(j-2*s)%M],kap[(j+m-2*s)%M]
            choices = {((a*(v*c+w*e))%p,(b*(v*c+w*e))%p)
                       for v in (-1,1) for w in (-1,1)}
            totals = {((x+u)%p,(y+z)%p) for x,y in totals for u,z in choices}
        if (0,0) in totals:
            return False
    return True

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    ms = list(range(3,301,2))
    for m in ms:
        check_signatures(m)
    print("PASS:",len(ms),"cyclotomic sign-pattern tables")
    for M,p in ((6,7),(14,29)):
        for B in (0,1):
            for r0 in range(M):
                for delta in range(1,M):
                    if gcd(delta,M)==1:
                        assert signed_reset(M,p,r0,(r0+delta)%M,B)
        print("PASS: all shifts and unit spacings",M,p)

    for M,delta in ((18,3),(30,3),(30,5),(42,7)):
        p=next(p for p in primerange(M+1,400)
               if (p-1)%M==0 and signed_reset(M,p,0,delta,0)
               and signed_reset(M,p,0,delta,1)
               and signed_reset(M,p,0,delta,-1))
        print("PASS: nonunit spacing",M,p,delta)
