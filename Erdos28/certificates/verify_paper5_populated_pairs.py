"""Exact Fourier checks for generic forcing with populated antipodal pairs."""
from itertools import product
from sympy import nextprime, primitive_root

def audit(m):
    M=2*m
    p=int(nextprime(M**(m-1)))
    while p%M!=1:
        p=int(nextprime(p))
    xi=pow(int(primitive_root(p)),(p-1)//M,p)
    dft=[[pow(xi,-r*j,p) for r in range(M)] for j in range(M)]
    mixed=single=0
    for pairs in product(((1,0),(0,1),(1,1)),repeat=m):
        eps=[a for a,b in pairs]+[b for a,b in pairs]
        c=[sum(e*x for e,x in zip(eps,row))%p for row in dft]
        # The even-column m x m circulant has these eigenvalues,
        # up to the common normalization used for c.
        for r in range(m):
            ev=sum(c[2*j]*pow(xi,2*r*j,p) for j in range(m))%p
            assert ev==m*(eps[r]+eps[r+m])%p and ev
        if all(eps) or all(eps[j]==eps[j%2] for j in range(M)):
            continue
        if all(a+b==1 for a,b in pairs):
            assert c[0] and not any(c[2::2]) and all(c[1::2])
            single+=1
        else:
            assert all(c[::2]) and any(c[1::2])
            mixed+=1
    print("PASS:",M,p,"mixed",mixed,"single",single,flush=True)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    for m in (3,5,7):
        audit(m)
