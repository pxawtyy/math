"""Exact Fourier checks for the reduced observation determinant."""
from itertools import combinations, product
from sympy import isprime, primitive_root
from verify_paper5_generic_irregular_holes import rank

def audit(m,p):
    M=2*m
    assert isprime(p) and (p-1)%M==0
    xi=pow(int(primitive_root(p)),(p-1)//M,p)
    w=xi*xi%p
    for h in range(1,m+1):
        for R in combinations(range(m),h):
            for S in combinations(range(m),h):
                assert rank([[pow(w,r*s,p) for r in R] for s in S],p,h)==h
    DFT=[[pow(xi,-r*j,p) for r in range(M)] for j in range(M)]
    mixed=single=odd=0
    for eps in product((0,1),repeat=M):
        sums=[eps[j]+eps[j+m] for j in range(m)]
        if max(sums)==0 or all(eps) or all(eps[j]==eps[j%2] for j in range(M)):
            continue
        c=[sum(e*x for e,x in zip(eps,row))%p for row in DFT]
        if eps[:m]==eps[m:]:
            assert all(c[::2]) and not any(c[1::2])
            odd+=1
        elif min(sums)==max(sums)==1:
            assert c[0] and not any(c[2::2]) and all(c[1::2])
            single+=1
        else:
            assert all(c[::2]) and any(c[1::2])
            mixed+=1
        active=[j for j in range(m) if sums[j]]
        A=[[c[(j-2*s)%M] for j in range(M)] for s in range(m)]
        assert rank(A,p,M)==len(active)
        assert rank([r[::2] for r in A],p,m)==len(active)
    print("PASS:",M,p,"nonconstant sums",mixed,"constant one",single,flush=True)

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    for m,p in ((3,1009),(5,1021),(7,1009)):
        audit(m,p)
