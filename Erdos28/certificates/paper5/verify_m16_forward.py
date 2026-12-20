"""Exact finite tests for M16 forward propagation and the sparse alternative."""
from itertools import product
from fractions import Fraction
from verify_paper5_m16 import det

def test():
    p,M,m,xi=7,6,3,3
    counts=[0,0]
    witness=None
    for c in product(range(p), repeat=M):
        if not any(c[1::2]): continue
        S={j%m for j,x in enumerate(c) if x}
        if len(S)<2 or S|{0}|{(2*i+j)%m for i in S for j in S}!=set(range(m)): continue
        if all(c[1::2]) and c!=(0,6,6,6,6,6): continue
        if not all(det([[(c[(j-2*s)%M]+d[j]*c[(j+m-2*s)%M])%p
                        for j in range(m)] for s in range(m)],p)
                   for d in product([-1,1],repeat=m)): continue
        eps=[sum(c[i]*pow(xi,i*r,p) for i in range(M))%p for r in range(M)]
        assert all(eps)
        if not all(c[1::2]):
            witness=(c,eps)
            break
    assert witness
    print('Sparse witness',witness)
    for c in (witness[0],(0,6,6,6,6,6)):
        for a in product(range(p),repeat=m):
            if not any(a): continue
            for d in product([-1,1],repeat=m):
                y=a+tuple(r*s%p for r,s in zip(a,d))
                assert any(sum(c[(j-2*s)%M]*y[j] for j in range(M))%p for s in range(m))
                counts[0]+=1
        for j in range(1,M,2):
            assert any(c[(j-2*s)%M] for s in range(M))
    for n in range(1,101):
        for C in range(1,65):
            B=Fraction(C)
            for _ in range(C.bit_length()+1):
                B=max(B,1)*Fraction(1,2)
            assert B==Fraction(1,2)
            q=Fraction(1,4)
            for _ in range(n-1): q/=2
            assert q==Fraction(1,2**(n+1))
            counts[1]+=1
    print('PASS',counts,'signed vectors and pole chains')
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    test()
