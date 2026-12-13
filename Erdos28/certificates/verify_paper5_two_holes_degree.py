"""Exact checks for the pole-depth bound for two adjacent holes."""
from itertools import product
from sympy import primerange, primitive_root

def audit_prime(m,p):
    M=2*m
    assert (p-1)%M==0
    xi=pow(int(primitive_root(p)),(p-1)//M,p)
    z=xi*xi%p
    d=next(a for a in range(1,p) if pow(a,(p-1)//2,p)==p-1)
    roots={x*x%p:(x,0) for x in range(p)}
    roots.update({d*x*x%p:(0,x) for x in range(p)})
    for r in range(m):
        sums={(0,0)}
        for k in range(m):
            value=(1+pow(xi,4*k-1,p))%p
            a,b=roots[value]
            factor=pow(z,-r*k,p)
            sums={((x+sgn*a*factor)%p,(y+sgn*b*factor)%p)
                  for x,y in sums for sgn in (-1,1)}
        if (0,0) in sums:return False
    for signs in product((0,1),repeat=m):
        indices=[j for j in range(m) if signs[j]]
        h=len(indices)
        if h in (0,m):continue
        s=sum(pow(z,j,p) for j in indices)
        t=sum(pow(z,-j,p) for j in indices)
        if (h*(m-h)+s*t)%p==0:return False
    return True

def audit_bandwidth():
    for m in range(3,202,2):
        inv2=pow(2,-1,m)
        depth=2+(m-2).bit_length()
        for terminal in (0,1):
            S={terminal}
            for j in range(1,depth-1):
                S={inv2*(a+b)%m for a in S for b in S}|{0,1}
                assert len(S)<=2**(j-1)+1
                assert len(S)<m
        assert 2**(depth-3)+1<m<=2**(depth-2)+1
    print("PASS: 100 dyadic bandwidth bounds")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    audit_bandwidth()
    for m in (3,5,7,9,11):
        p=next(p for p in primerange(2*m+1,5000)
               if (p-1)%(2*m)==0 and audit_prime(m,p))
        print("PASS:",2*m,p, "degree divisor",2**(3+(m-2).bit_length()))
