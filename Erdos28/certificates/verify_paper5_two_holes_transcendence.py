"""Exact finite-field certificate for transcendence with two adjacent holes."""
from itertools import product
from math import gcd
from sympy import isprime, primitive_root
from verify_paper5_two_holes_degree import audit_prime

def local_test(m,p):
    M=2*m
    xi=pow(int(primitive_root(p)),(p-1)//M,p)
    w=xi*xi%p
    d=next(z for z in range(1,p) if pow(z,(p-1)//2,p)==p-1)
    roots={x*x%p:(x,0) for x in range(p)}
    roots.update({d*x*x%p:(0,x) for x in range(p)})
    scale=lambda u,c:tuple(c*x%p for x in u)
    add=lambda u,v:tuple((x+y)%p for x,y in zip(u,v))
    mul=lambda u,v:((u[0]*v[0]+d*u[1]*v[1])%p,
                    (u[0]*v[1]+u[1]*v[0])%p)
    zero=(0,0)
    generic=[k for k in range(m) if (1-2*k)%m]
    H={k:roots[(1+pow(w,1-2*k,p))%p] for k in generic}
    a,b=generic[:2]
    xa,xb=pow(w,a,p),pow(w,b,p)
    for lam in ((1,0),(p-1,0),roots[p-1],scale(roots[p-1],-1)):
        allowed={k:{mul(H[k],add((s%p,0),scale(lam,-t)))
                    for s,t in product((-1,1),repeat=2)} for k in generic}
        for va,vb in product(allowed[a],allowed[b]):
            V=scale(add(vb,scale(va,-1)),pow(xb-xa,-1,p))
            U=add(va,scale(V,-xa))
            if (U!=zero or V!=zero) and all(
                add(U,scale(V,pow(w,k,p))) in allowed[k] for k in generic
            ):
                return False
    rows=[]
    for s in range(3,M,2):
        h=roots[(1+pow(w,1-s,p))%p]
        rows.append(h+scale(h,pow(xi,-s,p)))
    def half_sums(vectors):
        sums={(0,0,0,0):1}
        for vector in vectors:
            out={}
            for old,count in sums.items():
                for c in (-1,0,1):
                    key=tuple((a+c*b)%p for a,b in zip(old,vector))
                    out[key]=out.get(key,0)+count
            sums=out
        return sums
    left=half_sums(rows[:len(rows)//2])
    right=half_sums(rows[len(rows)//2:])
    if sum(count*right.get(tuple(-v%p for v in key),0)
           for key,count in left.items())!=1:
        return False
    k0=next(k for k in range(m) if (2*k+m-1)%M==0)
    ks=[k for k in range(m) if k!=k0]
    for signs in product((-1,1),repeat=m-1):
        S=sum(signs)
        T=sum(s*pow(w,k,p) for s,k in zip(signs,ks))
        Hs=sum(s*pow(w,-k,p) for s,k in zip(signs,ks))
        if (m*m-S*S+T*Hs)%p==0:
            return False
    return True

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for m in (7,9):
        patterns=set()
        for k in range(1,(m+1)//2):
            signs=tuple(4*(a*k%m)<m or 4*(a*k%m)>3*m
                        for a in range(1,m) if gcd(a,m)==1)
            patterns.add(min(signs,tuple(not t for t in signs)))
        assert len(patterns)>=3
    for m,p in ((5,41),(7,43),(9,163),(11,199),(13,1171),(15,2161)):
        assert isprime(p) and (p-1)%(2*m)==0
        assert local_test(m,p) and audit_prime(m,p)
        print("PASS: period",2*m,"prime",p,flush=True)
