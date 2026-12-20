"""Exact checks for the prime-power three-moment argument."""
from itertools import combinations
from sympy import Poly, QQ, cyclotomic_poly, invert, symbols, nextprime
from verify_paper5_generic_irregular_holes import rank

X = symbols("X")

def derivative_value(z, phi, s):
    U = invert(1-z, phi)
    if s == 2:
        return (z*U**2)%phi
    return (z*(1+z)*U**3)%phi

def audit(ell,e):
    m=ell**e
    phi=Poly(cyclotomic_poly(m,X),X,domain=QQ)
    Z=Poly(X,X,domain=QQ)
    units=[a for a in range(1,m//2+1) if a%ell]
    for s in (2,3):
        columns=[derivative_value(Z**a%phi,phi,s) for a in units]
        # A modular full-column-rank minor certifies full rank over QQ.
        prime=65521
        A=[[int(v.p)*pow(int(v.q),-1,prime)%prime
            for v in (f.nth(j) for f in columns)]
           for j in range(phi.degree())]
        assert rank(A,prime,len(units))==len(units)
        for j in range(1,e):
            d=ell**j
            q=m//d
            for a in range(1,d):
                if a%ell==0:continue
                lhs=sum((derivative_value(Z**(a+b*d)%phi,phi,s)
                         for b in range(q)),Poly(0,X,domain=QQ))
                rhs=q**s * derivative_value(Z**(q*a)%phi,phi,s)
                assert lhs==rhs
    print("PASS: parity ranks and lift identities",m,flush=True)

def subset_test(m,p):
    from sympy import primitive_root
    M=2*m
    xi=pow(int(primitive_root(p)),(p-1)//M,p)
    v=[pow(1-pow(xi,j,p),-1,p) for j in range(1,M)]
    radix=(2*m)*p
    packed=[sum(pow(x,j,p)*radix**(j-1) for j in (1,2,3)) for x in v]
    def reduce(n):
        prefix,u=divmod(n,radix)
        w,v=divmod(prefix,radix)
        return u%p+p*(v%p+p*(w%p))
    for h in range(1,m):
        seen=set()
        for J in combinations(packed,h):
            k=reduce(sum(J))
            if k in seen:return False
            seen.add(k)
    return True

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    for ell,e in ((3,2),(3,3),(5,2),(7,2),(11,1)):
        audit(ell,e)
    for m in (9,11):
        p=max(2*m,(2*m-3)**2)
        while True:
            p=int(nextprime(p))
            if (p-1)%(2*m)==0 and p%8==5 and subset_test(m,p):break
        print("PASS: period",2*m,"characteristic",p,flush=True)
