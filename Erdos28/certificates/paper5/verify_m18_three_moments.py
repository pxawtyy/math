"""Exact cyclotomic subset sums for the three M18 coefficients."""
from itertools import combinations
from math import comb
from sympy import Poly, QQ, cyclotomic_poly, invert, symbols

PERIODS = (4, 6, 10, 12, 14, 18, 20, 22)
x = symbols("x")

def signatures(M, r, phi):
    result = []
    for j in range(1, M):
        z = Poly(x**j, x, domain=QQ)%phi
        inv = invert(1-z, phi)
        u = Poly(x**((-2*r*j)%M), x, domain=QQ)*inv%phi
        v = u*u%phi
        w = (u*z*inv-M*M*u**3/4)%phi
        coords = [v0.nth(i)*4*M**3 for v0 in (u,v,w)
                  for i in range(phi.degree())]
        assert all(coef.q == 1 for coef in coords)
        result.append(tuple(map(int,coords)))
    return result

def audit(M):
    phi = Poly(cyclotomic_poly(M,x),x,domain=QQ)
    count = 0
    failed = []
    for r in range(M//2):
        vectors = signatures(M,r,phi)
        # Differences of subset sums have coordinates strictly smaller
        # than the radix. Reduction modulo the radix, repeated, proves
        # that equality of the encodings implies coordinatewise equality.
        radix = 1 + 2*sum(max(map(abs,row)) for row in vectors)
        encoded = [sum(c*radix**j for j,c in enumerate(row)) for row in vectors]
        for h in range(1,M//2):
            values = {sum(subset) for subset in combinations(encoded,h)}
            if len(values) != comb(M-1,h):
                failed.append((r,h))
            count += comb(M-1,h)
    print(M, count, failed,flush=True)
    assert not failed
    return count

def audit_prime(M, p):
    from sympy import isprime, primitive_root
    assert isprime(p) and p%8 == 5 and (p-1)%M == 0 and p>(M-1)**2
    xi = pow(int(primitive_root(p)),(p-1)//M,p)
    for r in range(M//2):
        data = []
        for j in range(1,M):
            z = pow(xi,j,p)
            v = pow(1-z,-1,p)
            u = pow(z,-2*r,p)*v%p
            data.append((u, u*u%p,(u*z*v-M*M*pow(4,-1,p)*u**3)%p))
        radix=M*p
        packed=[u+v*radix+w*radix**2 for u,v,w in data]
        def reduce_sum(n):
            prefix, u=divmod(n,radix)
            w,v=divmod(prefix,radix)
            return u%p + p*(v%p + p*(w%p))
        for h in range(1,M//2):
            keys = {reduce_sum(sum(subset)) for subset in combinations(packed,h)}
            assert len(keys)==comb(M-1,h),(M,p,r,h)
    print("prime PASS",M,p,flush=True)

if __name__ == "__main__":
    if not __debug__: raise RuntimeError("Assertions required")
    print("PASS",sum(audit(M) for M in PERIODS),"subset sums")
    for M,p in ((10,1000381),(12,1000117),(14,1000133),(18,1000117),
                (20,1000381),(22,1000253)):
        audit_prime(M,p)
