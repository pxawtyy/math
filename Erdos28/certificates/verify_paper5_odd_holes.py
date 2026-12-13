"""Exact sign-moment and determinant-degree checks for odd hole blocks."""
from itertools import product
from math import comb, gcd
from sympy import isprime, nextprime

def sign(j,n,h):
    return ((2*j//n) ^ (2*(h*j%n)//n))

def square_sum(x):
    return x*(x+1)*(2*x+1)//6

def moment_numerator(n,h):
    return sum((-1)**i * (-r*(r-h)*(r-2*h))
               for i in range(1,h) for r in (i*n%(2*h),))

def check_moments():
    count=0
    for h in range(3,32,2):
        for n in range(3,242,2):
            if gcd(n,h)>1: continue
            N=moment_numerator(n,h)
            assert (4*N+n**3)%h==0 and 0<abs(N)<h**4
            # Works even when the denominator is not invertible,
            # by clearing it before reduction.
            s=sum(j*j for j in range(1,n) if sign(j,n,h))
            assert (12*h**3*s-N)%n==0
            count+=1
    print("PASS:",count,"odd-block moment identities")

def degree_bound(m,h):
    return sum(comb(m-1,b)*(d-b-1)
               for d in ((h+1)//2,h//2)
               for b in range(max(0,d-1)))

def check_degree():
    for m,h in ((7,3),(9,4),(11,5),(13,6)):
        count=0
        for signs in product((-1,1),repeat=m-1):
            count+=sum(max(0,d-1-sum(s!=parity for s in signs))
                       for d,parity in (((h+1)//2,1),(h//2,-1)))
        assert count==degree_bound(m,h)
    print("PASS: compressed determinant degree bounds")

if __name__=="__main__":
    if not __debug__:raise RuntimeError("Assertions required")
    check_moments()
    check_degree()
    for h in (3,5,7,9,11):
        m=int(nextprime(h**4))
        while m%(2*h) not in (1,2*h-1):m=int(nextprime(m))
        assert isprime(m) and gcd(12*h,m)==1
        assert sum(j*j for j in range(1,m) if sign(j,m,h))%m
        print("Pure-pole parameters:",m,h,"degree bound",degree_bound(m,h))

def check_prime_power_signatures():
    from math import gcd
    examples=((5,2,3),(7,2,5),(5,3,7),(7,3,9),(11,2,15),
              (17,1,3),(31,1,5),(41,1,7))
    for ell,e,h in examples:
        assert gcd(12*h,ell)==1
        m=ell**e
        for j in range(1,e+1):
            n=ell**j
            assert moment_numerator(n,h)%ell
            total=sum(k*k for k in range(1,n) if gcd(k,n)==1)
            S=sum(k*k for k in range(1,n) if gcd(k,n)==1 and sign(k,n,h))
            assert total%n==0 and S%ell
        units=[k for k in range(1,m) if gcd(k,m)==1]
        sigs={}
        for k in range(1,m):
            sig=tuple(sign(a*k%m,m,h) for a in units)
            sigs.setdefault(sig,[]).append(k)
        assert all(set(v)=={v[0],m-v[0]} for v in sigs.values())
        if ell%4==3:
            assert all(tuple(1-v for v in sig) not in sigs for sig in sigs)
        print("PASS: period",2*m,"holes",h,"pure pole congruence",m%(2*h))

if __name__=="__main__":
    check_prime_power_signatures()
