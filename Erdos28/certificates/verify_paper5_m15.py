#!/usr/bin/env python3
"""Paper 5. Exact finite checks for odd Fourier support and specialization.
Run with python verify_paper5_m15.py. No floating-point arithmetic.
These checks cover the local inequalities and finite examples only.
"""
from fractions import Fraction as Q
from math import gcd

def odd(n):
    while n % 2 == 0:
        n //= 2
    return n

def check_orders():
    count = 0
    for M in range(2, 34, 2):
        for u in range(3, 42, 2):
            for n in range(1, 10):
                N = M*u*2**n
                for t in range(n+7):
                    d = N//gcd(N, 2**t)
                    assert d % (odd(M)*u) == 0
                    assert all(M*v % d for v in range(1, u))
                    poles = [s for s in range(M) if (s*(N//M)+u*2**t)%N == 0]
                    assert poles == ([] if t<n else [(-2**(t-n))%M])
                    count += 1
    return count

def check_support():
    count = 0
    for p,M,g in [(13,6,4),(17,8,2),(11,10,2),(13,12,2)]:
        assert next(i for i in range(1,M+1) if pow(g,i,p)==1)==M
        for mask in range(1,2**M):
            c = [sum(pow(g,-r*t,p) for r in range(M) if mask>>r&1)
                 *pow(M,-1,p)%p for t in range(M)]
            for j in range(1,M,2):
                assert all(c[(j-2*s)%M] for s in range(M)) == all(c[1::2])
            if M==6 and mask==5:
                assert all(c) and len(set(i%3 for i,a in enumerate(c) if a))==3
            count += 1
    return count

def check_bounds():
    for h in range(1,129):
        B = Q(2**h)
        for _ in range(h+1):
            B = max(1,B)*Q(1,2)
        assert B == Q(1,2)
    a = -Q(1,2)/2
    assert a > -1
    b = min(a/2,a+Q(1,2))
    assert b > -Q(1,2) and b+Q(1,4)==Q(1,8)
    for _ in range(1000):
        b = (b+Q(1,4)) if b<0 else b/2
        assert b>0
    for n in range(1,501):
        d = Q(1,8)
        for _ in range(n-1):
            d /= 2
        assert d == Q(1,2**(n+2))

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check_bounds()
    print("PASS",check_orders(),"layers,",check_support(),"binary masks")
