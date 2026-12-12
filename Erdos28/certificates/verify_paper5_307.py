#!/usr/bin/env python3
"""Paper 5: check the exact boundaries and one surviving support at (307,17).
The example is a support passing necessary tests, not a binary word.
"""
from collections import Counter
from math import isqrt


def check(x):
    if not x:
        raise ArithmeticError("307 check failed")


m, p, n = 307, 17, 153
check(all(m % j for j in range(2, isqrt(m)+1)))
check(pow(p, 3, m) == 1 and p % m != 1)
N = p**234
check(pow(p, 234, m) == 1)
check(76**153 < N and 77**153 // N == 5)
check(2*18 < 76 and 77+3*77 < 18**2)
weights = [w for w in range(1, n+1)
           if (w*(m-w))**n >= (m-1)**n * N]
check(weights == list(range(138, 154)))
print("PASS: exact norm bounds and weights", weights)
reps = [2,4,6,7,8,10,11,12,14,15,18,20,21,22,23,24,25,26,28,29,30,31,39,40]
T = {i*pow(p,r,m) % m for i in reps for r in range(3)}
check(len(T) == 72 and not {0,1} & T)
check(T == {p*i % m for i in T})
check(not T & {(1-2*i) % m for i in T})
sums = Counter((i+j) % m for i in T for j in T if i <= j)
check(all(sums[k] != 1 for k in set(range(1,m))-T))
print("PASS: size 72 passes the M11 necessary tests")
