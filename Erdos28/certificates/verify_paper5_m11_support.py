#!/usr/bin/env python3
"""Exact support sieve for binary masks of period 2m, m an odd prime <= 293.
Checks only the finite part of the argument. No floating-point arithmetic.
"""
from math import isqrt
from collections import Counter


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def check(m, p, stats):
    n = (m-1)//2
    units = set(range(1, m))
    H = {pow(p, i, m) for i in range(m-1)}
    # A missing nonzero output has been scaled to 1.
    # Nonzero spectral support must be a union of p-orbits.
    left = units.copy()
    candidates = []
    while left:
        i = min(left)
        orbit = {i*h % m for h in H}
        left -= orbit
        if 1 not in orbit and all((1-2*j) % m not in orbit for j in orbit):
            candidates.append(orbit)

    def enough(size):
        return p**(m-1-size)*4**n <= (m+1)**n

    def visit(S, pool):
        stats['nodes'] += 1
        bound = min(n, len(S) + len(pool)*len(H))
        if not enough(bound):
            stats['norm'] += 1
            return
        if not pool:
            if not S:
                return
            stats['tested'] += 1
            sums = Counter((i+j) % m for i in S for j in S if i <= j)
            if any(sums[k] == 1 for k in units-S):
                stats['unique'] += 1
                return
            if (m, p) == (223, 7) and len(S) == len(H) == 37:
                stats['recurrence'] += 1
                return  # checked separately by verify_paper5_m11_223.c
            raise ArithmeticError((m, p, sorted(S)))
        a, tail = pool[-1], pool[:-1]
        visit(S, tail)
        allowed = [b for b in tail if all((1-2*i) % m not in b for i in a)
                   and all((1-2*j) % m not in a for j in b)]
        visit(S | a, allowed)
    visit(set(), candidates)


if __name__ == '__main__':
    stats = Counter()
    for m in range(3, 294, 2):
        if not prime(m):
            continue
        stats['m'] += 1
        for p in range(3, (m+1)//4+1, 2):
            if prime(p):
                stats['pairs'] += 1
                check(m, p, stats)
    if stats['recurrence'] != 1:
        raise ArithmeticError(stats)
    print('PASS (sieve only)', dict(stats))
    print('Also run verify_paper5_m11_223.c for the remaining orbit.')
