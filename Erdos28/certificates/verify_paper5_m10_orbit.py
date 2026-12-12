#!/usr/bin/env python3
"""
verify_paper5_m10_orbit.py - Theorem M10 (Paper #5), binary M = 22, 26.
Exact integer arithmetic. Run beside verify_paper5_m14_descent.py.
[O1] Recompute all cyclotomic norms and bound the number of distinct zeros.
[O2] Exhaust all Frobenius-stable zero sets within those bounds.
[O3] Check the pair indexing in the two-step support propagation.
These checks do not formalize the field-theoretic argument.
"""
import sys
from itertools import product

sys.dont_write_bytecode = True
from verify_paper5_m14_descent import norm, prime_factors, require


def bounds(m):
    out = {}
    for mask in range(1, (1 << m) - 1):
        n = norm(mask, m)
        for p in prime_factors(n):
            if p in (2, m):
                continue
            exponent, t = 0, n
            while t % p == 0:
                exponent += 1
                t //= p
            out[p] = max(exponent, out.get(p, 0))
    return out


def check_sets(m, p, limit):
    units = set(range(1, m))
    unseen, orbits = units.copy(), []
    while unseen:
        a = min(unseen)
        orbit = {a * pow(p, k, m) % m for k in range(m-1)}
        require(orbit <= unseen, (m, p, a))
        unseen -= orbit
        orbits.append(orbit)
    count = 0
    for bits in product((0, 1), repeat=len(orbits)):
        z = set().union(*(o for o, take in zip(orbits, bits) if take))
        if not z or len(z) > limit:
            continue
        s = units - z
        require(z <= {(2*i+j) % m for i in s for j in s}, (m, p, z))
        count += 1
    return count


def check_indices(m):
    for i, j in product(range(m), repeat=2):
        target = (2*i + j) % m
        for u in (i, i+m):
            for v in (j, j+m):
                pair = {(2*u + v + b*m) % (2*m) for b in (0, 1)}
                require(pair == {target, target+m}, (u, v))


if __name__ == "__main__":
    for m in (11, 13):
        limits = bounds(m)
        print("[O1] PASS", m, sorted(limits.items()))
        counts = {p: check_sets(m, p, e) for p, e in limits.items()}
        require(sum(counts.values()) == {11: 32, 13: 109}[m], counts)
        print("[O2] PASS", m, sorted(counts.items()))
        check_indices(m)
        print("[O3] PASS", m)
