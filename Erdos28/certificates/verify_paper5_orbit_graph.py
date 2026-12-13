#!/usr/bin/env python3
"""Exact Frobenius orbit-graph certification for binary sigma-generation
in small-order prime pairs (Theorem binary_orbit_graph). Pure integer arithmetic."""
import argparse
from math import isqrt
from sympy import primerange


def orbit_graph(m, p):
    """Build the complement adjacency bitmasks of Gamma_{m,p} on surviving H-cosets."""
    H = []
    cur = 1
    while True:
        H.append(cur)
        cur = (cur * p) % m
        if cur == 1:
            break

    rep = {x: min((x * h) % m for h in H) for x in range(1, m)}
    bad = {1}
    for x in range(1, m):
        y = (1 - 2 * x) % m
        if y == 0:
            continue
        if rep[x] == rep[y]:
            bad.add(rep[x])

    verts = sorted(set(rep.values()) - bad)
    idx = {v: i for i, v in enumerate(verts)}
    V = len(verts)
    all_mask = (1 << V) - 1
    neighbors = [all_mask ^ (1 << i) for i in range(V)]
    for x in range(1, m):
        y = (1 - 2 * x) % m
        if y == 0:
            continue
        a, b = rep[x], rep[y]
        if a in idx and b in idx:
            ia, ib = idx[a], idx[b]
            neighbors[ia] &= ~(1 << ib)
            neighbors[ib] &= ~(1 << ia)
    return len(H), neighbors


def can_reach(neighbors, target, budget=200000):
    """Search for a target-clique in the complement using greedy coloring bounds."""
    nodes = 0

    def rec(P, k):
        nonlocal nodes
        nodes += 1
        if nodes > budget:
            raise TimeoutError
        if k == 0:
            return True
        if P.bit_count() < k:
            return False
        order = []
        rest = P
        color = 0
        while rest:
            color += 1
            available = rest
            while available:
                bit = available & -available
                v = bit.bit_length() - 1
                order.append((v, bit, color))
                rest ^= bit
                available &= ~(bit | neighbors[v])
        for v, bit, color in reversed(order):
            if color < k:
                return False
            if rec(P & neighbors[v], k - 1):
                return True
            P ^= bit
        return False

    try:
        return rec((1 << len(neighbors)) - 1, target), nodes
    except TimeoutError:
        return None, nodes


def threshold(m, p, d):
    n = (m - 1) // 2
    rhs = (m + 1) ** n
    for r in range(1, (m - 1) // d + 1):
        if (4 ** n) * (p ** (m - 1 - d * r)) <= rhs:
            return r
    raise AssertionError("Expected admissible size")


def census(limit=2000):
    for m in primerange(293, limit + 1):
        for p in primerange(3, (m + 1) // 4 + 1):
            d = next((i for i in range(1, 7) if pow(p, i, m) == 1), 0)
            if d < 3:
                continue
            k = threshold(m, p, d)
            if k > (m - d) // (2 * d):
                continue
            _, neighbors = orbit_graph(m, p)
            feasible, nodes = can_reach(neighbors, k)
            print(m, p, d, k, feasible, nodes, flush=True)


CERTIFIED = (
    (331, 31), (367, 83), (409, 53), (449, 67), (491, 101), (523, 61),
    (547, 41), (571, 109), (653, 149), (691, 89), (691, 149), (701, 89),
    (751, 73), (761, 67), (811, 131), (877, 151), (991, 197), (1051, 181),
    (1087, 257), (1231, 127), (1301, 163), (1321, 257), (1361, 211),
    (1597, 223), (1609, 251), (1621, 307), (1811, 433), (1993, 313),
)


def old_criteria_fail(m, p, d, k):
    e = (m - 1) // d
    if not (4 * p <= m + 1 and 2 * d < m - 1 and k <= (m - d) // (2 * d)):
        return False
    lhs = k * (m + 1) - 2 * e
    rhs = (e - k) * (e - 2)
    return lhs <= 0 or lhs * lhs <= m * rhs * rhs


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def audit():
    for m, p in CERTIFIED:
        assert prime(m) and prime(p)
        d, neighbors = orbit_graph(m, p)
        assert 3 <= d <= 6
        k = threshold(m, p, d)
        assert old_criteria_fail(m, p, d, k)
        feasible, nodes = can_reach(neighbors, k)
        assert feasible is False, (m, p, k, feasible, nodes)
        print(m, p, d, k, nodes, flush=True)
    print("PASS:", len(CERTIFIED), "prime pairs")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=int)
    args = parser.parse_args()
    if args.census:
        census(args.census)
    else:
        audit()
