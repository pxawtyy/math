#!/usr/bin/env python3
"""Paper 5 M12: exhaustive exact arithmetic for binary minimal period 18."""
from itertools import permutations
from collections import Counter


def check(ok):
    if not ok:
        raise ArithmeticError("M12 check failed")


def norm(bits):
    # In the power basis of Z[X]/(X^6+X^3+1), use X^9=1.
    # X^(6+i) = -X^i-X^(3+i) for 0 <= i < 3.
    a = [[bits[(i-j) % 9] - bits[(6+i%3-j) % 9]
          for j in range(6)] for i in range(6)]
    total = 0
    for perm in permutations(range(6)):
        term = 1
        for i, j in enumerate(perm):
            term *= a[i][j]
            for prev in perm[:i]:
                if prev > j:
                    term *= -1
        total += term
    return total


def main():
    counts = Counter()
    for w in range(512):
        bits = [(w >> i) & 1 for i in range(9)]
        d = norm(bits)
        check((d == 0) == all(bits[i] == bits[i % 3] for i in range(9)))
        counts[d] += 1
    check(set(counts) == {0, 1, 3, 9, 19})
    print("[M12-1] PASS", sorted(counts.items()))
    units = {1, 2, 4, 5, 7, 8}
    for missing in units:
        s = units - {missing}
        check({0} | s | {(2*i+j) % 9 for i in s for j in s} == set(range(9)))
        check({(2*i+j) % 9 for i in (0, 3, 6) for j in s} == units)
    print("[M12-2] PASS: six coverage and translation tests")
    for d in (6, 18):
        for h in range(1, d):
            orbit = {i*h % d for i in range(d)}
            if d == 6:
                check(h == 3 or 2 in orbit)
            elif h not in (3, 6, 9, 12, 15):
                check(2 in orbit)
            elif h != 9:
                check(6 in orbit)
    print("[M12-3] PASS: Fourier periods")


if __name__ == '__main__':
    main()
