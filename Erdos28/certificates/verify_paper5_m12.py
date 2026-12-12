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


# Exact arithmetic in Z[omega], omega^2 = -1 - omega.
# Elements are pairs (a, b) representing a + b*omega, with int entries.
ZOMEGA_ZERO = (0, 0)
ZOMEGA_ONE = (1, 0)
ZOMEGA_OMEGA = (0, 1)


def zomega_mul(p, q):
    a, b = p
    c, d = q
    # (a+b*omega)(c+d*omega) = (ac-bd) + (ad+bc-bd)*omega.
    return (a * c - b * d, a * d + b * c - b * d)


def zomega_sub(p, q):
    return (p[0] - q[0], p[1] - q[1])


def zomega_neg(p):
    return (-p[0], -p[1])


def zomega_det3(m):
    total = ZOMEGA_ZERO
    for perm in permutations(range(3)):
        inversions = sum(
            1 for i in range(3) for j in range(i + 1, 3) if perm[i] > perm[j]
        )
        term = ZOMEGA_ONE
        for i, j in enumerate(perm):
            term = zomega_mul(term, m[i][j])
        if inversions % 2:
            term = zomega_neg(term)
        total = (total[0] + term[0], total[1] + term[1])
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
    omega2 = zomega_mul(ZOMEGA_OMEGA, ZOMEGA_OMEGA)
    check(omega2 == (-1, -1))
    check(zomega_mul(omega2, ZOMEGA_OMEGA) == ZOMEGA_ONE)
    zero_triples = 0
    for mask in range(8):
        eps = [(mask >> i) & 1 for i in range(3)]
        value = (
            eps[0] * ZOMEGA_ONE[0]
            + eps[1] * ZOMEGA_OMEGA[0]
            + eps[2] * omega2[0],
            eps[0] * ZOMEGA_ONE[1]
            + eps[1] * ZOMEGA_OMEGA[1]
            + eps[2] * omega2[1],
        )
        check((value == ZOMEGA_ZERO) == (eps[0] == eps[1] == eps[2]))
        zero_triples += 1 if value == ZOMEGA_ZERO else 0
    check(zero_triples == 2)
    print("[M12-4] PASS: eps0+eps1*omega+eps2*omega^2=0 iff eps0=eps1=eps2 in Z[omega]")
    diffs = [
        zomega_sub(ZOMEGA_ONE, ZOMEGA_OMEGA),
        zomega_sub(ZOMEGA_ONE, omega2),
        zomega_sub(ZOMEGA_OMEGA, omega2),
    ]
    check(all(diff != ZOMEGA_ZERO for diff in diffs))
    diff_product = zomega_mul(zomega_mul(diffs[0], diffs[1]), diffs[2])
    check(diff_product != ZOMEGA_ZERO)
    powers = [ZOMEGA_ONE, ZOMEGA_OMEGA, omega2]
    vandermonde = [[powers[(i * j) % 3] for j in range(3)] for i in range(3)]
    det = zomega_det3(vandermonde)
    check(det != ZOMEGA_ZERO)
    check(det == zomega_neg(diff_product))
    print("[M12-5] PASS: det(omega^(ij)) != 0 in Z[omega], det =", det)


if __name__ == '__main__':
    main()
