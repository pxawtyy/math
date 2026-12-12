#!/usr/bin/env python3
"""Exact finite checks for the M1-M2 rotation correction, Paper 5.
The valuation argument is proved in the text. No numerical independence test.
"""


def check(ok):
    if not ok:
        raise ArithmeticError("rotation check failed")


def main():
    p, m, z, nmax = 29, 7, 16, 192
    check(pow(z, m, p) == 1 and z != 1 and pow(-z, m, p) == p-1)
    mask = [pow(-z, i, p) for i in range(2*m)]
    check(len(set(mask)) == 2*m)
    a = [1]
    for n in range(1, nmax+1):
        cross = sum(a[i]*a[n-i] for i in range(1, n))
        extra = a[n//2]*mask[n//2 % (2*m)] if n % 2 == 0 else 0
        a.append((2-cross-extra)*pow(2, -1, p) % p)
    v = [[a[n]*pow(-pow(z, j, p), n, p) % p for n in range(nmax+1)]
         for j in range(m)]
    for j in range(m):
        for n in range(nmax+1):
            lhs = sum(v[j][i]*v[j][n-i] for i in range(n+1))
            lhs += v[(2*j+1) % m][n//2] if n % 2 == 0 else 0
            check((lhs-2*pow(-pow(z, j, p), n, p)) % p == 0)
    print("[R1] PASS: 7 twist equations through degree 192")
    orbit = { (pow(2, r, m)-1) % m for r in range(3) }
    check(orbit == {0, 1, 3} and pow(2, 3, m) == 1)
    check(1 in orbit and 2 not in orbit and 7-len(orbit) == 4)
    print("[R2] PASS: orbit {0,1,3}, not additive")
    for level in range(32):
        # In mu_(2^(level+1)*m), z has exponent 2^(level+1).
        step = 1 << (level+1)
        modulus = step*m
        for target in range(m):
            j = (pow(2, level, m)*(target+1)-1) % m
            alpha = m-2*j
            for r in range(level+7):
                for i in range(m):
                    index = (pow(2, r, m)*(i+1)-1) % m
                    hit = (alpha*(1 << r) + step*index + modulus//2) % modulus == 0
                    check(hit == (r == level and i == target))
    print("[R3] PASS: isolated poles for 32 levels and all seven targets")


if __name__ == "__main__":
    main()
