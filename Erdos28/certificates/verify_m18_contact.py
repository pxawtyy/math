#!/usr/bin/env python3
"""Exact checks for arbitrary-order contact (h >= 0, even and odd) in weight-one
masks and end-to-end CRT forcing verification. Zero float64."""
from itertools import combinations
from sympy import Poly, invert, isprime, symbols

if not __debug__:
    raise RuntimeError("Assertions required")

for b in range(4):
    assert (-b) % 4 != (1 - b) % 4
for h in range(1, 100):
    t = 4 * h
    for b in range(4):
        grade = ((t - 1) * b + t * (t - 1) // 2) % 4
        assert grade == (2 * h - b) % 4
        assert grade != (1 - b) % 4

for M in range(4, 16, 2):
    weights = [2 ** j for j in range(M - 1)]
    for size in range(1, M // 2):
        sums = [sum(a) for a in combinations(weights, size)]
        assert len(set(sums)) == len(sums) and max(sums) < 2 ** (M - 1)

x, T = symbols("x T")
instances = [
    (157, 6, 0),
    (157, 6, 1),
    (541, 10, 2),
    (2293, 12, 3),
]
total_checked = 0

for p, M, h in instances:
    assert isprime(p) and p % 8 == 5 and M % 2 == 0 and M % 8 != 0
    assert p > (M - 1) ** 2 and p >= 2 ** (M - 1) and (p - 1) % M == 0
    weights = [2 ** j for j in range(M - 1)]
    for size in range(1, M // 2):
        sums_mod = [sum(a) % p for a in combinations(weights, size)]
        assert len(set(sums_mod)) == len(sums_mod)
    z = next(
        g for g in range(2, p)
        if pow(g, M, p) == 1 and all(pow(g, k, p) != 1 for k in range(1, M))
    )
    points = [pow(z, j, p) for j in range(1, M)]
    inv_points = [pow(pt, -1, p) for pt in points]
    moduli = [Poly(x - pt, x, modulus=p) ** (h + 1) for pt in points]
    product = Poly(1, x, modulus=p)
    for mod in moduli:
        product *= mod
    T_mod = Poly(T, T, modulus=p) ** (h + 1)
    c = 1
    for r in range(M):
        forcing = Poly(0, x, modulus=p)
        targets = []
        for j, (pt, inv_pt, mod) in enumerate(zip(points, inv_points, moduli), 1):
            t_in_x = Poly(inv_pt * x - 1, x, modulus=p)
            target = (
                pow(z, 2 * r * j, p) * weights[j - 1] * (t_in_x ** h)
                - c * invert(Poly(1 - x, x, modulus=p), mod)
            ) % mod
            other = product.exquo(mod)
            forcing += target * other * invert(other, mod)
            targets.append(target)
        forcing %= product
        assert forcing.degree() < (h + 1) * (M - 1)
        assert all(forcing % mod == tgt for mod, tgt in zip(moduli, targets))
        for j, pt in enumerate(points, 1):
            x_of_T = Poly(pt * T + pt, T, modulus=p)
            val_P = Poly(0, T, modulus=p)
            for coeff in forcing.all_coeffs():
                val_P = (val_P * x_of_T + Poly(int(coeff), T, modulus=p)) % T_mod
            val_R = (
                c * invert(Poly(1 - pt - pt * T, T, modulus=p), T_mod) + val_P
            ) % T_mod
            val_U = (pow(z, (-2 * r * j) % M, p) * val_R) % T_mod
            expected_U = Poly(weights[j - 1] * T ** h, T, modulus=p) % T_mod
            assert val_U == expected_U, (p, M, h, r, j, val_U, expected_U)
        total_checked += 1

print(f"PASS: all h >= 0 grades, subset sums, and {total_checked} end-to-end CRT instances")
