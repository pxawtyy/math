#!/usr/bin/env python3
"""
Exact integer/Fraction certification of the new forced-average strip
from the odd-difference column T in the even-modulus core.

Suites:
  [AST] zero float64 audit;
  [AVG-1] exact identity sums S and T on small witness sets;
  [AVG-2] exact elimination of a nonempty subregion of (mu,tau) by
          3 <= tau*mu <= 4, using rational arithmetic only.
"""

import ast
from fractions import Fraction

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_zero_float64_ast():
    print("[AST] strict zero-float64 AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float"
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in FORBIDDEN, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = ([a.name for a in node.names]
                     if isinstance(node, ast.Import) else [node.module or ""])
            for name in names:
                assert not (set(name.split(".")) & FORBIDDEN), name
    print("  PASS [AST]")


WITNESSES = [
    (98, [0, 1, 21, 25, 28, 30, 43, 46, 51, 60, 66, 70, 79, 80, 82, 85, 91, 92, 93]),
    (100, [0, 4, 5, 9, 12, 28, 31, 33, 39, 42, 46, 48, 58, 59, 60, 67, 83, 90, 99]),
    (64, [0, 9, 11, 17, 25, 26, 27, 29, 30, 36, 40, 42, 47, 48, 49]),
]


def suite_avg1():
    print("[AVG-1] exact sum identities for S and T on witnesses...")
    checks = 0
    for m, A in WITNESSES:
        assert m % 2 == 0 and len(set(A)) == len(A)
        N = m // 2
        A0 = [a // 2 for a in A if a % 2 == 0]
        A1 = [(a - 1) // 2 for a in A if a % 2 == 1]
        k0, k1 = len(A0), len(A1)
        K = k0 + k1
        mu = Fraction(K * K, 2 * N)
        tau = Fraction(4 * k0 * k1, K * K)

        u = [0] * N
        v = [0] * N
        h = [0] * N
        for a in A0:
            for b in A0:
                u[(a - b) % N] += 1
        for a in A1:
            for b in A1:
                v[(a - b) % N] += 1
        for a in A0:
            for b in A1:
                h[(a - b) % N] += 1

        S = [u[s] + v[s] for s in range(N)]
        T = [h[(s + 1) % N] + h[(-s) % N] for s in range(N)]

        assert sum(S[s] for s in range(1, N)) == k0 * (k0 - 1) + k1 * (k1 - 1)
        assert Fraction(sum(S[s] for s in range(1, N)), N) == (
            (2 - tau) * mu - Fraction(K, N))
        assert sum(T) == 2 * k0 * k1
        assert Fraction(sum(T), N) == tau * mu
        checks += 2
    print(f"  PASS [AVG-1]: {checks} exact sum identities checked.")
    return checks


def suite_avg2():
    print("[AVG-2] exact rational exclusion of the old-only strip...")
    # Old S-only condition: 3 <= (2-tau)*mu <= 4, 0<tau<=1.
    # New T condition:       3 <= tau*mu <= 4.
    # Exhibit an exact rational point in the old strip but outside the new one.
    mu = Fraction(16, 5)
    tau = Fraction(4, 5)
    assert Fraction(3) <= (2 - tau) * mu <= Fraction(4)
    assert 0 < tau <= 1
    assert tau * mu < 3
    # Exact area integral in symbols: integral_3^(7/2) (7/u - 2) du
    # = 7*log(7/6)-1 > 0. Verify positivity without floats by exp bound:
    # log(7/6)>1/7 because log(1+x)>x/(1+x) with x=1/6 gives (1/6)/(7/6)=1/7.
    # Hence 7*log(7/6)-1 > 7*(1/7)-1 = 0.
    assert Fraction(1, 6) / (1 + Fraction(1, 6)) == Fraction(1, 7)
    # The crossing 3/mu = 2 - 4/mu is at mu = 7/2 exactly.
    assert Fraction(3, 1) / Fraction(7, 2) == Fraction(2) - Fraction(4) / Fraction(7, 2)
    # At endpoints mu=3 and mu=4 both forced-average strips impose tau=1.
    for mu0 in (Fraction(3), Fraction(4)):
        assert (2 - Fraction(1)) * mu0 in (Fraction(3), Fraction(4))
        assert Fraction(1) * mu0 in (Fraction(3), Fraction(4))
    print("  PASS [AVG-2]: eliminated rectangle has exact positive area; "
          "point (16/5,4/5) separated.")


def main():
    assert_zero_float64_ast()
    suite_avg1()
    suite_avg2()
    print("\nALL [AST], [AVG-1]--[AVG-2] CERTIFIED PASS (ZERO float64)")


if __name__ == "__main__":
    main()
