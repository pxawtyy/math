#!/usr/bin/env python3
"""
Exact integer checks of the Boolean defect decomposition and parity identities
on small even-modulus witnesses, zero float64.
"""

import ast
from collections import Counter

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float"
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN
        if isinstance(node, ast.Attribute):
            assert node.attr not in FORBIDDEN
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = ([a.name for a in node.names] if isinstance(node, ast.Import)
                     else [node.module or ""])
            for nm in names:
                assert not (set(nm.split(".")) & FORBIDDEN)
    print("[AST] PASS")


WITNESSES = [
    (64, [0, 9, 11, 17, 25, 26, 27, 29, 30, 36, 40, 42, 47, 48, 49]),
    (98, [0, 1, 21, 25, 28, 30, 43, 46, 51, 60, 66, 70, 79, 80, 82, 85, 91, 92, 93]),
    (100, [0, 4, 5, 9, 12, 28, 31, 33, 39, 42, 46, 48, 58, 59, 60, 67, 83, 90, 99]),
]


def main():
    audit()
    for m, A in WITNESSES:
        N = m // 2
        A0 = [a // 2 for a in A if a % 2 == 0]
        A1 = [(a - 1) // 2 for a in A if a % 2 == 1]
        k0, k1 = len(A0), len(A1)
        K = k0 + k1

        # Cross sum r(j)
        r = [0] * N
        for a in A0:
            for b in A1:
                r[(a + b) % N] += 1
        # Differences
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

        # Sum convolutions U
        r0 = [0] * N
        r1 = [0] * N
        for a in A0:
            for b in A0:
                r0[(a + b) % N] += 1
        for a in A1:
            for b in A1:
                r1[(a + b) % N] += 1
        U = [r0[j] + r1[(j - 1) % N] for j in range(N)]

        D_S = sum((S[s] - 3) * (S[s] - 4) for s in range(1, N))
        D_T = sum((T[s] - 3) * (T[s] - 4) for s in range(N))
        D_U = sum((U[j] - 2) * (U[j] - 6) for j in range(N))
        D_r = sum((r[j] - 1) * (r[j] - 3) for j in range(N))

        # exact identity and D_r=-N2
        assert D_S + D_T + 12 == 7 * K + D_U + 4 * D_r
        assert D_r == -r.count(2) <= 0
        # evenness and congruence D' == 2d mod 4 where d = number of c=2 roots
        Dp = D_S + D_T
        assert Dp % 2 == 0
        # c(j)=# roots a in A with 2a=2j
        c_counts = [0] * N
        for a in A:
            c_counts[a % N] += 1
        d = sum(1 for x in c_counts if x == 2)
        assert Dp % 4 == (2 * d) % 4
        # U parity count = K-2d
        n_odd = sum(1 for x in U if x % 2 == 1)
        assert n_odd == K - 2 * d
        print(f"  PASS m={m}: K={K}, D'={Dp}, d={d}, D_U={D_U}, D_r={D_r}")
    print("ALL EXACT BOOLEAN DEFECT/PARITY CHECKS PASS (zero float64)")


if __name__ == "__main__":
    main()
