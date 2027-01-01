#!/usr/bin/env python3
"""
Zero-float64 certificate: classification of the full-fibre endpoint
K - 2d = 0 (equivalently Q_6 = 0 under 1 <= r_A <= 7) for even m = 2N.

Theorem content:
  If A subset Z/(2N)Z satisfies 1 <= r_A <= 7 and Q_6(A) = 0
  (i.e. r_A(n) is even for all n, equivalently K - 2d = 0), then
  A = pi^{-1}(B) for a unique B subset Z/NZ, |B| = b, K = 2b,
  r_A(n) = 2 r_B(n mod N), and
       1 <= r_B(u) <= 3  for all u in Z/NZ.
  The even-m exact deficit identity at the involution N gives
       (K - 1)^2 <= 12K - 23  <=>  (K - 2)(K - 12) <= 0,
  hence K <= 12 and b <= 6.  Since B is a basis, N <= b^2.

Exhaustive enumeration (fixing 0 in B by translation) for 1<=b<=6 and
1<=N<=b^2 yields precisely the moduli
       m = 2N in {2, 4, 6, 8, 10, 14}.
Representatives (B, b, N): (0,1,1), (0,1,2), (0,1,3),
(0,1,2,3,3), (0,1,2,4,3), (0,1,2,3,4,4), (0,1,2,4,4,7).

All arithmetic is exact integer; AST audit forbids float/float64/numpy/scipy.
"""

import ast
from itertools import combinations

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_ast():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float", node.lineno
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in FORBIDDEN, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = ([a.name for a in node.names] if isinstance(node, ast.Import)
                     else [node.module or ""])
            for nm in names:
                assert not (set(nm.split(".")) & FORBIDDEN), nm
    print("[AST] PASS")


def check_inequality_symbolic():
    # (K-1)^2 <= 12K - 23  <=>  K^2 - 14K + 24 <= 0  <=> (K-2)(K-12) <= 0
    for K in range(1, 20):
        lhs = (K - 1) * (K - 1)
        rhs = 12 * K - 23
        prod = (K - 2) * (K - 12)
        assert (lhs <= rhs) == (prod <= 0)
    assert all((K - 2) * (K - 12) <= 0 for K in range(2, 13))
    assert all((K - 2) * (K - 12) > 0 for K in range(13, 40))
    print("[INEQ] PASS: (K-1)^2 <= 12K-23 iff 2 <= K <= 12")


def reps_full_preimage(N, B):
    m = 2 * N
    A = []
    for b in B:
        A.append(b % m)
        A.append((b + N) % m)
    rA = [0] * m
    rB = [0] * N
    for x in A:
        for y in A:
            rA[(x + y) % m] += 1
    for x in B:
        for y in B:
            rB[(x + y) % N] += 1
    return rA, rB


def enumerate_b():
    valid_moduli = set()
    witnesses = {}
    for b in range(1, 7):
        for N in range(1, b * b + 1):
            for rest in combinations(range(1, N), b - 1):
                B = (0,) + rest
                rA, rB = reps_full_preimage(N, B)
                assert rA == [2 * rB[n % N] for n in range(2 * N)]
                if min(rB) >= 1 and max(rB) <= 3:
                    m = 2 * N
                    valid_moduli.add(m)
                    if m not in witnesses:
                        witnesses[m] = (N, b, B, (min(rB), max(rB)))
    assert valid_moduli == {2, 4, 6, 8, 10, 14}, valid_moduli
    # verify the listed representatives
    expect = {
        2: (1, 1, (0,)),
        4: (2, 2, (0, 1)),
        6: (3, 2, (0, 1)),
        8: (4, 3, (0, 1, 2)),
        10: (5, 3, (0, 1, 2)),
        14: (7, 4, (0, 1, 2, 4)),
    }
    for m, (N, b, B) in expect.items():
        rA, rB = reps_full_preimage(N, B)
        assert min(rB) >= 1 and max(rB) <= 3
        assert min(rA) >= 1 and max(rA) <= 7
    print("[ENUM] PASS: full-fibre valid moduli exactly {2,4,6,8,10,14} for b<=6, N<=b^2")


def main():
    assert_ast()
    check_inequality_symbolic()
    enumerate_b()
    print("ALL CHECKS PASS (zero float64 literals/imports).")


if __name__ == "__main__":
    main()
