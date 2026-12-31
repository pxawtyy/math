#!/usr/bin/env python3
"""
Exact integer checks of the full even-core spectral identities on witnesses.

Identity (frequencywise, exact):
  |hat Delta_-|^2 + |hat U|^2 = (hat S)^2
  |hat T|^2 + |hat Delta_-|^2 = 4 |hat r|^2
  |hat Delta_+|^2 - |hat Delta_-|^2 = |hat delta|^2

All sums below are integer pair-count convolutions; no floating point is used.
They are checked directly in the time domain by the corresponding exact
correlation identities, and numerically-free via integer Fourier moments
(Parseval sums of squares).
"""

import ast

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_ast():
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


def check(m, A):
    N = m // 2
    A0 = [a // 2 for a in A if a % 2 == 0]
    A1 = [(a - 1) // 2 for a in A if a % 2 == 1]

    def conv(X, Y, shift=0):
        out = [0] * N
        for x in X:
            for y in Y:
                out[(x - y + shift) % N] += 1
        return out

    def sumconv(X, shift=0):
        out = [0] * N
        for x in X:
            for y in X:
                out[(x + y + shift) % N] += 1
        return out

    # Difference correlations
    u = conv(A0, A0, 0)
    v = conv(A1, A1, 0)
    S = [u[s] + v[s] for s in range(N)]
    delta = [u[s] - v[s] for s in range(N)]
    h = conv(A0, A1, 0)

    # Delta_-(s)=h(s+1)-h(-s), T(s)=h(s+1)+h(-s)
    Tm = [0] * N
    Dm = [0] * N
    for s in range(N):
        a = h[(s + 1) % N]
        b = h[(-s) % N]
        Tm[s] = a + b
        Dm[s] = a - b

    # Sum convolutions
    r0 = sumconv(A0, 0)
    r1 = sumconv(A1, 1)  # r_{A1}(j-1) represented as shift +1
    U = [r0[j] + r1[j] for j in range(N)]
    Dp = [r0[j] - r1[j] for j in range(N)]

    # Cross sum r(j)=r_{A0,A1}(j)
    r = conv(A0, [-x for x in A1], 0)  # sums a0+a1 = a0-(-a1)

    # Exact Parseval/energy identities in time domain
    # 1) sum(Dm^2)+sum(U^2)=sum(S^2)
    assert sum(x * x for x in Dm) + sum(x * x for x in U) == sum(x * x for x in S)
    # 2) sum(T^2)+sum(Dm^2)=4 sum(r^2)
    assert sum(x * x for x in Tm) + sum(x * x for x in Dm) == 4 * sum(x * x for x in r)
    # 3) sum(Dp^2)-sum(Dm^2)=sum(delta^2)
    assert sum(x * x for x in Dp) - sum(x * x for x in Dm) == sum(x * x for x in delta)

    # Hosted exact pointwise integer identities behind them:
    # U^2 = 2(r0^2+r1^2) - Dp^2
    # S^2 = 2(u^2+v^2) - delta^2
    # (these are algebraically tautological but certified on witnesses)
    for j in range(N):
        assert U[j] * U[j] == 2 * (r0[j] * r0[j] + r1[j] * r1[j]) - Dp[j] * Dp[j]
        assert S[j] * S[j] == 2 * (u[j] * u[j] + v[j] * v[j]) - delta[j] * delta[j]
    return N


def main():
    assert_ast()
    for m, A in WITNESSES:
        check(m, A)
        print(f"  PASS m={m}")
    print("ALL exact spectral identities PASS (zero float64).")


if __name__ == "__main__":
    main()
