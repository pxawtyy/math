#!/usr/bin/env python3
"""
Zero-float64 certificate of the Singer three-copy boundary-peak barrier
for long interior intervals in N.

For every prime power q (certified here for q = 2,3,5,7,11), let
M = q^2+q+1 and let D subset Z/MZ be a Singer (M,q+1,1) difference set,
translated so that 0 not in B and B cap (-B) = empty.  Put
    A = B union (M-B) union (2M-B) subset [0,2M].
Then:
  * the three pieces are disjoint and |A| = 3(q+1);
  * at the boundary points M and 2M:
        r_A(M) = r_A(2M) = 2(q+1);
  * for every n in [M+1, 2M-1] (ordinary integer convolution, NO wraparound):
        2 <= r_A(n) = 2 + r_B(n) + r_B(2M-n) + 2r_B(3M-n) <= 8,
    where r_B(k) counts ordered pairs (b,b') in B^2 with b+b'=k as integers;
  * the three r_B terms are at most 2 because B mod M is sidon (all nonzero
    differences unique).

Thus arbitrarily long interior intervals of N admit 2 <= r_A <= 8; the
obstruction to a Cap-9 interval basis is concentrated in the boundary peaks
at M and 2M (of size ~ 2 sqrt(M)).

All arithmetic exact int; AST audit forbids float/float64/numpy/scipy.
"""

import ast
from collections import Counter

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


def find_irreducible_cubic(q):
    # t^3 + u t^2 + v t + w with no root in F_q
    for u in range(q):
        for v in range(q):
            for w in range(q):
                if w == 0:
                    continue  # t divides -> reducible
                ok = True
                for x in range(q):
                    if (x * x * x + u * x * x + v * x + w) % q == 0:
                        ok = False
                        break
                if ok:
                    return u, v, w  # t^3 = -u t^2 - v t - w
    raise AssertionError("no cubic")


def field_ops(q):
    u, v, w = find_irreducible_cubic(q)
    a2 = (-u) % q
    a1 = (-v) % q
    a0 = (-w) % q

    def add(x, y):
        return ((x[0] + y[0]) % q, (x[1] + y[1]) % q, (x[2] + y[2]) % q)

    def mul(x, y):
        c0 = x[0] * y[0]
        c1 = x[0] * y[1] + x[1] * y[0]
        c2 = x[0] * y[2] + x[1] * y[1] + x[2] * y[0]
        c3 = x[1] * y[2] + x[2] * y[1]
        c4 = x[2] * y[2]
        # reduce c4 t^4 + c3 t^3: t^3 = a2 t^2 + a1 t + a0
        # multiply by t: t^4 = a2 t^3 + a1 t^2 + a0 t
        # = a2(a2 t^2+a1 t+a0)+a1 t^2+a0 t
        r4 = (a2 * a2 + a1) % q
        r3 = (a2 * a1 + a0) % q
        r2 = (a2 * a0) % q
        # now add c3*(a2 t^2+a1 t+a0) + c4*(r4 t^2+r3 t+r2)
        o2 = (c2 + c3 * a2 + c4 * r4) % q
        o1 = (c1 + c3 * a1 + c4 * r3) % q
        o0 = (c0 + c3 * a0 + c4 * r2) % q
        return (o0, o1, o2)

    def powe(x, e):
        r = (1, 0, 0)
        while e:
            if e & 1:
                r = mul(r, x)
            x = mul(x, x)
            e >>= 1
        return r

    return add, mul, powe


def factor_primes(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def singer_set(q):
    assert q in (2, 3, 5, 7, 11)
    order = q ** 3 - 1
    M = q * q + q + 1
    add, mul, powe = field_ops(q)
    fac = factor_primes(order)
    alpha = None
    for a in range(q):
        for b in range(q):
            for c in range(q):
                z = (a, b, c)
                if z == (0, 0, 0):
                    continue
                if powe(z, order) != (1, 0, 0):
                    continue
                if all(powe(z, order // pp) != (1, 0, 0) for pp in fac):
                    alpha = z
                    break
            if alpha:
                break
        if alpha:
            break
    assert alpha is not None
    powers = [(1, 0, 0)]
    for _ in range(order - 1):
        powers.append(mul(powers[-1], alpha))
    # trace x + x^q + x^{q^2} = 0
    D = []
    for i in range(M):
        x = powers[i]
        tr = add(add(x, powe(x, q)), powe(x, q * q))
        if tr == (0, 0, 0):
            D.append(i)
    assert len(D) == q + 1
    # difference set (M,q+1,1)
    dif = Counter()
    for a in D:
        for b in D:
            if a != b:
                dif[(a - b) % M] += 1
    assert len(dif) == M - 1 and all(v == 1 for v in dif.values())
    return M, D


def translate_good(M, D):
    for t in range(M):
        B = sorted({(d + t) % M for d in D})
        assert len(B) == len(D)
        if 0 in B:
            continue
        if set(B) & set((M - b) % M for b in B):
            continue
        return B
    raise AssertionError("no admissible translate")


def check_q(q):
    M, D = singer_set(q)
    B = translate_good(M, D)
    # ordinary integer pair representations of B inside [1,M-1]
    rB = [0] * (2 * M)
    for a in B:
        for b in B:
            rB[a + b] += 1
    A = sorted(set(B) | set(M - b for b in B) | set(2 * M - b for b in B))
    assert len(A) == 3 * (q + 1)
    assert A[0] >= 1 and A[-1] <= 2 * M - 1
    rA = [0] * (4 * M + 2)
    for a in A:
        for b in A:
            rA[a + b] += 1
    assert rA[M] == 2 * (q + 1)
    assert rA[2 * M] == 2 * (q + 1)
    for n in range(M + 1, 2 * M):
        val = 2 + rB[n] + rB[2 * M - n] + 2 * rB[3 * M - n]
        assert rA[n] == val, (q, n, rA[n], val)
        assert 2 <= rA[n] <= 8, (q, n, rA[n])
    assert all(rB[k] <= 2 for k in range(2 * M))
    print("  q=%d M=%d |B|=%d |A|=%d peaks=%d interior=[%d,%d]"
          % (q, M, len(B), len(A), rA[M],
             min(rA[M + 1:2 * M]), max(rA[M + 1:2 * M])))


def main():
    assert_ast()
    for q in (2, 3, 5, 7, 11):
        check_q(q)
    print("[SINGER3] PASS: exact construction, boundary peaks 2(q+1), and 2<=r_A<=8 on [M+1,2M-1].")
    print("ALL CHECKS PASS (zero float64 literals/imports).")


if __name__ == "__main__":
    main()
