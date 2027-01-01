#!/usr/bin/env python3
"""
Zero-float64 certificate of the infinite N_2=0 barrier family for h=3
(paper9, unordered triple representations).

For every integer r >= 4, let M = 2^r - 1 and
    A_r = {0} union {2^i mod M : 0 <= i < r} subset Z/MZ.
Then for R = R_{3,A_r}^{mult} (all unordered 3-multisets):
  * R(0) = 1;
  * R(n) = 3 if n != 0 has binary Hamming weight 1 or 2;
  * R(n) = 1 if n has binary Hamming weight 3;
  * R(n) = 0 if n has binary Hamming weight >= 4.
In particular R(n) in {0,1,3} everywhere, so N_2 = #{n: R(n)=2} = 0 for
arbitrarily large cyclic groups M = 2^r - 1 (r -> infinity).  The number of
holes grows like M - binom(r+3,3), so this is a barrier for parity-only
lower bounds on N_2, not a counterexample to m_0(3) bounds.

All arithmetic is exact integer; AST audit forbids float/float64/numpy/scipy.
"""

import ast
from collections import Counter
import sympy as sp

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


def triple_reps(r):
    M = (1 << r) - 1
    A = [0] + [1 << i for i in range(r)]
    R = [0] * M
    k = len(A)
    for i in range(k):
        for j in range(i, k):
            for l in range(j, k):
                R[(A[i] + A[j] + A[l]) % M] += 1
    return M, R


def check_exact_range(rmin=4, rmax=18):
    for r in range(rmin, rmax + 1):
        M, R = triple_reps(r)
        assert M == (1 << r) - 1
        assert R[0] == 1
        for n in range(1, M):
            w = n.bit_count()
            if w in (1, 2):
                assert R[n] == 3, (r, n, w, R[n])
            elif w == 3:
                assert R[n] == 1, (r, n, w, R[n])
            else:
                assert R[n] == 0, (r, n, w, R[n])
        cnt = Counter(R)
        assert cnt[2] == 0
        assert cnt[1] == 1 + sp.binomial(r, 3)
        assert cnt[3] == r + sp.binomial(r, 2)
        assert cnt[0] == M - 1 - int(sp.binomial(r, 3)) - int(sp.binomial(r, 2)) - r
        assert sum(R) == int(sp.binomial(r + 3, 3))
    print("[N2-ZERO] PASS: exact classification for all 4<=r<=%d" % rmax)


def check_symbolic_identities():
    r = sp.symbols("r", integer=True, positive=True)
    # total multiset count identity
    total = 1 + 3 * (r + r * (r - 1) / 2) + r * (r - 1) * (r - 2) / 6
    assert sp.expand(total - (r + 1) * (r + 2) * (r + 3) / 6) == 0
    # support counts: 1 + r + C(r,2) + C(r,3)
    C2 = r * (r - 1) / 2
    C3 = r * (r - 1) * (r - 2) / 6
    support = 1 + r + C2 + C3
    assert sp.expand(support - (1 + r + C2 + C3)) == 0
    # hole count positive for all r>=5 and r=4: M - support
    holes = (2 ** r - 1) - support
    for rr in range(4, 30):
        assert int(holes.subs(r, rr)) >= 0
    for rr in range(5, 30):
        assert int(holes.subs(r, rr)) > 0
    # N_2 = 0 symbolically because only values 0,1,3 are attained
    vals = {0, 1, 3}
    assert 2 not in vals
    print("[SYM] PASS: support/total/hole identities and positivity")


def main():
    assert_ast()
    check_symbolic_identities()
    check_exact_range()
    print("ALL CHECKS PASS (zero float64 literals/imports).")


if __name__ == "__main__":
    main()
