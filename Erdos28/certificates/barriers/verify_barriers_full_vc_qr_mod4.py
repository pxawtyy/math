#!/usr/bin/env python3
"""
Zero-float64 certificate: elimination of full V^c=empty for primes
p == 7 (mod 8) with ord_p(2)=(p-1)/2 (t=2 quadratic-residue case).

Ingredients:
  (A) Full V^c=empty implies K = k0+k1 is even (from ab=J_p at x=1:
      k0,k1 odd) and K(K-1)/2 = sum_n U(n) is even, because
      U(n)=1+2*1_{W'}(n) is odd for every one of the 2p residues.
      Hence K == 0 (mod 4).
  (B) For p == 7 (mod 8), the extended binary QR code of length p+1 is
      self-dual doubly even; puncturing gives weight mod 4 in {0,3} in
      both cyclic factor ideals C1,C2.
      Since k0,k1 are odd, necessarily k0 == k1 == 3 (mod 4), so
      K == 2 (mod 4), contradiction.
  (C) Direct exhaustive verification of the weight-mod-4 property for the
      two cyclic factor codes at p=7 and p=23 (Golay), plus a certified list
      of primes p<10000 with p==7 mod8 and ord_p(2)=(p-1)/2.

All arithmetic exact int; AST audit forbids float/float64/numpy/scipy.
"""

import ast
from collections import Counter
import sympy as sp
from sympy.polys.domains import GF
from sympy.polys.factortools import dup_factor_list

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


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def factor_phi_bits(p):
    x = sp.symbols("x")
    poly = sp.Poly(sum(x ** i for i in range(p)), x, domain=GF(2))
    cs = [int(c) for c in poly.all_coeffs()]
    _, facts = dup_factor_list(cs, GF(2))
    out = []
    for f in facts:
        bits = 0
        for c in f[0]:
            bits = (bits << 1) | int(c)
        out.append(bits)
    return out


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
    return r


def pmod(a, f):
    df = f.bit_length() - 1
    while a and a.bit_length() - 1 >= df:
        a ^= f << ((a.bit_length() - 1) - df)
    return a


def code_words(g, p):
    dim = p - (g.bit_length() - 1)
    mod = (1 << p) | 1
    return [pmod(pmul(m, g), mod) for m in range(1 << dim)]


def check_K_mod4_logic():
    for K in range(2, 40, 2):
        val = (K * (K - 1) // 2) % 2
        assert (val == 0) == (K % 4 == 0)
    # k0,k1 odd -> K even; K even gives only K mod4 0 or2
    assert (3 + 3) % 4 == 2
    assert (1 + 3) % 4 == 0
    print("[K4] PASS: K(K-1)/2 even iff K==0 mod4; odd weights 3+3 give K==2 mod4")


def check_qr_mod4_small():
    for p, expected_dim in [(7, 4), (23, 12)]:
        fs = factor_phi_bits(p)
        assert len(fs) == 2 and all(f.bit_length() - 1 == (p - 1) // 2 for f in fs)
        for g in fs:
            words = code_words(g, p)
            assert len(words) == (1 << expected_dim)
            mods = set(w.bit_count() % 4 for w in words)
            assert mods.issubset({0, 3}), (p, mods)
            # odd weights are exactly 3 mod4; code has nonzero odd words
            assert any((w.bit_count() % 2 == 1) for w in words)
            assert all(w.bit_count() % 4 == 3 for w in words if w.bit_count() % 2 == 1)
    print("[MOD4] PASS: p=7 and p=23 cyclic factor codes have weights mod 4 in {0,3}")


def order2(p):
    o = p - 1
    n = p - 1
    fac = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fac.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        fac.append(n)
    for q in fac:
        while o % q == 0 and pow(2, o // q, p) == 1:
            o //= q
    return o


def check_prime_list():
    ps = []
    for p in range(7, 10000):
        if is_prime(p) and p % 8 == 7 and order2(p) == (p - 1) // 2:
            ps.append(p)
    assert ps[:8] == [7, 23, 47, 71, 79, 103, 167, 191]
    assert len(ps) > 50
    for p in ps:
        assert p % 8 == 7
        assert pow(2, (p - 1) // 2, p) == 1
        # order exactly half: no proper divisor q of (p-1)/2 reduces order
        m = (p - 1) // 2
        assert order2(p) == m
    print("[PRIMES] PASS: %d primes p<10000, p==7 mod8, ord_p(2)=(p-1)/2 (first: %s)"
          % (len(ps), ps[:8]))


def check_small_m_full_vc():
    # Exhaustive exact classification of full V^c=empty for even m<=20
    # with 1<=r_A<=7.
    from itertools import combinations
    summary = {}
    witnesses = {}
    for m in range(2, 21, 2):
        # admissibility from U(n) in {1,3}: 2m <= K(K-1) <= 6m
        Ks = [K for K in range(1, m + 1) if 2 * m <= K * (K - 1) <= 6 * m]
        cnt = 0
        ex = []
        for K in Ks:
            for comb in combinations(range(1, m), K - 1):
                A = (0,) + comb
                r = [0] * m
                for a in A:
                    for b in A:
                        r[(a + b) % m] += 1
                if min(r) < 1 or max(r) > 7:
                    continue
                c = [0] * m
                for a in A:
                    c[(2 * a) % m] += 1
                if all((r[n] - c[n]) % 4 == 2 for n in range(m)):
                    cnt += 1
                    if len(ex) < 7:
                        ex.append((K, A))
        summary[m] = cnt
        witnesses[m] = ex
    assert summary[2] == 0 and summary[4] == 0
    assert summary[6] == 4  # fixed 0 in A; 4 translates of the 6-element orbit
    assert all(summary[m] == 0 for m in range(8, 21, 2))
    # all m=6 solutions are translations of {0,1,2,4}
    base = {0, 1, 2, 4}
    trans = {frozenset((x + t) % 6 for x in base) for t in range(6)}
    assert len(trans) == 6
    # our enumeration fixed 0 in A; recovered all 6 translates should contain 0
    for K, A in witnesses[6]:
        assert K == 4
        assert frozenset(A) in trans
    print("[SMALL-FULL] PASS: exhaustive m<=20: full V^c=empty with cap7 only at m=6 "
          "(4 normalized subsets with 0 in A = translates of {0,1,2,4}); none at m=2,4 and 8,10,...,20")


def main():
    assert_ast()
    check_K_mod4_logic()
    check_qr_mod4_small()
    check_prime_list()
    check_small_m_full_vc()
    print("ALL CHECKS PASS (zero float64 literals/imports).")


if __name__ == "__main__":
    main()
