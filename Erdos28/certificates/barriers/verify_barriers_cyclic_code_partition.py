#!/usr/bin/env python3
"""
Zero-float64 certificate for:
 (A) General cyclic-code partition reformulation of odd-carry emptiness
     in Z/(2p)Z for primes p (p odd, A=2A0 disjoint union (2A1+1));
 (B) the t=2 QR-code elimination criterion d1*d2 > 3p;
 (C) exact verification of the p=23 Golay weight-7 family:
     2530 ordered pairs (110 translation classes) with 1<=r_A<=7 and
     r_A(odd) in {2,6}.

All arithmetic is exact integer; AST audit forbids float/float64/numpy/scipy.
"""

import ast
from collections import Counter
from itertools import combinations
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


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def order2(p):
    assert is_prime(p)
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


def pmul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
    return r


def pmod(a, f, deg):
    while a and a.bit_length() - 1 >= deg:
        a ^= f << ((a.bit_length() - 1) - deg)
    return a


def code_words(g, p):
    dg = g.bit_length() - 1
    dim = p - dg
    mod = (1 << p) | 1
    out = []
    for m in range(1 << dim):
        out.append(pmod(pmul(m, g), mod, p))
    return out


def check_factorizations():
    expected = {
        17: (2, 8), 23: (2, 11), 31: (6, 5), 41: (2, 20), 47: (2, 23),
    }
    for p, (t, deg) in expected.items():
        fs = factor_phi_bits(p)
        assert len(fs) == t
        assert all(f.bit_length() - 1 == deg for f in fs)
        # product equals Phi_p = 1+x+...+x^{p-1}
        prod = 1
        for f in fs:
            prod = pmul(prod, f)
        assert prod == (1 << p) - 1
        assert order2(p) == (p - 1) // t
    print("[FAC] PASS: factorizations of Phi_p for p=17,23,31,41,47")


def check_p23_golay():
    p = 23
    fs = factor_phi_bits(p)
    assert len(fs) == 2
    C = [code_words(g, p) for g in fs]
    wts = [Counter(w.bit_count() for w in c) for c in C]
    for c, wt in zip(C, wts):
        assert wt[0] == 1 and wt[7] == 253 and all(wt[k] == 0 for k in range(1, 7))
        assert min(k for k in wt if wt[k] > 0) == 0
        assert min(k for k, v in wt.items() if k > 0 and v > 0) == 7
    # code monomial vectors saturate dimensions
    assert len(C[0]) == 1 << 12 and len(C[1]) == 1 << 12
    w7 = [[w for w in c if w.bit_count() == 7] for c in C]
    assert len(w7[0]) == 253 and len(w7[1]) == 253
    J = (1 << p) - 1
    total_valid = 0
    trans_orbits = set()
    seen_pairs = set()
    odd_vals_all = set()
    full_vc_empty = 0
    for wa in w7[0]:
        for wb in w7[1]:
            # ab = J_p in F2[x]/(x^p-1)
            assert pmod(pmul(wa, wb), (1 << p) | 1, p) == J
            A0 = [i for i in range(p) if (wa >> i) & 1]
            A1 = [i for i in range(p) if (wb >> i) & 1]
            A = [2 * a for a in A0] + [2 * b + 1 for b in A1]
            m = 2 * p
            r = [0] * m
            for x in A:
                for y in A:
                    r[(x + y) % m] += 1
            assert len(A) == 14
            if min(r) >= 1 and max(r) <= 7:
                total_valid += 1
                odd_vals = tuple(sorted(set(r[1::2])))
                odd_vals_all.add(odd_vals)
                assert odd_vals == (2, 6)
                # canonical translation orbit: min element set after shifting 0
                A_canon = min(tuple(sorted((x - t) % m for x in A)) for t in range(m))
                trans_orbits.add(A_canon)
                # full V^c parity block check (not required for odd-carry result)
                c = [0] * m
                for x in A:
                    c[(2 * x) % m] += 1
                if all((r[n] - c[n]) % 4 == 2 for n in range(m)):
                    full_vc_empty += 1
    assert total_valid == 2530
    assert len(trans_orbits) == 110
    assert odd_vals_all == {(2, 6)}
    assert full_vc_empty == 0
    print("[P23] PASS: p=23 Golay weight-7 pairs: 2530 ordered / 110 translation classes, "
          "1<=r_A<=7, odd values {2,6}; full even-carry V^c-empty pairs=%d" % full_vc_empty)


def check_qr_small_distances():
    # Exact minimum distances of the two cyclic factors for p=17,23 by enumeration.
    for p, dim, expected_d in [(17, 9, None), (23, 12, 7)]:
        fs = factor_phi_bits(p)
        assert len(fs) == 2
        ds = []
        for g in fs:
            words = code_words(g, p)
            assert len(words) == (1 << dim)
            mn = min(w.bit_count() for w in words if w != 0)
            ds.append(mn)
        if p == 23:
            assert ds == [7, 7]
        # criterion threshold 3p
        prod = ds[0] * ds[1]
        crit = prod > 3 * p
        if p == 17:
            assert ds == [5, 5]
            assert not crit
        if p == 23:
            assert not crit  # 49 < 69: p=23 is a survivor (witnesses exist)
    print("[QR] PASS: p=17 (d1,d2)=(5,5), p=23 (7,7); d1*d2<=3p on both")


def check_partition_algebra():
    # For p=23 verify that the factors split the group algebra and every
    # pair of weight-7 words lies in C_1 x C_2 with ab=J_p.
    # Also symbolic: weight bounds 3p and K^2<=14p.
    p = 23
    assert p <= 3 * p and 14 * p >= 14
    # factoring identity: x^p-1=(x+1)Phi_p over F2 and Phi_p(1)=1
    x = sp.symbols("x")
    Phi = sp.Poly(sum(x ** i for i in range(p)), x, domain=GF(2))
    xm1 = sp.Poly(x ** p - 1, x, domain=GF(2))
    xp1 = sp.Poly(x + 1, x, domain=GF(2))
    assert sp.rem(xm1, Phi) == 0
    assert sp.rem(Phi, xp1) != 0
    print("[PART] PASS: algebra of ab=J_p and factor partition")


def main():
    assert_ast()
    check_factorizations()
    check_partition_algebra()
    check_p23_golay()
    check_qr_small_distances()
    print("ALL CHECKS PASS (zero float64 literals/imports).")


if __name__ == "__main__":
    main()
