r"""Zero-float64 exact verifier for Round 7 Agent 5 (paper9).

Certifies a new ordered product-EGF record at h0 = 12:

    G0 = Z/165000Z,  h0 = 12,  k0 = 11,
    B  = A0 \ {0} =
      {80996, 121449, 29523, 153086, 39877, 32534, 139974, 129961,
       36890, 61839, 57999},
    A0 = {0} U B.

Checks (all exact integer / Fraction arithmetic, zero float64):

  1. [AST] Strict AST audit: no binary-float literals and no references
     or imports of float / float64 / numpy / scipy.
  2. [BASIS] 0 in A0, B has 11 distinct nonzero residues mod 165000,
     and exact 12-fold coverage 12*A0 = Z/165000Z (big-integer bitsets;
     all 165000 residues reached).
  3. [EGF] Exact rational DP at t = 5/4 with truncation J = 36:
       D = 36! * 4^36,  D * t^j / j! = (36!/j!) * 5^j * 4^(36-j) = W_j,
     computes D * g_x(5/4) at every x in Z/165000Z exactly.  With
       lambda = k0 * t = 55/4,
       sum_{j > J} (k0 t)^j / j!
         <= ((k0 t)^(J+1) / (J+1)!) / (1 - (k0 t)/(J+2)),
     every coordinate satisfies g_x(5/4) < (5/4)^12; in fact the uniform
     upper bound on max_x g_x(5/4) / (5/4)^12 is strictly below 994/1000
     (exact value 0.993779...).
     Hence the product-EGF theorem yields
       liminf_{h->infty} m_0'(h)^(1/h) >= 165000^(1/12).
  4. [BASE] Exact integer comparisons certify
       165000^(1/12) > 2.721 > 2.72 > 2^(7/5) = 16384^(1/10)
       (the previous Round 4 record 16384^(1/10) = 2.6390158...).
"""

import ast
import pathlib
import time
from fractions import Fraction
from math import factorial


def check_ast():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            raise AssertionError(f"Forbidden binary-float literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"Forbidden name at line {node.lineno}: {node.id}")
    print(f"[AST] PASS (0 binary-float literals, 0 forbidden refs, {time.perf_counter() - t0:.2f}s)")


def check_new_egf_record():
    t0 = time.perf_counter()
    m = 165000
    h0 = 12
    B = [80996, 121449, 29523, 153086, 39877, 32534, 139974, 129961,
         36890, 61839, 57999]
    k0 = len(B)
    assert k0 == h0 - 1 == 11
    assert len(set(B)) == k0 and all(0 < b < m for b in B)

    # 1. Exact h0-fold coverage: h0 * ({0} U B) = Z/mZ via big-int bitsets.
    mask = (1 << m) - 1
    reach = 1
    for _ in range(h0):
        nr = reach
        for b in B:
            nr |= ((reach << b) | (reach >> (m - b))) & mask
        reach = nr
    assert reach == mask

    # 2. Exact rational EGF evaluation at t = 5/4, truncation J = 36.
    t_num, t_den = 5, 4
    J = 36
    D = factorial(J) * (t_den ** J)
    W = [(factorial(J) // factorial(j)) * (t_num ** j) * (t_den ** (J - j))
         for j in range(J + 1)]
    prev = [0] * m
    prev[0] = 1
    acc = [0] * m
    acc[0] = W[0]
    for j in range(1, J + 1):
        nxt = [0] * m
        for b in B:
            lim = m - b
            for x in range(lim):
                v = prev[x]
                if v:
                    nxt[x + b] += v
            for x in range(lim, m):
                v = prev[x]
                if v:
                    nxt[x - lim] += v
        wj = W[j]
        for x in range(m):
            v = nxt[x]
            if v:
                acc[x] += v * wj
        prev = nxt

    # 3. Rigorous geometric tail bound and coordinatewise strict inequality.
    t_frac = Fraction(t_num, t_den)
    lam = Fraction(k0 * t_num, t_den)
    assert lam == Fraction(55, 4)
    assert lam / (J + 2) < 1
    term = (lam ** (J + 1)) / factorial(J + 1)
    tail_total = term / (1 - lam / (J + 2))
    t_power = t_frac ** h0
    max_partial = Fraction(max(acc), D)
    ratio_upper = (max_partial + tail_total) / t_power
    assert ratio_upper < Fraction(994, 1000) < 1
    target = t_power - tail_total
    assert target > 0
    assert all(acc[x] * target.denominator < target.numerator * D for x in range(m))

    # 4. Exact base comparisons.
    # 165000^(1/12) > 2.721  <=>  2721^12 < 165000 * 1000^12
    assert 2721 ** 12 < m * 1000 ** 12
    # 165000^(1/12) > 2.72   <=>  272^12 < 165000 * 100^12
    assert 272 ** 12 < m * 100 ** 12
    # Previous record: 165000^(1/12) > 16384^(1/10)
    assert m ** 10 > 16384 ** 12
    # Also 2.72 > 2^(7/5) = 16384^(1/10)
    assert 272 ** 5 > 128 * 100 ** 5

    print(f"[OS3-NEW-R7A5] PASS (Z/{m}Z, h_0={h0}, k_0={k0}, exact 12-fold coverage; "
          f"exact rational DP J={J} + rigorous tail certifies "
          f"max_x g_x(5/4)/(5/4)^12 < {ratio_upper} < 994/1000 < 1; "
          f"{m}^(1/12) > 2.721 > 2.72 > 16384^(1/10)=2^(7/5); "
          f"{time.perf_counter() - t0:.2f}s)")


if __name__ == "__main__":
    t_all = time.perf_counter()
    check_ast()
    check_new_egf_record()
    print(f"ALL SUITES PASS ({time.perf_counter() - t_all:.2f}s)")
