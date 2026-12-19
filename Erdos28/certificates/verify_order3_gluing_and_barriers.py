#!/usr/bin/env python3
"""
Exact zero-float64 verification of:
  [O1] Prime-dilation gluing exact averages (Proposition prop:prime_gluing)
  [O2] Degree-2 collapse and asymmetric cubic identity (Proposition prop:cubic_collapse)
"""
from fractions import Fraction
import os

os.environ.setdefault("SYMPY_GROUND_TYPES", "python")
import sympy as sp


def exact_delta1(S):
    d = {}
    for x in S:
        for y in S:
            k = x - y
            d[k] = d.get(k, 0) + 1
    return d


def exact_delta2(S):
    s2 = {}
    for x in S:
        for y in S:
            s2[x + y] = s2.get(x + y, 0) + 1
    d2 = {}
    for n1, c1 in s2.items():
        for n2, c2 in s2.items():
            k = n1 - n2
            d2[k] = d2.get(k, 0) + c1 * c2
    return d2


def check_O1_prime_gluing():
    q, M = 19, 2
    B = [0, 1, 3, 7, 12]
    assert len({(a + b + c) % q for a in B for b in B for c in B}) == q
    X = [0, 1, 3, 7, 14, 23, 35, 48, 61, 77, 89, 94]
    d1X, d2X = exact_delta1(X), exact_delta2(X)
    E2X = d2X[0]

    def make_V(a):
        V0 = sorted((a * b) % q for b in B)
        return sorted(q + v + j * q for v in V0 for j in range(M + 1))

    V1 = make_V(1)
    s3V1 = {x + y + z for x in V1 for y in V1 for z in V1}
    assert set(range(5 * q, (3 * M + 4) * q)).issubset(s3V1)

    d1_nonmult = {}
    d2_nonmult = {}
    sum_C11 = 0
    sum_C22 = 0
    max_E2V = 0
    for a in range(1, q):
        Va = make_V(a)
        d1V, d2V = exact_delta1(Va), exact_delta2(Va)
        max_E2V = max(max_E2V, d2V[0])
        sum_C11 += sum(d2X[d] * d1V.get(d, 0) for d in d2X)
        sum_C22 += sum(d1X[d] * d2V.get(d, 0) for d in d1X)
        for d, c in d1V.items():
            if d % q != 0:
                d1_nonmult[d] = d1_nonmult.get(d, 0) + c
        for d, c in d2V.items():
            if d % q != 0:
                d2_nonmult[d] = d2_nonmult.get(d, 0) + c

    max_avg_d1 = Fraction(max(d1_nonmult.values()), q - 1)
    max_avg_d2 = Fraction(max(d2_nonmult.values()), q - 1)
    bnd_d1 = Fraction((M + 1) * len(B) ** 2, q - 1)
    bnd_d2 = Fraction(((M + 1) ** 3) * len(B) ** 4, q - 1)
    assert max_avg_d1 <= bnd_d1
    assert max_avg_d2 <= bnd_d2

    mult_q_d1X = sum(1 for d in d1X if d % q == 0)
    mult_q_d2X = sum(1 for d in d2X if d % q == 0)
    V_size = (M + 1) * len(B)
    avg_C11 = Fraction(sum_C11, q - 1)
    avg_C22 = Fraction(sum_C22, q - 1)
    bnd_C11 = mult_q_d2X * V_size * E2X + bnd_d1 * (len(X) ** 4)
    bnd_C22 = mult_q_d1X * max_E2V * len(X) + bnd_d2 * (len(X) ** 2)
    assert avg_C11 <= bnd_C11 and avg_C22 <= bnd_C22
    print(
        f"[O1] PASS: max_d1={max_avg_d1}<={bnd_d1}, max_d2={max_avg_d2}<={bnd_d2}, "
        f"avg_C11={avg_C11}<={bnd_C11}, avg_C22={avg_C22}<={bnd_C22}"
    )


def check_O2_symbolic_cubic():
    v, x, y, z, k1, k2, l, s, q, R = sp.symbols("v x y z k1 k2 l s q R")
    s_v = x - v
    p2_v = (y + k1 * v**2) / k1
    eq = sp.expand(2 * k1 * (l * s_v * (3 * p2_v - s_v**2) / 2 - (z - l * v**3)))
    poly_v = sp.Poly(eq, v)
    assert poly_v.degree() == 1
    v_sol = sp.cancel(-poly_v.nth(0) / poly_v.nth(1))
    Y, Z = sp.symbols("Y Z")
    disc = sp.cancel((2 * p2_v - s_v**2).subs(v, v_sol).subs({y: k1 * Y, z: l * Z}))
    expected_disc = (
        -2
        * (x**6 - 3 * x**4 * Y + 9 * x**2 * Y**2 - 9 * Y**3 - 8 * x**3 * Z + 12 * x * Y * Z - 2 * Z**2)
        / (9 * (x**2 - Y) ** 2)
    )
    assert sp.simplify(disc - expected_disc) == 0

    u_e = (k2 * s + R) / (k1 + k2)
    w_e = (k1 * s - R) / (k1 + k2)
    Delta = (k1 + k2) * q - k1 * k2 * s**2
    assert sp.simplify(sp.expand(k1 * u_e**2 + k2 * w_e**2 - q).subs(R**2, Delta)) == 0
    cube = sp.expand(k1**2 * u_e**3 + k2**2 * w_e**3)
    pR = sp.Poly(cube, R)
    assert sp.simplify(pR.nth(1)) == 0
    rhs = (
        (k1 - k2) / (k1 + k2) ** 2 * R**3
        + k1 * k2 * s * (3 * (k1 + k2) * q - 2 * k1 * k2 * s**2) / (k1 + k2) ** 2
    )
    assert sp.simplify((cube - rhs).subs(R**2, Delta)) == 0

    t = sp.symbols("t")
    P_t = sp.Poly(sp.expand(expected_disc.as_numer_denom()[0].subs(Y, y - t)), t)
    assert P_t.degree() == 3 and P_t.LC() == -18
    print("[O2] PASS: exact symbolic collapse, vanishing R^1 identity, and -18 t^3 leading term verified.")


if __name__ == "__main__":
    check_O1_prime_gluing()
    check_O2_symbolic_cubic()
    print("ALL [O1]-[O2] CERTIFIED PASS (zero float64).")
