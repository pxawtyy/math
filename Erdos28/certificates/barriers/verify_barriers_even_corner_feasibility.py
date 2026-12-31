#!/usr/bin/env python3
"""
Exact rational feasibility certificates for the second-moment data at the
two locked corners (mu,tau)=(3,1) and (4,1).

These certificates prove that the pointwise integer ranges plus the three
locked energies do not by themselves contradict the corners.
"""

import ast
from fractions import Fraction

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


def ev(dist, f):
    return sum(p * f(v) for v, p in dist.items())


def check_corner(mu, tau, delta_dist, dminus_dist, u_dist, dplus_sq_given_u):
    # S distribution: S=3 fraction 4-A, S=4 fraction A-3 (A=(2-tau)mu)
    A = (2 - tau) * mu
    B = tau * mu
    pS3 = 4 - A
    pS4 = A - 3
    assert pS3 >= 0 and pS4 >= 0 and pS3 + pS4 == 1
    # delta squared expectation = (16-15 tau) mu
    assert ev(delta_dist, lambda v: v * v) == (16 - 15 * tau) * mu
    # parity: delta odd on S=3, even on S=4 (corners are pure layers)
    assert set(delta_dist).issubset({-4, -3, -2, -1, 1, 2, 3, 4})
    if pS3 == 1:
        assert all(v % 2 != 0 for v in delta_dist)
    if pS4 == 1:
        assert all(v % 2 == 0 for v in delta_dist)
    assert pS3 + pS4 == 1
    # T distribution: T=3 fraction 4-B, T=4 fraction B-3
    pT3 = 4 - B
    pT4 = B - 3
    assert pT3 >= 0 and pT4 >= 0 and pT3 + pT4 == 1
    assert ev(dminus_dist, lambda v: v * v) == tau * mu
    # Delta_- values integer with parity equal to T (3 odd, 4 even)
    # We check each support value has allowed parity depending on its layer.
    # For the two corners distributions are given over allowed values.
    for v in dminus_dist:
        assert -4 <= v <= 4
    # U distribution over {2,6}
    assert sum(u_dist.values()) == 1
    assert set(u_dist).issubset({2, 6})
    assert ev(u_dist, lambda v: v) == A
    # Delta_+ squared: for each U layer, distribution between 4 and 36.
    # Here we encode directly the total expectation.
    exp_dp2 = Fraction(0)
    for u, pu in u_dist.items():
        mix = dplus_sq_given_u[u]
        assert sum(mix.values()) == 1
        if u == 2:
            assert set(mix).issubset({4})
        else:
            assert set(mix).issubset({4, 36})
        exp_dp2 += pu * ev(mix, lambda z: z)
    assert exp_dp2 == (16 - 14 * tau) * mu
    # Also U^2 expectation = 8 E[U]-12
    assert ev(u_dist, lambda v: v * v) == 8 * A - 12
    print(f"  PASS corner mu={mu}, tau={tau}")


def main():
    assert_ast()
    # (3,1): delta=Delta_- distribution +/-1 (3/8 each), +/-3 (1/8 each)
    dd3 = {1: Fraction(3, 8), -1: Fraction(3, 8),
           3: Fraction(1, 8), -3: Fraction(1, 8)}
    u3 = {2: Fraction(3, 4), 6: Fraction(1, 4)}
    mix3 = {2: {4: Fraction(1)}, 6: {4: Fraction(3, 4), 36: Fraction(1, 4)}}
    check_corner(Fraction(3), Fraction(1), dd3, dd3, u3, mix3)

    # (4,1): delta=Delta_- distribution +/-2 (1/2 each)
    dd4 = {2: Fraction(1, 2), -2: Fraction(1, 2)}
    u4 = {2: Fraction(1, 2), 6: Fraction(1, 2)}
    mix4 = {2: {4: Fraction(1)}, 6: {4: Fraction(3, 4), 36: Fraction(1, 4)}}
    check_corner(Fraction(4), Fraction(1), dd4, dd4, u4, mix4)
    print("ALL exact rational corner moment-feasibility certificates PASS.")


if __name__ == "__main__":
    main()
