"""Exact checks for Erdos28-Two-Frequencies.tex. Standard Python 3.10+.
Run: python -B verify_two_frequencies.py
The complex kernel and localization are imported mathematically from
Linear Spread. The checks below are specific to its new extension.
"""
import ast
from fractions import Fraction as Q
from itertools import product
from math import gcd
from pathlib import Path


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    banned = {"float", "float64", "scipy", "numpy"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in banned
        if isinstance(node, ast.ImportFrom):
            assert node.module not in banned
        if isinstance(node, (ast.Name, ast.Attribute, ast.alias)):
            name = getattr(node, "id", getattr(node, "attr", getattr(node, "name", "")))
            assert not set(name.split(".")) & banned
    print("[AST] integer and rational arithmetic only")


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def add(z, w):
    return (z[0]+w[0], z[1]+w[1])


def norm(z):
    return z[0]**2+z[1]**2


def mixed():
    count = 0
    n = 7
    for real, imag, denominator in ((-1, 0, 1), (0, 1, 1), (3, 4, 5),
                                    (-5, 12, 13), (8, -15, 17)):
        assert real**2+imag**2 == denominator**2
        power = [(1, 0)]
        for _ in range(n):
            power.append(mul(power[-1], (real, imag)))
        # Unit phases with the single denominator denominator**n.
        phase = [mul(power[j], (denominator**(n-j), 0)) for j in range(n)]
        for mask, (a, b) in product(range(1 << n), ((1, 2), (3, 4), (6, 7))):
            elements = [j for j in range(n) if mask >> j & 1]
            u, v = {}, {}
            for j, k in product(elements, repeat=2):
                # Integer numerators for exp(-t)=a/b.
                weight = a**(j+k)*b**(2*n-j-k)
                d = j-k
                u[d] = u.get(d, 0)+weight*denominator**n
                v[d] = add(v.get(d, (0, 0)), mul(phase[j], (weight, 0)))
            deficit = {d: u[d]**2-norm(v[d]) for d in u}
            assert all(x >= 0 for x in deficit.values())
            diag = sum(a**(2*j)*b**(2*n-2*j)*denominator**n for j in elements)
            corr = (0, 0)
            for j in elements:
                corr = add(corr, mul(phase[j], (a**(2*j)*b**(2*n-2*j), 0)))
            gap = diag**2-norm(corr)
            assert deficit.get(0, 0) == gap
            for h in (1, 3, 5, 8):
                # Fejer multiplier, clearing h squared.
                assert sum(max(0, h-abs(d))**2*val
                           for d, val in deficit.items()) >= h*h*gap
                count += 1
    print("[M]", count, "mixed-product inequalities with unit phases")


def reflected_lines():
    count = 0
    for s, g, y, k in product((Q(1, 3), Q(1), Q(5, 2)),
                               (Q(1, 10), Q(1), Q(7)), range(-2, 3), range(40)):
        # Reflection across a vertical line keeps the imaginary coordinate.
        def reflect(a, z):
            return 2*a-z[0], z[1]
        z = (s+2*k*g, y)
        assert reflect(s+g, reflect(s, z)) == (s+2*(k+1)*g, y)
        # Map Re(z)>s/2 to the disk, sending s+iy to zero.
        radius = 2*k*g*Q(1, s+2*k*g)
        assert 0 <= radius < 1
        assert (1-radius)*(k+1) >= s*Q(1, s+2*g)
        count += 1
    print("[B]", count, "reflection and disk-radius comparisons")


def shifts():
    count = 0
    for n in range(2, 106):
        for h in range(1, n):
            grid = [min(k*h % n, (-k*h) % n) for k in range(n)]
            for a, b in ((1, 3), (3, 4), (1, 2), (1, 8), (7, 13)):
                small = sum(8*b*k < a*n for k in grid)
                assert 4*b*small <= a*n + 4*b*gcd(h, n)
                count += 1
    for delta, K in product((Q(1, 4), Q(1, 8), Q(2, 3)), (1, 9, 100)):
        c = delta**5 * Q(1, 1024*K*K)
        assert c <= delta*Q(1, 4)
        assert 32*K*K*c+16*16*K*K*c*c < delta**5*Q(1, 8)
    print("[S]", count, "grid bounds and ordinary-prefix constants")


def margin():
    star = Q(17401, 16000)
    gap = (63-(9-star)**2)*Q(1, 4)
    assert gap == Q(100693199, 1024000000) > 0
    for w in (2, 4, 6, 8):
        d = (8*w-1-(w+1-star)**2)*Q(1, 8*w)
        assert 0 < d < Q(3, 4)
        for mu, lam in product((Q(1), Q(17, 5), Q(4), Q(8)),
                               (Q(0), Q(1, 2), Q(3, 2))):
            lower = mu**2+lam**2+(mu-lam)+star*mu
            upper = (w+2)*mu-2*w
            assert (lower-upper == (mu-(w+1-star)*Q(1, 2))**2
                    + (lam-Q(1, 2))**2 + 2*w*d)
    print("[C] fourth-moment gap", gap, "and four hole thresholds")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    audit()
    mixed()
    reflected_lines()
    shifts()
    margin()
    print("PASS")
