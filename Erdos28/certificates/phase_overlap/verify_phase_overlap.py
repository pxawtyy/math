"""Exact finite checks for Erdos28-Phase-Overlap.tex. Python 3.10+.
Run: python -B verify_phase_overlap.py
Standard library only. Analytic limit arguments are outside these checks.
"""
import ast
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import factorial
from pathlib import Path


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    banned = {"float", "float64", "numpy", "scipy"}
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


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def minus(x, y):
    return x[0]-y[0], x[1]-y[1]


def times(x, y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def adj(x):
    return x[0], -x[1]


def scale(x, c):
    return x[0]*c, x[1]*c


def sq(x):
    return x[0]**2+x[1]**2


def convolve(x, y, difference=False):
    result = {}
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            k = i-j if difference else i+j
            value = times(a, adj(b) if difference else b)
            result[k] = plus(result.get(k, (0, 0)), value)
    return result


def mixed_radii():
    # r_s=2^-s. Clear both radial denominators at the outset.
    # The common factor 2 sqrt(s t)/N cancels. Convolution on the
    # left and the weighted difference sum on the right are independent.
    count = 0
    for coeff in product(((0, 0), (1, 0), (-1, 1), (0, -1), (2, 1)), repeat=5):
        n = len(coeff)-1
        for s, t in ((1, 3), (2, 8), (1, 9), (2, 2)):
            mid = (s+t)//2
            x, y, z = ([scale(a, 1 << (h*(n-j))) for j, a in enumerate(coeff)]
                       for h in (s, t, mid))
            left = sum(sq(w) for w in convolve(x, y).values())
            corr = convolve(z, z, difference=True)
            shift = (t-s)*n
            right = sum(sq(w) << (shift+(t-s)*k) for k, w in corr.items())
            reverse = sum(sq(w) << (shift-(t-s)*k) for k, w in corr.items())
            assert (left << shift) == right == reverse
            count += 1
    print(f"[G] {count} exact mixed-radius identities over Gaussian integers")


def domination():
    # All vectors have squared norm 25. Both real and imaginary phases occur.
    samples = [((5, 0), (0, 0)), ((0, 0), (5, 0)), ((3, 0), (0, 4)),
               ((0, -4), (3, 0)), ((-3, 0), (-4, 0)), ((1, 2), (4, -2))]
    for a, b in samples:
        assert sq(a)+sq(b) == 25
    count = 0
    for values in product(samples, repeat=5):
        weights = (16, 8, 4, 2, 1)
        x = [scale(a, u) for (a, b), u in zip(values, weights)]
        y = [scale(b, u) for (a, b), u in zip(values, weights)]
        f = convolve(x, x, True)
        g = convolve(y, y, True)
        for d in range(-4, 5):
            majorant = 25*sum(u*v for i, u in enumerate(weights)
                              for j, v in enumerate(weights) if i-j == d)
            assert sq(minus(f[d], g[d])) <= majorant**2
        count += 1
    print(f"[D] {count} weighted coefficient comparisons at nine differences")


def color():
    count = 0
    for word in product((-1, 0, 1), repeat=8):
        a = [i for i, u in enumerate(word) if u]
        x = [i for i in a if word[i] == 1]
        y = [i for i in a if word[i] == -1]
        signed = Counter()
        for i in a:
            for j in a:
                signed[i+j] += word[j]
        expected = Counter(i+j for i in x for j in x)
        expected.subtract(i+j for i in y for j in y)
        assert expected == signed
        count += 1
    print(f"[P] {count} sets with two-colorings and mixed pair cancellation")


def margins():
    assert 6+Q(6, 8) < 9
    assert 2*Q(1, 16) == Q(1, 8)
    for r in (2, 4, 6, 8):
        assert r*r <= 10*r-16
    # Bound e by summing its series through degree three. For k>=4
    # the ratio to the next term is at most 1/5.
    low = sum(Q(1, factorial(i)) for i in range(4))
    high = low+Q(1, factorial(4))*Q(5, 4)
    assert low == Q(8, 3) and high < Q(11, 4)
    assert high**2 < 8
    assert 2*26**2 >= 2*(2**2)*2*9**2
    exponent = 4095*8
    assert exponent % 2 == 0
    assert 26*low**-8+9*Q(1, 2**(50000-3*(exponent//2))) < Q(1, 10)
    assert 9*Q(1, 2**50000) < Q(1, 100)**2
    assert 2*Q(401, 100) < Q(81, 10)
    pair_sum = 2*Q(16, 65)+Q(128, 4097)
    upper = 3*Q(81, 10)+2*Q(81, 10)*pair_sum+Q(6, 10)
    lower = 9*Q(399, 100)
    assert lower-upper > Q(3, 2)
    print("[C] general and explicit Gram contradictions; explicit slack", lower-upper)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    audit()
    mixed_radii()
    domination()
    color()
    margins()
    print("PASS")
