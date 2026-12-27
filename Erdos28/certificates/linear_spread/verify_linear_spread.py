"""Exact certificate for Erdos28-Linear-Spread.tex. Python 3.10+ and SymPy.
Run with python -B verify_linear_spread.py. No files outside this script
are required. This tests the algebra, not the analytic limit arguments.
"""
import ast
from math import comb, factorial, gcd
from pathlib import Path
import sympy as sp
from sympy import Rational as Q


# Paper 6, first Laplace certificate, copied as integer numerator tables
# from Erdos28/certificates/paper6/verify_laplace_sos.py.
M_HALF_DEN = 6_000_000
M_HALF_INT = [
    [14559192, -1019187,  4528170,  2101248,   331920, -4416699,   455181, -3110670,  -361917,  3087006],
    [-1019187,  7512864,  -426636,  -308322, -1796946,   -10818, -2549912,   -15996,  2691045,  -143778],
    [ 4528170,  -426636,  5747988,  2815704,   411072, -5104728,   -67098, -1886232,   -56832,  2092321],
    [ 2101248,  -308322,  2815704,  1400886,   210636, -2494524,   -34857,  -866604,   -68853,  1009782],
    [  331920, -1796946,   411072,   210636,   468546,  -269526,   631776,  -117006,  -631566,   126702],
    [-4416699,   -10818, -5104728, -2494524,  -269526,  4588452,   177162,  1761276,   -90336, -1920762],
    [  455181, -2549912,   -67098,   -34857,   631776,   177162,   953600,   -50268,  -905823,     8100],
    [-3110670,   -15996, -1886232,  -866604,  -117006,  1761276,   -50268,   972354,   -45396,  -906471],
    [ -361917,  2691045,   -56832,   -68853,  -631566,   -90336,  -905823,   -45396,   971058,   -24756],
    [ 3087006,  -143778,  2092321,  1009782,   126702, -1920762,     8100,  -906471,   -24756,   953600],
]
N_HALF_DEN = 1_000_000
N_HALF_INT = [
    [ 511144,   65860, -257276,  -96595, -111371,  220426],
    [  65860,   15699,  -35615,  -29341,    3520,   25981],
    [-257276,  -35615,  133179,   55870,   49956, -111480],
    [ -96595,  -29341,   55870,   61887,  -24538,  -35854],
    [-111371,    3520,   49956,  -24538,   73093,  -55281],
    [ 220426,   25981, -111480,  -35854,  -55281,   97102],
]

alpha = [Q(3, 25), -Q(383, 500), Q(447, 1000), -Q(261, 200)]
star = Q(17401, 16000)


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        assert not isinstance(node, ast.Div)
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in forbidden
        if isinstance(node, (ast.alias, ast.Name, ast.Attribute)):
            name = getattr(node, "id", getattr(node, "name", getattr(node, "attr", "")))
            assert not set(name.split(".")) & forbidden
        if isinstance(node, ast.ImportFrom):
            assert node.module not in forbidden
    print("[AST] exact arithmetic")


def numerator(s, w):
    return (4*s**6 + 16*alpha[0]*(1-w)*s**4
            + 64*alpha[1]*(1-w**2)*s**2
            + 256*alpha[2]*(1-w**3)
            + 256*alpha[3]*w*(1-w))


def gram_test():
    u, v = sp.symbols("u v")
    s = u+v
    result = sp.Integer(0)
    for shift, degree, matrix, den in ((0, 3, M_HALF_INT, M_HALF_DEN),
                                       (1, 2, N_HALF_INT, N_HALF_DEN)):
        basis = [(p, q) for p in range(degree+1) for q in range(p+1)]
        m = sp.Matrix(matrix)
        assert m == m.T and den > 0 and m.rows == len(basis)
        for n in range(1, m.rows+1):
            assert m[:n, :n].det(method="bareiss") > 0
        for i, (p, q) in enumerate(basis):
            for j, (r, l) in enumerate(basis):
                k = p+r+shift
                result += Q(m[i, j], den)*factorial(k)*u**q*v**l*s**(6-k)
    target = numerator(s, Q(1, 4)*(u-v)**2)
    assert sp.Poly(sp.expand(result-target), u, v, domain=sp.QQ).is_zero
    print("[G] 16 positive leading minors and kernel identity over QQ")


def exchange_test():
    x, y = sp.symbols("x y", positive=True)
    # x=d/n and y=d'/n. The normalized correction is n*(K-K0)/(2d).
    s, w = 2*x**-1, y**2*x**-2
    corr = sp.cancel(Q(1, 2)*x**-1*s**-7*(numerator(s, w)-4*s**6))
    target = sum(alpha[j-1]*(x**(2*j)-y**(2*j)) for j in (1, 2, 3))
    target += alpha[3]*x**2*y**2*(x**2-y**2)
    assert sp.expand(corr-target) == 0
    assert sp.expand(corr+corr.xreplace({x:y, y:x})) == 0
    assert sp.expand(corr.subs(y, 0)-sum(alpha[j-1]*x**(2*j)
                                         for j in (1, 2, 3))) == 0
    print("[X] exact swap, sign and diagonal correction")


def mellin_test():
    z = sp.Symbol("z")  # z is omega squared
    factors = [sp.Integer(1)]
    for h in range(1, 4):
        factors.append(factors[-1]*((2*h-1)**2+4*z)*Q(1, 2*h*(2*h-1)))
    multiplier = 1
    for j in range(1, 4):
        multiplier -= alpha[j-1]*sum((-1)**k*comb(j, k)*factors[k]
                                      for k in range(j+1))
    target = star-Q(9143, 20000)*z-Q(107, 3000)*z**2+Q(149, 3750)*z**3
    assert sp.expand(multiplier-target) == 0
    residual = sp.Poly(sp.cancel((multiplier-star+Q(1, 2)*z)*z**-1), z)
    assert residual.degree() == 2 and residual.LC() > 0
    assert residual.discriminant() < 0
    print("[M] Mellin polynomial and derivative loss")


def margin_test():
    mu, lam, p, q = sp.symbols("mu lam p q")
    assert sp.expand((p+q)**2-(p-q)**2-4*p*q) == 0
    gap = Q(1, 4)*(63-(9-star)**2)
    assert gap == Q(100693199, 1024000000)
    assert gap*Q(1, 16) == Q(100693199, 16384000000)
    assert gap > Q(98, 1000)
    assert sp.expand(mu**2+(star-9)*mu+16+lam**2-lam
                     -(mu-(9-star)*Q(1, 2))**2-(lam-Q(1, 2))**2-gap) == 0
    assert 8*(1-gap*Q(1, 16)) > Q(1, 2)
    for b in (2, 4, 6, 8):
        assert b*b <= 10*b-16
    print("[C] moment gap =", gap, "  hole threshold =", gap*Q(1, 16))
    thresholds = [(2, 2903701199, 4096000000, 708911),
                  (4, 4017365199, 8192000000, 490401),
                  (6, 3083029199, 12288000000, 250897),
                  (8, 100693199, 16384000000, 6145)]
    for w, num, den, lower in thresholds:
        threshold = Q(num, den)
        assert Q(lower, 1000000) < threshold < Q(3, 4)
        assert threshold == (8*w-1-(w+1-star)**2)*Q(1, 8*w)
        for b in range(2, w+1, 2):
            assert b*b <= (w+2)*b-2*w
        lhs = mu**2+(star-w-1)*mu+2*w+lam**2-lam
        rhs = (mu-(w+1-star)*Q(1, 2))**2+(lam-Q(1, 2))**2+2*w*threshold
        assert sp.expand(lhs-rhs) == 0
    print("[H] four Abel-density thresholds")


def grid_test():
    count = 0
    for t in range(2, 101):
        for h in range(1, t):
            g = gcd(h, t)
            grid = [min(k*h % t, (-k*h) % t) for k in range(t)]
            for a, b in ((1, 2), (1, 3), (1, 7), (2, 3), (1, 1)):
                small = sum(8*b*d < a*t for d in grid)
                assert 4*b*small <= a*t+4*b*g
                count += 1
    print("[D]", count, "cyclic grid counts, including non-coprime shifts")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled.")
    audit()
    gram_test()
    exchange_test()
    mellin_test()
    margin_test()
    grid_test()
    print("PASS")
