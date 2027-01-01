"""Exact Bernstein certificate for the cut-size bounds in trace_variance.tex.

Run with Python 3 and SymPy. The checked boxes cover continua, including faces.
"""
from itertools import combinations, product
from math import comb, lcm
from sympy.polys.rings import ring
from sympy.polys.domains import QQ


RING, a, b, u = ring("a,b,u", QQ)
ONE = RING.one
T = QQ(1, 50)
HALF = QQ(1, 2)


def polynomials(r, x, w):
    """Denominators cleared exactly as in the manuscript."""
    h, y = HALF - x, 1 - x
    J = T * (1 - r)
    H = HALF * (1 - r) - r * (HALF + 2*h)
    P = HALF * H - r*h**2
    t = u*h
    B = x*r*P - 2*J*H
    R = P - t*H
    U = (1-u) * (J - r*T*(1 + 4*h + 4*(1-u)*h**2))
    F = (4*(2*J*R - w*t*B)*T*(r-x)*R
         - 4*(1-w)*B*U*R*h*y - w**2*B**2*t*(y-t)*h)
    return 4*T*r*y**2 - J, -B, F


def bernstein(poly):
    """Tensor Bernstein coefficients on the unit cube, up to a positive scale."""
    degrees = poly.degrees()
    sizes = tuple(d+1 for d in degrees)
    indices = list(product(*(range(n) for n in sizes)))
    denominator, integral = poly.clear_denoms()
    if denominator <= 0 or any(c.denominator != 1 for c in integral.values()):
        raise ArithmeticError("invalid denominator clearing")
    coeff = {p: int(c.numerator) for p, c in integral.items()}
    for axis, n in enumerate(degrees):
        scale = lcm(*(comb(n, k) for k in range(n+1)))
        mat = [[scale * comb(i, k) // comb(n, k) for k in range(i+1)]
               for i in range(n+1)]
        coeff = {p: sum(m * coeff.get(p[:axis]+(k,)+p[axis+1:], 0)
                        for k, m in enumerate(mat[p[axis]])) for p in indices}
    return sizes, [coeff[p] for p in indices]


def split(tensor, axis):
    """Simultaneous de Casteljau subdivision at the midpoint along one axis."""
    sizes, data = tensor
    n = sizes[axis]
    stride = (sizes[1]*sizes[2], sizes[2], 1)[axis]
    left, right = [0]*len(data), [0]*len(data)
    for start in range(0, len(data), n*stride):
        for i in range(start, start+stride):
            row = data[i:i+n*stride:stride]
            for k in range(n):
                left[i+k*stride] = row[0] << (n-1-k)
                right[i+(n-1-k)*stride] = row[-1] << (n-1-k)
                row = [c+d for c, d in zip(row, row[1:])]
    return (sizes, left), (sizes, right)


def certify(tensors, path=""):
    for i, (_, data) in enumerate(tensors):
        if min(data) > 0:
            return tuple(int(i == j) for j in range(3))
    if len(path) >= 45:
        raise ArithmeticError("uncertified subbox " + path)
    halves = [split(t, len(path) % 3) for t in tensors]
    left, right = (certify([pair[k] for pair in halves], path+str(k))
                   for k in range(2))
    return tuple(c+d for c, d in zip(left, right))


def check_examples():
    # Kneser presentation of the Petersen graph. Check all 252 integral halves.
    vertices = list(map(set, combinations(range(5), 2)))
    costs = [sum(i.isdisjoint(j) for i, j in combinations(half, 2))
             for half in combinations(vertices, 5)]
    if len(costs) != 252 or QQ(min(costs), 100) != T:
        raise ArithmeticError("Petersen endpoint")

    # Build the 64-vertex obstruction independently of the density formulas.
    X, Y = set(range(24)), set(range(24, 64))
    adj = [set() for _ in range(64)]

    def link(i, k):
        adj[i].add(k)
        adj[k].add(i)

    for bit, base in enumerate((24, 44)):
        for i in range(10):
            for shift in range(7):
                link(base+i, base+10+(i+shift) % 10)
        for i in X:
            offset = 10*((i//6 >> (1-bit)) & 1)
            for k in range(10):
                link(i, base+offset+k)

    def edges(S):
        return sum(len(adj[i] & S) for i in S)//2

    if any(i in adj[i] or any(adj[i] & adj[k] for k in adj[i]) for i in X | Y):
        raise ArithmeticError("loop or triangle")
    if ({(len(adj[i] & X), len(adj[i] & Y)) for i in X} != {(0, 20)}
            or {(len(adj[i] & X), len(adj[i] & Y)) for i in Y} != {(12, 7)}):
        raise ArithmeticError("wrong degrees")
    S = set(range(12)) | set(range(34, 54))
    if (len(S), edges(S), edges((X | Y)-S), edges(Y-set(range(24, 32)))) != (32, 60, 60, 84):
        raise ArithmeticError("wrong witnesses")
    x, j = QQ(len(X), 64), QQ(edges(Y), 4096)
    C = QQ(sum(len(adj[i] & Y) for i in X), 4096)
    y, h = 1-x, HALF-x
    m = 2*j/y
    if not (C/y >= m and C/x == y/2 and m < (j-T)/h and j <= QQ(1, 25)
            and x > max(T/(j+T)-QQ(1, 200), QQ(1643, 5000), QQ(1579, 5000))):
        raise ArithmeticError("scalar conditions")
    values = [m*max(0, x/2-z) + C*z*(HALF-z)/(x*y) for z in (QQ(0), x/2, x)]
    if (values != [QQ(21, 1024), QQ(15, 512), QQ(3, 128)] or min(values) <= T):
        raise ArithmeticError("uniform-on-one-side obstruction")
    x, j, C = QQ(39, 100), QQ(4, 125), QQ(59, 500)
    y = 1-x
    if not (0 < 8*j/y**2 < 1 and 0 < 2*C/(x*y) < 1 and C/4 < j and 2*j < C):
        raise ArithmeticError("regular link densities")
    values = [x*j/y, C/4, C*(HALF-x)/y]
    if values != [QQ(156, 7625), QQ(59, 2000), QQ(649, 30500)] or not C/8 < T < min(values):
        raise ArithmeticError("regular link costs")
    print("Petersen, 64-vertex obstruction and regular variant verified")


def main():
    check_examples()
    # r = T/(j+T). Scaling implies x > 1/4 for the entire range.
    for label, lo, hi, cap, w in (
        ("profile", QQ(47,147), HALF, None, QQ(7,20)),
        ("2/47", QQ(47,147), HALF, QQ(1579,5000), HALF),
        ("1/25", QQ(1,3), HALF, QQ(1643,5000), QQ(21,50)),
    ):
        r = lo + (hi-lo)*a
        upper = r - QQ(1,200) if cap is None else cap*ONE
        x = upper - b*(upper - QQ(1,4))
        tensors = [bernstein(f) for f in polynomials(r, x, w)]
        counts = certify(tensors)
        print(label, counts, "total", sum(counts))
    print("PASS")


if __name__ == "__main__":
    main()
