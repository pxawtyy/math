"""Exact checks for dominant_block.tex. Run with python -B -S."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

S = 10**10
T = S*S//50


def small_blocks():
    # q > 1/(25x) in a block of share at most 1/2 is impossible.
    stack = [(F(1, 10), F(2, 5))]
    counts = [0, 0]
    while stack:
        x, X = stack.pop()
        a = F(1, 25) / X
        s = (1 - x) / 4
        if s <= a:
            counts[0] += 1
            continue
        v = max(x, min(X, F(1, 4)))
        b = 1 - F(1, 25) / (v * (F(1, 2) - v))
        if 2*a > s and (2*a-s)**2 >= 2*(s-a)*b*max(s, F(1, 2)-x):
            counts[1] += 1
            continue
        if X-x < F(1, 10**8):
            raise ArithmeticError((x, X))
        mid = (x+X)/2
        stack.extend([(x, mid), (mid, X)])
    print("Small blocks:", counts)
    assert counts == [1, 19]


def endpoint():
    # Upper endpoint x = 2/5 - d, with 0 < d <= eps.
    eps = F(1, 100000)
    assert F(1, 60) - F(17, 20)*eps - eps**2 >= F(1, 61)
    assert (F(3, 10)+eps/2)*(F(2, 3)+eps/2+2*eps**2) < F(201, 1000)
    assert 2*F(15, 2)*F(201, 1000) < F(31, 10)
    assert F(1, 10)-F(31, 10)*eps > F(99, 1000)
    assert F(99, 1000)/61 > 12**2*eps
    assert 12-F(31, 10) > 8
    assert (F(1, 10)-eps)/2-F(15, 2)*eps*(F(1, 10)+eps) > F(49, 1000)
    assert F(201, 2000) < F(11, 100) and F(1, 10)+eps < F(11, 100)
    assert 8*F(49, 1000)/F(11, 100) > F(15, 2)*F(201, 1000)
    print("Endpoint constants: PASS")


def ceil_div(a, b):
    return -((-a)//b)


def check(lo, hi, profile):
    # Scaled lower/upper endpoints of (x, block share, internal degree).
    x, c, p = lo
    X, C, U = hi
    d = 2*S//5 - x
    if profile and 6*S*c > 4*S*S + 3*S*d + 12*d*d:
        return 6
    m, M = (S-X)//2, ceil_div(S-x, 2)
    l, L = m*c//S, ceil_div(M*C, S)
    R = ceil_div(M*(S-c), S)
    h, H = S//2-X, S//2-x
    if L <= h or X*U <= 2*T or p >= L:
        return 1
    # P increases in x. The lower bound for f uses p > P.
    P = ceil_div(X*(S-X)-8*T, 2*X)
    if 2*p >= L+P:
        return 2
    e = max(0, 2*p-L)
    f = S//2 + max(0, p-P)*S//(2*(L-p))
    if f >= S:
        return 2
    # Maximise x(1/2-x) on the interval.
    a = max(x, min(X, S//4))
    b = S - 2*T*S//(a*(S//2-a))
    if f*e >= b*L:
        return 3
    # Lower bound for G, upper bounds for k and h.
    K = L-p
    G = max(0, isqrt(max(0, l-U)*e) - max(0, 2*U-l))
    outside = max(0, f*(h-2*max(0, H-p)) - b*H)
    if G*outside >= (b*L-f*e)*max(K, H):
        return 5
    # Upper bounds z, B for the two tail parameters.
    z = P - e*(2*f-S)//S
    B = ceil_div(b*max(R, H), S)
    tail = R*R
    if R > z:
        tail = ceil_div(R*R*(R-z+2*B), 2*(R-z+B))
        if 2*z >= R:
            tail = max(tail, z*z+(R-z)**2)
    if (L-h)*U + tail <= T:
        return 4
    return 0


def run(xmax, share, expected, profile=False):
    # Inputs are in millionths, rounded upwards at rational breakpoints.
    top = (xmax*S//10**6, share*S//10**6, 3*S//10)
    stack = [((S//10, S//2, S//10), top, 0)]
    counts = Counter()
    while stack:
        lo, hi, depth = stack.pop()
        code = check(lo, hi, profile)
        if code:
            counts[code] += 1
            continue
        if depth >= 85:
            raise ArithmeticError(("undecided", lo, hi, depth))
        i = depth % 3
        mid = (lo[i]+hi[i])//2
        assert lo[i] < mid < hi[i]
        stack.append((lo, hi[:i]+(mid,)+hi[i+1:], depth+1))
        stack.append((lo[:i]+(mid,)+lo[i+1:], hi, depth+1))
    totals = [counts[i] for i in range(1, 7)]
    print(xmax, share, totals, sum(totals))
    assert sum(totals) == expected
    return sum(totals)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    small_blocks()
    endpoint()
    total = run(399990, 1000000, 7664, profile=True)
    for args in [(300000, 833334, 200), (333334, 780000, 511),
                 (350000, 750000, 711), (370000, 700000, 724),
                 (380000, 680000, 706)]:
        total += run(*args)
    print("PASS:", total, "three-dimensional leaves")
