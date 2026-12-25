"""Exact checks for the coercivity bound, island transfer, and weighted Gram estimate."""

from fractions import Fraction as Q

import sympy as sp
from mpmath import iv
from verify_schatten_cone import old, witnesses

iv.dps = 50


def local():
    q = sp.Symbol("q")
    X = q * (q + 4)
    Y = 6 * q + 15
    W = q * X
    C = Q(15, 2)

    def positive(poly, l, r):
        f = sp.Poly(poly, q, domain=sp.QQ)
        assert f.eval(l) > 0 and f.eval(r) > 0 and not f.count_roots(l, r)

    positive((2 * X - Y) ** 2 + W - C, -4, 5)
    ends = [(-4, Q(-331, 100)), (Q(-19, 10), Q(121, 100))]
    for l, r in ends:
        positive(W + Y**2 - C, l, r)
        positive((X - Y) ** 2 - X**2, l, r)
    positive(W - C, ends[0][1], ends[1][0])
    positive(W - C, ends[1][1], 5)
    L = X * (2 * X - Y) + W
    assert sp.expand(L - X * (2 * q * q + 3 * q - 15)) == 0
    positive(15 - 2 * q * q - 3 * q, Q(-7, 2), 0)
    for l, r in [(-4, Q(-7, 2)), (0, Q(121, 100))]:
        positive((X - Y) ** 2 - C * (q + 5), l, r)
    print("PASS local 15/2 by rational root counts")


def transfer():
    h, y, x = sp.symbols("h y x")
    assert sp.cancel((x - h * h / x) / (h * h / x) - (x + h) * (x / h**2 - 1 / h)) == 0
    assert (2 * iv.sqrt(7) - 1) * (iv.sqrt(7) + iv.sqrt(iv.mpf(7) / 2)) < 29
    g = y / x + (1 - 2 / x) * y**2
    assert sp.cancel(g - y * y - y * (1 - 2 * y) / x) == 0
    assert sp.cancel(g - (1 - y) ** 2 - (2 * y - 1) * (x - y) / x) == 0
    t = Q(3, 20)
    assert (4 - 1 + Q(42, 100) - 4) ** 2 > 14 * t * t
    assert (5 - 1 + Q(36, 100) - 5) ** 2 > 18 * t * t
    assert 2 * Q(36, 100) ** 2 > Q(1, 4)
    assert (8 * (2 * t + t * t / 5)) ** 2 < 29 * Q(46, 100) ** 2
    assert 4 * t + t * t / 5 < Q(61, 100)
    assert Q(26, 100) + (Q(26, 10) + Q(61, 100)) * t < Q(75, 100)
    assert Q(75, 100) ** 2 < Q(54, 100) * (2 - Q(1, 29))
    assert Q(15, 2) * t * t == Q(27, 160)
    for p, k in [(233, 29), (673, 49), (881, 56), (1153, 64), (1993, 84), (3121, 105)]:
        assert sp.isprime(p) and 7 * (p - 1) == 2 * k * (k - 1)
        L = iv.mpf(2 * k - 7) / 2
        e = iv.mpf(1) / 2 - L / iv.sqrt(14 * p)
        assert 0 < e < iv.mpf(".06") and e * iv.sqrt(p - 1) < iv.mpf(".16") * iv.sqrt(k)
        assert iv.mpf(1) / 2 < iv.mpf(".1") * iv.sqrt(k)
        assert 1 + iv.sqrt(p) / (2 * L) + iv.sqrt(p - 1) * iv.mpf(".04") / k < iv.mpf(
            "1.4"
        )
        assert 1 + iv.sqrt(p) / (2 * L) + iv.sqrt(p - 1) / (2 * k) < iv.mpf("1.3") ** 2
    assert (
        ((210 - 7) ** 2 - 3121) // 4 == 9522
        and 9522 % 4 == 2
        and sp.n_order(2, 3121) == 156
    )
    # M(k-M^2) <= 4(k-M) does not exclude the whole proposed interval.
    m = sp.Symbol("m")
    f = m**3 - 109 * m + 420
    assert f.subs(m, 4) == 48 and f.subs(m, 5) == 0 and f.subs(m, 6) < 0 < f.subs(m, 8)
    assert sp.expand((m - 5) * (m * m + 5 * m - 84) - f) == 0
    for p, A in witnesses():
        for h in range(1, p):
            l = sum((x + h) % p in A for x in A)
            if l and sp.isprime(p):
                assert (
                    sum((int((x - h) % p in A) + int((x + h) % p in A)) ** 2 for x in A)
                    <= 4 * l - 2
                )
    old.adversaries()
    print("PASS transfer, sixth QR exclusion, gap and path estimates")


def gram():
    a = [
        254,
        274,
        290,
        305,
        320,
        335,
        352,
        370,
        390,
        413,
        440,
        474,
        518,
        580,
        686,
        1000,
    ]
    w = [45, 70, 90, 109, 128, 148, 169, 191, 217, 246, 281, 324, 380, 460, 595, 1000]
    assert sorted(w) == w and min(w) > 0 and max(a) == max(w) == 1000
    P = sum(
        Q(a[i] ** 2 * a[j] ** 2, w[i] + w[j] + max(w[i], w[j]))
        for i in range(16)
        for j in range(16)
    ) / (256 * 10**9)
    A = Q(sum(a), 16000)
    W = Q(sum(w), 16000)
    assert P * W / A**4 < Q(304, 1000)
    assert 44 * A**2 > 8 and (44 * A**2 - 8) ** 2 > 4 * P
    # Lower iteration on the nonzero multiples of a persistent frequency.
    N = 12
    unit = 10**9
    x = {i: (17 * unit // 100 if abs(i) == 1 else 0) for i in range(-N, N + 1)}
    for _ in range(28):
        x = {
            i: max(v, sum(x[j] * x.get(i - j, 0) for j in x) // unit) if i else 0
            for i, v in x.items()
        }
    assert sum(x.values()) == 500324698 > unit // 2
    u = sp.Symbol("u")
    for D, coeff, scale, left in [
        (2, (1049, -7609, 13750), 125, 3413),
        (Q(3, 4), (1696, -12936, 24375), 500, 3399),
        (Q(17, 200), (732, -7252, 16165), 1000, 3387),
    ]:
        f = (u - 3) * (4 - u) - D * (7 - 2 * u) ** 2 - Q(304, 1000) * u * (7 - 2 * u)
        assert sp.expand(f * scale + sp.Poly.from_list(coeff, u).as_expr()) == 0
        assert f.subs(u, Q(left, 1000)) > 0 > f.subs(u, Q(left - 1, 1000))
        assert f.diff(u).subs(u, Q(7, 2)) > 0
    print("PASS weighted 0.304, denominator 44, atom iteration and three thresholds")


if __name__ == "__main__":
    assert __debug__
    local()
    transfer()
    gram()
