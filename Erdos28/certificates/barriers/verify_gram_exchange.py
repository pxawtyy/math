"""Exact coefficient, PSD and endpoint checks for the two exchange certificates."""

import json
from fractions import Fraction as F
from pathlib import Path

import sympy as sp


def check():
    a, y, u, v, p, q, d = sp.symbols("a y u v p q d")
    t = sp.Rational(1, 10)
    n = d / t**2
    b = d * n
    H, J = u * u + v * v, p * p + q * q
    polys = [
        1,
        y,
        u,
        y * y,
        H,
        y * u,
        -a * a * H,
        -a * a * (u * u - v * v),
        -a * a * J,
        a * a * (p * p - q * q),
        -a * a * (u * p + v * q),
        a * a * (u * p - v * q),
        -(a**3) * u,
        -(H**2),
        -H * J,
        a * H * u - t * H**2,
    ]
    bounds = [
        1,
        -d / t,
        0,
        2 * n,
        n,
        n,
        -n - b,
        -3 * b,
        -n - b,
        -2 * b,
        -b,
        -2 * b,
        -2 * d / t,
        -5 * n**2,
        -5 * n**2,
        -sp.Rational(144, 1000) * b / t,
    ]
    body = [[1, y, u, y * y, y * u, u * u, v * v], [v, y * v, u * v]]
    tail = [
        [a * a, a * u, a * p, u * u, v * v, u * p, v * q],
        [a * v, a * q, u * v, u * q, v * p],
    ]
    rows = json.loads(Path(__file__).with_name("gram_exchange.json").read_text("ascii"))
    assert [row[:2] for row in rows] == [[1, 10], [10, 36]]
    for lo, hi, z in rows:
        assert all(type(i) is int for i in z)
        den = 10**15
        assert all(i >= 0 for i in z[6:16])
        it = iter(z[16:])

        def squares(bases, it=it):
            out = 0
            for base in bases:
                k = len(base)
                M = sp.zeros(k)
                for j in range(k):
                    for i in range(j + 1):
                        M[i, j] = M[j, i] = next(it)
                assert all(M[:j, :j].det() > 0 for j in range(1, k + 1))
                X = sp.Matrix(base)
                out += (X.T * M * X)[0]
            return out

        res = den * (a * a - 1) ** 2 - sum(
            i * P for i, P in zip(z[:16], polys, strict=True)
        )
        sub = {a: 1 + t * y, p: u - y, q: v}
        assert sp.Poly(res.subs(sub) - squares(body), y, u, v, domain=sp.QQ).is_zero
        quartic = den * a**4 - sum(
            i * P for i, P in zip(z[6:16], polys[6:], strict=True)
        )
        assert sp.Poly(quartic - squares(tail), a, u, v, p, q, domain=sp.QQ).is_zero
        assert not list(it)
        f = sp.Poly(
            sum(i * P for i, P in zip(z[:16], bounds, strict=True)) / den,
            d,
            domain=sp.QQ,
        )
        assert f.degree() == 2 and f.nth(2) < 0
        ends = [f.eval(sp.Rational(x, 1000)) for x in [lo, hi]]
        assert min(ends) > sp.Rational(3, 40)
        print(
            "PASS Gram SOS",
            lo,
            hi,
            "endpoint floors x 10^6",
            [int(x * 10**6) for x in ends],
        )
    # v <= 7 - 4 sqrt(3) < 0.072.
    assert (7 - F(72, 1000)) ** 2 < 48
    d = F(1, 1000)
    assert 4 * 10 * d == F(1, 5) ** 2
    assert (1 - 5 * d) ** 2 > 4 * (1 + 5 * d) * (d + F(1, 5))
    # Bernoulli third moment and the threshold for the off-diagonal estimate.
    g = (a - 3) * (4 - a)
    assert sp.cancel(g / a - (7 - 2 * a) - (a - 12 / a)) == 0
    assert (
        sp.expand((4 - a) * (3 - a) ** 3 + (a - 3) * (4 - a) ** 3 - g * (7 - 2 * a))
        == 0
    )
    # Quantitative transfer and the exact Cauchy remainder.
    assert (
        sp.expand(
            4 * (y * y + u * u) - (sp.sqrt(3) * y + u) ** 2 - (y - sp.sqrt(3) * u) ** 2
        )
        == 0
    )
    assert (
        sp.expand(
            a**2 * (v**2 - v * q) - (v**2 - v * q) - (a - 1) * v * (a + 1) * (v - q)
        )
        == 0
    )
    print("PASS small exchanges, quantitative transfer and Gram constants")


if __name__ == "__main__":
    assert __debug__
    check()
