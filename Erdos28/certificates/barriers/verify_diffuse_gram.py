"""Exact algebra and finite checks for diffuse Gram weights and positive rounding."""

from fractions import Fraction as Q
from itertools import product

import sympy as sp
from mpmath import iv
from verify_gram_exchange import check as exchange
from verify_schatten_cone import old, witnesses

iv.dps = 50


def gram():
    u, x, y, z = sp.symbols("u x y z")
    # Optimizing the tail mass by separating Re s and Im s.
    assert (1 + Q(2, 16)) * Q(16, 9) == 2
    assert (
        sp.expand(
            (1 + Q(2, 16)) * (x * x + y * y)
            - (x + sp.sqrt(2) * y / 4) ** 2
            - (y - sp.sqrt(2) * x / 4) ** 2
        )
        == 0
    )
    assert (
        sp.expand(
            (x * y + y * z + z * x) ** 2
            - (x * x * y * y + y * y * z * z + z * z * x * x)
            - 2 * x * y * z * (x + y + z)
        )
        == 0
    )
    lam = 7 - 2 * u
    gamma = (u - 3) * (4 - u)
    for h, b, f, r in [
        (1, 2, (-25 * u**2 + 182 * u - 330) / 3, (91 - sp.sqrt(31)) / 25),
        (
            Q(1, 4),
            Q(19, 32),
            (-260 * u**2 + 2044 * u - 3945) / 96,
            (511 - 2 * sp.sqrt(1174)) / 130,
        ),
    ]:
        assert (1 + 3 * h * h) == 2 * b
        assert sp.expand(gamma - b * lam**2 - lam * u / 3 - f) == 0
        assert sp.simplify(f.subs(u, r)) == 0 and 3 < r < 2 * sp.sqrt(3)
        assert f.diff(u).subs(u, Q(7, 2)) > 0 and f.diff(u, 2) < 0
    U = 2 * iv.sqrt(3)
    L = 7 - 2 * U
    T = L - 2 * L**2 / U
    c = (T - iv.sqrt(L * T / 3)) / (8 + 2 / iv.sqrt(3))
    assert c > iv.mpf("0.003084") and c / iv.sqrt(iv.sqrt(U)) > iv.mpf("0.00226")
    print("PASS Gram constants, thresholds and Double Singer density", c)


def finite():
    # Check the full and restricted triangular sums with exact integer weights.
    for m, A in witnesses():
        k = len(A)
        assert max(old.counts(m, A, A, 1)) <= 7 and min(old.counts(m, A, A, 1)) >= 1
        delta = old.counts(m, A, A, -1)
        assert sum(delta) == k * k and delta[0] == k
        B = [0] + [
            int(i % 5 != 0 and (m - i) % 5 != 0) * (1 + min(i, m - i) % 3)
            for i in range(1, m)
        ]
        co = [0] * m
        a = b = 0
        for i, j in product(range(m), repeat=2):
            co[(i + j) % m] += B[i] * B[j]
            x, y, z = B[i], B[j], B[-(i + j) % m]
            if x * y * z:
                a += x * x * y * y
                b += (x * y + y * z + z * x) ** 2 - 6 * x * x * y * z
        assert 3 * a == b
        assert sum(t * t for t in co[1:]) >= 2 * sum(t * t for t in B) ** 2 - 3 * sum(
            t**4 for t in B
        )
    old.adversaries()
    print("PASS ten pairing and permutation checks")


def rounding():
    t = Q(1, 5)
    assert all((l - 1 + Q(1, 10) - l) ** 2 > 4 * l * t * t for l in [4, 5])
    assert (2 * 4 * (2 * t + t * t / 5)) ** 2 < Q(61, 100) ** 2 * 29
    assert 4 * t + t * t / 5 < Q(81, 100)
    assert Q(6, 5) ** 2 > Q(7, 5)
    assert Q(17, 100) + (Q(12, 5) + Q(81, 100)) * t < Q(82, 100)
    assert Q(82, 100) ** 2 < Q(39, 100) * (2 - Q(1, 29))
    for p, k in [(233, 29), (673, 49), (881, 56), (1153, 64), (1993, 84)]:
        assert 7 * (p - 1) == 2 * k * (k - 1) and k * k <= 4 * p
        L = iv.mpf(2 * k - 7) / 2
        err = iv.mpf(1) / 2 - L / iv.sqrt(14 * p)
        assert 0 < err < iv.mpf("0.06") and err * iv.sqrt(p - 1) < iv.mpf(
            "0.16"
        ) * iv.sqrt(k)
        assert iv.mpf("0.04") / iv.sqrt(k) < iv.mpf("0.01")
        assert 1 + iv.sqrt(p) / (2 * L) + iv.sqrt(p - 1) * iv.mpf(".04") / k < iv.mpf(
            "1.4"
        )
        if p == 233:
            S = {pow(2, i, p) for i in range(29)}
            assert len(S) == 29 and max(old.counts(p, S, S, -1)[1:]) == 5
            assert sp.factorint(((2 * k - 7) ** 2 - p) // 4) == {2: 4, 37: 1}
            assert sp.n_order(2, p) == sp.n_order(37, p) == 29
        else:
            q = {673: 2, 881: 317, 1153: 3, 1993: 2}[p]
            assert (
                sp.factorint(((2 * k - 7) ** 2 - p) // 4)[q] % 2
                and sp.n_order(q, p) % 2 == 0
            )
    print("PASS positive rounding, perturbation radius and five QR exclusions")


if __name__ == "__main__":
    assert __debug__
    exchange()
    gram()
    finite()
    rounding()
