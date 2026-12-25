"""Run python -B verify_e16_gram.py. The search is not part of this proof."""

import json
from pathlib import Path
from fractions import Fraction as Q
from math import isqrt
from mpmath import iv
import sympy as sp
import verify_q2_torus as cert
import verify_locked_budget as locked

iv.dps = 50
I, old = cert.I, cert.old
pairs = cert.PAIRS + [(1993, 84)]
floors = [
    204,
    68,
    246,
    81,
    219,
    96,
    218,
    92,
    214,
    113,
    209,
    106,
    241,
    116,
    260,
    124,
    1178,
    195,
    1224,
    206,
]


def gram():
    a, b, s, t, mu, L, m, r, h = sp.symbols("a b s t mu L m r h")
    assert sp.expand(a * a - 1 - (a - 1) ** 2 - 2 * (a - 1)) == 0
    assert sp.expand((a - 1) ** 2 - t**2 - (a - 1 - t) * (a - 1 + t)) == 0
    # Centered sign function c with c^2=1/4 and test P=h.
    assert sp.expand(s * h * h - s * (h - s) ** 2 - 2 * s**2 * h + s**3) == 0
    # Physical Gram trace minus Fourier diagonal, alpha = mu-L/m.
    assert (
        sp.cancel(
            ((mu - L / m) * b + L * r / m + t) / mu - b - ((L / m) * (r - b) + t) / mu
        )
        == 0
    )
    u = I(Q(7, 2))
    d = I(Q(1, 100000))
    eta = iv.sqrt(u) * (2 * iv.sqrt(2 * d) + 2 * iv.sqrt(14 * d))
    assert eta < I(Q(62, 1000))
    assert iv.sqrt(8 * u * d) < I(Q(17, 1000))
    R = I(Q(62, 1000))
    lower = (I(Q(1, 4)) - R / 2) / u - I(Q(17, 1000))
    upper = I(Q(1, 10**6)) + (R**2 / 2 + iv.sqrt(12 * u) / 2000) / u
    assert lower > I(Q(45, 1000)) and upper < I(Q(15, 10000)) < lower**2
    assert Q(1, 4) / Q(7, 2) == Q(1, 14)
    assert 1 + 3 * iv.sqrt(2) < 6 and (9 + 36 * 36) == 435 * 3
    assert ((2 * 84 - 7) ** 2 - 1993) // 4 == 5982
    assert 5982 % 4 == 2 and sp.n_order(2, 1993) == 996
    for p, k in pairs:
        gap2 = Q((2 * k - 7) ** 2, 56 * p)
        assert Q(41, 100) ** 2 < gap2 <= Q(1, 4)
        assert Q(2, 5) + Q(1, 25 * k) < Q(41, 100)
    locked.sos()
    print("PASS Gram normalization, body/tail constants and transfer")


def witness_gram():
    rows = old.table("verify_barriers_conservation.py", "WIT_5")
    rows.update(old.table("verify_barriers_r11_r18.py", "WITNESSES"))
    cases = list(rows.items()) + [
        (m, old.table("verify_barriers_closure.py", "A" + str(m))) for m in (103, 133)
    ]
    assert len(cases) == 10
    for m, A in cases:
        k = len(A)
        delta = old.counts(m, A, A, -1)
        mu = Q(k * k, m)
        L = Q(k * (m - k), m - 1)
        alpha = mu - L / m
        g = [v - alpha - L * (j == 0) for j, v in enumerate(delta)]
        # P=delta_A-mu. Fourier weights are |Ahat|^2/m off zero.
        P = [v - mu for v in delta]
        T = sum(P[(a - b) % m] for a in A for b in A) / (k * k)
        norm = sum(v * v for v in P) / m
        hs = sum(P[(a - b) % m] ** 2 for a in A for b in A) / (k * k)
        assert T == (sum(x * y for x, y in zip(P, g)) / m + L * P[0] / m) / mu
        off = hs - norm
        assert (
            off
            == (L * (P[0] ** 2 - norm) / m + sum(x * x * y for x, y in zip(P, g)) / m)
            / mu
        )
        # Exact real trig enclosures for the diagonal maximum.
        co = [iv.cos(2 * iv.pi * j / m) for j in range(m)]
        upper = max(
            (sum(v * co[(j * i) % m] for j, v in enumerate(delta)) / m).b
            for i in range(1, (m + 1) // 2)
        )
        assert off >= 0 and I(off) >= old.part(I(T) - upper) ** 2
    print("PASS physical and spectral Gram identities on ten witnesses")


def energy(row, limit, expected):
    p, k, v, indices, nums = row
    assert all(p % j for j in range(2, isqrt(p) + 1))
    assert p % 4 == 1 and 7 * (p - 1) == 2 * k * (k - 1)
    N = (p - 1) // 2
    assert len(nums) == N and all(type(x) is int for x in nums)
    (i,) = indices
    assert 1 <= i <= N
    L = I(Q(2 * k - 7, 2))
    tau = iv.sqrt(p) / (2 * L) if v else 1 / iv.sqrt(14)
    z = [1 + tau * (1 if pow(j, N, p) == 1 else -1) for j in range(1, N + 1)]
    assert (k * k - L) / p == I(Q(7, 2))
    if v:
        assert I(Q(1, 2)) in L * tau / iv.sqrt(p)
    t = [iv.mpf(x) / 10**13 for x in nums]

    def fold(offset):
        t[i - 1] = iv.mpf(nums[i - 1] + offset) / 10**13
        y = iv.mpf(0)
        for j in range(1, N + 1):
            l, sgn = (2 * j, 1) if 2 * j <= N else (p - 2 * j, -1)
            y += z[j - 1] * iv.sqrt(z[l - 1]) * iv.cos(t[j - 1] - sgn * t[l - 1] / 2)
        return y

    assert fold(-5000) * fold(5000) < 0
    t[i - 1] = iv.mpf([nums[i - 1] - 5000, nums[i - 1] + 5000]) / 10**13
    psi = [(iv.cos(u), iv.sin(u)) for u in t]
    h = [x / iv.sqrt(p) for x in cert.synthesis(p, psi)]
    r = [
        (k * k + L * x) / p
        for x in cert.synthesis(p, [(a * c, a * s) for (c, s), a in zip(psi, z)])
    ]
    F = [
        (k + x) / p
        for x in cert.synthesis(
            p,
            [
                (iv.sqrt(L * a) * iv.cos(u / 2), iv.sqrt(L * a) * iv.sin(u / 2))
                for u, a in zip(t, z)
            ],
        )
    ]
    B = [F[(n * ((p + 1) // 2)) % p] for n in range(p)]
    assert k in sum(B) and k in sum(y * y for y in B)
    assert all(1 < x < 7 for x in r) and any(y < 0 for y in B)
    scores = [
        I(Q(p - 1, p)) - s * s / (j * (p - j))
        for j, s in enumerate(list(old.top_sums(h))[:-1], 1)
    ]
    loss = iv.mpf([min(x.a for x in scores), min(x.b for x in scores)])
    assert loss < I(limit)
    total = iv.mpf(0)
    for x, y in zip(r, B):
        q = (x - 2) * (x - 6)
        total += (q * (q + 4) - (6 * q + 15) * y) ** 2 + ((x - 4) * q * (1 - y)) ** 2
    assert expected < total / k < expected + 1
    print("PASS", p, v, limit, "E16 floor", expected)


if __name__ == "__main__":
    assert __debug__
    gram()
    locked.witnesses()
    witness_gram()
    old.adversaries()
    rows = json.loads(Path(__file__).with_name("e16_angles.json").read_text("ascii"))
    assert [tuple(row[:3]) for row in rows] == [
        (m, k, v) for m, k in pairs for v in (0, 1) for _ in range(2)
    ]
    for j, (row, value) in enumerate(zip(rows, floors, strict=True)):
        energy(row, (Q(3, 50), Q(117, 1000))[j % 2], value)
    print("ALL GRAM AND E16 CHECKS PASS")
