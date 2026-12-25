"""Exact calibration checks. The dataset contains only integers."""

import json
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

import sympy as sp
import verify_physical_island as island
from mpmath import iv
from verify_schatten_cone import local, old, prev, witnesses

iv.dps = 50
prev.B = 10**24
box = prev.box
counts = old.counts


def phase(row):
    p, k, j, sign, nums = row
    n = (p - 1) // 2
    assert len(sign) == len(nums) == n and set(sign) == {1, -1} and sum(sign) == 0
    assert 7 * (p - 1) == 2 * k * (k - 1)
    if j != 2:
        assert sign == [1 if pow(h, n, p) == 1 else -1 for h in range(1, n + 1)]
    L = iv.mpf(2 * k - 7) / 2
    tau = iv.sqrt(p) / (2 * L) if j == 1 else 1 / iv.sqrt(14)
    z = [L * (1 + tau * s) for s in sign]
    t = [iv.mpf(a) / 10**13 for a in nums]
    F = [
        (k + x) / p
        for x in prev.synthesis(
            p, [(iv.sqrt(c) * iv.cos(a), iv.sqrt(c) * iv.sin(a)) for c, a in zip(z, t)]
        )
    ]
    psi = [(iv.cos(2 * a), iv.sin(2 * a)) for a in t]
    r = [
        (k * k + x) / p
        for x in prev.synthesis(p, [(c * a, c * b) for c, (a, b) in zip(z, psi)])
    ]
    assert k in sum(F) and k in sum(x * x for x in F)
    assert all(0 < x < iv.sqrt(7) for x in F) and all(1 < x < 7 for x in r)
    assert all(
        0 in r[i] - sum(F[a] * F[(i - a) % p] for a in range(p)) for i in range(p)
    )
    h = [x / iv.sqrt(p) for x in prev.synthesis(p, psi)]
    loss = island.extrema(
        [
            iv.mpf(p - 1) / p - s * s / (i * (p - i))
            for i, s in enumerate(list(old.top_sums(h))[:-1], 1)
        ]
    )[0]
    E = sum(local(x, F[(i * (n + 1)) % p]) for i, x in enumerate(r)) / k
    ans = [box(x) for x in (*island.extrema(F), *island.extrema(r), loss)] + [box(E, 1)]
    print("phase", p, j, ans, flush=True)
    return ans


def discrete(row):
    p, j, lock, c, A = row
    k = len(A)
    assert (
        k == len(set(A))
        and 0 <= min(A) <= max(A) < p
        and 7 * (p - 1) == 2 * k * (k - 1)
    )
    r = counts(p, A, A)
    assert c == sum(max(1 - x, x - 7, 0) ** 2 for x in r)
    d = counts(p, A, A, -1)
    n = (p - 1) // 2
    signs = [1 if pow(i, n, p) == 1 else -1 for i in range(1, p)]
    L = iv.mpf(2 * k - 7) / 2
    if j == 1:
        score = sum((x - 3 - (s == 1)) ** 2 for x, s in zip(d[1:], signs))
        assert score % 4 == 0
        a = score * 10**6
    elif j == 0:
        a = box(
            sum(
                (x - iv.mpf(7) / 2 - s * L / iv.sqrt(14 * p)) ** 2
                for x, s in zip(d[1:], signs)
            )
        )
    else:
        a = box(
            2
            * sum((abs(x - L) - L / iv.sqrt(14)) ** 2 for x in old.signals(p, A)[2])
            / p
        )
    print("swap", p, j, lock, a, c, min(r), max(r), flush=True)
    return a, c


def exact61():
    p = 61
    assert (
        (23**2 - p) // 4 == 3**2 * 13
        and sp.n_order(3, p) == 10
        and sp.n_order(13, p) == 3
    )
    H = {1, 13, 13**2 % p}
    C = sorted({tuple(sorted(i * h % p for h in H)) for i in range(1, p)})
    assert len(C) == 20 and C[0][0] == 1
    D = [15] + [3 + int(pow(h, 30, p) == 1) for h in range(1, p)]
    tried = hits = 0
    for c in combinations(C[1:], 4):
        tried += 1
        A = sum(c, C[0])
        if counts(p, A, A, -1) in (D, [15] + [7 - x for x in D[1:]]):
            hits += 1
            r = counts(p, A, A)
            assert min(r) == 0
    assert tried == 3876 and hits == 1
    print("61 multiplier", tried, hits)


def transfer():
    x = sp.Symbol("x")
    k = x + 29
    p = 1 + 2 * k * (k - 1) / 7
    L = k - Q(7, 2)
    for v in (
        p - k**2 / 4,
        4 * Q(31, 100) ** 2 * L**2 - p,
        p / 4 - L**2 / 14,
        k / 4 + L / 4 - 3 * k / 7,
    ):
        assert all(c >= 0 for c in sp.Poly(v, x).all_coeffs()) and v.subs(x, 0) > 0
    assert sp.expand(p / 4 - L**2 / 14 - (6 * k - Q(35, 4)) / 14) == 0
    r, b = sp.symbols("r b")
    q = (r - 2) * (r - 6)
    assert (
        sp.expand(
            q * (q + 4)
            - (6 * q + 15) * b
            - (r - 4) ** 2 * q * (1 - b)
            - b * (q - 5) * (q + 3)
        )
        == 0
    )
    t = Q(37, 1000)
    assert t * t > Q(2, 1500)
    assert 1 + 4 * 36 + Q(6, 5) < 13**2 and 26 + 6 * t < 27
    assert Q(19, 100) ** 2 > Q(1, 29)
    assert (27 * t + Q(1, 5) + Q(19, 100)) ** 2 < 2 - Q(1, 29)
    assert Q(7, 8) * Q(69, 100) - Q(2, 5) > Q(45, 100) ** 2
    assert 8**2 * (1 - 2 * t) ** 2 > 49
    assert (Q(45, 100) - t) > Q(35, 100) * Q(115, 100)
    assert (1 - 3 * t - Q(15, 100)) * Q(35, 100) > Q(3, 2) * t
    assert (Q(45, 100) - t) * 4 > Q(3, 2)
    assert 3 + 16 * t < 5 * Q(7, 8) * Q(99, 100)
    W = witnesses()
    assert len(W) == 10
    for m, A in W:
        r = counts(m, A, A)
        assert all(
            1 <= v <= 7 and local(v, int((i * ((m + 1) // 2)) % m in A)) == 0
            for i, v in enumerate(r)
        )
        assert len(A) < 29
    assert all(2 * i * (i - 1) != 7 * 400 for i in range(402))
    print("PASS parity transfer and ten binary regressions")


def main():
    data = json.loads(
        Path(__file__).with_name("control_profiles.json").read_text("ascii")
    )

    def integers(x):
        return all(map(integers, x)) if isinstance(x, list) else type(x) is int

    assert all(map(integers, data.values()))
    rows = data["raw"]
    assert [x[:4] for x in rows] == [
        [q * q + q + 1, q + 1, 3, 7] for q in (17, 27, 41, 59)
    ] + [
        [p, k, j, b]
        for p, k in [(53, 14), (61, 15), (233, 29)]
        for j in range(3)
        for b in (7, 16)
    ]
    assert len(data["singer"]) == 4
    for (p, k, *_), A in zip(rows, data["singer"]):
        assert 0 <= min(A) <= max(A) < p and len(A) == len(set(A)) == k
        assert counts(p, A, A, -1) == [k] + [1] * (p - 1)
    assert [island.check(row, True) for row in rows] == [
        486185,
        537994,
        587852,
        618352,
    ] + [0] * 12 + [137104, 85176, 124519, 76784, 86226, 50390]
    assert [a[:3] for a in data["phase"]] == [
        [53, 14, 0],
        [53, 14, 1],
        [61, 15, 0],
        [61, 15, 1],
        [61, 15, 2],
    ]
    phases = [phase(a) for a in data["phase"]]
    assert [a[:3] for a in data["swaps"]] == [
        [p, j, h] for p in (53, 61, 233) for j in range(3) for h in range(2)
    ]
    swaps = [discrete(a) for a in data["swaps"]]
    assert phases == [
        [1, 1689608, 1496996, 6635822, 150717, 227],
        [1, 1897736, 1487395, 6999899, 175121, 296],
        [1, 2531903, 1458828, 6932771, 216068, 574],
        [1, 1862679, 1000100, 6973531, 190770, 535],
        [1, 1783561, 1110171, 6314328, 189152, 273],
    ]
    assert [c for c, v in swaps] == [
        682124,
        682124,
        0,
        0,
        682124,
        682124,
        680255,
        21272955,
        0,
        20000000,
        680255,
        5098562,
        89802931,
        190816235,
        84000000,
        224000000,
        57524086,
        73218130,
    ]
    assert [v for c, v in swaps] == [0] * 6 + [1, 0] * 3 + [31, 14, 31, 14, 23, 14]
    exact61()
    transfer()
    print("PASS exact controls, physical profiles, phases and discrete scores")


if __name__ == "__main__":
    assert __debug__
    main()
