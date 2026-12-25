"""Certify the 36 physical profiles by exact normalization and interval summation."""

import json
from math import isqrt
from pathlib import Path

import verify_q2_torus as prev
from mpmath import iv

iv.dps = 50
prev.B = 10**24
pairs = [(233, 29), (673, 49), (881, 56), (1153, 64), (1993, 84), (3121, 105)]


def extrema(x):
    return (
        iv.mpf([min(a.a for a in x), min(a.b for a in x)]),
        iv.mpf([max(a.a for a in x), max(a.b for a in x)]),
    )


def check(row, control=False):
    p, k, j, box, raw = row
    assert all(p % i for i in range(2, isqrt(p) + 1)) and (
        (j == 3 and control and p == k * (k - 1) + 1)
        or (j in (0, 1, 2) and p % 4 == 1 and 7 * (p - 1) == 2 * k * (k - 1))
    )
    assert all(type(i) is int and type(a) is int and 0 <= i < p for i, a in raw)
    n = len(raw)
    assert len(dict(raw)) == n > k
    total = sum(a for _, a in raw)
    u = [(i, n * a - total) for i, a in raw]
    norm = sum(a * a for _, a in u)
    assert norm > 0 and sum(a for _, a in u) == 0
    # Exactly sum F = sum F^2 = k before any interval evaluation.
    t = iv.sqrt(iv.mpf(k * (n - k)) / (n * norm))
    F = [(i, iv.mpf(k) / n + t * a) for i, a in u]
    assert all(0 < x < iv.sqrt(box) for i, x in F)
    assert k in sum(x for _, x in F) and k in sum(x * x for _, x in F)
    peak = extrema([x for _, x in F])[1]
    (co, dc), (si, ds) = prev.roots(p)
    values = [(i, *prev.fixed(v)) for i, v in F]
    unit = prev.B
    err = sum(d * unit + abs(a) * max(dc, ds) for _, a, d in values)
    err2 = sum(d for _, _, d in values) * (2 * k * unit + sum(d for _, _, d in values))
    sums = [0] * p
    for i, a, _ in values:
        for l, b, _ in values:
            sums[(i + l) % p] += a * b
    low, high = extrema([iv.mpf([s - err2, s + err2]) / unit**2 for s in sums])
    if not control:
        assert low < 1 and high > 7
    if (p, j, box) == (3121, 2, 7):
        assert (prev.box(peak), prev.box(low), prev.box(high)) == (
            2453631,
            207143,
            12820430,
        )

    def strip(u):
        return iv.mpf([u - err, u + err]) / unit**2

    L = iv.mpf(k * (p - k)) / (p - 1)
    tau = iv.sqrt(p) / (2 * L) if j == 1 else 1 / iv.sqrt(14)
    if j == 3:
        tau = 0
    n = (p - 1) // 2
    score = iv.mpf(0)
    for h in range(1, n + 1):
        a = strip(sum(x * co[i * h % p] for i, x, _ in values))
        b = strip(sum(x * si[i * h % p] for i, x, _ in values))
        z = (a * a + b * b) / L - 1
        if j == 2:
            z = abs(z)
        elif pow(h, n, p) != 1:
            z = -z
        score += (z - tau) ** 2
    eta = iv.sqrt(score / n)
    if control:
        if p in (53, 61):
            assert eta < iv.mpf("1e-7")
            return 0
        return prev.box(eta)
    print(
        p,
        j,
        box,
        prev.box(eta),
        prev.box(peak),
        prev.box(low),
        prev.box(high),
        flush=True,
    )
    return prev.box(eta)


if __name__ == "__main__":
    assert __debug__
    rows = json.loads(
        Path(__file__).with_name("physical_island.json").read_text("ascii")
    )
    assert [r[:4] for r in rows] == [
        [p, k, j, b] for p, k in pairs for j in range(3) for b in [7, 16]
    ]
    table = [check(row) for row in rows]
    assert min(table) > 10000
    path = Path(__file__).resolve().parents[2] / "papers" / "barriers" / "barriers.tex"
    if path.is_file():
        paper = path.read_text(encoding="utf8")
        for n, (p, k) in enumerate(pairs):
            line = [p, k] + [table[n * 6 + i] for i in (0, 2, 4, 1, 3, 5)]
            assert "&".join(map(str, line)) + r"\\" in paper
    print(
        "PASS island profiles, equalities, caps, spectral distances and range extrema"
    )
