"""Interval checks on positive profiles. Data are 10^-12 angles and centered z offsets."""

import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

import verify_q2_torus as cert
from mpmath import iv

iv.dps = 50
cert.B = 10**22
I = cert.I
pairs = cert.PAIRS + [(1993, 84)]


def check(row):
    p, k, j, eps, angles, extra = row
    n = (p - 1) // 2
    assert len(angles) == n and len(extra) == (n if eps else 0)
    assert all(type(i) is int for i in angles + extra)
    assert p % 8 == 1 and all(p % i for i in range(2, isqrt(p) + 1))
    assert 7 * (p - 1) == 2 * k * (k - 1)
    L = I(Q(2 * k - 7, 2))
    t = [iv.mpf(i) / 10**12 for i in angles]
    total = sum(extra)
    e = (
        [iv.mpf(i * n - total) / (n * 10**12) for i in extra]
        if extra
        else [iv.mpf(0)] * n
    )
    assert not eps or sum(x * x for x in e) < I(Q(eps, 100) ** 2 * n)
    chi = [1 if pow(i, n, p) == 1 else -1 for i in range(1, n + 1)]
    tau = iv.sqrt(p) / (2 * L) if j else 1 / iv.sqrt(14)
    z = [1 + tau * c + x for c, x in zip(chi, e)]
    assert all(x > 0 for x in z) and n in sum(z)
    a = [iv.sqrt(L * x) for x in z]
    F = [
        (k + x) / p
        for x in cert.synthesis(
            p, [(b * iv.cos(v), b * iv.sin(v)) for b, v in zip(a, t)]
        )
    ]
    r = [
        (k * k + x) / p
        for x in cert.synthesis(
            p, [(L * b * iv.cos(2 * v), L * b * iv.sin(2 * v)) for b, v in zip(z, t)]
        )
    ]
    assert k in sum(F) and k in sum(x * x for x in F) and k * k in sum(r)
    assert all(x > 0 for x in F)

    def peak(h):
        i = max(range(p), key=lambda j: h[j].a)
        assert all(i == j or h[i].a > h[j].b for j in range(p))
        return i

    i = peak(F)
    b = peak(r)
    assert i == b == 0 and r[b] > 8 and F[i] ** 2 > 7
    if not eps:
        assert 2 * F[i] ** 2 > k + 7
    assert r[b] > F[i] ** 2
    height = k - F[i] ** 2
    assert F[i] * height < 4 * (k - F[i]) + L * I(Q(eps, 100)) * iv.sqrt(height)
    low = iv.mpf([min(x.a for x in r), min(x.b for x in r)])
    assert r[b] - 7 > 1 - low
    stats = [
        r[b],
        r[b] - 7,
        low,
        F[i],
        sum(x**3 for x in F),
        sum(x**4 for x in F),
        sum(x * y for x, y in zip(F, r)),
    ]
    floors = [cert.box(v, 1000) for v in stats]
    print(p, j, eps, i, b, *floors, flush=True)
    return floors


if __name__ == "__main__":
    assert __debug__
    rows = json.loads(Path(__file__).with_name("cone_range.json").read_text("ascii"))
    assert [r[:4] for r in rows] == [
        [p, k, j, e] for p, k in pairs for j in (0, 1) for e in (0, 1, 5)
    ]
    paper = Path(__file__).resolve().parents[2] / "papers" / "barriers" / "barriers.tex"
    text = paper.read_text(encoding="utf-8") if paper.is_file() else None
    for row in rows:
        floors = check(row)
        if text is not None:
            p, _, j, e = row[:4]
            label = r"\mathrm{II}" if j else r"\mathrm{I}"
            assert "&".join(map(str, [p, label, e, *floors])) + r"\\" in text
    print("PASS positive cone, range extrema and moments")
