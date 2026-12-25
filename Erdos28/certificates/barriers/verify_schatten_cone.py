"""Exact Gram trace and cone checks. Run with python -B."""

from fractions import Fraction as Q
from math import isqrt

import verify_q2_torus as prev
from mpmath import iv

iv.dps = 50
prev.B = 10**22
I, old = prev.I, prev.old


def witnesses():
    tbl = old.table("verify_barriers_conservation.py", "WIT_5")
    tbl.update(old.table("verify_barriers_r11_r18.py", "WITNESSES"))
    return list(tbl.items()) + [
        (m, old.table("verify_barriers_closure.py", "A" + str(m))) for m in (103, 133)
    ]


def trace(m, A):
    k = len(A)
    A = sorted(A)
    h, _, _ = old.signals(m, A)
    order = sorted(range(m), key=lambda t: h[t].a, reverse=True)
    assert h[order[k - 1]].a > h[order[k]].b
    S = order[:k]
    L = I(Q(k * (m - k), m - 1))
    co = [iv.cos(2 * iv.pi * i / m) for i in range(m)]
    si = [iv.sin(2 * iv.pi * i / m) for i in range(m)]

    def fft(X, j):
        return sum(co[i * j % m] for i in X), -sum(si[i * j % m] for i in X)

    b = []
    for j in range(1, (m + 1) // 2):
        u, v = fft(A, j)
        r, t = fft(S, j)
        norm = iv.sqrt(u**2 + v**2)
        if norm.a > 0:
            u, v = u / norm, v / norm
        else:
            u, v = iv.mpf(1), iv.mpf(0)  # zeros tested by old.signals
        x = (norm - iv.sqrt(L)) ** 2
        y = (r - u * iv.sqrt(L)) ** 2 + (t - v * iv.sqrt(L)) ** 2
        b.append(iv.mpf([min(x.a, y.a), min(x.b, y.b)]) / m)
    P = [2 * sum(v * co[i * j % m] for j, v in enumerate(b, 1)) / k for i in range(m)]
    mat = [[P[(i - j) % m] for j in A] for i in A]
    sq = [[sum(x * y for x, y in zip(a, b)) for b in mat] for a in mat]
    ans = []
    for t, q in [(3, mat), (4, sq)]:
        total = sum(a * b for row1, row2 in zip(q, sq) for a, b in zip(row1, row2))
        diag = k * P[0] ** t
        assert diag > 0
        ratio = (total - diag) / diag
        ans.append(prev.box(ratio, 1000))
    assert set(S) == set(A)
    distinct = sum(
        mat[i][j] * mat[j][l] * mat[l][i]
        for i in range(k)
        for j in range(k)
        for l in range(k)
        if len({i, j, l}) == 3
    )
    ans.append(int((1000 * distinct / (k * P[0] ** 3)).a) - int(distinct.b < 0))
    assert ans[-1] < 1000 * distinct / (k * P[0] ** 3) < ans[-1] + 1
    print("Gram", m, k, len(set(A) - set(S)), ans)
    return ans


def synthetic(t):
    # Quotient profile from a cyclic difference set, optimal flat body correction.
    h = t * t + t + 1
    m = h * (14 * t * t * h + 1)
    k = 7 * t * h
    L = I(Q(k * (m - k), m - 1))
    peak = h * h * t / L
    body = (m - 1 - (h - 1) * peak) / (m - h)
    assert 0 < body < 1 < peak
    b = L * (iv.sqrt(peak) - 1) ** 2 / m
    c = L * (iv.sqrt(body) - 1) ** 2 / m
    # P = cm I + (b-c)h J_block - b J. Use a two-class quotient.
    U = t + 1
    V = h - U
    d = 7 * t - U
    a = d + h
    assert a * U + d * V == k

    def block(q):
        return c * m + (b - c) * h * q

    # Unscaled trace ratios.
    z, w = block(a) - b * U * a, block(d) - b * V * d
    det = z * w - b**2 * U * V * a * d
    tr = [2, z + w]
    ans = []
    for j in range(2, 5):
        tr.append((z + w) * tr[-1] - det * tr[-2])
        tot = (
            (k - h) * (m * c) ** j
            + (U - 1) * block(a) ** j
            + (V - 1) * block(d) ** j
            + tr[-1]
        )
        diag = k * ((h - 1) * b + (m - h) * c) ** j
        if j == 2:
            two = (tot - diag) / diag
        if j == 3:
            three = prev.box((tot - diag) / diag - 3 * two, 1)
        if j > 2:
            ans.append(prev.box((tot - diag) / diag, 1))
    print("synthetic", t, ans, three)
    return ans


def local(r, B):
    q = (r - 2) * (r - 6)
    return (q * (q + 4) - (6 * q + 15) * B) ** 2 + ((r - 4) * q * (1 - B)) ** 2


def cone(p, k, j, angles=None, pos=False):
    assert all(p % i for i in range(2, isqrt(p) + 1))
    assert p % 8 == 1 and 7 * (p - 1) == 2 * k * (k - 1)
    N = (p - 1) // 2
    L = I(Q(2 * k - 7, 2))
    tau = iv.sqrt(p) / (2 * L) if j else 1 / iv.sqrt(14)
    if angles is None:
        x, y = iv.sqrt(L * (1 + tau)), iv.sqrt(L * (1 - tau))
        a, b = (x + y) / 2, (x - y) / 2
        F0 = (k + (p - 1) * a) / p
        E = local(iv.mpf(k), F0)
        for sign in [-1, 1]:
            F = (k - a + sign * iv.sqrt(p) * b) / p
            r = I(Q(7, 2)) + sign * L * tau / iv.sqrt(p)
            assert 0 < F < 1 < F0
            E += N * local(r, F)
        print(
            "Dirac",
            p,
            j,
            prev.box((k - a - iv.sqrt(p) * b) / p),
            prev.box(F0),
            prev.box(E / k, 1),
        )
        return
    assert len(angles) == N and all(type(x) is int for x in angles)
    t = [iv.mpf(x) / 10**12 for x in angles]
    z = [L * (1 + tau * (1 if pow(i, N, p) == 1 else -1)) for i in range(1, N + 1)]
    F = [
        (k + x) / p
        for x in prev.synthesis(
            p, [(iv.sqrt(c) * iv.cos(u), iv.sqrt(c) * iv.sin(u)) for c, u in zip(z, t)]
        )
    ]
    psi = [(iv.cos(2 * u), iv.sin(2 * u)) for u in t]
    r = [
        (k * k + x) / p
        for x in prev.synthesis(p, [(c * a, c * b) for c, (a, b) in zip(z, psi)])
    ]
    assert k in sum(F) and k in sum(a * a for a in F)
    if pos:
        assert all(x > 0 for x in F) and max(x.a for x in r) > 7
        h = [x / iv.sqrt(p) for x in prev.synthesis(p, psi)]
        scores = [
            I(Q(p - 1, p)) - s * s / (i * (p - i))
            for i, s in enumerate(list(old.top_sums(h))[:-1], 1)
        ]
        loss = iv.mpf([min(x.a for x in scores), min(x.b for x in scores)])
        E = sum(local(x, F[(n * ((p + 1) // 2)) % p]) for n, x in enumerate(r)) / k
        print("extra", p, j, prev.box(loss), prev.box(E, 1))
    else:
        assert all(1 < x < 7 for x in r)
        neg = [iv.mpf([max(0, -x.b), max(0, -x.a)]) for x in F]
        n2 = sum(x * x for x in neg) / k
        peak = iv.mpf([max(x.a for x in neg), max(x.b for x in neg)])
        print("range", p, j, prev.box(n2), prev.box(peak))


def exchange(m, A):
    # Deliberately perturb the optimizer to test both exchange blocks.
    k = len(A)
    V = sorted(A)[:3]
    W = sorted(set(range(m)) - set(A))[:3]
    l = len(V)
    co = [iv.cos(2 * iv.pi * i / m) for i in range(m)]
    si = [iv.sin(2 * iv.pi * i / m) for i in range(m)]

    def freq(X, j):
        return sum(co[i * j % m] for i in X), sum(si[i * j % m] for i in X)

    def dot(x, y):
        return sum(a * b for a, b in zip(x, y))

    def mul(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[1] * y[0] + x[0] * y[1])

    def moments(a, h, j):
        z, H, J = dot(a, a), dot(h, h), dot(j, j)
        return [
            z * H,
            dot(mul(a, a), mul(h, h)),
            z * J,
            dot(mul(a, a), mul(j, j)),
            z * dot(h, j),
            dot(mul(a, a), mul(h, j)),
            z * dot(a, h),
            H**2,
            H * J,
            H * (dot(a, h) - H),
        ]

    P = [0] * 10
    for i in range(1, (m + 1) // 2):
        for index, val in enumerate(moments(*(freq(X, i) for X in (A, V, W)))):
            P[index] += 2 * val
    dc = moments((k, 0), (l, 0), (l, 0))
    delta, R = old.counts(m, A, A, -1), old.counts(m, A, A, 1)
    D = old.counts(m, V, V, -1)

    def pair(X, Y):
        return [
            sum(C[(i + s * j) % m] for i in X for j in Y)
            for C, s in [(delta, -1), (R, 1)]
        ]

    val = (
        pair(V, V)
        + pair(W, W)
        + pair(V, W)
        + [
            pair(A, V)[0],
            dot(D, D),
            dot(D, old.counts(m, W, W, -1)),
            dot(D, old.counts(m, set(A) - set(V), V, -1)),
        ]
    )
    assert all(m * y - z in x for x, y, z in zip(P, val, dc, strict=True))


if __name__ == "__main__":
    import json
    from pathlib import Path

    assert __debug__
    old.adversaries()
    for t in (3, 7, 17, 31):
        synthetic(t)
    assert len(witnesses()) == 10
    for m, A in witnesses():
        exchange(m, A)
        trace(m, A)
    keys = [(p, k, j) for p, k in prev.PAIRS + [(1993, 84)] for j in (0, 1)]
    for key in keys:
        cone(*key)
    for pos, name in enumerate(["negative_angles.json", "positive_angles.json"]):
        rows = json.loads(Path(__file__).with_name(name).read_text("ascii"))
        assert [tuple(r[:3]) for r in rows] == [
            k for k in keys if not pos or k[0] not in ([233, 1153] if k[2] else [881])
        ]
        for row in rows:
            cone(*row, pos=pos)
    print("PASS Schatten traces and signed cone tests")
