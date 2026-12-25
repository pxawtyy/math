"""Exploration only. Run from a scratch directory. No phase initialization."""

import json
from pathlib import Path

import numpy as np
from scipy.fft import irfft, rfft
from verify_schatten_cone import witnesses

pairs = [(233, 29), (673, 49), (881, 56), (1153, 64), (1993, 84), (3121, 105)]


def project(y, k, cap):
    # Projection to a sphere in a hyperplane, with active upper/lower faces.
    # Sort once and solve both moment equations on each trial free face.
    z = np.sort(y)[::-1]
    c = np.r_[0, z.cumsum()]
    d = np.r_[0, (z * z).cumsum()]
    for h in range(1 + int(k / cap**2)):
        s = k - h * cap
        ss = k - h * cap**2
        if ss <= 0:
            break
        low = h + int(s * s / ss) + 1
        hi = len(y)
        if low > hi:
            break
        while low < hi:
            i = (low + hi) // 2
            n = i - h
            f = c[i] - c[h]
            if n * (d[i] - d[h]) - f * f > (n * ss - s * s) * ((f - n * z[i]) / s) ** 2:
                low = i + 1
            else:
                hi = i
        n = low - h
        f = c[low] - c[h]
        var = n * (d[low] - d[h]) - f * f
        if var <= 0:
            continue
        a = np.sqrt((n * ss - s * s) / var)
        b = (s - a * f) / n
        if a * z[h] + b <= cap + 1e-10 and (not h or a * z[h - 1] + b >= cap - 1e-10):
            v = (a * y + b).clip(0, cap)
            if abs(v.sum() - k) < 1e-7 and abs(v @ v - k) < 1e-7:
                return v
    raise ArithmeticError("face")


def starts(p, k):
    rng = np.random.default_rng(8000 + p)
    for s in range(2):
        a = np.zeros(p)
        a[rng.choice(p, k, replace=False)] = 1
        yield (
            "smooth",
            0.86 * a
            + 0.07 * (np.roll(a, 1) + np.roll(a, -1))
            + rng.normal(0, 0.025, p),
        )
    for m, A in (witnesses()[2], witnesses()[4]):
        a = np.zeros(p)
        for i in range((k + len(A) - 1) // len(A)):
            for x in sorted(A):
                a[(round(x * p / m) + i * int(np.sqrt(p))) % p] += 1
        yield "lift", a + rng.normal(0, 0.035, p)
    # Greedy reduction of the squared difference discrepancies by swaps.
    A = set(rng.choice(p, k, replace=False))
    v = np.zeros(p)
    v[list(A)] = 1
    target = np.array([3 + int(pow(i, (p - 1) // 2, p) == 1) for i in range(p)])
    target[0] = k
    for _ in range(k):
        g = irfft(rfft(v) * (abs(rfft(v)) ** 2 - rfft(target)), n=p)
        i = (g - 1e6 * (1 - v)).argmax()
        j = (g + 1e6 * v).argmin()
        v[i] = 0
        v[j] = 1
    yield "difference", v + rng.normal(0, 0.015, p)
    yield "random", rng.exponential(0.30, p)


def solve(y, k, cap, tau, chi, steps=260):
    p = len(y)
    L = k * (p - k) / (p - 1)
    v = project(y, k, cap)
    w = v.copy()
    best = np.inf
    rate = 0.32
    for i in range(steps):
        a = rfft(v)
        r = abs(a) ** 2 / L - 1
        r[0] = 0
        if chi is None:
            r -= tau * np.sign(r)
        else:
            r[1:] -= tau * chi
        score = (r @ r) * 2 / (p - 1)
        if score < best:
            best = score
            ans = v
        grad = irfft(a * r, n=p)
        z = v - rate * grad + (0.62 if i else 0) * (v - w)
        try:
            t = project(z, k, cap)
        except ArithmeticError:
            rate *= 0.5
            w = v
            continue
        w, v = v, t
        if i % 40 == 39:
            rate *= 0.88
    return best**0.5, ans


def refine(v, k, cap, tau, chi):
    """Monotone restarted acceleration in physical coordinates."""
    p = len(v)

    def grad(x):
        a = rfft(x)
        q = abs(a) ** 2 / (k * (p - k) / (p - 1)) - 1
        q[0] = 0
        if chi is None:
            q[1:] -= tau * np.where(q[1:] >= 0, 1, -1)
        else:
            q[1:] -= tau * chi
        return q @ q, irfft(a * q, n=p)

    score, g = grad(v)
    w = v
    rate = 0.16
    for it in range(450):
        mom = 0.75 if it % 50 else 0
        for attempt in range(14):
            try:
                z = project(v + mom * (v - w) - rate * g, k, cap)
            except ArithmeticError:
                rate *= 0.5
                continue
            a, h = grad(z)
            if a < score:
                w, v = v, z
                g = h
                gain = score - a
                score = a
                rate = min(0.46, rate * 1.07)
                break
            if mom:
                mom = 0
            else:
                rate *= 0.5
        else:
            break
        if gain < 1e-12 * score:
            break
    return (score * 2 / (p - 1)) ** 0.5, v


if __name__ == "__main__":
    rows = []
    for p, k in pairs:
        chi = np.array(
            [
                1 if pow(i, (p - 1) // 2, p) == 1 else -1
                for i in range(1, (p - 1) // 2 + 1)
            ]
        )
        seeds = list(starts(p, k))
        for j in range(3):
            tau = np.sqrt(p) / (2 * k - 7) if j == 1 else 1 / np.sqrt(14)
            choice = None
            for box in (7, 16):
                results = []
                for label, y in seeds:
                    score, v = solve(
                        y, k, np.sqrt(box) - 1e-6, tau, chi if j != 2 else None
                    )
                    results.append((score, label, v))
                for sc, label, v in sorted(results, key=lambda item: item[0])[:2]:
                    sc, v = refine(
                        v, k, np.sqrt(box) - 1e-6, tau, chi if j != 2 else None
                    )
                    results.append((sc, label, v))
                if choice is not None:
                    sc, label, v = choice
                    sc, v = refine(
                        v, k, np.sqrt(box) - 1e-6, tau, chi if j != 2 else None
                    )
                    results.append((sc, label, v))
                choice = min(results, key=lambda item: item[0])
                score, label, v = choice
                print(
                    p,
                    j,
                    box,
                    label,
                    f"{score:.8f}",
                    f"{v.max():.5f}",
                    *(round(x[0], 5) for x in results[:6]),
                    flush=True,
                )
                rows.append(
                    [
                        p,
                        k,
                        j,
                        box,
                        [[i, round(a * 10**13)] for i, a in enumerate(v) if a > 1e-10],
                    ]
                )
                Path("island_search.json").write_text(json.dumps(rows))
