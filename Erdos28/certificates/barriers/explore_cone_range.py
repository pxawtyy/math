"""Exploratory L-BFGS for the positive cone. Run from an empty scratch directory.
Use python -B explore_cone_range.py 7. The final two seeds warm-start
from exact positive candidates and from earlier signed range witnesses.
Seeds 0 and 1 use the initial short schedules."""

import json
import sys
from pathlib import Path

import numpy as np
from explore_negative_cone import PAIRS
from scipy.optimize import minimize


def run(p, k, j, eps, both, seed, start=None):
    n = (p - 1) // 2
    L = k - 3.5
    signs = np.array([1 if pow(i, n, p) == 1 else -1 for i in range(1, n + 1)])
    base = 1 + (np.sqrt(p) / (2 * L) if j else 1 / np.sqrt(14)) * signs
    rng = np.random.default_rng(1317 + seed)
    t = rng.normal(0, [0.32, 0.85, 0.65, 0.46][seed % 4], n) if start is None else start
    if eps:
        t = np.r_[t, np.zeros(n)]

    def fields(x):
        z = base
        if eps:
            w = x[n:]
            z = base + w - w.mean()
        a = np.sqrt(L * z) * np.exp(1j * x[:n])
        f = np.fft.irfft(np.r_[k, a], n=p)
        r = np.fft.irfft(np.r_[k * k, a * a], n=p)
        return z, a, f, r

    def obj(x, pen):
        z, a, f, r = fields(x)
        # log-sum-exp on either the ceiling or both walls
        y = np.r_[r - 7, 1 - r] if both else r
        top = y.max()
        w = np.exp(12 * (y - top))
        val = top + np.log(w.sum()) / 12
        w /= w.sum()
        if both:
            w = w[:p] - w[p:]
        u = np.minimum(f - 0.00003, 0)
        val += pen * (u @ u)
        u *= 2 * pen
        D = np.fft.rfft(u)[1:] * a.conj() + 2 * np.fft.rfft(w)[1:] * (a * a).conj()
        grad = 2 * D.imag / p
        if eps:
            dz = z - base
            norm = np.linalg.norm(dz) / np.sqrt(n)
            e = max(0, norm - eps * (0.999 if seed in (0, 1) else 0.984))
            val += pen * e * e
            g = D.real / (z * p) + 2 * pen * e * dz / (n * max(norm, 1e-10))
            grad = np.r_[grad, g - g.mean()]
        return val, grad

    best = None
    schedule = [
        (25, 140),
        (450, 110),
        (6500, 120),
        (120000, 150),
        (2000000, 180),
        (100000000, 95),
    ]
    if seed in (0, 1):
        schedule = [(15, 120), (180, 100), (3000, 120), (80000, 130), (4000000, 160)]
    if seed == 5 and eps:
        schedule = [(10000, 200), (80000, 240), (1200000, 180), (100000000, 180)]
    for pen, steps in schedule:
        t = minimize(
            obj,
            t,
            jac=True,
            args=(pen,),
            method="L-BFGS-B",
            bounds=None if not eps else [(None, None)] * n + [(-0.34, 0.34)] * n,
            options={"maxiter": steps, "ftol": 1e-14, "maxcor": 10},
        ).x
        z, _, f, r = fields(t)
        if f.min() > 1e-9 and (
            not eps or np.linalg.norm(z - base) / np.sqrt(n) < eps - 1e-9
        ):
            score = max(r.max() - 7, 1 - r.min()) if both else r.max()
            if best is None or score < best[0]:
                best = (score, t[:n].copy(), z - base, f, r)
    return best


if __name__ == "__main__":
    out = Path("cone_runs")
    out.mkdir(exist_ok=True)
    for seed in range(
        int(sys.argv[2]) if len(sys.argv) > 2 else 0,
        int(sys.argv[1]) if len(sys.argv) > 1 else 2,
    ):
        for p, k in PAIRS:
            for j in (0, 1):
                for both in (0, 1):
                    start = None
                    if seed == 5:
                        opts = [
                            json.loads(path.read_text())
                            for path in out.glob(f"{p}-{j}-*-0-*.json")
                        ]
                        start = (
                            np.array(min(opts, key=lambda v: v[0] + 7 * v[1][3])[1][5])
                            / 10**12
                        )
                    if seed == 6:
                        pool = json.loads(
                            Path(__file__).with_name("negative_angles.json").read_text()
                        )
                        start = (
                            np.array(
                                next(row[3] for row in pool if row[:3] == [p, k, j])
                            )
                            / 10**12
                        )
                    for eps in (1, 5) if seed == 5 else (0, 1, 5):
                        ans = run(p, k, j, eps / 100, both, seed, start)
                        if ans is None:
                            print("miss", p, j, both, eps, seed, flush=True)
                            continue
                        score, t, dz, f, r = ans
                        if not eps:
                            start = t
                        print(
                            p,
                            j,
                            both,
                            eps,
                            seed,
                            *(
                                round(v, 6)
                                for v in [f.min(), f.max(), r.min(), r.max(), score]
                            ),
                            flush=True,
                        )
                        row = [
                            p,
                            k,
                            j,
                            both,
                            eps,
                            [round(z * 10**12) for z in t],
                            [round(z * 10**12) for z in dz] if eps else [],
                        ]
                        (out / f"{p}-{j}-{both}-{eps}-{seed}.json").write_text(
                            json.dumps([score, row])
                        )

    # Pool successful starts across both objectives. Eligibility for a larger
    # radius includes every point from a smaller radius.
    pool = [json.loads(path.read_text()) for path in out.glob("*.json")]
    winners = []
    for p, k in PAIRS:
        for j in (0, 1):
            for e in (0, 1, 5):
                opts = [
                    (v, x) for v, x in pool if x[0] == p and x[2] == j and x[4] <= e
                ]
                if not opts:
                    continue
                _, x = min(opts, key=lambda r: r[0] + 7 * r[1][3])
                winners.append(
                    [p, k, j, e, x[5], x[6] or ([0] * len(x[5]) if e else [])]
                )
    if len(winners) == 30:
        Path("cone_range_search.json").write_text(json.dumps(winners))
