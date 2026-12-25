"""Numerical search only. No binary loss or coupled budget in the objectives."""

import sys
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

PAIRS = [(233, 29), (673, 49), (881, 56), (1153, 64), (1993, 84)]


def run(p, k, j, seed):
    N = (p - 1) // 2
    L = k - 3.5
    tau = np.sqrt(p) / (2 * L) if j else 1 / np.sqrt(14)
    amp = np.sqrt(
        L
        * (
            1
            + tau * np.array([1 if pow(i, N, p) == 1 else -1 for i in range(1, N + 1)])
        )
    )

    def signal(t):
        a = amp * np.exp(1j * t)
        return a, np.fft.irfft(np.r_[k, a], n=p), np.fft.irfft(np.r_[k * k, a * a], n=p)

    def obj(t, pen):
        a, f, r = signal(t)
        u = np.minimum(0, f)
        v = r - r.clip(1.003, 6.997)
        val = u @ u / k + pen * (v @ v) / p
        grad = (
            4
            / p
            * (
                np.fft.rfft(u)[1:] * a.conj() / k
                + 2 * pen * np.fft.rfft(v)[1:] * (a * a).conj() / p
            ).imag
        )
        return val, grad

    rng = np.random.default_rng(891 + seed)
    if not seed:
        t = np.zeros(N)
    elif seed % 3 == 1:
        t = np.angle(np.fft.rfft((rng.random(p) < k / p).astype(int))[1:])
    elif seed % 3 == 2:
        t = rng.uniform(-np.pi, np.pi, N)
    else:
        t = rng.normal(0, 1, N)
    for pen in [0, 0.03, 0.5, 10, 500]:
        if pen == 0.03 and seed == 0:
            t += rng.normal(0, 0.6, N)
        t = minimize(
            obj,
            t,
            jac=True,
            method="L-BFGS-B",
            args=(pen,),
            options={"maxiter": 240, "ftol": 1e-13, "gtol": 1e-11, "maxcor": 10},
        ).x
        if pen in (0, 500):
            _, f, r = signal(t)
            print(
                p,
                k,
                j,
                seed,
                int(pen),
                *(f"{v:.10g}" for v in (obj(t, 0)[0], -min(f), max(f), min(r), max(r))),
                flush=True,
            )
            if (
                pen and min(r) > 1 and max(r) < 7 or not pen and seed and min(f) > 0
            ) and "--save" in sys.argv:
                np.save(Path(f"neg-{p}-{j}-{seed}-{int(pen)}.npy"), t)


if __name__ == "__main__":
    for seed in range(int(sys.argv[1]) if len(sys.argv) > 1 else 4):
        for p, k in PAIRS:
            for j in (0, 1):
                run(p, k, j, seed)
