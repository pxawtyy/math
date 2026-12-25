"""Exploratory constrained searches, never imported by the verifier.
python -B explore_e16.py A --p 1153     # minimize E16 at both loss cutoffs
python -B explore_e16.py B              # positivity, no upper box, 3 starts
Use --cold to start A from the older locked-budget phases or random phases.
By default A resumes from e16_angles.json for the matching row and cutoff.
Output order after mode/p/variant/budget/limit-or-seed:
loss, E16, budget ratio, r min/max, folding residual, F min/max, negative energy/k.
A negative F minimum disqualifies a B iterate. The penalties cannot prove infeasibility.
"""

import argparse
import numpy as np
import json
from scipy.optimize import minimize, root
from pathlib import Path

C = Path(__file__).resolve().parent
warm = json.loads((C / "e16_angles.json").read_text())
cases = json.loads((C / "locked_budget.json").read_text())[:8] + [
    [1993, 84, i, None, []] for i in (0, 1)
]


def run(row, mode, seed, cold=False):
    p, k, ex, _, nums = row
    rng = np.random.default_rng(412 + seed)
    N = (p - 1) // 2
    L = k - 3.5
    mu = k * k / p
    cap = 73 * k - 48
    jj = np.arange(1, N + 1)
    j = np.minimum(2 * jj, p - 2 * jj) - 1
    sg = np.sign(p - 4 * jj)
    rev = np.argsort(j)
    chi = np.array([1 if pow(i, N, p) == 1 else -1 for i in range(1, N + 1)])
    tau = np.sqrt(p) / (2 * L) if ex else 1 / np.sqrt(14)
    z = 1 + chi * tau
    ed = (p - 1) * ((L * tau) ** 2 / p - 0.25)
    w = z * np.sqrt(z[j])
    amp = np.sqrt(L * z)
    db = np.arange(p) * ((p + 1) // 2) % p
    two = np.arange(p) * 2 % p
    ns = np.arange(1, p)

    def obj(t, wd, we, wp, wr, wb, wf, lim, how="normal"):
        om = np.exp(1j * t / 2)
        psi = om * om
        h = np.fft.irfft(np.r_[0.0, psi], n=p, norm="ortho")
        r = mu + L * np.fft.irfft(np.r_[0.0, psi * z], n=p)
        F = np.fft.irfft(np.r_[k, amp * om], n=p)
        B = F[db]
        x = r - 4
        q = x * x - 4
        G = q * (q + 4)
        E = G - 45 * B
        budget = (q @ q + 4 * ed + E @ E / 48) / cap
        D = G - (6 * q + 15) * B
        V = x * q * (1 - B)
        e16 = (D @ D + V @ V) / k
        bad = r - np.clip(r, 1.02, 6.98)
        neg = np.minimum(B, 0)
        order = np.argsort(h)
        cs = np.cumsum(h[order])[:-1]
        a = (cs * cs / (ns * (p - ns))).argmax() + 1
        err = h.copy()
        err[order[:a]] -= cs[a - 1] / a
        err[order[a:]] += cs[a - 1] / (p - a)
        d = err @ err / p
        phase = t - sg * t[j] / 2
        f = w @ np.cos(phase) / np.sqrt(N)
        u = -w * np.sin(phase) / np.sqrt(N)
        gf = u - (sg * u)[rev] / 2
        if how == "info":
            return np.array(
                [d, e16, budget, r.min(), r.max(), f, F.min(), F.max(), neg @ neg / k]
            )
        if how == "fold":
            return f, gf

        def grad(dr, dB):
            return (
                2 * L * z / p * (np.fft.rfft(dr)[1:] * psi.conj()).imag
                + amp / p * (np.fft.rfft(dB[two])[1:] * om.conj()).imag
            )

        rb = 4 * x * q + E * (2 * q + 4) * x / 12
        bb = -45 * E / 24
        if how == "jac":
            return np.array([budget - 1, f]), np.array([grad(rb, bb) / cap, gf])
        ds, dd = (d, 1) if lim <= 0 else (max(0, d - lim) ** 2, 2 * max(0, d - lim))
        beta = budget - 1 if wb < 0 else max(0, budget - 0.999)
        cost = (
            wd * ds
            + we * e16 / 300
            + wp * (neg @ neg) / k
            + wr * (bad @ bad) / p
            + abs(wb) * beta**2
            + wf * f * f / N
        )
        dr = 2 * wr * bad / p + 2 * abs(wb) * beta * rb / cap
        dB = 2 * wp * neg / k + 2 * abs(wb) * beta * bb / cap
        if we:
            dr += (
                2
                * we
                / (300 * k)
                * (D * (2 * q + 4 - 6 * B) * 2 * x + V * (3 * q + 8) * (1 - B))
            )
            dB -= 2 * we / (300 * k) * (D * (6 * q + 15) + V * x * q)
        g = grad(dr, dB) + 2 * wf * f * gf / N
        g += 4 * wd * dd / p * (np.fft.rfft(err, norm="ortho")[1:] * psi.conj()).imag
        return cost, g

    def calc(t, key="info"):
        return obj(t, 1, 1, 1, 1, 1, 1, 0, key)

    def solve(t, stages):
        for steps, args in stages:
            res = minimize(
                obj,
                t,
                args=args,
                jac=True,
                method="L-BFGS-B",
                options={"maxiter": steps, "ftol": 2e-13, "maxcor": 14, "gtol": 1e-9},
            )
            t = res.x
        return t

    if nums:
        t = np.array(nums) * 1e-13
    else:
        t = rng.uniform(-2 * np.pi, 2 * np.pi, N)
        t = solve(t, [(160, (1, 0, 0, 0.2, 0.08, 1, 0)), (170, (1, 0, 0, 5, 1, 3, 0))])
    if seed and mode == "B":
        t += rng.normal(0, 0.03, N)
        if mode == "B":
            t = 2 * np.angle(np.fft.rfft((rng.random(p) < k / p) * 1.0)[1:])
    if mode == "A":
        for lock in (0, 1):
            cur = t.copy()
            for limit in (0.117, 0.06):
                cur = t.copy()
                lam = limit - 0.0004
                if not cold:
                    offset = 2 * next(
                        i for i, r0 in enumerate(cases) if r0[:3] == row[:3]
                    )
                    cur = np.array(warm[offset + int(limit > 0.06)][-1]) * 1e-13
                cur = solve(
                    cur,
                    [
                        (150, (600, 1, 0, 20, -lock * 3, 10, lam)),
                        (300, (2000, 1, 0, 300, -20 * lock, 50, lam)),
                        (370, (30000, 1, 0, 4000, -300 * lock, 400, lam)),
                        (300, (400000, 1, 0, 50000, -3000 * lock, 5000, lam)),
                    ],
                )
                v = cur.copy()
                for repeat in range(5):
                    if lock:
                        err, J = calc(v, "jac")
                        v -= J.T @ np.linalg.solve(J @ J.T, err)
                    else:
                        f, gf = calc(v, "fold")
                        v -= gf * f / (gf @ gf)
                if lock:
                    _, J = calc(v, "jac")
                    piv = np.unravel_index(
                        np.abs(np.outer(J[0], J[1]) - np.outer(J[1], J[0])).argmax(),
                        (N, N),
                    )
                    ix = list(piv)

                    def fun(dx):
                        v[ix] = dx
                        val, J = calc(v, "jac")
                        return val, J[:, ix]

                    sol = root(fun, v[ix], jac=True, tol=1e-12)
                    v[ix] = sol.x
                else:
                    i = abs(calc(v, "fold")[1]).argmax()
                    ix = [i]
                    for a1 in range(6):
                        f, gf = calc(v, "fold")
                        v[i] -= f / gf[i]
                info = calc(v)
                print(
                    mode, p, ex, lock, limit, *(round(x, 6) for x in info), flush=True
                )
                if (
                    info[0] < limit
                    and info[3] > 1
                    and info[4] < 7
                    and abs(info[5]) < 1e-9
                    and (not lock or abs(info[2] - 1) < 1e-9)
                ):
                    print("Numerical A candidate, not certified")
    else:
        for lock in (0, 1):
            v = t.copy()
            if seed == 2:
                for it in range(150):
                    F = np.fft.irfft(np.r_[k, amp * np.exp(1j * v / 2)], n=p)
                    v = 2 * np.angle(np.fft.rfft(F.clip(0))[1:])
            v = solve(
                v,
                [
                    (200, (1, 0, 1, 1, lock * 0.1, 0, 0)),
                    (350, (1, 0, 10, 12, lock, 0, 0)),
                    (500, (1, 0, 1000, 1000, lock * 100, 0, 0)),
                    (300, (1, 0, 1e5, 1e5, lock * 1e4, 0, 0)),
                ],
            )
            info = calc(v)
            print(mode, p, ex, lock, seed, *(round(x, 6) for x in info), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["A", "B"])
    parser.add_argument("--p", type=int, choices=sorted({r0[0] for r0 in cases}))
    parser.add_argument("--cold", action="store_true")
    args = parser.parse_args()
    for seed in range(3 if args.mode == "B" else 1):
        for row in cases:
            if args.p is None or row[0] == args.p:
                run(row, args.mode, seed, args.cold)
