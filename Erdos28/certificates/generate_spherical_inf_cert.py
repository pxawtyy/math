from fractions import Fraction
from pathlib import Path
import json
from legendre import compute_exact_Q_leg

here = Path(__file__).resolve().parent
c = json.loads((here / "seed.json").read_text())
q = compute_exact_Q_leg([Fraction(n, 10**7) for n in c["a_leg_num"]])
import numpy as np
from scipy.special import loggamma
from scipy.optimize import linprog


def F(s, x):
    z = 0.25 + 1j * x
    t = s[:, None]
    return np.exp(
        np.pi * t
        + np.log1p(np.exp(-2 * np.pi * t))
        - np.log(2 * np.pi)
        + loggamma(z)
        - loggamma(1 - z)
        + loggamma(0.5 - z + 1j * t)
        + loggamma(0.5 - z - 1j * t)
    )


def ga(t):
    return np.array(
        [
            (
                np.exp(-0.5 * ((t - a / 100) / (b / 100)) ** 2)
                + np.exp(-0.5 * ((t + a / 100) / (b / 100)) ** 2)
            )
            / (0.1 + (a / 100) ** 2)
            for a, b in c["gauss_specs_num"]
        ]
    ).T


s = np.arange(17 * 40 + 1) / 40
x = np.arange(26 * 30 + 1) / 30
A = ga(s) * s[:, None] ** 2 / 40
I = (1 / np.cosh(np.pi * s)) @ A
T = A.T @ F(s, x)
E = np.vstack([F(np.array([0]), x), T]).T / (30 * np.pi)
E[0] *= 0.5
v = np.array(c["c_g_num"]) / 1e6


def rows(t):
    B = (F(t, x) @ E).real
    B[:, 1:] += ga(t) * (t / 2 / np.tanh(np.pi * t))[:, None]
    P = (
        np.pi**2
        * np.polynomial.polynomial.polyval(4 * t * t, [float(i) for i in q])
        * 2
        * np.exp(-np.pi * t)
        / (1 + np.exp(-2 * np.pi * t))
    )
    return B[:, 0], B[:, 1:], P


from threadpoolctl import threadpool_limits
# Keep the initial dense sample reproducible across threaded BLAS runs.
limit=threadpool_limits(limits=1,user_api="blas")
t = np.unique(np.r_[np.arange(0.001, 16, 0.001), 1.59375])
R0, B, P = [np.concatenate(a) for a in zip(*(rows(b) for b in np.array_split(t, 64)))]
tt = np.exp(np.linspace(np.log(16), np.log(2000), 800))
rt, bt, pt = rows(tt)
gt = rt - bt @ v - pt
limit.restore_original_limits()
print("worst", tt[(gt * tt).argmin()])
g = R0 - P - B @ v


def minima(g):
    return np.where((g < np.roll(g, 1)) & (g < np.roll(g, -1)))[0]


idx = minima(g)
margin = np.where(tt < 100, 0.06, np.where(tt < 300, 0.27, 0.12)) / (2 * tt)
print("tail before", np.min(2 * tt * gt))
for i in range(20):
    # variables in micro units, minimize infinity norm
    r = linprog(
        np.r_[np.zeros(77), 1],
        np.vstack(
            [
                np.c_[bt, np.zeros(len(tt))],
                np.c_[B[idx], np.zeros(len(idx))],
                np.r_[-2 * I, 0],
                np.c_[np.eye(77), -np.ones(77)],
                np.c_[-np.eye(77), -np.ones(77)],
            ]
        ),
        np.r_[(gt - margin) * 1e6, g[idx] * 1e6 - 16 * R0[idx] - 2, 44, np.zeros(154)],
        bounds=[((-2000 - a) * 1e6, (2000 - a) * 1e6) for a in v] + [(0, None)],
    )
    if not r.success:
        raise ValueError(r.message)
    d = np.round(r.x[:-1], 3)
    h = g - B @ d / 1e6
    j = minima(h[: len(t)])
    j = j[(j > 1) & (j < len(t) - 2)]
    w = (h[j - 1] - h[j + 1]) / (2 * (h[j + 1] + h[j - 1] - 2 * h[j]))
    tx = t[j] + w * 0.001
    rr, bb, pp = rows(tx)
    gg = rr - pp - bb @ v
    hh = gg - bb @ d / 1e6
    print("local sample", hh.min(), tx[hh.argmin()])
    print(i, r.fun, h.min(), h.argmin(), -2 * I @ d)
    if np.min(h / R0) > 1.5e-5 and np.min(hh / rr) > 1.5e-5:
        break
    idx = np.r_[idx, len(g) + np.arange(len(rr))]
    B = np.vstack([B, bb])
    R0 = np.r_[R0, rr]
    g = np.r_[g, gg]
    idx = np.unique(np.r_[idx, minima(h)])
else:
    raise RuntimeError("no convergence")
c["c_g_num"] = [int(round(1000 * (a + b))) for a, b in zip(c["c_g_num"], d)]
print("tail after", min(2 * tt * (gt - bt @ d / 1e6)))
c["c_g_den"] = 10**9

from scipy.special import loggamma


def main():
    # Recheck the original six-direction LP proxy.

    # Exact rational (center, sigma) in units of 1/100 (all sigma >= 0.06)
    # Covers all critical spherical touchpoints: ~0.24, ~1.87-2.06, ~2.86, ~7.84, ~11.26
    gauss_specs_i100 = (
        [(k, 18) for k in range(15, 166, 15)]  # [0.15, 1.65] sig=0.18 (11)
        + [(k, 6) for k in range(170, 219, 4)]  # [1.70, 2.18] sig=0.06 (13)
        + [(k, 8) for k in range(225, 324, 7)]  # [2.25, 3.23] sig=0.08 (15)
        + [(k, 28) for k in range(340, 701, 30)]  # [3.40, 7.00] sig=0.28 (13)
        + [(k, 14) for k in range(720, 861, 14)]  # [7.20, 8.60] sig=0.14 (11)
        + [(k, 28) for k in range(890, 1281, 30)]  # [8.90, 12.80] sig=0.28 (14)
    )
    Nb = len(gauss_specs_i100)
    K_LEG = 12
    L_MAX = 18
    T_CUT = 17
    XI_CUT = 26
    XI_5 = 24
    TAU_SPLIT = 160
    y_sh = 0.125  # 1/8

    def eval_gauss_mat(s_arr):
        out = np.zeros((len(s_arr), Nb), dtype=s_arr.dtype)
        for k, (sc100, ss100) in enumerate(gauss_specs_i100):
            sc, ss = sc100 / 100.0, ss100 / 100.0
            norm = sc * sc + 0.1
            out[:, k] = (s_arr**2 / norm) * (
                np.exp(-0.5 * ((s_arr - sc) / ss) ** 2)
                + np.exp(-0.5 * ((s_arr + sc) / ss) ** 2)
            )
        return out

    xi_c = np.unique(
        np.concatenate(
            [
                np.linspace(0.05, 1.65, 16),
                np.linspace(1.65, 2.20, 24),
                np.linspace(2.20, 3.30, 20),
                np.linspace(3.30, 16.0, 40),
            ]
        )
    )
    w_xc = np.zeros(len(xi_c))
    dxc = np.diff(xi_c)
    w_xc[:-1] += 0.5 * dxc
    w_xc[1:] += 0.5 * dxc
    w_xc *= 2.0 / np.pi

    t_sh = np.arange(-340, 341) * 0.05
    Ue_sh = eval_gauss_mat(t_sh + 1j * y_sh)
    c_py, s_py = np.cos(np.pi * y_sh), np.sin(np.pi * y_sh)
    ch_st = (1.0 / (2.0 * np.pi)) * (
        c_py * (1.0 + np.exp(-2 * np.pi * np.abs(t_sh)))
        + 1j * s_py * np.sign(t_sh) * (1.0 - np.exp(-2 * np.pi * np.abs(t_sh)))
    )
    Ue_xi = eval_gauss_mat(xi_c)
    J_mat_g = np.zeros((len(xi_c), Nb), dtype=np.complex128)
    for idx, xv in enumerate(xi_c):
        res_fac = np.exp(
            np.pi * xv
            - np.log(2.0)
            + np.log1p(np.exp(-2 * np.pi * xv))
            + loggamma(-2j * xv)
        )
        g_ker = np.exp(
            loggamma(y_sh - 1j * (t_sh + xv))
            + loggamma(-y_sh + 1j * (t_sh - xv))
            + np.pi * np.abs(t_sh)
        )
        J_mat_g[idx, :] = res_fac * Ue_xi[idx, :] + 0.5 * 0.05 * (
            (ch_st * g_ker) @ Ue_sh
        )

    Nxc = len(xi_c)
    angles6 = np.arange(6) * (np.pi / 3.0)

    z = J_mat_g @ (np.array(c["c_g_num"]) / c["c_g_den"])
    proxy = w_xc @ np.max((np.exp(1j * angles6[:, None]) * z).real, axis=0)
    print("hex LP proxy", proxy, "coarse modulus", w_xc @ abs(z))
    if proxy > 24.5 or max(map(abs, c["c_g_num"])) > 2000 * c["c_g_den"]:
        raise RuntimeError("LP limits")
    c.update(
        description="M=infinity candidate, 77 Gaussians, L=18. Run verifier before use.",
        Xi_5=27,
    )
    bound = (
        2 - c["a_leg_num"][0] / 10**7 - 2 * I @ (np.array(c["c_g_num"]) / c["c_g_den"])
    )
    if not bound < 8 - 4 * np.sqrt(3) - 2e-5:
        raise RuntimeError("objective")
    print("candidate only", bound)
    (here / "regenerated.json").write_text(json.dumps(c, indent=2))


main()

