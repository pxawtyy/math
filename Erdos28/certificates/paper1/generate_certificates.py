import json
import os
import time
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def build_certificate(lam_int, N_int=72, z_max=12.0, filename="cert.json"):
    """
    Build an exact rational certificate (Q_int, c_int, beta_int) for the continuous
    copositive decomposition M_lam = P_cont + N_cont on the uniform partition
    z_k = k/6 (k=0..72), with the exponential tail exp(-(z - z_max)/2) for z >= z_max.
    """
    h = z_max / N_int  # = 1/6
    z_nodes = np.linspace(0.0, z_max, N_int + 1)

    # 1. Exact formula for d^2 tilde_M_lam / dz^2 via SymPy in the Bernstein basis (t, s=1-t)
    u_s, v_s = sp.symbols("u v", positive=True)
    r_s = 2 * sp.sqrt(u_s * v_s) / (u_s + v_s)
    Mt_s = 2 * (lam_int + 1) * r_s - 4 * (1 + 1 / (u_s * v_s)) * r_s**3
    d2_s = sp.simplify(u_s * sp.diff(Mt_s, u_s) + (u_s**2 - 1) * sp.diff(Mt_s, u_s, 2))
    hom_s = sp.Rational(lam_int + 1, 2) * r_s - (lam_int + 10) * r_s**3 + 12 * r_s**5
    rem_s = sp.simplify((d2_s - hom_s) / (r_s / (2 * u_s**2)))

    S_sym, t_sym = sp.symbols("S t", positive=True)
    rem_St = sp.expand(sp.simplify(rem_s.subs({u_s: S_sym * t_sym, v_s: S_sym * (1 - t_sym)})))
    p4_t = sp.simplify(rem_St.subs(S_sym, sp.oo))
    p2_t = sp.simplify((rem_St - p4_t) * S_sym**2)

    def to_bernstein_coeffs(poly_expr, deg):
        y = sp.Symbol("y")
        q = sp.expand(sp.simplify((1 + y) ** deg * poly_expr.subs(t_sym, y / (1 + y))))
        P = sp.Poly(q, y)
        return [int(P.nth(k)) for k in range(deg + 1)]  # coefficients of s^d, t s^{d-1}, ..., t^d

    b4 = to_bernstein_coeffs(p4_t, 4)
    b2 = to_bernstein_coeffs(p2_t, 2)
    print(f"lam={lam_int}: Bernstein b4 (s^4..t^4) = {b4}, b2 (s^2..t^2) = {b2}")

    # Fast interval upper bound (2x2 subcells) to guide the SDP with the same margin as the verifier
    def iv_add(a, b):
        return (a[0] + b[0], a[1] + b[1])

    def iv_mul_c(a, c):
        return (a[0] * c, a[1] * c) if c >= 0 else (a[1] * c, a[0] * c)

    def iv_mul(a, b):
        p1, p2, p3, p4 = a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1]
        return (
            np.minimum(np.minimum(p1, p2), np.minimum(p3, p4)),
            np.maximum(np.maximum(p1, p2), np.maximum(p3, p4)),
        )

    sub_div = 2
    z_sub = np.linspace(0.0, z_max, sub_div * N_int + 1)
    u_lo = np.maximum(1.0, np.cosh(z_sub[:-1]) * (1.0 - 1e-11))
    u_hi = np.cosh(z_sub[1:]) * (1.0 + 1e-11)
    U_lo, U_hi = u_lo[:, None], u_hi[:, None]
    V_lo, V_hi = u_lo[None, :], u_hi[None, :]
    q_lo = (U_lo / V_hi) * (1.0 - 1e-11)
    q_hi = (U_hi / V_lo) * (1.0 + 1e-11)
    r_q = lambda q: 2.0 * np.sqrt(q) / (1.0 + q)
    r_lo = np.minimum(r_q(q_lo), r_q(q_hi)) * (1.0 - 1e-11)
    r_hi = np.minimum(
        1.0,
        np.where((q_lo <= 1.0) & (q_hi >= 1.0), 1.0, np.maximum(r_q(q_lo), r_q(q_hi)) * (1.0 + 1e-11)),
    )
    t_lo = (q_lo / (1.0 + q_lo)) * (1.0 - 1e-11)
    t_hi = np.minimum(1.0, (q_hi / (1.0 + q_hi)) * (1.0 + 1e-11))
    s_lo = np.maximum(0.0, 1.0 - t_hi)
    s_hi = np.minimum(1.0, 1.0 - t_lo)

    Aq, Bq, Cq = 60.0, -3.0 * (lam_int + 10.0), 0.5 * (lam_int + 1.0)
    disc = Bq**2 - 4 * Aq * Cq
    rcrits = [
        np.sqrt((-Bq + sg * np.sqrt(disc)) / (2 * Aq))
        for sg in (-1, 1)
        if 0 < (-Bq + sg * np.sqrt(disc)) / (2 * Aq) < 1
    ]
    f_hom = lambda rr: 0.5 * (lam_int + 1.0) * rr - (lam_int + 10.0) * rr**3 + 12.0 * rr**5
    fh_lo = np.minimum(f_hom(r_lo), f_hom(r_hi))
    fh_hi = np.maximum(f_hom(r_lo), f_hom(r_hi))
    for rc in rcrits:
        inc = (r_lo <= rc) & (rc <= r_hi)
        vc = f_hom(rc)
        fh_lo = np.where(inc, np.minimum(fh_lo, vc), fh_lo)
        fh_hi = np.where(inc, np.maximum(fh_hi, vc), fh_hi)

    def eval_bern_iv(b_coefs, t_iv, s_iv):
        d = len(b_coefs) - 1
        acc = (np.zeros_like(t_iv[0]), np.zeros_like(t_iv[1]))
        for k, c in enumerate(b_coefs):
            if c == 0:
                continue
            tk = (t_iv[0] ** k, t_iv[1] ** k) if k > 0 else (np.ones_like(t_iv[0]), np.ones_like(t_iv[0]))
            sd = (
                (s_iv[0] ** (d - k), s_iv[1] ** (d - k))
                if (d - k) > 0
                else (np.ones_like(t_iv[0]), np.ones_like(t_iv[0]))
            )
            acc = iv_add(acc, iv_mul_c(iv_mul(tk, sd), float(c)))
        return acc

    p4_iv = eval_bern_iv(b4, (t_lo, t_hi), (s_lo, s_hi))
    p2_iv = eval_bern_iv(b2, (t_lo, t_hi), (s_lo, s_hi))
    inv_S2 = (1.0 / ((U_hi + V_hi) ** 2) * (1.0 - 1e-11), 1.0 / ((U_lo + V_lo) ** 2) * (1.0 + 1e-11))
    inner = iv_add(p4_iv, iv_mul(p2_iv, inv_S2))
    pref = (0.5 * r_lo / (U_hi**2) * (1.0 - 1e-11), 0.5 * r_hi / (U_lo**2) * (1.0 + 1e-11))
    extra = iv_mul(pref, inner)
    tot_lo = fh_lo + extra[0] - 1e-10
    tot_hi = fh_hi + extra[1] + 1e-10
    max_sub = np.maximum(np.abs(tot_lo), np.abs(tot_hi)) * (1.0 + 1e-8)
    M_zz_rig = max_sub.reshape(N_int, sub_div, N_int, sub_div).max(axis=(1, 3))

    E_cell = (h**2 / 8.0) * (M_zz_rig + M_zz_rig.T)
    delta_rig = np.zeros((N_int + 1, N_int + 1))
    for i in range(N_int + 1):
        ar = [a for a in (i - 1, i) if 0 <= a < N_int]
        for j in range(N_int + 1):
            br = [b for b in (j - 1, j) if 0 <= b < N_int]
            delta_rig[i, j] = max(E_cell[a, b] for a in ar for b in br)

    # 2. Weights w_hat (trapezoid m=400 + tail [z_max, inf))
    m_tr = 400
    dz = h / m_tr
    t_sub = np.linspace(0.0, 1.0, m_tr + 1)
    wt = np.ones(m_tr + 1) * dz
    wt[0] *= 0.5
    wt[-1] *= 0.5
    w_hat = np.zeros(N_int + 1)
    for k in range(N_int):
        z_s = z_nodes[k] + h * t_sub
        g = 1.0 / (np.pi * np.sqrt(np.cosh(z_s)))
        w_hat[k] += float(np.sum(wt * (1.0 - t_sub) * g))
        w_hat[k + 1] += float(np.sum(wt * t_sub * g))
    w_hat[N_int] += (np.sqrt(2.0) / np.pi) * np.exp(-0.5 * z_max)

    # 3. Solve the SDP via ADMM
    u_n = np.cosh(z_nodes)
    r_n = 2.0 * np.sqrt(u_n[:, None] * u_n[None, :]) / (u_n[:, None] + u_n[None, :])
    M_nodes = 2.0 * (lam_int + 1.0) * r_n - 4.0 * (1.0 + 1.0 / (u_n[:, None] * u_n[None, :])) * (r_n**3)
    M_safe = M_nodes - delta_rig

    n = N_int + 1
    s_sc = np.sqrt(w_hat)
    M_target = M_safe * (1.0 - 2.5e-4)
    M_s = (s_sc[:, None] * M_target) * s_sc[None, :]
    V_mat = np.outer(w_hat / s_sc, w_hat / s_sc)
    P_s = np.zeros((n, n))
    N_s = np.maximum(M_s, 0.0)
    U = np.zeros((n, n))
    rho = 2.0
    for it in range(4500):
        tP = 0.5 * ((M_s - N_s - U) + (M_s - N_s - U).T)
        vals, vecs = np.linalg.eigh(tP)
        P_s = (vecs * np.maximum(vals, 0.0)) @ vecs.T
        N_old = N_s
        N_s = np.maximum(0.0, M_s - P_s - U - V_mat / rho)
        R = P_s + N_s - M_s
        U += R
        if (it + 1) % 250 == 0:
            pr, dr = np.linalg.norm(R), rho * np.linalg.norm(N_s - N_old)
            if pr < 1e-10 and dr < 1e-10:
                break
            if pr > 5 * dr:
                rho *= 1.5
                U /= 1.5
            elif dr > 5 * pr:
                rho /= 1.5
                U *= 1.5

    vals, vecs = np.linalg.eigh(0.5 * (P_s + P_s.T))
    pos = vals > 1e-14
    Q_raw = (vecs[:, pos] * np.sqrt(vals[pos])) / s_sc[:, None]
    P_raw = Q_raw @ Q_raw.T
    max_r = np.max(P_raw / M_safe)
    Q_scaled = Q_raw / np.sqrt(max(1.0, max_r * (1.0 + 3e-5)))

    Q_scale = 10**6
    Q_int = np.round(Q_scaled * Q_scale).astype(int)
    P_rat = (Q_int @ Q_int.T) / (Q_scale**2)
    mr2 = np.max(P_rat / M_safe)
    if mr2 >= 1.0 - 1e-5:
        Q_int = np.round((Q_scaled / np.sqrt(mr2 * (1.0 + 3e-5))) * Q_scale).astype(int)
        P_rat = (Q_int @ Q_int.T) / (Q_scale**2)

    # 4. Build the rational exponential minorant L(Delta) = sum c_k exp(-beta_k Delta)
    B_val = float(w_hat @ P_rat @ w_hat)
    psi_nodes = (P_rat @ w_hat) / np.sqrt(B_val)
    D_N = 2.0 * np.log(1.0 / np.tanh(0.5 * z_max))

    def eval_H(Delta):
        out = np.empty_like(Delta, dtype=float)
        mt = Delta <= D_N
        if np.any(mt):
            d = Delta[mt]
            out[mt] = (psi_nodes[-1] * np.exp(0.5 * z_max)) / (
                2.0 * np.sqrt(2.0) * np.cosh(0.25 * d) * np.sqrt(np.cosh(0.5 * d))
            )
        if np.any(~mt):
            d = Delta[~mt]
            z = -np.log(np.tanh(0.25 * d))
            out[~mt] = np.interp(z, z_nodes, psi_nodes) / np.sqrt(2.0 * np.sinh(d))
        return out

    betas_num = [
        50, 65, 90, 130, 190, 280, 420, 650, 1000, 1600, 2600, 4200,
        7000, 11500, 19000, 32000, 55000, 95000, 160000, 280000,
        500000, 900000, 1600000, 3000000, 6000000,
    ]
    beta_scale = 100
    betas = np.array(betas_num, dtype=float) / beta_scale

    D_lp = np.concatenate([[0.0], np.geomspace(1e-7, 0.5, 600), np.linspace(0.5, 24.0, 400)[1:]])
    H_lp = eval_H(D_lp)
    res = linprog(
        -1.0 / betas,
        A_ub=np.exp(-np.outer(D_lp, betas)),
        b_ub=H_lp * (1.0 - 4e-4),
        bounds=[(0, psi_nodes[0] * (1.0 - 2e-4))] + [(0, None)] * (len(betas) - 1),
        method="highs",
    )
    c_scale = 10**5
    c_int = np.floor(res.x * c_scale).astype(int)
    act = c_int > 0
    c_act = c_int[act].tolist()
    b_act = [betas_num[i] for i in range(len(betas_num)) if act[i]]

    L0 = sum((c / c_scale) / (b / beta_scale) for c, b in zip(c_act, b_act))
    print(
        f"  -> {filename}: Q shape={Q_int.shape}, active exp={len(c_act)}, "
        f"min_slack={np.min(M_safe - P_rat):.3e}, B={B_val:.6f}, L0={L0:.6f}"
    )

    h_frac = Fraction(int(z_max), N_int)
    cert = {
        "lambda": lam_int,
        "N": N_int,
        "z_max": int(z_max),
        "h_num": h_frac.numerator,
        "h_den": h_frac.denominator,
        "b4_bernstein": b4,
        "b2_bernstein": b2,
        "Q_scale": Q_scale,
        "Q_int": Q_int.tolist(),
        "c_scale": c_scale,
        "c_int": c_act,
        "beta_scale": beta_scale,
        "beta_int": b_act,
    }
    out_path = filename if os.path.isabs(filename) else os.path.join(SCRIPT_DIR, filename)
    with open(out_path, "w") as f:
        json.dump(cert, f)
    return cert


if __name__ == "__main__":
    t0 = time.time()
    build_certificate(6, N_int=72, z_max=12.0, filename="cert_lam6.json")
    build_certificate(8, N_int=72, z_max=12.0, filename="cert_lam8.json")
    print(f"Generation finished in {time.time() - t0:.2f}s")
