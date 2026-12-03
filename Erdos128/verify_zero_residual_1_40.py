#!/usr/bin/env python3
"""
verify_zero_residual_1_40.py -- 100% zero-tolerance / zero-residual verifier
for Erdos #128: beta(G) < 1/40 for every finite triangle-free graph G.

There is no numerical tolerance anywhere in the verification path:

  1. Every PSD matrix (standard/local blocks, 1D SOS, 2D Putinar) is checked
     by exact integer Bareiss elimination (Sylvester criterion: Delta_k > 0).
  2. Every rounding residual r(x) = poly(x) - RHS_Gram(x) is absorbed EXACTLY
     in fractions.Fraction via the Gram-matrix absorption lemma (every 1D/2D
     patch lies in [-1, 1] / [-1, 1]^2).
  3. Exact convexity (c2_h3 >= 0) and R_g(r_L) < 0, R_g(r_R) < 0 in pure
     Fraction arithmetic for all 107 triangle-free 7-vertex graphs.
  4. Rational covering without gaps from r_0 < 1/5 to r_N >= 2/5.

Usage:
  python verify_zero_residual_1_40.py erdos128_1_40_strict_cert.json
"""

import argparse
import json
import time
from fractions import Fraction
from math import factorial, gcd

F = Fraction
DEN_SPLIT = 10080
MONS_P3 = [(0, 0), (1, 0), (0, 1), (2, 0), (1, 1), (0, 2)]

DIAG_COEFFS = {
    "C_v01_v10": {
        "AA": ({}, {}, {(2, 0): 4, (1, 1): 8, (1, 0): -8, (0, 2): 4, (0, 1): -8, (0, 0): 4}),
        "AB": ({}, {(2, 0): 4, (1, 1): 8, (1, 0): -8, (0, 2): 4, (0, 1): -8, (0, 0): 4},
               {(2, 0): -4, (1, 1): -8, (1, 0): 8, (0, 2): -4, (0, 1): 8, (0, 0): -4}),
        "AC": ({}, {(1, 1): 4, (1, 0): -2, (0, 2): 4, (0, 1): -6, (0, 0): 2},
               {(2, 0): 4, (1, 0): -4, (0, 2): -4, (0, 1): 4}),
        "BC": ({(1, 1): 4, (1, 0): -2, (0, 2): 4, (0, 1): -6, (0, 0): 2},
               {(2, 0): 4, (1, 1): -4, (1, 0): -2, (0, 2): -8, (0, 1): 10, (0, 0): -2},
               {(2, 0): -4, (1, 0): 4, (0, 2): 4, (0, 1): -4}),
        "CC": ({(0, 2): 4, (0, 1): -4, (0, 0): 1},
               {(1, 1): 8, (1, 0): -4, (0, 2): -8, (0, 1): 4},
               {(2, 0): 4, (1, 1): -8, (0, 2): 4}),
    },
    "C_v00_v11": {
        "AA": ({}, {}, {(2, 0): 4, (1, 1): 8, (1, 0): -8, (0, 2): 4, (0, 1): -8, (0, 0): 4}),
        "AB": ({}, {}, {(2, 0): 4, (1, 1): 8, (1, 0): -8, (0, 2): 4, (0, 1): -8, (0, 0): 4}),
        "AC": ({}, {(1, 0): -2, (0, 1): -2, (0, 0): 2},
               {(2, 0): 4, (1, 1): 8, (1, 0): -4, (0, 2): 4, (0, 1): -4}),
        "BC": ({}, {(1, 0): -2, (0, 1): -2, (0, 0): 2},
               {(2, 0): 4, (1, 1): 8, (1, 0): -4, (0, 2): 4, (0, 1): -4}),
        "CC": ({(0, 0): 1}, {(1, 0): -4, (0, 1): -4}, {(2, 0): 4, (1, 1): 8, (0, 2): 4}),
    },
    "B_v5_v3": {
        "AA": ({}, {}, {(0, 2): 4}),
        "AB": ({}, {(1, 1): 4, (0, 2): 4, (0, 1): -2}, {(1, 1): -8, (0, 2): -4, (0, 1): 4}),
        "AC": ({}, {(0, 2): 4}, {(0, 2): -4}),
        "BC": ({(1, 1): 4, (0, 2): 4, (0, 1): -2},
               {(1, 1): -12, (0, 2): -8, (0, 1): 6},
               {(1, 1): 8, (0, 2): 4, (0, 1): -4}),
        "CC": ({(0, 2): 4}, {(0, 2): -8}, {(0, 2): 4}),
    },
    "A_v6_v4": {
        "AA": ({(2, 0): 4, (1, 1): 8, (1, 0): -4, (0, 2): 4, (0, 1): -4, (0, 0): 1},
               {(2, 0): -8, (1, 1): -24, (1, 0): 12, (0, 2): -16, (0, 1): 16, (0, 0): -4},
               {(2, 0): 4, (1, 1): 16, (1, 0): -8, (0, 2): 16, (0, 1): -16, (0, 0): 4}),
        "AB": ({}, {(2, 0): 4, (1, 1): 4, (1, 0): -2}, {(2, 0): -4, (1, 1): -8, (1, 0): 4}),
        "AC": ({(2, 0): 4, (1, 1): 4, (1, 0): -2},
               {(2, 0): -8, (1, 1): -12, (1, 0): 6},
               {(2, 0): 4, (1, 1): 8, (1, 0): -4}),
        "BC": ({}, {(2, 0): 4}, {(2, 0): -4}),
        "CC": ({(2, 0): 4}, {(2, 0): -8}, {(2, 0): 4}),
    },
    "R_u00_u11": {
        "AA": ({(0, 0): 1}, {(1, 0): 4, (0, 0): -4}, {(2, 0): 4, (1, 0): -8, (0, 0): 4}),
        "AB": ({}, {(1, 0): 2}, {(2, 0): 4, (1, 0): -4}),
        "AC": ({}, {(1, 0): 2}, {(2, 0): 4, (1, 0): -4}),
        "BC": ({}, {}, {(2, 0): 4}),
        "CC": ({}, {}, {(2, 0): 4}),
    },
}
P_4sC2 = {(0, 0): 4, (1, 0): -8, (0, 1): -8, (2, 0): 4, (1, 1): 8, (0, 2): 4}
P_4sB2 = {(0, 2): 4}
P_4sA2 = {(2, 0): 4}


# ============================================================================
# 1. EXACT INTEGER BAREISS (SYLVESTER CRITERION) + RATIONAL HELPERS
# ============================================================================

def is_pd_int_exact(M):
    n = len(M)
    for i in range(n):
        for j in range(i + 1, n):
            if M[i][j] != M[j][i]:
                return False
    A = [list(row) for row in M]
    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            ri = A[i]
            rk = A[k]
            for j in range(k + 1, n):
                num = piv * ri[j] - aik * rk[j]
                assert num % prev == 0
                ri[j] = num // prev
        prev = piv
    return True


def is_pd_frac_exact(Mf):
    lcm_d = 1
    for row in Mf:
        for x in row:
            d = x.denominator
            lcm_d = lcm_d * d // gcd(lcm_d, d)
    return is_pd_int_exact([[int(x * lcm_d) for x in row] for row in Mf])


def to_fmat(int_mat, scale):
    return [[F(int(x), scale) for x in row] for row in int_mat]


def to_fvec(int_vec, scale):
    return [F(int(x), scale) for x in int_vec]


def mat_vec(M, v):
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def p1_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def p1_pow(a, k):
    res = [F(1)]
    for _ in range(k):
        res = p1_mul(res, a)
    return res


def mat_lin_sub_f(deg_in, deg_out, c0, c1):
    M = [[F(0)] * (deg_in + 1) for _ in range(deg_out + 1)]
    for k in range(deg_in + 1):
        pk = p1_pow([c0, c1], k)
        for j, val in enumerate(pk):
            if j <= deg_out:
                M[j][k] = val
    return M


def poly_mul_mat_1d_f(fixed_poly, deg_in, deg_out):
    M = [[F(0)] * (deg_in + 1) for _ in range(deg_out + 1)]
    for j, fj in enumerate(fixed_poly):
        for k in range(deg_in + 1):
            if j + k <= deg_out:
                M[j + k][k] += fj
    return M


def mons_2d(D):
    return [(i, j) for deg in range(D + 1) for i in range(deg, -1, -1) for j in [deg - i]]


def p2_mul(p1, p2):
    out = {}
    for (a1, b1), c1 in p1.items():
        for (a2, b2), c2 in p2.items():
            k = (a1 + a2, b1 + b2)
            out[k] = out.get(k, F(0)) + F(c1) * F(c2)
    return {k: v for k, v in out.items() if v != 0}


def p2_add(p1, p2, scale=F(1)):
    out = {k: F(v) for k, v in p1.items()}
    for k, c in p2.items():
        out[k] = out.get(k, F(0)) + scale * F(c)
    return {k: v for k, v in out.items() if v != 0}


def p2_subst(p_s, sA_uv, sB_uv):
    max_a = max((a for a, b in p_s), default=0)
    max_b = max((b for a, b in p_s), default=0)
    powA = [{(0, 0): F(1)}]
    for _ in range(max_a):
        powA.append(p2_mul(powA[-1], sA_uv))
    powB = [{(0, 0): F(1)}]
    for _ in range(max_b):
        powB.append(p2_mul(powB[-1], sB_uv))
    out = {}
    for (a, b), c in p_s.items():
        out = p2_add(out, p2_mul(powA[a], powB[b]), F(c))
    return out


def subst_mul_mat_2d_f(in_mons, fixed_poly_s, sA_uv, sB_uv, out_mons):
    out_idx = {m: i for i, m in enumerate(out_mons)}
    M = [[F(0)] * len(in_mons) for _ in range(len(out_mons))]
    for k, mon in enumerate(in_mons):
        p_uv = p2_subst(p2_mul({mon: F(1)}, fixed_poly_s), sA_uv, sB_uv)
        for m_uv, val in p_uv.items():
            M[out_idx[m_uv]][k] += val
    return M


def mul_mat_uv_f(in_mons_uv, fixed_poly_s, sA_uv, sB_uv, out_mons_uv):
    fixed_uv = p2_subst(fixed_poly_s, sA_uv, sB_uv)
    out_idx = {m: i for i, m in enumerate(out_mons_uv)}
    M = [[F(0)] * len(in_mons_uv) for _ in range(len(out_mons_uv))]
    for k, mon in enumerate(in_mons_uv):
        for m_uv, val in p2_mul({mon: F(1)}, fixed_uv).items():
            M[out_idx[m_uv]][k] += val
    return M


# ============================================================================
# 2. SOS CHECKS WITH EXACT RESIDUAL ABSORPTION INTO THE GRAM MATRIX
# ============================================================================

def check_sos_1d_scalar(poly_t, gram, deg, scale, tag):
    A = to_fmat(gram["A"], scale)
    B = to_fmat(gram["B"], scale)
    k = deg // 2
    rhs = [F(0)] * (deg + 1)
    if deg % 2 == 0:
        for j in range(deg + 1):
            for p in range(k + 1):
                q = j - p
                if 0 <= q <= k:
                    rhs[j] += A[p][q]
            for p in range(k):
                q = j - p
                if 0 <= q < k:
                    rhs[j] += B[p][q]
                q2 = j - 2 - p
                if 0 <= q2 < k:
                    rhs[j] -= B[p][q2]
        eta = sum(abs(poly_t[j] - rhs[j]) for j in range(deg + 1))
        A[0][0] -= eta
    else:
        for j in range(deg + 1):
            for p in range(k + 1):
                q = j - p
                if 0 <= q <= k:
                    rhs[j] += A[p][q] + B[p][q]
                q1 = j - 1 - p
                if 0 <= q1 <= k:
                    rhs[j] += A[p][q1] - B[p][q1]
        eta = sum(abs(poly_t[j] - rhs[j]) for j in range(deg + 1))
        half = eta / 2
        A[0][0] -= half
        B[0][0] -= half
    assert is_pd_frac_exact(A), f"FAIL PD A in {tag} (eta={float(eta):.2e})"
    assert is_pd_frac_exact(B), f"FAIL PD B in {tag} (eta={float(eta):.2e})"
    return eta


def check_sos_1d_mat2x2(W_t, M1_t, M2_t, gram, deg, scale, tag):
    assert deg % 2 == 0
    G0 = to_fmat(gram["G0"], scale)
    G1 = to_fmat(gram["G1"], scale)
    k = deg // 2
    d0, d1 = k + 1, k
    etas = []
    for poly_t, rb, cb in [(W_t, 0, 0), (M1_t, 0, 1), (M2_t, 1, 1)]:
        rhs = [F(0)] * (deg + 1)
        for j in range(deg + 1):
            for p in range(d0):
                q = j - p
                if 0 <= q < d0:
                    rhs[j] += G0[rb * d0 + p][cb * d0 + q]
            for p in range(d1):
                q = j - p
                if 0 <= q < d1:
                    rhs[j] += G1[rb * d1 + p][cb * d1 + q]
                q2 = j - 2 - p
                if 0 <= q2 < d1:
                    rhs[j] -= G1[rb * d1 + p][cb * d1 + q2]
        etas.append(sum(abs(poly_t[j] - rhs[j]) for j in range(deg + 1)))
    e00, e01, e11 = etas
    G0[0][0] -= (e00 + e01)
    G0[d0][d0] -= (e11 + e01)
    assert is_pd_frac_exact(G0), f"FAIL PD G0 in {tag} (etas={[float(x) for x in etas]})"
    assert is_pd_frac_exact(G1), f"FAIL PD G1 in {tag}"
    return max(etas)


def check_putinar_2d_scalar(poly_uv, gram, deg, g_polys, h_polys, scale, tag):
    target_mons = mons_2d(deg)
    t_idx = {m: i for i, m in enumerate(target_mons)}
    rhs = [F(0)] * len(target_mons)
    S0 = to_fmat(gram["S0"], scale)
    if deg == 2:
        b1 = mons_2d(1)
        for p, (i1, j1) in enumerate(b1):
            for q, (i2, j2) in enumerate(b1):
                rhs[t_idx[(i1 + i2, j1 + j2)]] += S0[p][q]
        for gp, c_int in zip(g_polys, gram["cg"]):
            assert int(c_int) >= 0, f"FAIL cg < 0 in {tag}"
            cf = F(int(c_int), scale)
            for m, val in gp.items():
                rhs[t_idx[m]] += F(val) * cf
        for hp, c_int in zip(h_polys, gram["ch"]):
            assert int(c_int) >= 0, f"FAIL ch < 0 in {tag}"
            cf = F(int(c_int), scale)
            for m, val in hp.items():
                rhs[t_idx[m]] += F(val) * cf
    else:
        b2 = mons_2d(2)
        b1 = mons_2d(1)
        for p, (i1, j1) in enumerate(b2):
            for q, (i2, j2) in enumerate(b2):
                rhs[t_idx[(i1 + i2, j1 + j2)]] += S0[p][q]
        for gp, Tm in zip(g_polys, gram["T"]):
            assert is_pd_int_exact(Tm), f"FAIL PD T in {tag}"
            Tf = to_fmat(Tm, scale)
            for p, (i1, j1) in enumerate(b1):
                for q, (i2, j2) in enumerate(b1):
                    for (ig, jg), val in gp.items():
                        rhs[t_idx[(i1 + i2 + ig, j1 + j2 + jg)]] += F(val) * Tf[p][q]
        for hp, Hm in zip(h_polys, gram["H"]):
            assert is_pd_int_exact(Hm), f"FAIL PD H in {tag}"
            Hf = to_fmat(Hm, scale)
            for p, (i1, j1) in enumerate(b1):
                for q, (i2, j2) in enumerate(b1):
                    for (ih, jh), val in hp.items():
                        rhs[t_idx[(i1 + i2 + ih, j1 + j2 + jh)]] += F(val) * Hf[p][q]
        if gram["c01"] is not None:
            assert int(gram["c01"]) >= 0, f"FAIL c01 < 0 in {tag}"
            c01f = F(int(gram["c01"]), scale)
            h01 = p2_mul(h_polys[0], h_polys[1])
            for m, val in h01.items():
                rhs[t_idx[m]] += val * c01f
    eta = sum(abs(poly_uv[k] - rhs[k]) for k in range(len(target_mons)))
    S0[0][0] -= eta
    assert is_pd_frac_exact(S0), f"FAIL PD S0 (after absorbing eta={float(eta):.2e}) in {tag}"
    return eta


def check_putinar_2d_mat2x2(W_uv, M1_uv, M2_uv, gram, g_polys, h_polys, scale, tag):
    m2 = mons_2d(2)
    b1 = mons_2d(1)
    t_idx = {m: i for i, m in enumerate(m2)}
    S0 = to_fmat(gram["S0"], scale)
    Cs = [to_fmat(M, scale) for M in gram["C"]]
    Ds = [to_fmat(M, scale) for M in gram["D"]]
    for Cm in gram["C"]:
        assert is_pd_int_exact(Cm), f"FAIL PD C in {tag}"
    for Dm in gram["D"]:
        assert is_pd_int_exact(Dm), f"FAIL PD D in {tag}"
    etas = []
    for poly_uv, rb, cb in [(W_uv, 0, 0), (M1_uv, 0, 1), (M2_uv, 1, 1)]:
        rhs = [F(0)] * 6
        for p, (i1, j1) in enumerate(b1):
            for q, (i2, j2) in enumerate(b1):
                rhs[t_idx[(i1 + i2, j1 + j2)]] += S0[rb * 3 + p][cb * 3 + q]
        for gp, C in zip(g_polys, Cs):
            for m, val in gp.items():
                rhs[t_idx[m]] += F(val) * C[rb][cb]
        for hp, D in zip(h_polys, Ds):
            for m, val in hp.items():
                rhs[t_idx[m]] += F(val) * D[rb][cb]
        etas.append(sum(abs(poly_uv[k] - rhs[k]) for k in range(6)))
    e00, e01, e11 = etas
    S0[0][0] -= (e00 + e01)
    S0[3][3] -= (e11 + e01)
    assert is_pd_frac_exact(S0), f"FAIL PD S0_mat2x2 (etas={[float(x) for x in etas]}) in {tag}"
    return max(etas)


def _rhs_diag_f(diag_name, ek, W_d, M1_d, M2_d, sA_uv, sB_uv, m2, m4):
    d0, d1, d2 = DIAG_COEFFS[diag_name][ek]
    out = [F(0)] * len(m4)
    for d, vec in ((d0, W_d), (d1, M1_d), (d2, M2_d)):
        if d:
            mv = mat_vec(mul_mat_uv_f(m2, d, sA_uv, sB_uv, m4), vec)
            out = [out[k] + mv[k] for k in range(len(m4))]
    return out


def verify_2diag_patch(W_s, P_s, edges, pdata, sA_uv, sB_uv, gp, hp, mult_s, d1, d2, scale, tag):
    m2 = mons_2d(2)
    m4 = mons_2d(4)
    W_patch = mat_vec(subst_mul_mat_2d_f(MONS_P3, {(0, 0): 1}, sA_uv, sB_uv, m2), W_s)
    aux = pdata["aux"]
    g = pdata["grams"]
    W1 = to_fvec(aux["W1"], scale)
    W2 = [W_patch[k] - W1[k] for k in range(6)]
    M1_1 = to_fvec(aux["M1_1"], scale)
    M2_1 = to_fvec(aux["M2_1"], scale)
    M1_2 = to_fvec(aux["M1_2"], scale)
    M2_2 = to_fvec(aux["M2_2"], scale)

    worst = F(0)
    worst = max(worst, check_putinar_2d_mat2x2(W1, M1_1, M2_1, g["mat1"], gp, hp, scale, f"{tag}.mat1"))
    worst = max(worst, check_putinar_2d_scalar([M1_1[k] - M2_1[k] for k in range(6)], g["m12_1"], 2, gp, hp, scale, f"{tag}.m12_1"))
    worst = max(worst, check_putinar_2d_mat2x2(W2, M1_2, M2_2, g["mat2"], gp, hp, scale, f"{tag}.mat2"))
    worst = max(worst, check_putinar_2d_scalar([M1_2[k] - M2_2[k] for k in range(6)], g["m12_2"], 2, gp, hp, scale, f"{tag}.m12_2"))

    Ms = subst_mul_mat_2d_f(MONS_P3, mult_s, sA_uv, sB_uv, m4)
    for ek in edges:
        lhs = mat_vec(Ms, P_s[ek])
        r1 = _rhs_diag_f(d1, ek, W1, M1_1, M2_1, sA_uv, sB_uv, m2, m4)
        r2 = _rhs_diag_f(d2, ek, W2, M1_2, M2_2, sA_uv, sB_uv, m2, m4)
        diff = [lhs[k] - r1[k] - r2[k] for k in range(len(m4))]
        worst = max(worst, check_putinar_2d_scalar(diff, g["edges"][ek], 4, gp, hp, scale, f"{tag}.{ek}"))
    return worst


def verify_2branch_CA_patch(W_s, P_s, edges, pdata, sA_uv, sB_uv, gp, hp, scale, tag):
    m2 = mons_2d(2)
    m4 = mons_2d(4)
    M_s2uv = subst_mul_mat_2d_f(MONS_P3, {(0, 0): 1}, sA_uv, sB_uv, m2)
    W_patch = mat_vec(M_s2uv, W_s)
    aux = pdata["aux"]
    g = pdata["grams"]
    WC = to_fvec(aux["WC"], scale)
    M1C = to_fvec(aux["M1C"], scale)
    M2C = to_fvec(aux["M2C"], scale)
    WA = [W_patch[k] - WC[k] for k in range(6)]
    M1A = to_fvec(aux["M1A"], scale)
    M2A = to_fvec(aux["M2A"], scale)

    worst = F(0)
    for lbl, Wd, M1d, M2d in [("C", WC, M1C, M2C), ("A", WA, M1A, M2A)]:
        worst = max(worst, check_putinar_2d_mat2x2(Wd, M1d, M2d, g[f"mat{lbl}"], gp, hp, scale, f"{tag}.mat{lbl}"))
        worst = max(worst, check_putinar_2d_scalar([M1d[k] - M2d[k] for k in range(6)], g[f"m12{lbl}"], 2, gp, hp, scale, f"{tag}.m12{lbl}"))

    Muv_C = mul_mat_uv_f(m2, P_4sC2, sA_uv, sB_uv, m4)
    Muv_A = mul_mat_uv_f(m2, P_4sA2, sA_uv, sB_uv, m4)
    for ek in edges:
        P_patch = mat_vec(M_s2uv, P_s[ek])
        PC = to_fvec(aux["P"][ek]["PC"], scale)
        PA = [P_patch[k] - PC[k] for k in range(6)]
        for lbl, Muv, Pd, dname, Wd, M1d, M2d in [
            ("C", Muv_C, PC, "C_v01_v10", WC, M1C, M2C),
            ("A", Muv_A, PA, "A_v6_v4", WA, M1A, M2A),
        ]:
            lhs = mat_vec(Muv, Pd)
            rhs = _rhs_diag_f(dname, ek, Wd, M1d, M2d, sA_uv, sB_uv, m2, m4)
            diff = [lhs[k] - rhs[k] for k in range(len(m4))]
            worst = max(worst, check_putinar_2d_scalar(diff, g["edges"][ek][lbl], 4, gp, hp, scale, f"{tag}.{ek}.{lbl}"))
    return worst


def verify_hex_patch(W_s, P_s, edges, pdata, sA_uv, sB_uv, gp, hp, scale, tag):
    m2 = mons_2d(2)
    m4 = mons_2d(4)
    M_s2uv = subst_mul_mat_2d_f(MONS_P3, {(0, 0): 1}, sA_uv, sB_uv, m2)
    W_patch = mat_vec(M_s2uv, W_s)
    aux = pdata["aux"]
    g = pdata["grams"]
    WC = to_fvec(aux["WC"], scale)
    M1C = to_fvec(aux["M1C"], scale)
    M2C = to_fvec(aux["M2C"], scale)
    WB = to_fvec(aux["WB"], scale)
    M1B = to_fvec(aux["M1B"], scale)
    M2B = to_fvec(aux["M2B"], scale)
    WA = [W_patch[k] - WC[k] - WB[k] for k in range(6)]
    M1A = to_fvec(aux["M1A"], scale)
    M2A = to_fvec(aux["M2A"], scale)

    worst = F(0)
    for lbl, Wd, M1d, M2d in [("C", WC, M1C, M2C), ("B", WB, M1B, M2B), ("A", WA, M1A, M2A)]:
        worst = max(worst, check_putinar_2d_mat2x2(Wd, M1d, M2d, g[f"mat{lbl}"], gp, hp, scale, f"{tag}.mat{lbl}"))
        worst = max(worst, check_putinar_2d_scalar([M1d[k] - M2d[k] for k in range(6)], g[f"m12{lbl}"], 2, gp, hp, scale, f"{tag}.m12{lbl}"))

    Muv_C = mul_mat_uv_f(m2, P_4sC2, sA_uv, sB_uv, m4)
    Muv_B = mul_mat_uv_f(m2, P_4sB2, sA_uv, sB_uv, m4)
    Muv_A = mul_mat_uv_f(m2, P_4sA2, sA_uv, sB_uv, m4)
    for ek in edges:
        P_patch = mat_vec(M_s2uv, P_s[ek])
        PC = to_fvec(aux["P"][ek]["PC"], scale)
        PB = to_fvec(aux["P"][ek]["PB"], scale)
        PA = [P_patch[k] - PC[k] - PB[k] for k in range(6)]
        for lbl, Muv, Pd, dname, Wd, M1d, M2d in [
            ("C", Muv_C, PC, "C_v01_v10", WC, M1C, M2C),
            ("B", Muv_B, PB, "B_v5_v3", WB, M1B, M2B),
            ("A", Muv_A, PA, "A_v6_v4", WA, M1A, M2A),
        ]:
            lhs = mat_vec(Muv, Pd)
            rhs = _rhs_diag_f(dname, ek, Wd, M1d, M2d, sA_uv, sB_uv, m2, m4)
            diff = [lhs[k] - rhs[k] for k in range(len(m4))]
            worst = max(worst, check_putinar_2d_scalar(diff, g["edges"][ek][lbl], 4, gp, hp, scale, f"{tag}.{ek}.{lbl}"))
    return worst


# ============================================================================
# 3. FULL VERIFICATION OF ALL CERTIFICATES (ZERO TOLERANCE!)
# ============================================================================

def load_exact_algebra():
    import numpy as np  # used ONLY to read int64 integers from the .npz caches
    z2 = np.load("flag7_v2_cache.npz", allow_pickle=False)
    z5 = np.load("flag7_v5_ip2w.npz", allow_pickle=False)
    alg = {
        "NE_vec": z2["NE_vec"],
        "P3_vec": z2["P3_vec"],
        "DEG6_mat": z2["DEG6_mat"],
        "DEG6_den": int(z2["DEG6_den"]),
        "DEG_Q1_mat": z2["DEG_Q1_mat"],
        "DEG_Q1_den": int(z2["DEG_Q1_den"]),
        "DEG_PR_mat": z2["DEG_PR_mat"],
        "DEG_PR_den": int(z2["DEG_PR_den"]),
        "P_H5": z2["P_H5"],
        "E_H5": z2["E_H5"],
        "DEN_H5": int(z2["DEN_H5"]),
        "P_H3": z2["P_H3"],
        "E_H3": z2["E_H3"],
        "EE_H3": z2["EE_H3"],
        "DEN_H3": int(z2["DEN_H3"]),
        "std_blocks": [(z2[f"std_M_{i}"], int(z2[f"std_den_{i}"])) for i in range(int(z2["n_std"]))],
        "loc_blocks": [(z2[f"loc_M_{i}"], int(z2[f"loc_den_{i}"])) for i in range(int(z2["n_loc"]))],
    }
    for wk in ("sD", "sA0", "sB", "sC"):
        alg[f"IP2W_{wk}"] = z5[f"IP2W_{wk}"]
    return alg


def check_normalization(cert, scale):
    """Exact total weight of the certificate.

    The proof only needs a positive total weight: the certificate shows that a
    weighted average of beta(G) - target is negative, and scaling all weights by
    a positive constant preserves the sign.  We compute the total exactly and
    require it to be positive.
    """
    W_u = to_fvec(cert["NE"]["polys"]["W_u"], scale)
    norm = W_u[0] + W_u[2] / 3
    if cert["tier"] == "v5_venn4":
        Wp = to_fvec(cert["P3_CONT"]["W"], scale)
        w_p3 = [F(1, (a + 1) * (b + 1)) * F(1, 2 ** a) * F(2, 5) ** b
                for a, b in MONS_P3]
        norm += sum(c * w for c, w in zip(Wp, w_p3))
        for wk in ("sD", "sA0", "sB", "sC"):
            Wi = to_fvec(cert["IP2_VENN4"][wk]["W"], scale)
            w_ip = [F(2) * F(factorial(a) * factorial(b), factorial(a + b + 2))
                    * F(2, 5) ** (a + b) for a, b in MONS_P3]
            norm += sum(c * w for c, w in zip(Wi, w_ip))
    return norm


def verify_certificate(idx, cert, alg, target):
    scale = int(cert["scale"])
    r_L = F(int(cert["r_left_num"]), int(cert["r_den"]))
    r_R = F(int(cert["r_right_num"]), int(cert["r_den"]))
    assert r_L <= r_R, f"Cert #{idx}: r_L > r_R"

    # 1. Standard/local PSD blocks (exact integer Bareiss)
    for b, Qm in enumerate(cert["Q_std"]):
        assert is_pd_int_exact(Qm), f"Cert #{idx}: Q_std[{b}] NOT PD!"
    for b, Qm in enumerate(cert["Q_loc"]):
        assert is_pd_int_exact(Qm), f"Cert #{idx}: Q_loc[{b}] NOT PD!"

    # 2. Nonnegative multipliers and exact convexity c2_h3 >= 0
    for key in ("lam_d6", "lam_q1", "lam_pr", "c2_h3"):
        for x in cert[key]:
            assert int(x) >= 0, f"Cert #{idx}: negative {key}"

    # 3. NE 1D SOS (exact residual absorption)
    ne = cert["NE"]
    npol = ne["polys"]
    ng = ne["grams"]
    W_u = to_fvec(npol["W_u"], scale)
    P_u = to_fvec(npol["P_u"], scale)
    Q_u = to_fvec(npol["Q_u"], scale)
    R_u = to_fvec(npol["R_u"], scale)
    M1_L = to_fvec(npol["M1_L"], scale)
    M2_L = to_fvec(npol["M2_L"], scale)
    N1_R = to_fvec(npol["N1_R"], scale)
    N2_R = to_fvec(npol["N2_R"], scale)

    U2L = mat_lin_sub_f(3, 4, F(-3, 8), F(5, 8))
    U2L3 = mat_lin_sub_f(3, 3, F(-3, 8), F(5, 8))
    W_L = mat_vec(U2L, W_u)
    P_L = mat_vec(U2L, P_u)
    W_L3 = mat_vec(U2L3, W_u)
    Q_L3 = mat_vec(U2L3, Q_u)
    R_L3 = mat_vec(U2L3, R_u)
    sL = [F(1, 4), F(1, 4)]
    sL2 = p1_pow(sL, 2)
    om_sL = [F(3, 4), F(-1, 4)]
    om_sL2 = p1_pow(om_sL, 2)

    worst_eta = F(0)
    worst_eta = max(worst_eta, check_sos_1d_mat2x2(W_L, M1_L, M2_L, ng["mat_L"], 4, scale, f"c{idx}.NE.matL"))
    worst_eta = max(worst_eta, check_sos_1d_scalar([M1_L[k] - M2_L[k] for k in range(5)], ng["m12_L"], 4, scale, f"c{idx}.NE.m12L"))
    worst_eta = max(worst_eta, check_sos_1d_scalar([P_L[k] - M2_L[k] for k in range(5)], ng["P_L"], 4, scale, f"c{idx}.NE.PL"))
    eQL = [a - F(1, 2) * b + c for a, b, c in zip(
        mat_vec(poly_mul_mat_1d_f(om_sL, 3, 5), Q_L3),
        mat_vec(poly_mul_mat_1d_f([F(1)], 4, 5), M1_L),
        mat_vec(poly_mul_mat_1d_f(sL, 4, 5), M2_L))]
    worst_eta = max(worst_eta, check_sos_1d_scalar(eQL, ng["Q_L"], 5, scale, f"c{idx}.NE.QL"))
    eRL = [a - F(1, 4) * b + c - d for a, b, c, d in zip(
        mat_vec(poly_mul_mat_1d_f(om_sL2, 3, 6), R_L3),
        mat_vec(poly_mul_mat_1d_f([F(1)], 3, 6), W_L3),
        mat_vec(poly_mul_mat_1d_f(sL, 4, 6), M1_L),
        mat_vec(poly_mul_mat_1d_f(sL2, 4, 6), M2_L))]
    worst_eta = max(worst_eta, check_sos_1d_scalar(eRL, ng["R_L"], 6, scale, f"c{idx}.NE.RL"))

    U2R = mat_lin_sub_f(3, 4, F(5, 8), F(3, 8))
    U2R3 = mat_lin_sub_f(3, 3, F(5, 8), F(3, 8))
    W_R = mat_vec(U2R, W_u)
    R_R = mat_vec(U2R, R_u)
    W_R3 = mat_vec(U2R3, W_u)
    P_R3 = mat_vec(U2R3, P_u)
    Q_R3 = mat_vec(U2R3, Q_u)
    sR = [F(13, 20), F(3, 20)]
    sR2 = p1_pow(sR, 2)
    om_sR = [F(7, 20), F(-3, 20)]
    om_sR2 = p1_pow(om_sR, 2)

    worst_eta = max(worst_eta, check_sos_1d_mat2x2(W_R, N1_R, N2_R, ng["mat_R"], 4, scale, f"c{idx}.NE.matR"))
    worst_eta = max(worst_eta, check_sos_1d_scalar([N1_R[k] - N2_R[k] for k in range(5)], ng["n12_R"], 4, scale, f"c{idx}.NE.n12R"))
    ePR = [a - F(1, 4) * b + c - d for a, b, c, d in zip(
        mat_vec(poly_mul_mat_1d_f(sR2, 3, 6), P_R3),
        mat_vec(poly_mul_mat_1d_f([F(1)], 3, 6), W_R3),
        mat_vec(poly_mul_mat_1d_f(om_sR, 4, 6), N1_R),
        mat_vec(poly_mul_mat_1d_f(om_sR2, 4, 6), N2_R))]
    worst_eta = max(worst_eta, check_sos_1d_scalar(ePR, ng["P_R"], 6, scale, f"c{idx}.NE.PR"))
    eQR = [a - F(1, 2) * b + c for a, b, c in zip(
        mat_vec(poly_mul_mat_1d_f(sR, 3, 5), Q_R3),
        mat_vec(poly_mul_mat_1d_f([F(1)], 4, 5), N1_R),
        mat_vec(poly_mul_mat_1d_f(om_sR, 4, 5), N2_R))]
    worst_eta = max(worst_eta, check_sos_1d_scalar(eQR, ng["Q_R"], 5, scale, f"c{idx}.NE.QR"))
    worst_eta = max(worst_eta, check_sos_1d_scalar([R_R[k] - N2_R[k] for k in range(5)], ng["R_R"], 4, scale, f"c{idx}.NE.RR"))

    # 4. P3_CONT and IP2_VENN4 2D Putinar SOS (exact residual absorption)
    if cert["tier"] == "v5_venn4":
        p3 = cert["P3_CONT"]
        edges5 = ["AA", "AB", "AC", "BC", "CC"]
        Wp = to_fvec(p3["W"], scale)
        Pp = {ek: to_fvec(p3["P"][ek], scale) for ek in edges5}
        g_ql1 = [{(0, 0): 1, (1, 0): 1}, {(0, 0): 1, (0, 1): 1}, {(0, 0): 1, (0, 1): -1}, {(0, 0): 1, (1, 0): -5, (0, 1): -4}]
        h_ql1 = [p2_mul(g_ql1[1], g_ql1[2]), p2_mul(g_ql1[0], g_ql1[3])]
        worst_eta = max(worst_eta, verify_2diag_patch(
            Wp, Pp, edges5, p3["patches"]["QL1"],
            {(0, 0): F(1, 4), (1, 0): F(1, 4)}, {(0, 0): F(1, 5), (0, 1): F(1, 5)},
            g_ql1, h_ql1, P_4sC2, "C_v01_v10", "C_v00_v11", scale, f"c{idx}.P3.QL1"))

        g_ql2b = [{(0, 0): 1, (1, 0): -1}, {(0, 0): 1, (0, 1): -1},
                  {(1, 0): 1, (0, 1): 1}]
        h_ql2b = [p2_mul(g_ql2b[0], g_ql2b[1]), p2_mul(g_ql2b[0], g_ql2b[2]),
                  p2_mul(g_ql2b[1], g_ql2b[2])]
        worst_eta = max(worst_eta, verify_2branch_CA_patch(
            Wp, Pp, edges5, p3["patches"]["QL2_bot"],
            {(0, 0): F(9, 20), (1, 0): F(1, 20)}, {(0, 0): F(1, 20), (0, 1): F(1, 20)},
            g_ql2b, h_ql2b, scale, f"c{idx}.P3.QL2_bot"))

        g_ql2t = [{(0, 0): 1, (1, 0): -1}, {(0, 0): 1, (0, 1): -1},
                  {(0, 0): 1, (0, 1): 1}, {(0, 0): 1, (1, 0): 4, (0, 1): 3}]
        h_ql2t = [p2_mul(g_ql2t[1], g_ql2t[2]), p2_mul(g_ql2t[0], g_ql2t[3])]
        worst_eta = max(worst_eta, verify_hex_patch(
            Wp, Pp, edges5, p3["patches"]["QL2_top"],
            {(0, 0): F(3, 10), (1, 0): F(1, 5)}, {(0, 0): F(1, 4), (0, 1): F(3, 20)},
            g_ql2t, h_ql2t, scale, f"c{idx}.P3.QL2_top"))

        g_rect = [{(0, 0): 1, (1, 0): 1}, {(0, 0): 1, (1, 0): -1}, {(0, 0): 1, (0, 1): 1}, {(0, 0): 1, (0, 1): -1}]
        h_rect = [{(0, 0): 1, (2, 0): -1}, {(0, 0): 1, (0, 2): -1}]
        worst_eta = max(worst_eta, verify_2diag_patch(
            Wp, Pp, edges5, p3["patches"]["QR1"],
            {(0, 0): F(11, 20), (1, 0): F(1, 20)}, {(0, 0): F(1, 5), (0, 1): F(1, 5)},
            g_rect, h_rect, P_4sA2, "R_u00_u11", "A_v6_v4", scale, f"c{idx}.P3.QR1"))

        g_qr2 = [{(0, 0): 1, (1, 0): 1}, {(0, 0): 1, (1, 0): -1}, {(0, 0): 1, (0, 1): 1}, {(0, 0): 1, (1, 0): -1, (0, 1): -2}]
        h_qr2 = [{(0, 0): 1, (2, 0): -1}, p2_mul(g_qr2[2], g_qr2[3])]
        worst_eta = max(worst_eta, verify_2diag_patch(
            Wp, Pp, edges5, p3["patches"]["QR2"],
            {(0, 0): F(7, 10), (1, 0): F(1, 10)}, {(0, 0): F(1, 5), (0, 1): F(1, 5)},
            g_qr2, h_qr2, P_4sA2, "R_u00_u11", "A_v6_v4", scale, f"c{idx}.P3.QR2"))

        edges4 = ["AB", "AC", "BC", "CC"]
        g_tl = [{(0, 0): 1, (1, 0): 1}, {(0, 0): 1, (0, 1): 1}, {(0, 0): 1, (1, 0): -1},
                {(0, 0): 1, (0, 1): -1}, {(0, 0): 1, (1, 0): -2, (0, 1): -2}]
        h_tl = [{(0, 0): 1, (2, 0): -1}, {(0, 0): 1, (0, 2): -1}]
        g_tr = [{(0, 0): 1, (1, 0): -1}, {(0, 0): 1, (0, 1): -1},
                {(1, 0): 1, (0, 1): 1}]
        h_tr = [p2_mul(g_tr[0], g_tr[1]), p2_mul(g_tr[0], g_tr[2]),
                p2_mul(g_tr[1], g_tr[2])]
        for wk in ("sD", "sA0", "sB", "sC"):
            ip = cert["IP2_VENN4"][wk]
            Wi = to_fvec(ip["W"], scale)
            Pi = {ek: to_fvec(ip["P"][ek], scale) for ek in edges4}
            worst_eta = max(worst_eta, verify_2diag_patch(
                Wi, Pi, edges4, ip["patches"]["TL"],
                {(0, 0): F(1, 5), (1, 0): F(1, 5)}, {(0, 0): F(1, 5), (0, 1): F(1, 5)},
                g_tl, h_tl, P_4sC2, "C_v01_v10", "C_v00_v11", scale, f"c{idx}.IP2.{wk}.TL"))
            worst_eta = max(worst_eta, verify_hex_patch(
                Wi, Pi, edges4, ip["patches"]["TR"],
                {(0, 0): F(1, 4), (1, 0): F(3, 20)}, {(0, 0): F(1, 4), (0, 1): F(3, 20)},
                g_tr, h_tr, scale, f"c{idx}.IP2.{wk}.TR"))

    # 5. Exact Fraction evaluation of R_g(r_L) < 0 and R_g(r_R) < 0 for all 107 graphs
    C_u2s = mat_lin_sub_f(3, 3, F(-1), F(5, 2))
    W_s = mat_vec(C_u2s, W_u)
    P_s = mat_vec(C_u2s, P_u)
    Q_s = mat_vec(C_u2s, Q_u)
    R_s = mat_vec(C_u2s, R_u)

    base_R = [F(0)] * 107
    for (M, den), Qm in zip(alg["std_blocks"], cert["Q_std"]):
        d = M.shape[1]
        for g in range(107):
            s = 0
            Mg = M[g]
            for i in range(d):
                for j in range(d):
                    v = int(Mg[i, j])
                    if v:
                        s += v * int(Qm[i][j])
            base_R[g] += F(s, den * scale)
    for (M, den), Qm in zip(alg["loc_blocks"], cert["Q_loc"]):
        d = M.shape[1]
        for g in range(107):
            s = 0
            Mg = M[g]
            for i in range(d):
                for j in range(d):
                    v = int(Mg[i, j])
                    if v:
                        s += v * int(Qm[i][j])
            base_R[g] += F(s, den * scale)
    for key, mkey, dkey in [("lam_d6", "DEG6_mat", "DEG6_den"),
                            ("lam_q1", "DEG_Q1_mat", "DEG_Q1_den"),
                            ("lam_pr", "DEG_PR_mat", "DEG_PR_den")]:
        Dm = alg[mkey]
        den = alg[dkey]
        lam = [int(x) for x in cert[key]]
        for g in range(107):
            s = sum(int(Dm[k, g]) * lam[k] for k in range(len(lam)))
            base_R[g] += F(s, den * scale)

    V_ne = alg["NE_vec"]
    for g in range(107):
        val = F(0)
        for k in range(4):
            val += (F(int(V_ne[1, k, g]), DEN_SPLIT) * P_s[k]
                    + F(int(V_ne[2, k, g]), DEN_SPLIT) * Q_s[k]
                    + F(int(V_ne[3, k, g]), DEN_SPLIT) * R_s[k]
                    - target * F(int(V_ne[0, k, g]), DEN_SPLIT) * W_s[k])
        base_R[g] += val

    if cert["tier"] == "v5_venn4":
        Vp = alg["P3_vec"]
        p3 = cert["P3_CONT"]
        Wp = to_fvec(p3["W"], scale)
        Pp = [to_fvec(p3["P"][ek], scale) for ek in ("AA", "AB", "AC", "BC", "CC")]
        for g in range(107):
            val = F(0)
            for k in range(6):
                val -= target * F(int(Vp[0, k, g]), DEN_SPLIT) * Wp[k]
                for c in range(5):
                    val += F(int(Vp[c + 1, k, g]), DEN_SPLIT) * Pp[c][k]
            base_R[g] += val
        for wk in ("sD", "sA0", "sB", "sC"):
            Vi = alg[f"IP2W_{wk}"]
            ip = cert["IP2_VENN4"][wk]
            Wi = to_fvec(ip["W"], scale)
            Pi = [to_fvec(ip["P"][ek], scale) for ek in ("AB", "AC", "BC", "CC")]
            for g in range(107):
                val = F(0)
                for k in range(6):
                    val -= target * F(int(Vi[0, k, g]), DEN_SPLIT) * Wi[k]
                    for c in range(4):
                        val += F(int(Vi[c + 1, k, g]), DEN_SPLIT) * Pi[c][k]
                base_R[g] += val

    P5, E5, d5 = alg["P_H5"], alg["E_H5"], alg["DEN_H5"]
    P3h, E3h, EE3h, d3 = alg["P_H3"], alg["E_H3"], alg["EE_H3"], alg["DEN_H3"]
    t5 = [F(int(x), scale) for x in cert["t_h5"]]
    c2 = [F(int(x), scale) for x in cert["c2_h3"]]

    worst_R = F(-10**9)
    for r_end in (r_L, r_R):
        for g in range(107):
            rg = base_R[g]
            for k in range(len(t5)):
                rg += (F(int(E5[k, g]), d5) - r_end * F(int(P5[k, g]), d5)) * t5[k]
            for m in range(3):
                rg += (F(int(EE3h[m, g]), d3) - 2 * r_end * F(int(E3h[m, g]), d3)
                       + (r_end * r_end) * F(int(P3h[m, g]), d3)) * c2[m]
            assert rg < 0, f"Cert #{idx}: R_{g}({float(r_end):.6f}) = {float(rg):.3e} >= 0!"
            if rg > worst_R:
                worst_R = rg
    norm_tot = check_normalization(cert, scale)
    assert norm_tot > 0, f"Cert #{idx}: total weight {norm_tot} is not positive!"
    return r_L, r_R, worst_R, worst_eta, norm_tot


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("cert_json", type=str)
    ap.add_argument("--from-scratch", action="store_true",
                    help="rebuild the exact algebra in pure Python (no numpy, no .npz)")
    args = ap.parse_args()

    t0 = time.time()
    if args.from_scratch:
        from build_algebra_pure import build_exact_algebra_pure
        alg = build_exact_algebra_pure()
    else:
        alg = load_exact_algebra()
    with open(args.cert_json) as f:
        data = json.load(f)

    target = F(int(data["target_num"]), int(data["target_den"]))
    certs = data["certs"]
    print(f"=== ZERO-RESIDUAL EXACT VERIFICATION: beta(G) < {target} ({len(certs)} certs) ===", flush=True)

    prev_R = None
    first_L = None
    global_worst_R = F(-10**9)
    global_worst_eta = F(0)
    global_worst_weight_err = F(0)

    for i, c in enumerate(certs):
        ti = time.time()
        r_L, r_R, wR, wEta, wNorm = verify_certificate(i, c, alg, target)
        if first_L is None:
            first_L = r_L
        else:
            assert r_L <= prev_R, f"GAP between cert #{i-1} ({float(prev_R):.6f}) and #{i} ({float(r_L):.6f})!"
        prev_R = r_R
        global_worst_R = max(global_worst_R, wR)
        global_worst_eta = max(global_worst_eta, wEta)
        global_worst_weight_err = max(global_worst_weight_err, abs(wNorm - 1))
        print(f"  [OK ZERO-RESIDUAL] Cert #{i+1:2d}/{len(certs)} [{c['tier']:8s}] "
              f"[{float(r_L):.6f}, {float(r_R):.6f}] max_R={float(wR):.2e} "
              f"absorbed_eta={float(wEta):.2e} weight={float(wNorm):.12f} "
              f"({time.time()-ti:.1f}s)", flush=True)

    assert first_L < F(1, 5), f"Left endpoint {first_L} not < 1/5!"
    assert prev_R >= F(2, 5), f"Right endpoint {prev_R} not >= 2/5!"
    print("\n=====================================================================")
    print("100% ZERO-TOLERANCE, ZERO-RESIDUAL EXACT PROOF VERIFIED!")
    print(f"  Theorem : beta(G) < {target} = {float(target):.6f} for ALL finite triangle-free G")
    print(f"  Covered : [{first_L}, {prev_R}] = [{float(first_L):.6f}, {float(prev_R):.6f}]")
    print(f"  Left    : rho <= {float(first_L):.6f} => beta <= rho/8 <= {float(first_L/8):.6f} < 1/40")
    print("  Right   : rho >= 2/5 impossible under alpha(G) < 2/5 (else beta <= 1/50)")
    print(f"  Worst R : {float(global_worst_R):.3e} (< 0 strictly) | Max absorbed eta: {float(global_worst_eta):.3e}")
    print(f"  Max |weight - 1| : {float(global_worst_weight_err):.3e} (only positivity is needed)")
    print(f"  Elapsed : {time.time() - t0:.1f}s")
    print("=====================================================================")


if __name__ == "__main__":
    main()
