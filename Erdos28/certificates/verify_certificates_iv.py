import json
import os
import sys
import time
from fractions import Fraction
import mpmath
from mpmath import iv

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))

iv.dps = 20  # 20 decimal digits of precision in rigorous interval arithmetic


def iv_frac(num, den=1):
    return iv.mpf(num) / iv.mpf(den)


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / iv.mpf(2)


def iv_sinh(x):
    return (iv.exp(x) - iv.exp(-x)) / iv.mpf(2)


def iv_tanh(x):
    e2 = iv.exp(iv.mpf(2) * x)
    return (e2 - iv.mpf(1)) / (e2 + iv.mpf(1))


def iv_Mtilde_point(z_iv, w_iv, lam_iv):
    u = iv_cosh(z_iv)
    v = iv_cosh(w_iv)
    r = iv.mpf(2) * iv.sqrt(u * v) / (u + v)
    return iv.mpf(2) * (lam_iv + iv.mpf(1)) * r - iv.mpf(4) * (iv.mpf(1) + iv.mpf(1) / (u * v)) * (r**3)


def f_hom_iv(rr, lam_iv):
    return (lam_iv + iv.mpf(1)) / iv.mpf(2) * rr - (lam_iv + iv.mpf(10)) * (rr**3) + iv.mpf(12) * (rr**5)


def bound_pos_d2_subcell_iv(u_iv, v_iv, lam_iv, b4_iv, b2_iv, r_crits_iv):
    q = u_iv / v_iv
    q_lo, q_hi = iv.mpf(q.a), iv.mpf(q.b)
    r_q = lambda qq: iv.mpf(2) * iv.sqrt(qq) / (iv.mpf(1) + qq)
    rq_lo = r_q(q_lo)
    rq_hi = r_q(q_hi)
    r_min = min(rq_lo.a, rq_hi.a)
    r_max = iv.mpf(1).b if (q.a <= 1 <= q.b) else max(rq_lo.b, rq_hi.b)
    r_iv = iv.mpf([r_min, r_max])

    # Exact homogeneous part on [r_min, r_max] using the critical points
    f_lo = f_hom_iv(iv.mpf(r_min), lam_iv)
    f_hi = f_hom_iv(iv.mpf(r_max), lam_iv)
    h_min = min(f_lo.a, f_hi.a)
    h_max = max(f_lo.b, f_hi.b)
    for rc in r_crits_iv:
        if rc.b >= r_min and rc.a <= r_max:
            fc = f_hom_iv(rc, lam_iv)
            h_min = min(h_min, fc.a)
            h_max = max(h_max, fc.b)
    hom_iv = iv.mpf([h_min, h_max])

    # t = u / (u + v) = q / (1 + q) (strictly increasing in q)
    t_lo = (q_lo / (iv.mpf(1) + q_lo)).a
    t_hi = min(iv.mpf(1).b, (q_hi / (iv.mpf(1) + q_hi)).b)
    t_iv = iv.mpf([t_lo, t_hi])
    s_iv = iv.mpf(
        [
            max(iv.mpf(0).a, (iv.mpf(1) - iv.mpf(t_hi)).a),
            min(iv.mpf(1).b, (iv.mpf(1) - iv.mpf(t_lo)).b),
        ]
    )

    # Evaluation of Bernstein b4 (degree 4) and b2 (degree 2)
    t2 = t_iv * t_iv
    t3 = t2 * t_iv
    t4 = t2 * t2
    s2 = s_iv * s_iv
    s3 = s2 * s_iv
    s4 = s2 * s2
    p4_iv = b4_iv[0] * s4 + b4_iv[1] * t_iv * s3 + b4_iv[2] * t2 * s2 + b4_iv[3] * t3 * s_iv + b4_iv[4] * t4
    p2_iv = b2_iv[0] * s2 + b2_iv[1] * t_iv * s_iv + b2_iv[2] * t2

    inv_S2 = iv.mpf(1) / ((u_iv + v_iv) ** 2)
    pref = (r_iv / iv.mpf(2)) / (u_iv * u_iv)
    tot = hom_iv + pref * (p4_iv + p2_iv * inv_S2)
    # Only the positive part of d_zz can make the bilinear interpolant exceed the
    # function: in one variable I[f]-f = -(f''/2)(x-a)(x-b) with (x-a)(x-b) <= 0,
    # so I[f]-f <= (h^2/8) sup max(0,f'').  tot.b is a rigorous upper bound for
    # d_zz, hence max(0,tot.b) bounds sup max(0,d_zz).
    return max(tot.b, iv.mpf(0))


def verify_certificate_file(cert_path, theorems):
    t_start = time.time()
    if not os.path.isabs(cert_path) and not os.path.exists(cert_path):
        cert_path = os.path.join(SCRIPT_DIR, cert_path)
    with open(cert_path, "r") as f:
        cert = json.load(f)

    lam_int = cert["lambda"]
    N_int = cert["N"]
    z_max = cert["z_max"]
    h_num = cert["h_num"]
    h_den = cert["h_den"]
    h_iv = iv_frac(h_num, h_den)
    lam_iv = iv.mpf(lam_int)
    b4_iv = [iv.mpf(x) for x in cert["b4_bernstein"]]
    b2_iv = [iv.mpf(x) for x in cert["b2_bernstein"]]
    Q_scale = cert["Q_scale"]
    Q_int = cert["Q_int"]
    c_scale = cert["c_scale"]
    c_int = cert["c_int"]
    beta_scale = cert["beta_scale"]
    beta_int = cert["beta_int"]
    n = N_int + 1
    R = len(Q_int[0])

    print("=" * 80)
    print(f"INDEPENDENT VERIFIER mpmath.iv ({iv.dps} dps) - {cert_path} (lambda={lam_int}, N={N_int}, R={R})")
    print("=" * 80)

    # ------------------------------------------------------------------
    # PILLAR 1: P_rat = Q_rat @ Q_rat.T in EXACT integers (algebraic PSD)
    # ------------------------------------------------------------------
    P_scale2 = Q_scale * Q_scale
    P_num = [[0] * n for _ in range(n)]
    for i in range(n):
        Qi = Q_int[i]
        for j in range(i, n):
            Qj = Q_int[j]
            val = sum(Qi[m] * Qj[m] for m in range(R))
            P_num[i][j] = val
            P_num[j][i] = val
    print(f"[PILLAR 1] Exact PSD: P = Q Q^T with Q in (1/{Q_scale}) Z^({n}x{R}) -> PASSED (algebraic identity)")

    # ------------------------------------------------------------------
    # PILLAR 2: RIGOROUS upper bound for |d^2 tilde_M_lam / dz^2| in mpmath.iv
    #          and check M_nodes[i,j] - delta[i,j] - P_rat[i,j] > 0
    # ------------------------------------------------------------------
    Aq = iv.mpf(60)
    Bq = -iv.mpf(3 * (lam_int + 10))
    Cq = iv_frac(lam_int + 1, 2)
    disc = iv.sqrt(Bq * Bq - iv.mpf(4) * Aq * Cq)
    r_crits_iv = []
    for sgn in (-1, 1):
        r2 = (-Bq + iv.mpf(sgn) * disc) / (iv.mpf(2) * Aq)
        if r2.b > 0 and r2.a < 1:
            r_crits_iv.append(iv.sqrt(r2))

    z_nodes_iv = [iv_frac(k * h_num, h_den) for k in range(n)]
    z_sub2_iv = [iv_frac(k * h_num, 2 * h_den) for k in range(2 * N_int + 1)]
    u_sub2_lo = [iv_cosh(z).a for z in z_sub2_iv]
    u_sub2_hi = [iv_cosh(z).b for z in z_sub2_iv]
    u_sub2_cell = [iv.mpf([u_sub2_lo[k], u_sub2_hi[k + 1]]) for k in range(2 * N_int)]
    u_1x_cell = [iv.mpf([u_sub2_lo[2 * k], u_sub2_hi[2 * k + 2]]) for k in range(N_int)]

    M_zz = [[None] * N_int for _ in range(N_int)]
    for a in range(N_int):
        for b in range(N_int):
            if abs(a - b) <= 16 or (a <= 16 and b <= 16):
                m_val = max(
                    bound_pos_d2_subcell_iv(u_sub2_cell[2 * a], u_sub2_cell[2 * b], lam_iv, b4_iv, b2_iv, r_crits_iv),
                    bound_pos_d2_subcell_iv(u_sub2_cell[2 * a], u_sub2_cell[2 * b + 1], lam_iv, b4_iv, b2_iv, r_crits_iv),
                    bound_pos_d2_subcell_iv(u_sub2_cell[2 * a + 1], u_sub2_cell[2 * b], lam_iv, b4_iv, b2_iv, r_crits_iv),
                    bound_pos_d2_subcell_iv(u_sub2_cell[2 * a + 1], u_sub2_cell[2 * b + 1], lam_iv, b4_iv, b2_iv, r_crits_iv),
                )
            else:
                m_val = bound_pos_d2_subcell_iv(u_1x_cell[a], u_1x_cell[b], lam_iv, b4_iv, b2_iv, r_crits_iv)
            M_zz[a][b] = m_val

    h2_div_8 = (h_iv * h_iv) / iv.mpf(8)
    E_cell_hi = [[(h2_div_8 * (iv.mpf(M_zz[a][b]) + iv.mpf(M_zz[b][a]))).b for b in range(N_int)] for a in range(N_int)]

    def refine_cell_2x2(a, b):
        m_ab = max(
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * a], u_sub2_cell[2 * b], lam_iv, b4_iv, b2_iv, r_crits_iv),
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * a], u_sub2_cell[2 * b + 1], lam_iv, b4_iv, b2_iv, r_crits_iv),
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * a + 1], u_sub2_cell[2 * b], lam_iv, b4_iv, b2_iv, r_crits_iv),
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * a + 1], u_sub2_cell[2 * b + 1], lam_iv, b4_iv, b2_iv, r_crits_iv),
        )
        m_ba = max(
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * b], u_sub2_cell[2 * a], lam_iv, b4_iv, b2_iv, r_crits_iv),
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * b], u_sub2_cell[2 * a + 1], lam_iv, b4_iv, b2_iv, r_crits_iv),
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * b + 1], u_sub2_cell[2 * a], lam_iv, b4_iv, b2_iv, r_crits_iv),
            bound_pos_d2_subcell_iv(u_sub2_cell[2 * b + 1], u_sub2_cell[2 * a + 1], lam_iv, b4_iv, b2_iv, r_crits_iv),
        )
        M_zz[a][b] = m_ab
        M_zz[b][a] = m_ba
        val = (h2_div_8 * (iv.mpf(m_ab) + iv.mpf(m_ba))).b
        E_cell_hi[a][b] = val
        E_cell_hi[b][a] = val

    min_slack = None
    for i in range(n):
        ar = [a for a in (i - 1, i) if 0 <= a < N_int]
        for j in range(i, n):
            br = [b for b in (j - 1, j) if 0 <= b < N_int]
            delta_hi = max(E_cell_hi[a][b] for a in ar for b in br)
            M_ij = iv_Mtilde_point(z_nodes_iv[i], z_nodes_iv[j], lam_iv)
            P_ij = iv_frac(P_num[i][j], P_scale2)
            slack = M_ij - iv.mpf(delta_hi) - P_ij
            if slack.a <= 0:
                for a in ar:
                    for b in br:
                        refine_cell_2x2(a, b)
                delta_hi = max(E_cell_hi[a][b] for a in ar for b in br)
                slack = M_ij - iv.mpf(delta_hi) - P_ij
                if slack.a <= 0:
                    raise AssertionError(f"PILLAR 2 FAILED at node ({i},{j}) even at 2x2: slack.a = {slack.a}")
            if min_slack is None or slack.a < min_slack:
                min_slack = slack.a
    print(f"[PILLAR 2] M_nodes - delta_iv - P_rat > 0 at all {n}x{n} nodes: PASSED (min_slack.a = {float(min_slack):.3e})")

    # ------------------------------------------------------------------
    # PILLAR 3: Weights w_hat, B_rig and psi_nodes in pure mpmath.iv
    # ------------------------------------------------------------------
    # m_tr must match generate_certificates.py (m_tr = 400).  The trapezoid rule
    # for the weight pieces is then identical in both places up to float rounding,
    # and the rigorous error bound below is ~1e-9, so the exponential minorant can
    # be fitted with a very small relative margin (see PILLAR 5/6).
    m_tr = 400
    dz_iv = h_iv / iv.mpf(m_tr)
    err_tr_hi = ((h_iv * dz_iv * dz_iv / iv.mpf(12)) * ((iv.mpf(1) / h_iv + iv_frac(1, 2)) / iv.pi)).b
    err_iv = iv.mpf([-err_tr_hi, err_tr_hi])

    w_iv = [iv.mpf(0) for _ in range(n)]
    for k in range(N_int):
        s_dec = iv.mpf(0)
        s_asc = iv.mpf(0)
        for j in range(m_tr + 1):
            t_j = iv_frac(j, m_tr)
            z_j = z_nodes_iv[k] + h_iv * t_j
            g_j = iv.mpf(1) / (iv.pi * iv.sqrt(iv_cosh(z_j)))
            wt = dz_iv / iv.mpf(2) if (j == 0 or j == m_tr) else dz_iv
            s_dec += wt * (iv.mpf(1) - t_j) * g_j
            s_asc += wt * t_j * g_j
        w_iv[k] += s_dec + err_iv
        w_iv[k + 1] += s_asc + err_iv

    tail_pref = (iv.sqrt(iv.mpf(2)) / iv.pi) * iv.exp(-iv_frac(z_max, 2))
    tail_fac_lo = (iv.mpf(1) / iv.sqrt(iv.mpf(1) + iv.exp(iv.mpf(-2 * z_max)))).a
    w_iv[N_int] += tail_pref * iv.mpf([tail_fac_lo, iv.mpf(1).b])

    B_iv = iv.mpf(0)
    for m in range(R):
        s_m = iv.mpf(0)
        for i in range(n):
            if Q_int[i][m] != 0:
                s_m += iv_frac(Q_int[i][m], Q_scale) * w_iv[i]
        B_iv += s_m * s_m
    sqrt_B_iv = iv.sqrt(B_iv)

    psi_iv = []
    for i in range(n):
        num = iv.mpf(0)
        for j in range(n):
            num += iv_frac(P_num[i][j], P_scale2) * w_iv[j]
        psi_iv.append(num / sqrt_B_iv)

    print(f"[PILLAR 3] w_hat and B_rig in mpmath.iv: PASSED (B_rig in [{float(B_iv.a):.7f}, {float(B_iv.b):.7f}])")

    # ------------------------------------------------------------------
    # PILLAR 4: Analytic monotonicity H_*'(Delta) < 0 on ALL of (0, inf)
    # ------------------------------------------------------------------
    min_mono = None
    for k in range(N_int):
        bk = (psi_iv[k + 1] - psi_iv[k]) / h_iv
        p_min_lo = min(psi_iv[k].a, psi_iv[k + 1].a)
        if bk.a < 0:
            zh = z_nodes_iv[k + 1]
            ch = iv_cosh(zh)
            sh = iv_sinh(zh)
            fac_hi = min(iv_frac(1, 2).b, (ch * sh / (ch * ch + iv.mpf(1))).b)
            margin = iv.mpf(p_min_lo) + iv.mpf(2) * iv.mpf(bk.a) * iv.mpf(fac_hi)
        else:
            margin = iv.mpf(p_min_lo)
        assert margin.a > 0, f"PILLAR 4 FAILED on interval {k}: margin.a = {margin.a}"
        if min_mono is None or margin.a < min_mono:
            min_mono = margin.a
    assert psi_iv[N_int].a > 0, "psi_N must be > 0 for the tail to decrease"
    print(f"[PILLAR 4] Analytic proof of H_*'(Delta) < 0 on (0, inf): PASSED (min_margin.a = {float(min_mono):.5f})")

    # ------------------------------------------------------------------
    # PILLAR 5: H_*(Delta) > L(Delta) on ALL of (0, inf) in pure mpmath.iv
    # ------------------------------------------------------------------
    assert all(x >= 0 for x in c_int), "PILLAR 5 requires non-negative c_int for monotonicity of L(Delta)!"
    assert all(beta_int[i] < beta_int[i + 1] for i in range(len(beta_int) - 1)), "beta_int must be strictly increasing!"
    c_iv = [iv_frac(x, c_scale) for x in c_int]
    b_iv = [iv_frac(x, beta_scale) for x in beta_int]
    assert b_iv[0] == iv_frac(1, 2), "The first beta must be 1/2!"

    D_max_int = 30
    assert (-iv.log(iv_tanh(iv_frac(D_max_int, 4)))).b <= h_iv.a, "z(D_max) must lie in the first cell [0, h]!"
    tail_L = c_iv[0]
    for ck, bk in zip(c_iv[1:], b_iv[1:]):
        tail_L += ck * iv.exp(-(bk - iv_frac(1, 2)) * iv.mpf(D_max_int))
    psi_min_first = min(psi_iv[0].a, psi_iv[1].a)
    assert psi_min_first > tail_L.b, f"PILLAR 5 (tail) FAILED: {psi_min_first} <= {tail_L.b}"

    D_N_iv = -iv.mpf(2) * iv.log(iv_tanh(iv_frac(z_max, 2)))
    tail_H_pref = (psi_iv[N_int] * iv.exp(iv_frac(z_max, 2))) / (iv.mpf(2) * iv.sqrt(iv.mpf(2)))

    def eval_H_iv(D_pt):
        if D_pt.b <= D_N_iv.a:
            return tail_H_pref / (iv_cosh(D_pt / iv.mpf(4)) * iv.sqrt(iv_cosh(D_pt / iv.mpf(2))))
        elif D_pt.a >= D_N_iv.b:
            z_pt = -iv.log(iv_tanh(D_pt / iv.mpf(4)))
            k_lo = int(mpmath.floor(mpmath.mpf(z_pt.a.a) * h_den / h_num))
            k_hi = int(mpmath.floor(mpmath.mpf(z_pt.b.b) * h_den / h_num))
            k_lo = max(0, min(N_int - 1, k_lo))
            k_hi = max(0, min(N_int - 1, k_hi))
            h_min_v = None
            h_max_v = None
            for k in range(k_lo, k_hi + 1):
                t_loc = (z_pt - z_nodes_iv[k]) / h_iv
                t_a = max(iv.mpf(0).a, t_loc.a)
                t_b = min(iv.mpf(1).b, t_loc.b)
                if t_a <= t_b:
                    tl = iv.mpf([t_a, t_b])
                    pv = (iv.mpf(1) - tl) * psi_iv[k] + tl * psi_iv[k + 1]
                    h_min_v = pv.a if h_min_v is None else min(h_min_v, pv.a)
                    h_max_v = pv.b if h_max_v is None else max(h_max_v, pv.b)
            return iv.mpf([h_min_v, h_max_v]) / iv.sqrt(iv.mpf(2) * iv_sinh(D_pt))
        else:
            v1 = tail_H_pref / (iv_cosh(D_pt / iv.mpf(4)) * iv.sqrt(iv_cosh(D_pt / iv.mpf(2))))
            psi_lo = min(psi_iv[N_int - 1].a, psi_iv[N_int].a)
            return iv.mpf([min(v1.a, psi_lo / iv.sqrt(iv.mpf(2) * iv_sinh(D_pt)).b), v1.b])

    def eval_L_iv(D_pt):
        s = iv.mpf(0)
        for ck, bk in zip(c_iv, b_iv):
            s += ck * iv.exp(-bk * D_pt)
        return s

    init_pts = [Fraction(0)]
    for p in range(23, 0, -1):
        init_pts.append(Fraction(1, 2**p))
    for k in range(1, 61):
        init_pts.append(Fraction(k, 2))
    init_pts = sorted(set(init_pts))

    init_La = [eval_L_iv(iv_frac(pt.numerator, pt.denominator)) for pt in init_pts]
    init_Hb = [eval_H_iv(iv_frac(pt.numerator, pt.denominator)) for pt in init_pts]
    stack_d = [
        (init_pts[k], init_La[k], init_pts[k + 1], init_Hb[k + 1], 0)
        for k in range(len(init_pts) - 1)
    ]
    checked_HL = 0
    max_depth = 18
    while stack_d:
        a_f, La, b_f, Hb, dep = stack_d.pop()
        if (Hb - La).a > 0:
            checked_HL += 1
        else:
            assert dep < max_depth, f"PILLAR 5 FAILED on [{float(a_f)}, {float(b_f)}]: Hb.a={Hb.a}, La.b={La.b}"
            mid = (a_f + b_f) / 2
            Dmid = iv_frac(mid.numerator, mid.denominator)
            Hmid = eval_H_iv(Dmid)
            Lmid = eval_L_iv(Dmid)
            stack_d.append((a_f, La, mid, Hmid, dep + 1))
            stack_d.append((mid, Lmid, b_f, Hb, dep + 1))

    L0_iv = sum(ck / bk for ck, bk in zip(c_iv, b_iv))
    print(
        f"[PILLAR 5] H_*(Delta) > L(Delta) on ALL of (0, inf) (mpmath.iv): PASSED "
        f"({checked_HL} subintervals + tail >= 30, L0 in [{float(L0_iv.a):.6f}, {float(L0_iv.b):.6f}])"
    )

    # ------------------------------------------------------------------
    # PILLAR 6: Global spectral inequality for each associated theorem
    # ------------------------------------------------------------------
    def eval_Lhat_iv(om_pt):
        om2 = om_pt * om_pt
        s = iv.mpf(0)
        for ck, bk in zip(c_iv, b_iv):
            s += (ck * bk) / (bk * bk + om2)
        return s

    for th in theorems:
        name = th["name"]
        eq_A = Fraction(th["eq_A_num"], th["eq_A_den"])
        eq_C = Fraction(th["eq_C_num"], th["eq_C_den"])
        alpha_f = Fraction(th["alpha_num"], th["alpha_den"])

        slack_rat = eq_C - alpha_f * alpha_f
        assert slack_rat > 0, f"{name}: alpha^2 >= eq_C!"
        assert eq_A >= 1, f"{name}: eq_A >= 1 required for monotonicity of RHS(omega)!"

        alpha_iv = iv_frac(alpha_f.numerator, alpha_f.denominator)
        eq_A_iv = iv_frac(eq_A.numerator, eq_A.denominator)

        # Tail omega >= 6
        lhs_6 = iv.mpf(2) * alpha_iv * (c_iv[0] * b_iv[0]) / (b_iv[0] * b_iv[0] + iv.mpf(36))
        rhs_6 = iv.mpf(2) * iv.pi * (eq_A_iv + iv.mpf(144)) * iv.exp(-iv.mpf(6) * iv.pi)
        assert (lhs_6 - rhs_6).a > 0, f"{name}: tail om >= 6 failed!"

        # Adaptive bisection on [0, 6] (reusing endpoint evaluations)
        def eval_rhs_iv(om_pt):
            return (eq_A_iv + iv.mpf(4) * om_pt * om_pt) * iv.pi / iv_cosh(iv.pi * om_pt)

        om_pts = [Fraction(k, 4) for k in range(25)]
        om_rhs = [eval_rhs_iv(iv_frac(pt.numerator, pt.denominator)) for pt in om_pts]
        om_lhs = [iv.mpf(2) * alpha_iv * eval_Lhat_iv(iv_frac(pt.numerator, pt.denominator)) for pt in om_pts]
        om_stack = [(om_pts[k], om_rhs[k], om_pts[k + 1], om_lhs[k + 1], 0) for k in range(24)]
        checked_om = 0
        min_gap_om = None
        while om_stack:
            oa_f, rhs_a, ob_f, lhs_b, dep = om_stack.pop()
            diff = lhs_b - rhs_a
            if diff.a > 0:
                checked_om += 1
                if min_gap_om is None or diff.a < min_gap_om:
                    min_gap_om = diff.a
            else:
                assert dep < 16, f"{name}: PILLAR 6 FAILED on [{float(oa_f)}, {float(ob_f)}]: diff.a={diff.a}"
                mid = (oa_f + ob_f) / 2
                omid = iv_frac(mid.numerator, mid.denominator)
                rhs_mid = eval_rhs_iv(omid)
                lhs_mid = iv.mpf(2) * alpha_iv * eval_Lhat_iv(omid)
                om_stack.append((oa_f, rhs_a, mid, lhs_mid, dep + 1))
                om_stack.append((mid, rhs_mid, ob_f, lhs_b, dep + 1))

        print(f"[PILLAR 6] {name}:")
        print(f"          alpha = {alpha_f} ({float(alpha_f):.6f}), EXACT slack = {slack_rat} ({float(slack_rat):+.6f} > 0)")
        print(
            f"          2*alpha*L_hat(om) > RHS(om) on [0, inf): PASSED "
            f"({checked_om} subintervals + tail >= 6, min_gap.a = {float(min_gap_om):.4e})  >>> Q.E.D. <<<"
        )

    print(f"Verification time for {cert_path}: {time.time() - t_start:.2f}s\n")


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if which in ("lam6", "all"):
        verify_certificate_file(
            "cert_lam6.json",
            [
                {
                    "name": "THEOREM A (D_Abel(E) < 1/4 => limsup r_A(n) >= 6)",
                    "eq_A_num": 24,
                    "eq_A_den": 1,
                    "eq_C_num": 30,
                    "eq_C_den": 1,
                    "alpha_num": 219,
                    "alpha_den": 40,
                }
            ],
        )
    if which in ("lam8", "all"):
        verify_certificate_file(
            "cert_lam8.json",
            [
                {
                    "name": "THEOREM B1 (Asymptotic base, p0 = 0 => limsup r_A(n) >= 8)",
                    "eq_A_num": 48,
                    "eq_A_den": 1,
                    "eq_C_num": 84,
                    "eq_C_den": 1,
                    "alpha_num": 229,
                    "alpha_den": 25,
                },
                {
                    "name": "THEOREM B2 (D_Abel(E) < 1/400 => limsup r_A(n) >= 8)",
                    "eq_A_num": 48,
                    "eq_A_den": 1,
                    "eq_C_num": 8379,
                    "eq_C_den": 100,
                    "alpha_num": 91535,
                    "alpha_den": 10000,
                },
                {
                    "name": "THEOREM C (d_{4,6} > 1/2 => limsup r_A(n) >= 10)",
                    "eq_A_num": 62,
                    "eq_A_den": 1,
                    "eq_C_num": 140,
                    "eq_C_den": 1,
                    "alpha_num": 5915,
                    "alpha_den": 500,
                },
            ],
        )
    if which in ("sandor", "all"):
        # Sándor (2008) critical intervals t = 2,...,6.
        # Critical-case data: A_t(lambda) = 2(lambda-1)(t+1)^2 - lambda,
        # C_t(lambda) = (lambda-1) t (t+1)^2 (t+2), alpha_t < sqrt(C_t(lambda)).
        verify_certificate_file(
            "cert_lam20.json",
            [
                {
                    "name": "SANDOR t=2 (mu=17/2)",
                    "eq_A_num": 322, "eq_A_den": 1,
                    "eq_C_num": 1368, "eq_C_den": 1,
                    "alpha_num": 3698, "alpha_den": 100,
                },
                {
                    "name": "SANDOR t=3 (mu=31/2)",
                    "eq_A_num": 588, "eq_A_den": 1,
                    "eq_C_num": 4560, "eq_C_den": 1,
                    "alpha_num": 33763, "alpha_den": 500,
                },
            ],
        )
        verify_certificate_file(
            "cert_lam44.json",
            [
                {
                    "name": "SANDOR t=4 (mu=49/2)",
                    "eq_A_num": 2106, "eq_A_den": 1,
                    "eq_C_num": 25800, "eq_C_den": 1,
                    "alpha_num": 160623, "alpha_den": 1000,
                },
                {
                    "name": "SANDOR t=5 (mu=71/2)",
                    "eq_A_num": 3052, "eq_A_den": 1,
                    "eq_C_num": 54180, "eq_C_den": 1,
                    "alpha_num": 232765, "alpha_den": 1000,
                },
                {
                    "name": "SANDOR t=6 (mu=97/2)",
                    "eq_A_num": 4170, "eq_A_den": 1,
                    "eq_C_num": 101136, "eq_C_den": 1,
                    "alpha_num": 318018, "alpha_den": 1000,
                },
            ],
        )
