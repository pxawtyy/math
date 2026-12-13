#!/usr/bin/env python3
"""Rigorous pure mpmath.iv (40 dps, zero float64, zero numpy/scipy) verification of:
  [1] 2D uncentered clipped kurtosis kappa_4(clip_2(h_2)) <= -0.21016 < -21/100
      over ALL (mu, V) in [3,4] x [0, V_max(mu)] (3-valued r_A in {2,4,6});
  [2] 2D true centered clipped kurtosis kappa_4^ctr(clip_2(h_2)) <= -0.34003 < -17/50
      over ALL (mu, V) in [3,4] x [0, V_max(mu)];
  [3] Joint Hankel-+1 explosion constant inf_{mu in [3,4]} C(mu) >= 0.15977 > 0.1597;
  [4] PD6-Sharp exact Bessel torus concentration rate/m <= 0.416191 < 1/2 (m >= 5).
"""
from fractions import Fraction
import heapq
import mpmath as mp

mp.mp.dps = 40
iv = mp.iv
iv.dps = 40

def iv_frac(f: Fraction): return iv.mpf(f.numerator) / iv.mpf(f.denominator)
def iv_lo(z): return mp.mpf(z.a)
def iv_hi(z): return mp.mpf(z.b)

def enclose_Vmax_iv(ma: Fraction, mb: Fraction):
    a, b = iv_frac(ma), iv_frac(mb)
    Va, Vb = 7 - a - 12 / a, 7 - b - 12 / b
    lo, hi = min(iv_lo(Va), iv_lo(Vb)), max(iv_hi(Va), iv_hi(Vb))
    peak = 2 * iv.sqrt(3)
    if iv_lo(a) <= iv_hi(peak) and iv_hi(b) >= iv_lo(peak):
        hi = max(hi, iv_hi(7 - 4 * iv.sqrt(3)))
    return iv.mpf([max(mp.mpf(0), lo), hi])

def eval_psi_cell(ua_f: Fraction, ub_f: Fraction, c_iv, lam_iv, f0_iv, nu_iv):
    mid_f = (ua_f + ub_f) / 2
    u_mid = iv_frac(mid_f)
    half_w = iv_hi(iv_frac((ub_f - ua_f) / 2))
    v = u_mid - f0_iv
    d = iv.mpf([-half_w, half_w])
    p0 = u_mid**4 - c_iv * u_mid**2 - nu_iv * u_mid - lam_iv * v**2
    p1 = 4 * u_mid**3 - 2 * c_iv * u_mid - nu_iv - 2 * lam_iv * v
    p2 = 6 * u_mid**2 - c_iv - lam_iv
    p3 = 4 * u_mid
    return p0 + d * (p1 + d * (p2 + d * (p3 + d)))

def certify_max_psi(lo_f: Fraction, hi_f: Fraction, c_iv, lam_iv, f0_iv, nu_iv, min_w=Fraction(1, 64)):
    n0 = 8
    step = (hi_f - lo_f) / n0
    heap = []
    best_lb = mp.mpf('-inf')
    for ep in (lo_f, hi_f):
        ve = eval_psi_cell(ep, ep, c_iv, lam_iv, f0_iv, nu_iv)
        if iv_lo(ve) > best_lb: best_lb = iv_lo(ve)
    for j in range(n0):
        a_f, b_f = lo_f + step * j, lo_f + step * (j + 1)
        val = eval_psi_cell(a_f, b_f, c_iv, lam_iv, f0_iv, nu_iv)
        mid_f = (a_f + b_f) / 2
        vm = eval_psi_cell(mid_f, mid_f, c_iv, lam_iv, f0_iv, nu_iv)
        if iv_lo(vm) > best_lb: best_lb = iv_lo(vm)
        heap.append((-iv_hi(val), a_f, b_f))
    heapq.heapify(heap)
    while heap:
        _, a_f, b_f = heap[0]
        if (b_f - a_f) <= min_w: break
        heapq.heappop(heap)
        mid_f = (a_f + b_f) / 2
        for ca, cb in ((a_f, mid_f), (mid_f, b_f)):
            val = eval_psi_cell(ca, cb, c_iv, lam_iv, f0_iv, nu_iv)
            cm = (ca + cb) / 2
            vm = eval_psi_cell(cm, cm, c_iv, lam_iv, f0_iv, nu_iv)
            if iv_lo(vm) > best_lb: best_lb = iv_lo(vm)
            if iv_hi(val) > best_lb: heapq.heappush(heap, (-iv_hi(val), ca, cb))
    return max(best_lb, -heap[0][0] if heap else best_lb)

def interp_knots(knots, x_f: Fraction):
    for i in range(len(knots) - 1):
        if knots[i][0] <= x_f <= knots[i + 1][0]:
            t = (x_f - knots[i][0]) / (knots[i + 1][0] - knots[i][0])
            return tuple(knots[i][j] + t * (knots[i + 1][j] - knots[i][j]) for j in range(1, len(knots[i])))
    raise ValueError(x_f)

KNOTS_UNC = [
    (Fraction(300,100), Fraction(575,100), Fraction(4000,100)),
    (Fraction(305,100), Fraction(553,100), Fraction(1614,100)),
    (Fraction(310,100), Fraction(534,100), Fraction(1248,100)),
    (Fraction(315,100), Fraction(514,100), Fraction(1106,100)),
    (Fraction(320,100), Fraction(494,100), Fraction(1007,100)),
    (Fraction(330,100), Fraction(456,100), Fraction(884,100)),
    (Fraction(340,100), Fraction(423,100), Fraction(808,100)),
    (Fraction(350,100), Fraction(394,100), Fraction(755,100)),
    (Fraction(360,100), Fraction(369,100), Fraction(715,100)),
    (Fraction(370,100), Fraction(356,100), Fraction(739,100)),
    (Fraction(380,100), Fraction(383,100), Fraction(991,100)),
    (Fraction(390,100), Fraction(433,100), Fraction(1623,100)),
    (Fraction(400,100), Fraction(542,100), Fraction(6862,100)),
]

KNOTS_CTR = [
    (Fraction(3,1),    Fraction(533,100), Fraction(1021,50), Fraction(19,5)),
    (Fraction(61,20),  Fraction(247,50),  Fraction(1251,100),Fraction(329,100)),
    (Fraction(31,10),  Fraction(481,100), Fraction(1149,100),Fraction(151,50)),
    (Fraction(63,20),  Fraction(469,100), Fraction(1077,100),Fraction(137,50)),
    (Fraction(16,5),   Fraction(229,50),  Fraction(51,5),    Fraction(251,100)),
    (Fraction(33,10),  Fraction(109,25),  Fraction(943,100), Fraction(209,100)),
    (Fraction(17,5),   Fraction(417,100), Fraction(89,10),   Fraction(167,100)),
    (Fraction(7,2),    Fraction(199,50),  Fraction(423,50),  Fraction(33,25)),
    (Fraction(18,5),   Fraction(19,5),    Fraction(203,25),  Fraction(24,25)),
    (Fraction(37,10),  Fraction(363,100), Fraction(196,25),  Fraction(3,5)),
    (Fraction(19,5),   Fraction(191,50),  Fraction(197,20),  Fraction(21,50)),
    (Fraction(39,10),  Fraction(433,100), Fraction(807,50),  Fraction(11,50)),
    (Fraction(4,1),    Fraction(271,50),  Fraction(3417,50), Fraction(-1,50)),
]

def eval_2d_box(ma: Fraction, mb: Fraction, ta: Fraction, tb: Fraction, mode: str):
    mu_iv = iv.mpf([iv_lo(iv_frac(ma)), iv_hi(iv_frac(mb))])
    t_iv = iv.mpf([iv_lo(iv_frac(ta)), iv_hi(iv_frac(tb))])
    Vmax_iv = enclose_Vmax_iv(ma, mb)
    V_iv = t_iv * Vmax_iv
    eps_iv = 2 - 2 / iv.sqrt(1 + V_iv)
    sd_iv = iv.sqrt(mu_iv * (1 + V_iv))
    f2_iv, f4_iv, f6_iv = (2 - mu_iv) / sd_iv, (4 - mu_iv) / sd_iv, (6 - mu_iv) / sd_iv
    p4_iv = (mu_iv / 4) * (1 - t_iv) * Vmax_iv
    if mode == "unc":
        c_f, lam_f = interp_knots(KNOTS_UNC, (ma + mb) / 2)
        nu_f = Fraction(0)
        lo_f, hi_f = Fraction(-2), Fraction(2)
    else:
        c_f, lam_f, nu_f = interp_knots(KNOTS_CTR, (ma + mb) / 2)
        s_hi = iv_hi(iv.sqrt(iv.mpf(iv_hi(eps_iv))))
        M_eff = Fraction(2, 1) + Fraction(int(mp.ceil(s_hi * 1000)), 1000)
        lo_f, hi_f = -M_eff, M_eff
    c_iv, lam_iv, nu_iv = iv_frac(c_f), iv_frac(lam_f), iv_frac(nu_f)
    min_w = Fraction(1, 64) if (mb - ma) >= Fraction(1, 40) else Fraction(1, 256)
    v2 = certify_max_psi(lo_f, hi_f, c_iv, lam_iv, f2_iv, nu_iv, min_w=min_w)
    v4 = certify_max_psi(lo_f, hi_f, c_iv, lam_iv, f4_iv, nu_iv, min_w=min_w)
    v6 = certify_max_psi(lo_f, hi_f, c_iv, lam_iv, f6_iv, nu_iv, min_w=min_w)
    p0a, p0b = (iv_frac(ma) - 2) / 4, (iv_frac(mb) - 2) / 4
    base_hi = max(iv_hi((1 - p0a) * v2 + p0a * v6), iv_hi((1 - p0b) * v2 + p0b * v6))
    p4_term_hi = iv_hi(p4_iv * (iv.mpf(v4) - (iv.mpf(v2) + iv.mpf(v6)) / 2))
    return iv_hi(lam_iv * eps_iv + iv.mpf(base_hi) + iv.mpf(p4_term_hi) + c_iv**2 / 12)

def certify_2d_adaptive(mode: str, target_mp, max_boxes=450):
    queue = []
    for l in range(20):
        ma, mb = Fraction(3) + Fraction(l, 20), Fraction(3) + Fraction(l + 1, 20)
        for j in range(2):
            ta, tb = Fraction(j, 2), Fraction(j + 1, 2)
            queue.append((-eval_2d_box(ma, mb, ta, tb, mode), ma, mb, ta, tb))
    heapq.heapify(queue)
    certified_max, total_evals, leaves = mp.mpf('-inf'), len(queue), 0
    while queue and total_evals < max_boxes:
        neg_ub, ma, mb, ta, tb = heapq.heappop(queue)
        ub = -neg_ub
        if ub < target_mp:
            certified_max = max(certified_max, ub)
            leaves += 1
            continue
        if (mb - ma) * 16 >= (tb - ta):
            mm = (ma + mb) / 2
            children = ((ma, mm, ta, tb), (mm, mb, ta, tb))
        else:
            tm = (ta + tb) / 2
            children = ((ma, mb, ta, tm), (ma, mb, tm, tb))
        for cma, cmb, cta, ctb in children:
            heapq.heappush(queue, (-eval_2d_box(cma, cmb, cta, ctb, mode), cma, cmb, cta, ctb))
            total_evals += 1
    while queue:
        neg_ub, *_ = heapq.heappop(queue)
        certified_max = max(certified_max, -neg_ub)
        leaves += 1
    assert certified_max < target_mp
    return certified_max, leaves

def iv_besseli0(x_iv, terms=120):
    half_x2 = (x_iv / 2) ** 2
    s, term = iv.mpf(0), iv.mpf(1)
    for k in range(terms):
        s += term
        term = term * half_x2 / ((k + 1) ** 2)
    r = half_x2 / ((terms + 1) ** 2)
    assert iv_hi(r) < 1
    return s + iv.mpf([0, iv_hi(term / (1 - r))])

def main():
    ub_u, leaves_u = certify_2d_adaptive("unc", mp.mpf('-0.21'))
    print(f"[1] 2D Uncentered kappa_4(clip_2(h_2)) <= {mp.nstr(ub_u, 10)} < -21/100 ({leaves_u} boxes) PASS")
    ub_c, leaves_c = certify_2d_adaptive("ctr", mp.mpf('-0.34'))
    print(f"[2] 2D Centered   kappa_4^ctr(clip_2(h_2)) <= {mp.nstr(ub_c, 10)} < -17/50 ({leaves_c} boxes) PASS")
    min_C = mp.mpf('inf')
    for l in range(200):
        ma, mb = Fraction(3) + Fraction(l, 200), Fraction(3) + Fraction(l + 1, 200)
        mu_iv = iv.mpf([iv_lo(iv_frac(ma)), iv_hi(iv_frac(mb))])
        V_hi = iv_hi(enclose_Vmax_iv(ma, mb))
        eps_hi = iv_hi(2 - 2 / iv.sqrt(1 + iv.mpf(V_hi)))
        min_C = min(min_C, iv_lo(((1 - iv.sqrt(iv.mpf(eps_hi))) ** 4) / iv.sqrt(mu_iv)))
    assert min_C > mp.mpf('0.1597')
    print(f"[3] Joint Hankel-+1 constant inf C(mu) >= {mp.nstr(min_C, 10)} > 0.1597 (4*C >= {mp.nstr(4*min_C, 10)}) PASS")
    t_crit = (iv.sqrt(6) + iv.sqrt(2)) / 4
    c0 = iv_frac(Fraction(149379, 10000))
    rateN = iv_besseli0(c0) * iv.exp(-c0 * t_crit)
    ratem = iv.sqrt(rateN)
    assert iv_hi(ratem) < mp.mpf('0.5') and iv_hi((iv.mpf(2) ** 5) * (rateN ** 2)) < 1
    print(f"[4] PD6-Sharp D_bin rate/m <= {mp.nstr(iv_hi(ratem), 10)} < 1/2 (m >= 5) PASS")

if __name__ == "__main__":
    main()
