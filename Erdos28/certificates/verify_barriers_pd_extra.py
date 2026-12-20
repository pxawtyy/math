#!/usr/bin/env python3
"""
verify_barriers_pd_extra.py — Unified zero-float64 verification suite for the
Phase-Doubling / Paley / Barrier #15-eps extensions to Erdos28/papers/barriers/barriers.tex.

Usage:
  python3 verify_barriers_pd_extra.py           # runs blocks [1/5]..[5/5] (~19s)
  python3 verify_barriers_pd_extra.py --cpsat   # also runs OR-Tools CP-SAT even/lift checks (~24s)

Zero float64 in every certification path:
- [prop1_singer_mod]   65-dps mpmath.iv certification of all 4 cases of Prop. 1.
- [prop2_pinch]        Exact fractions.Fraction identity lhs - rhs = d_pen / k^2 >= 0.
- [barrier15_eps]      140-bit certified integer-ball Bluestein FFT (pure Python + mpmath.iv
                         65 dps, rigorously tracking L_inf rounding & twiddle error balls),
                         cross-checked against O(m^2) direct mpmath.iv on m=127, 331 and
                         (optionally, if installed) python-flint Arb ball arithmetic, certifying
                         J_PD < C_PD at m=127 (k=19), m=331 (k=31), and strictly inside mu in (3,4)
                         at m=24571 (k=272, mu=3.011029, width ~2.51e-33, margin >= 7.59e-4).
- [thm3_pd5_quant]     65-dps mpmath.iv pointwise integrality for Singer m=133 (+T and T^c)
                         and exact Fraction check of the (E - E_bar)*1_{-A} convolution identity
                         on A_103, A_127, A_133, A_151, A_185 plus 15/16 > 1/4.
- [thm4_mellin_jacobi] 65-dps mpmath.iv certification of Mellin-Jacobi diagonalization,
                         parallelogram law, exact NQR mean & centered variance identities,
                         orthogonal decomposition of ||f_-||_2^2, and two-term lower bound on
                         ||P_-(QR_p) e_A||_2^2 for p in {13, 19, 29, 31} (0 in/out of A).
"""

import argparse
import math
import time
from fractions import Fraction
import numpy as np
import mpmath as mp

mp.mp.dps = 65
mp.iv.dps = 65


def _fmt(iv_val, digits=10):
    return mp.nstr(mp.mpf(iv_val), digits)


def _mul_f3(u, v, poly, q):
    a0, a1, a2 = poly
    c0 = u[0] * v[0]
    c1 = u[0] * v[1] + u[1] * v[0]
    c2 = u[0] * v[2] + u[1] * v[1] + u[2] * v[0]
    c3 = u[1] * v[2] + u[2] * v[1]
    c4 = u[2] * v[2]
    c1 += c4 * a0
    c2 += c4 * a1
    c3 += c4 * a2
    c0 += c3 * a0
    c1 += c3 * a1
    c2 += c3 * a2
    return (c0 % q, c1 % q, c2 % q)


def _pow_f3(u, e, poly, q):
    res = (1, 0, 0)
    base = u
    while e > 0:
        if e & 1:
            res = _mul_f3(res, base, poly, q)
        base = _mul_f3(base, base, poly, q)
        e >>= 1
    return res


def find_primitive_cubic(q):
    order = q**3 - 1
    tmp = order
    factors = []
    d = 2
    while d * d <= tmp:
        if tmp % d == 0:
            factors.append(d)
            while tmp % d == 0:
                tmp //= d
        d += 1
    if tmp > 1:
        factors.append(tmp)
    x = (0, 1, 0)
    for a2 in range(q):
        for a1 in range(q):
            for a0 in range(1, q):
                poly = (a0, a1, a2)
                if _pow_f3(x, order, poly, q) != (1, 0, 0):
                    continue
                if all(_pow_f3(x, order // f, poly, q) != (1, 0, 0) for f in factors):
                    return poly
    raise RuntimeError(f"No primitive cubic found for q={q}")


def build_singer_set(q, poly=None, verify_ds=True):
    if poly is None:
        poly = find_primitive_cubic(q)
    M = q * q + q + 1
    cur = (1, 0, 0)
    x = (0, 1, 0)
    D = []
    for i in range(M):
        if cur[2] == 0:
            D.append(i)
        cur = _mul_f3(cur, x, poly, q)
    assert len(D) == q + 1
    if verify_ds:
        seen = bytearray(M)
        for a in D:
            for b in D:
                if a != b:
                    d = (a - b) % M
                    assert seen[d] == 0, f"Duplicate difference {d}"
                    seen[d] = 1
        assert sum(seen) == M - 1 and seen[0] == 0
    return M, D, poly


def _mpiv_to_int_certified(iv_val, B):
    """Round mp.iv.mpf to nearest multiple of 2^-B, certifying |val - q/2^B| <= 0.55 * 2^-B."""
    S = 1 << B
    scaled = iv_val * mp.iv.mpf(S)
    q = int(mp.nint(scaled.mid))
    err = abs(scaled - mp.iv.mpf(q))
    assert err.b <= mp.mpf("0.55"), f"Quantization interval too wide: {err}"
    return q


def _build_unit_roots_2level(D, sign, B):
    S = 1 << B
    half_S = 1 << (B - 1)
    R = int(math.isqrt(D)) + 1
    Q = (D + R - 1) // R
    step = (sign * 2 * mp.iv.pi) / D
    ur = [0] * R
    ui = [0] * R
    for r in range(R):
        ang = step * r
        ur[r] = _mpiv_to_int_certified(mp.iv.cos(ang), B)
        ui[r] = _mpiv_to_int_certified(mp.iv.sin(ang), B)
    vr = [0] * Q
    vi = [0] * Q
    for q_idx in range(Q):
        ang = step * (q_idx * R)
        vr[q_idx] = _mpiv_to_int_certified(mp.iv.cos(ang), B)
        vi[q_idx] = _mpiv_to_int_certified(mp.iv.sin(ang), B)
    wr = [0] * D
    wi = [0] * D
    idx = 0
    for q_idx in range(Q):
        vq_r = vr[q_idx]
        vq_i = vi[q_idx]
        lim = min(R, D - idx)
        for r in range(lim):
            ur_r = ur[r]
            ur_i = ui[r]
            wr[idx] = (ur_r * vq_r - ur_i * vq_i + half_S) >> B
            wi[idx] = (ur_r * vq_i + ur_i * vq_r + half_S) >> B
            idx += 1
    inv_S = mp.iv.mpf(1) / mp.iv.mpf(S)
    e1 = mp.iv.mpf("0.55") * mp.iv.sqrt(2) * inv_S
    e_rnd = (mp.iv.sqrt(2) / 2) * inv_S
    eps_w = e_rnd + e1 + (1 + e1) * e1
    return wr, wi, eps_w


def _int_radix2_fft_certified(ar, ai, wr, wi, B, M0_iv, E0_iv, eps_w_iv):
    L = len(ar)
    p = L.bit_length() - 1
    assert (1 << p) == L
    S = 1 << B
    half_S = 1 << (B - 1)
    j = 0
    for i in range(1, L):
        bit = L >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            ar[i], ar[j] = ar[j], ar[i]
            ai[i], ai[j] = ai[j], ai[i]
    length = 2
    while length <= L:
        half = length >> 1
        stride = L // length
        for start in range(0, L, length):
            for k in range(half):
                idx = k * stride
                w_r = wr[idx]
                w_i = wi[idx]
                i1 = start + k
                i2 = i1 + half
                vr = ar[i2]
                vi = ai[i2]
                tr = (w_r * vr - w_i * vi + half_S) >> B
                ti = (w_r * vi + w_i * vr + half_S) >> B
                ur = ar[i1]
                ui = ai[i1]
                ar[i1] = ur + tr
                ai[i1] = ui + ti
                ar[i2] = ur - tr
                ai[i2] = ui - ti
        length <<= 1
    inv_S = mp.iv.mpf(1) / mp.iv.mpf(S)
    e_rnd = (mp.iv.sqrt(2) / 2) * inv_S
    M = M0_iv
    E = E0_iv
    for _ in range(p):
        E = E + (e_rnd + eps_w_iv * M + (1 + eps_w_iv) * E)
        M = 2 * M
    return M, E


def bluestein_idft_certified(a_re_int, a_im_int, m, B, Ma_iv, Ea_iv):
    """Certified computation of Y[x] = sum_{xi=0}^{m-1} a[xi] exp(+2*pi*i*xi*x/m). ZERO float64."""
    S = 1 << B
    half_S = 1 << (B - 1)
    inv_S = mp.iv.mpf(1) / mp.iv.mpf(S)
    e_rnd = (mp.iv.sqrt(2) / 2) * inv_S

    L = 1
    while L < 2 * m - 1:
        L <<= 1
    p = L.bit_length() - 1

    ur2m, ui2m, eps_c = _build_unit_roots_2level(2 * m, +1, B)
    cr = [0] * m
    ci = [0] * m
    two_m = 2 * m
    for k in range(m):
        r = (k * k) % two_m
        cr[k] = ur2m[r]
        ci[k] = ui2m[r]

    wf_r, wf_i, eps_w = _build_unit_roots_2level(L, -1, B)
    wf_r = wf_r[: L // 2]
    wf_i = wf_i[: L // 2]
    wi_r = wf_r[:]
    wi_i = [-x for x in wf_i]

    Ar = [0] * L
    Ai = [0] * L
    for xi in range(m):
        ar_x = a_re_int[xi]
        ai_x = a_im_int[xi]
        c_r = cr[xi]
        c_i = ci[xi]
        Ar[xi] = (ar_x * c_r - ai_x * c_i + half_S) >> B
        Ai[xi] = (ar_x * c_i + ai_x * c_r + half_S) >> B
    M_A = Ma_iv
    E_A = e_rnd + eps_c * Ma_iv + (1 + eps_c) * Ea_iv

    Br = [0] * L
    Bi = [0] * L
    Br[0] = cr[0]
    Bi[0] = -ci[0]
    for k in range(1, m):
        Br[k] = cr[k]
        Bi[k] = -ci[k]
        Br[L - k] = cr[k]
        Bi[L - k] = -ci[k]
    M_B = mp.iv.mpf(1)
    E_B = eps_c

    _, E_FA = _int_radix2_fft_certified(Ar, Ai, wf_r, wf_i, B, M_A, E_A, eps_w)
    _, E_FB = _int_radix2_fft_certified(Br, Bi, wf_r, wf_i, B, M_B, E_B, eps_w)
    M_FA_true = m * M_A
    M_FB_true = mp.iv.mpf(2 * m - 1)

    Pr = [0] * L
    Pi = [0] * L
    for j in range(L):
        fa_r = Ar[j]
        fa_i = Ai[j]
        fb_r = Br[j]
        fb_i = Bi[j]
        Pr[j] = (fa_r * fb_r - fa_i * fb_i + half_S) >> B
        Pi[j] = (fa_r * fb_i + fa_i * fb_r + half_S) >> B
    M_P = M_FA_true * M_FB_true
    E_P = e_rnd + E_FA * M_FB_true + (M_FA_true + E_FA) * E_FB

    _, E_inv_unnorm = _int_radix2_fft_certified(Pr, Pi, wi_r, wi_i, B, M_P, E_P, eps_w)
    half_L = 1 << (p - 1)
    M_C_true = m * Ma_iv
    E_C = E_inv_unnorm / L + e_rnd

    Yr = [0] * m
    Yi = [0] * m
    for x in range(m):
        cx_r = (Pr[x] + half_L) >> p
        cx_i = (Pi[x] + half_L) >> p
        c_r = cr[x]
        c_i = ci[x]
        Yr[x] = (cx_r * c_r - cx_i * c_i + half_S) >> B
        Yi[x] = (cx_r * c_i + cx_i * c_r + half_S) >> B
    E_Y = e_rnd + eps_c * M_C_true + (1 + eps_c) * E_C
    return Yr, Yi, E_Y


def certify_phase_witness_bluestein(m, k, nums, denom_bits, S_set, T_set, B=140):
    """Zero-float64 certification of D_k, D_bin, J_PD upper bounds via 140-bit Bluestein FFT."""
    N = (m - 1) // 2
    assert len(nums) == N
    assert len(S_set) == k and len(set(S_set)) == k and all(0 <= x < m for x in S_set)
    assert 1 <= len(T_set) < m and len(set(T_set)) == len(T_set) and all(0 <= x < m for x in T_set)
    S_scale = 1 << B
    inv_S = mp.iv.mpf(1) / mp.iv.mpf(S_scale)
    denom = mp.iv.mpf(1 << denom_bits)

    w1r = [0] * m
    w1i = [0] * m
    w2r = [0] * m
    w2i = [0] * m
    for xi in range(1, N + 1):
        th = mp.iv.mpf(nums[xi - 1]) / denom
        c1 = _mpiv_to_int_certified(mp.iv.cos(th), B)
        s1 = _mpiv_to_int_certified(mp.iv.sin(th), B)
        c2 = _mpiv_to_int_certified(mp.iv.cos(2 * th), B)
        s2 = _mpiv_to_int_certified(mp.iv.sin(2 * th), B)
        w1r[xi] = c1
        w1i[xi] = s1
        w1r[m - xi] = c1
        w1i[m - xi] = -s1
        w2r[xi] = c2
        w2i[xi] = s2
        w2r[m - xi] = c2
        w2i[m - xi] = -s2
    Ea = mp.iv.mpf("0.55") * mp.iv.sqrt(2) * inv_S
    Ma = mp.iv.mpf(1)

    Y1r, _, E_Y1 = bluestein_idft_certified(w1r, w1i, m, B, Ma, Ea)
    Y2r, _, E_Y2 = bluestein_idft_certified(w2r, w2i, m, B, Ma, Ea)

    sum_Y1_int = sum(Y1r[x] for x in S_set)
    sum_Y2_int = sum(Y2r[x] for x in T_set)
    rad1 = (k * E_Y1).b
    rad2 = (len(T_set) * E_Y2).b
    sum_Y1_iv = mp.iv.mpf(sum_Y1_int) * inv_S + mp.iv.mpf([-rad1, rad1])
    sum_Y2_iv = mp.iv.mpf(sum_Y2_int) * inv_S + mp.iv.mpf([-rad2, rad2])

    inv_sqrt_m = mp.iv.mpf(1) / mp.iv.sqrt(m)
    Dk_iv = mp.iv.mpf(2) - mp.iv.mpf(1) / m - (mp.iv.mpf(2) / mp.iv.sqrt(k * (m - k))) * (sum_Y1_iv * inv_sqrt_m)
    tsz = len(T_set)
    c2_iv = (sum_Y2_iv * inv_sqrt_m) / mp.iv.sqrt(tsz * (m - tsz))
    Db_iv = mp.iv.mpf(1) - mp.iv.mpf(1) / m - c2_iv**2
    return Dk_iv, Db_iv, Dk_iv + Db_iv


def certify_phase_witness_direct_mpiv(m, k, nums, denom_bits, S_set, T_set):
    """Independent O(m^2) direct mpmath.iv certification (cross-check for m=127, 331)."""
    N = (m - 1) // 2
    denom = mp.iv.mpf(1 << denom_bits)
    pi2_m = 2 * mp.iv.pi / m
    cos_tab = [mp.iv.cos(pi2_m * r) for r in range(m)]
    sin_tab = [mp.iv.sin(pi2_m * r) for r in range(m)]

    sum_h1_S = mp.iv.mpf(0)
    sum_h2_T = mp.iv.mpf(0)
    for xi in range(1, N + 1):
        th = mp.iv.mpf(nums[xi - 1]) / denom
        c1 = mp.iv.cos(th)
        s1 = mp.iv.sin(th)
        c2 = mp.iv.cos(2 * th)
        s2 = mp.iv.sin(2 * th)
        sc = mp.iv.mpf(0)
        ss = mp.iv.mpf(0)
        for x in S_set:
            r = (xi * x) % m
            sc += cos_tab[r]
            ss += sin_tab[r]
        sum_h1_S += c1 * sc - s1 * ss
        tc = mp.iv.mpf(0)
        ts = mp.iv.mpf(0)
        for x in T_set:
            r = (xi * x) % m
            tc += cos_tab[r]
            ts += sin_tab[r]
        sum_h2_T += c2 * tc - s2 * ts

    inv_sqrt_m = mp.iv.mpf(1) / mp.iv.sqrt(m)
    Dk_iv = mp.iv.mpf(2) - mp.iv.mpf(1) / m - (mp.iv.mpf(2) / mp.iv.sqrt(k * (m - k))) * (2 * inv_sqrt_m * sum_h1_S)
    tsz = len(T_set)
    c2_iv = (2 * inv_sqrt_m * sum_h2_T) / mp.iv.sqrt(tsz * (m - tsz))
    Db_iv = mp.iv.mpf(1) - mp.iv.mpf(1) / m - c2_iv**2
    return Dk_iv, Db_iv, Dk_iv + Db_iv


def certify_phase_witness_flint(m, k, nums, denom_bits, S_set, T_set):
    """Optional Arb (python-flint) Bluestein cross-check (zero float64) when installed."""
    import flint
    flint.ctx.dps = 50
    N = (m - 1) // 2
    denom = flint.arb(1 << denom_bits)
    pi_over_m = flint.arb.pi() / m
    c = [None] * m
    for j in range(m):
        r = (j * j) % (2 * m)
        ang = pi_over_m * r
        c[j] = flint.acb(ang.cos(), ang.sin())
    B_poly = [c[abs(d)].conjugate() for d in range(-(m - 1), m)]
    pB = flint.acb_poly(B_poly)

    def _arb_idft_real_sum(w_vec, idx_set):
        pProd = flint.acb_poly([w_vec[xi] * c[xi] for xi in range(m)]) * pB
        tot = flint.arb(0)
        for x in idx_set:
            tot += (pProd[x + m - 1] * c[x]).real
        return tot

    w1 = [flint.acb(0)] * m
    w2 = [flint.acb(0)] * m
    for xi in range(1, N + 1):
        th = flint.arb(nums[xi - 1]) / denom
        z1 = flint.acb(th.cos(), th.sin())
        z2 = z1 * z1
        w1[xi] = z1
        w1[m - xi] = z1.conjugate()
        w2[xi] = z2
        w2[m - xi] = z2.conjugate()

    inv_sm = flint.arb(1) / flint.arb(m).sqrt()
    S_sum = _arb_idft_real_sum(w1, S_set) * inv_sm
    T_sum = _arb_idft_real_sum(w2, T_set) * inv_sm
    Dk_f = flint.arb(2) - flint.arb(1) / m - (flint.arb(2) / flint.arb(k * (m - k)).sqrt()) * S_sum
    tsz = len(T_set)
    c2_f = T_sum / flint.arb(tsz * (m - tsz)).sqrt()
    Db_f = flint.arb(1) - flint.arb(1) / m - c2_f * c2_f
    J_f = Dk_f + Db_f
    C_PD_f = (flint.arb(10) - 2 * flint.arb(6).sqrt() - 2 * flint.arb(2).sqrt() - flint.arb(3).sqrt()) / 4
    assert J_f < C_PD_f, f"Arb certification failed: J_f={J_f}, C_PD_f={C_PD_f}"
    return Dk_f, Db_f, J_f


def _intervals_overlap(a, b):
    return not (a.b < b.a or b.b < a.a)


def verify_prop1_singer_mod():
    print("[1/5] [prop1_singer_mod] Sharp affine Singer sign modulations in T^d...")
    pi = mp.iv.pi
    s2 = mp.iv.sqrt(2)
    s3 = mp.iv.sqrt(3)
    ds_mu4 = 2 - 4 * s2 / pi
    ds_mu3 = 2 - 4 * (mp.iv.mpf(3) ** (mp.iv.mpf(1) / 4)) / pi
    rand_floor = 2 - mp.iv.sqrt(pi)
    assert (rand_floor - ds_mu4).a > mp.mpf("0.0281")
    assert (2 * s3 / pi - 1).a > mp.mpf("0.1026")
    assert (1 - 4 / pi).b < mp.mpf("-0.2732")
    assert (pi**2 - 8).a > 0
    w_lo = s3 - 1
    assert ((pi**2 - 8) * (1 + w_lo**2) - 16 * w_lo).b < mp.mpf("-8.8")
    assert ((pi**2 - 8) * 2 - 16).b < mp.mpf("-12.2")
    print(f"  PASS: 2-4*sqrt(2)/pi = {_fmt(ds_mu4.mid, 10)} < 2-sqrt(pi) = {_fmt(rand_floor.mid, 10)} "
          f"(margin >= {_fmt((rand_floor - ds_mu4).a, 8)}); 2-4*3^(1/4)/pi = {_fmt(ds_mu3.mid, 10)}")


def verify_prop2_pinch():
    print("[2/5] [prop2_pinch] Bilateral integrality pinch on Var(Z_S)...")
    rng = np.random.default_rng(2026)
    test_cases = [
        (103, [0,1,8,9,13,14,23,30,34,61,64,66,72,76,79,81,93,100]),
        (127, [0,2,8,13,25,29,38,39,43,45,46,55,87,93,94,96,106,109,112,116,120,121]),
        (133, [0,1,4,5,16,19,20,25,38,54,64,66,76,80,83,93,100,101,106,123,125,131]),
        (185, [1,2,11,14,17,22,26,28,29,36,52,53,57,58,72,74,83,101,111,119,121,123,134,154,173,179]),
    ]
    for m in [53, 101, 199]:
        for mu in [3.1, 3.464, 3.9]:
            k = int(round(math.sqrt(mu * m)))
            test_cases.append((m, sorted(rng.choice(m, size=k, replace=False).tolist())))

    for m, S in test_cases:
        k = len(S)
        delta = [0] * m
        for a in S:
            for b in S:
                delta[(a - b) % m] += 1
        E2 = sum(d * d for d in delta)
        d_pen = sum((delta[h] - 3) * (delta[h] - 4) for h in range(1, m))
        assert d_pen >= 0
        lhs = Fraction(m * E2 - k**4, m * k**2)
        mu_f = Fraction(k * k, m)
        v_mu = (mu_f - 3) * (4 - mu_f) / mu_f
        rhs = Fraction(1) + v_mu - Fraction(7, k) + Fraction(12, k * k)
        assert lhs - rhs == Fraction(d_pen, k * k)
        assert lhs >= rhs
    print(f"  PASS: Exact rational identity lhs - rhs = d_pen/k^2 >= 0 verified on {len(test_cases)} sets.")


def _generate_singer3_witness(q, k_override=None, poly=None):
    """Deterministic search path returning exact integer/dyadic witness (m, k, nums, S, T)."""
    M, D, poly_used = build_singer_set(q, poly=poly, verify_ds=True)
    assert M % 3 == 0
    m = M // 3
    N = (m - 1) // 2
    ind_m = np.zeros(m)
    for d in D:
        ind_m[d % m] += 1.0
    if k_override is None:
        S_fixed = np.array(sorted(set(d % m for d in D)))
        k = len(S_fixed)
    else:
        k = k_override
        alpha_m = np.angle(np.fft.fft(ind_m)[1 : N + 1])
        w0 = np.zeros(m, dtype=complex)
        w0[1 : N + 1] = np.exp(1j * alpha_m)
        w0[N + 1 :] = np.conj(w0[1 : N + 1][::-1])
        h1_0 = np.real(np.fft.ifft(w0) * np.sqrt(m))
        S_fixed = np.argpartition(h1_0, -k)[-k:]
    indS = np.zeros(m)
    indS[S_fixed] = 1.0
    t1S = (indS - k / m) / np.sqrt((k / m) * (1 - k / m))
    fS = np.fft.fft(t1S)[1 : N + 1]
    th = np.angle(fS)
    vel = np.zeros(N)
    for it in range(1, 161):
        beta = 0.8 if it <= 40 else (2.5 if it <= 80 else (10.0 if it <= 120 else 40.0))
        w = np.zeros(m, dtype=complex)
        w[1 : N + 1] = np.exp(1j * th)
        w[N + 1 :] = np.conj(w[1 : N + 1][::-1])
        h2 = np.real(np.fft.ifft(w**2) * np.sqrt(m))
        g_h2 = (2.0 / m) * (h2 - np.tanh(2.0 * beta * h2))
        fg = np.fft.fft(g_h2)[1 : N + 1]
        e1 = np.exp(1j * th)
        e2 = e1 * e1
        grad = (4.0 / (m**1.5)) * np.imag(e1 * np.conj(fS)) - (4.0 / np.sqrt(m)) * np.imag(e2 * np.conj(fg))
        vel = 0.75 * vel - (0.22 * (N / 2.0)) * grad
        th = th + vel
    denom_bits = 16
    scale = 1 << denom_bits
    nums = [int(round(float(x) * scale)) for x in th]
    th_q = np.array(nums) / float(scale)
    w_q = np.zeros(m, dtype=complex)
    w_q[1 : N + 1] = np.exp(1j * th_q)
    w_q[N + 1 :] = np.conj(w_q[1 : N + 1][::-1])
    h1_q = np.real(np.fft.ifft(w_q) * np.sqrt(m))
    h2_q = np.real(np.fft.ifft(w_q**2) * np.sqrt(m))
    S_set = sorted(np.argpartition(h1_q, -k)[-k:].tolist())
    order = np.argsort(h2_q)
    h2s = h2_q[order]
    cs = np.cumsum(h2s)
    cs2 = np.cumsum(h2s**2)
    t_arr = np.arange(1, m)
    m1 = cs[:-1] / t_arr
    m2 = (cs[-1] - cs[:-1]) / (m - t_arr)
    tb = int(np.argmin((cs2[:-1] - t_arr * m1**2 + (cs2[-1] - cs2[:-1]) - (m - t_arr) * m2**2) / m)) + 1
    T_set = sorted(order[tb:].tolist())
    return m, k, nums, denom_bits, S_set, T_set, poly_used


def verify_barrier15_eps():
    print("[3/5] [barrier15_eps] Barrier #15-eps zero-float64 certification...")
    s3 = mp.iv.sqrt(3)
    vals_X = [-3 / s3, -1 / s3, 1 / s3, 3 / s3]
    probs = [mp.iv.mpf(1) / 8, mp.iv.mpf(3) / 8, mp.iv.mpf(3) / 8, mp.iv.mpf(1) / 8]
    vals_sgn = [mp.iv.mpf(-1), mp.iv.mpf(-1), mp.iv.mpf(1), mp.iv.mpf(1)]
    vals_Y = [2 * sg - s3 * x for sg, x in zip(vals_sgn, vals_X)]
    for y, ey in zip(vals_Y, [1, -1, 1, -1]):
        assert abs(y - ey).b < mp.mpf("1e-55")
    assert abs(sum(p * x * y for p, x, y in zip(probs, vals_X, vals_Y))).b < mp.mpf("1e-55")
    assert abs(sum(p * x * sg for p, x, sg in zip(probs, vals_X, vals_sgn)) - s3 / 2).b < mp.mpf("1e-55")

    C_PD_iv = (10 - 2 * mp.iv.sqrt(6) - 2 * mp.iv.sqrt(2) - s3) / 4
    print(f"  C_PD (65 dps) = [{_fmt(C_PD_iv.a, 16)}, {_fmt(C_PD_iv.b, 16)}]")

    try:
        import flint  # noqa: F401
        has_flint = True
    except ImportError:
        has_flint = False

    specs = [
        (19, None, True),
        (31, None, True),
        (271, 272, False),
    ]
    for q, k_ov, do_direct in specs:
        t0 = time.time()
        m, k, nums, denom_bits, S_set, T_set, poly_used = _generate_singer3_witness(q, k_override=k_ov)
        t1 = time.time()
        Dk_b, Db_b, J_b = certify_phase_witness_bluestein(m, k, nums, denom_bits, S_set, T_set, B=140)
        t2 = time.time()
        margin = C_PD_iv - J_b
        assert margin.a > 0, f"Certification failed for q={q}, m={m}: J={J_b}"
        tags = []
        if do_direct:
            Dk_d, Db_d, J_d = certify_phase_witness_direct_mpiv(m, k, nums, denom_bits, S_set, T_set)
            assert _intervals_overlap(Dk_b, Dk_d) and _intervals_overlap(Db_b, Db_d) and _intervals_overlap(J_b, J_d)
            assert (C_PD_iv - J_d).a > 0
            tags.append("direct-mpiv OVERLAP")
        if has_flint:
            import flint
            _, _, J_f = certify_phase_witness_flint(m, k, nums, denom_bits, S_set, T_set)
            assert abs(J_f - flint.arb(_fmt(J_b.mid, 35))) < flint.arb("1e-25")
            tags.append("Arb-flint OVERLAP")
        mu_iv = mp.iv.mpf(k * k) / m
        tag_str = (" [" + ", ".join(tags) + "]") if tags else ""
        print(f"  CERTIFIED q={q:3d} (poly={poly_used}), m={m:5d}, k={k:3d} (mu={_fmt(mu_iv.mid, 7)}): "
              f"Dk<={_fmt(Dk_b.b, 9)}, Db<={_fmt(Db_b.b, 9)}, J_PD<={_fmt(J_b.b, 10)} < C_PD "
              f"(margin>={_fmt(margin.a, 8)}, width={_fmt(J_b.delta, 3)}, gen={t1-t0:.2f}s, cert={t2-t1:.2f}s){tag_str}")


def verify_thm3_pd5_quant():
    print("[4/5] [thm3_pd5_quant] Quantitative pointwise integrality & S_4-swamping...")
    s3 = mp.iv.sqrt(3)
    singer_floor_mu3 = (2 - s3)**2 / (4 * s3)
    assert mp.mpf("0.0103629710") < singer_floor_mu3.a and singer_floor_mu3.b < mp.mpf("0.0103629712")

    M, T_singer, _ = build_singer_set(11, verify_ds=True)
    rng = np.random.default_rng(133)
    A_test = sorted(rng.choice(M, size=20, replace=False).tolist())
    k = len(A_test)
    inT = [1 if x in T_singer else 0 for x in range(M)]
    inA = [1 if x in A_test else 0 for x in range(M)]

    for sign_label, T_bits in [("+T", inT), ("T^c (opp sign)", [1 - b for b in inT])]:
        t = sum(T_bits)
        n_T = mp.iv.mpf(t * (M - t)) / (M - 1)
        assert abs(n_T - 11).b < mp.mpf("1e-55")
        sqrt_nT = mp.iv.sqrt(n_T)
        alpha = mp.iv.mpf(k) * (mp.iv.mpf(t) - sqrt_nT) / M
        lhs_sq = mp.iv.mpf(0)
        for x in range(M):
            Ix = sum(T_bits[(a + x) % M] for a in A_test)
            diff = mp.iv.mpf(Ix) - (alpha + (sqrt_nT if inA[x] else mp.iv.mpf(0)))
            lhs_sq += diff * diff
        d_alpha = abs(alpha - mp.iv.mpf(int(mp.nint(alpha.mid))))
        ab = alpha + sqrt_nT
        d_ab = abs(ab - mp.iv.mpf(int(mp.nint(ab.mid))))
        rhs_lb = (M - k) * d_alpha**2 + k * d_ab**2
        denom = 4 * n_T * mp.iv.mpf(k * (M - k)) / M
        p_minus2 = lhs_sq / denom
        lb_p_minus2 = rhs_lb / denom
        assert (p_minus2 - lb_p_minus2).a >= 0
        print(f"  Singer m=133 ({sign_label:14s}): ||P_- e_A||^2 = {_fmt(p_minus2.mid, 8)} >= int_lb = {_fmt(lb_p_minus2.mid, 8)}")

    witnesses = [
        (103, [0,1,8,9,13,14,23,30,34,61,64,66,72,76,79,81,93,100]),
        (127, [0,2,8,13,25,29,38,39,43,45,46,55,87,93,94,96,106,109,112,116,120,121]),
        (133, [0,1,4,5,16,19,20,25,38,54,64,66,76,80,83,93,100,101,106,123,125,131]),
        (151, [0,1,8,9,19,20,29,44,50,59,64,68,72,78,81,84,86,91,94,98,110,123,124,125,127,148]),
        (185, [1,2,11,14,17,22,26,28,29,36,52,53,57,58,72,74,83,101,111,119,121,123,134,154,173,179]),
    ]
    for m, A in witnesses:
        k = len(A)
        rA = [0] * m
        for a in A:
            for b in A:
                rA[(a + b) % m] += 1
        T = [1 if r >= 5 else 0 for r in rA]
        E = [rA[n] - 2 - 4 * T[n] for n in range(m)]
        t_sz = sum(T)
        E_bar = Fraction(sum(E), m)
        for x in range(m):
            lhs = Fraction(sum(T[(a + x) % m] for a in A)) - Fraction(k * t_sz, m)
            term_r = Fraction(sum(rA[(a + x) % m] for a in A) - Fraction(k**3, m), 4)
            term_E = Fraction(sum(Fraction(E[(a + x) % m]) - E_bar for a in A), 4)
            assert lhs == term_r - term_E
    assert Fraction(15, 16) > Fraction(1, 4)
    print(f"  PASS: Singer mu=3 floor = {_fmt(singer_floor_mu3.mid, 10)}; exact (E-E_bar)*1_{{-A}} identity on 5 witnesses; 15/16 > 1/4.")


def _legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def _prim_root(p):
    for g in range(2, p):
        if len(set(pow(g, j, p) for j in range(p - 1))) == p - 1:
            return g
    raise RuntimeError


def verify_thm4_mellin_jacobi():
    print("[5/5] [thm4_mellin_jacobi] Exact Mellin-Jacobi diagonalization & Paley NQR identities (65-dps mpmath.iv)...")
    rng = np.random.default_rng(777)
    eps_tol = mp.mpf("1e-50")

    for p in [13, 19, 29, 31]:
        N = (p - 1) // 2
        chi = [_legendre(x, p) for x in range(p)]
        g = _prim_root(p)
        xs = [pow(g, j, p) for j in range(p - 1)]
        sqrt_p = mp.iv.sqrt(p)
        step = -2 * mp.iv.pi / (p - 1)
        w_re = [mp.iv.cos(step * t) for t in range(p - 1)]
        w_im = [mp.iv.sin(step * t) for t in range(p - 1)]

        tJ_re = [mp.iv.mpf(0)] * (p - 1)
        tJ_im = [mp.iv.mpf(0)] * (p - 1)
        chi_1pt = [_legendre(1 + x, p) for x in xs]
        for r in range(p - 1):
            sr = mp.iv.mpf(0)
            si = mp.iv.mpf(0)
            for j in range(p - 1):
                c = chi_1pt[j]
                if c != 0:
                    idx = (r * j) % (p - 1)
                    sr += c * w_re[idx]
                    si += c * w_im[idx]
            tJ_re[r] = sr
            tJ_im[r] = si

        for r in range(1, p - 1):
            if r == N:
                continue
            r2 = (r + N) % (p - 1)
            assert abs(tJ_re[r]**2 + tJ_im[r]**2 - p).b < eps_tol
            prod_re = tJ_re[r] * tJ_re[r2] - tJ_im[r] * tJ_im[r2]
            prod_im = tJ_re[r] * tJ_im[r2] + tJ_im[r] * tJ_re[r2]
            assert abs(prod_re - p).b < eps_tol and abs(prod_im).b < eps_tol

        for include_zero in [False, True]:
            k = int(round(math.sqrt(3.5 * p)))
            A = sorted(rng.choice(range(1, p), size=k - (1 if include_zero else 0), replace=False).tolist())
            if include_zero:
                A = [0] + A
            inA = set(A)
            f = [mp.iv.mpf(1 if x in inA else 0) - mp.iv.mpf(k) / p for x in range(p)]
            Hf = [mp.iv.mpf(0)] * p
            for x in range(p):
                s = mp.iv.mpf(0)
                for y in range(p):
                    c = chi[(x + y) % p]
                    if c != 0:
                        s += c * f[y]
                Hf[x] = s / sqrt_p
            fp = [(f[x] + Hf[x]) / 2 for x in range(p)]
            fm = [(f[x] - Hf[x]) / 2 for x in range(p)]

            def mellin(vec):
                Re = [mp.iv.mpf(0)] * (p - 1)
                Im = [mp.iv.mpf(0)] * (p - 1)
                for r in range(p - 1):
                    sr = mp.iv.mpf(0)
                    si = mp.iv.mpf(0)
                    for j in range(p - 1):
                        v = vec[xs[j]]
                        idx = (r * j) % (p - 1)
                        sr += v * w_re[idx]
                        si += v * w_im[idx]
                    Re[r] = sr
                    Im[r] = si
                return Re, Im

            F_r, F_i = mellin(f)
            HF_r, HF_i = mellin(Hf)
            Fp_r, Fp_i = mellin(fp)
            Fm_r, Fm_i = mellin(fm)

            for r in range(1, p - 1):
                if r == N:
                    continue
                r2 = (r + N) % (p - 1)
                pred_r = (tJ_re[r] * F_r[r2] - tJ_im[r] * F_i[r2]) / sqrt_p
                pred_i = (tJ_re[r] * F_i[r2] + tJ_im[r] * F_r[r2]) / sqrt_p
                assert abs(HF_r[r] - pred_r).b < eps_tol and abs(HF_i[r] - pred_i).b < eps_tol
                lhs_para = (Fp_r[r]**2 + Fp_i[r]**2) + (Fm_r[r]**2 + Fm_i[r]**2)
                rhs_para = ((F_r[r]**2 + F_i[r]**2) + (F_r[r2]**2 + F_i[r2]**2)) / 2
                assert abs(lhs_para - rhs_para).b < eps_tol

            I_nqr = [sum(1 for a in A if (c * a) % p in inA) for c in range(1, p) if chi[c] == -1]
            I_bar = mp.iv.mpf(sum(I_nqr)) / N
            kp = sum(1 for a in A if a != 0 and chi[a] == 1)
            km = sum(1 for a in A if a != 0 and chi[a] == -1)
            I_bar_exact = mp.iv.mpf(1 if 0 in inA else 0) + mp.iv.mpf(4 * kp * km) / (p - 1)
            assert abs(I_bar - I_bar_exact).b < eps_tol
            assert abs((I_bar - mp.iv.mpf(k * k) / p) - (mp.iv.mpf(4 * p) / (p - 1)) * fp[0] * fm[0]).b < eps_tol

            lhs_var = sum((mp.iv.mpf(ic) - I_bar)**2 for ic in I_nqr)
            rhs_var = mp.iv.mpf(0)
            sum_Fm2 = mp.iv.mpf(0)
            M_x = mp.iv.mpf(0)
            for r in range(1, p - 1):
                if r == N:
                    continue
                rhs_var += (Fp_r[r] * Fm_r[r] + Fp_i[r] * Fm_i[r])**2
                sum_Fm2 += Fm_r[r]**2 + Fm_i[r]**2
                val_F2 = F_r[r]**2 + F_i[r]**2
                if val_F2.b > M_x.b:
                    M_x = val_F2
            rhs_var = (mp.iv.mpf(4) / (p - 1)) * rhs_var
            assert abs(lhs_var - rhs_var).b < eps_tol

            norm_fm2 = sum(v * v for v in fm)
            norm_f2 = mp.iv.mpf(k * (p - k)) / p
            u_term = (mp.iv.mpf(2 * p) / (p - 1)) * fm[0]**2
            v_term = sum_Fm2 / (p - 1)
            assert abs(norm_fm2 - (u_term + v_term)).b < eps_tol

            p_minus2 = norm_fm2 / norm_f2
            lb1 = (mp.iv.mpf(p - 1) / (2 * p * norm_f2 * (1 + mp.iv.mpf(k) / sqrt_p)**2)) * (I_bar - mp.iv.mpf(k * k) / p)**2
            lb2 = lhs_var / (4 * norm_f2 * M_x)
            assert (p_minus2 - (lb1 + lb2)).a >= 0
    print("  PASS: All Mellin-Jacobi, mean, variance, orthogonal decomposition, and two-term bounds certified at 65 dps.")


def verify_cpsat_even_and_lifts():
    from ortools.sat.python import cp_model
    print("[opt] [cpsat_even_lifts] Verifying even-modulus subgroup boundary and 2m'-lifts via CP-SAT...")
    for m_base, A_base in [
        (103, [0,1,8,9,13,14,23,30,34,61,64,66,72,76,79,81,93,100]),
        (127, [0,2,8,13,25,29,38,39,43,45,46,55,87,93,94,96,106,109,112,116,120,121]),
        (133, [0,1,4,5,16,19,20,25,38,54,64,66,76,80,83,93,100,101,106,123,125,131]),
    ]:
        M = 2 * m_base
        cands = sorted([a for a in A_base] + [a + m_base for a in A_base])
        n = len(cands)
        model = cp_model.CpModel()
        x = [model.NewBoolVar(f"x{i}") for i in range(n)]
        y = {}
        for i in range(n):
            for j in range(i + 1, n):
                v = model.NewBoolVar(f"y{i}_{j}")
                model.AddMultiplicationEquality(v, [x[i], x[j]])
                y[(i, j)] = v
        buckets = [[] for _ in range(M)]
        for i in range(n):
            buckets[(2 * cands[i]) % M].append((1, x[i]))
            for j in range(i + 1, n):
                buckets[(cands[i] + cands[j]) % M].append((2, y[(i, j)]))
        for c in range(M):
            model.Add(sum(w * var for w, var in buckets[c]) >= 1)
            model.Add(sum(w * var for w, var in buckets[c]) <= 7)
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 5.0
        solver.parameters.num_search_workers = 4
        assert solver.Solve(model) == cp_model.INFEASIBLE, f"Lift {m_base}->{M} not INFEASIBLE"

    cnt_unsat = 0
    for m in range(186, 301, 2):
        seen = set()
        for g in range(2, m):
            if math.gcd(g, m) != 1:
                continue
            H = []
            x_el = 1
            while True:
                H.append(x_el)
                x_el = (x_el * g) % m
                if x_el == 1:
                    break
            if (m - 1) in H or not (7 <= len(H) <= 30):
                continue
            key = frozenset(H)
            if key in seen:
                continue
            seen.add(key)
            vis = [False] * m
            orbs = []
            for a in range(m):
                if vis[a]:
                    continue
                orb = sorted(set((a * h) % m for h in H))
                for yy in orb:
                    vis[yy] = True
                orbs.append(orb)
            if len(orbs) > 26:
                continue
            L = len(orbs)
            sizes = [len(o) for o in orbs]
            orb_id = [0] * m
            for idx, o in enumerate(orbs):
                for yy in o:
                    orb_id[yy] = idx
            C = np.zeros((L, L, L), dtype=np.int32)
            for i in range(L):
                for j in range(i, L):
                    cnt = np.zeros(L, dtype=np.int32)
                    for a in orbs[i]:
                        for b in orbs[j]:
                            cnt[orb_id[(a + b) % m]] += 1
                    for c in range(L):
                        val = int(cnt[c]) // sizes[c]
                        C[i, j, c] = val if i == j else 2 * val
            model = cp_model.CpModel()
            xv = [model.NewBoolVar(f"x{i}") for i in range(L)]
            model.Add(sum(sizes[i] * xv[i] for i in range(L)) >= int(math.ceil(math.sqrt(m))))
            model.Add(sum(sizes[i] * xv[i] for i in range(L)) <= int(math.floor(math.sqrt(7 * m))))
            yv = {}
            for i in range(L):
                for j in range(i + 1, L):
                    v = model.NewBoolVar(f"y{i}_{j}")
                    model.AddMultiplicationEquality(v, [xv[i], xv[j]])
                    yv[(i, j)] = v
            for c in range(L):
                terms = []
                for i in range(L):
                    if C[i, i, c] > 0:
                        terms.append(int(C[i, i, c]) * xv[i])
                    for j in range(i + 1, L):
                        if C[i, j, c] > 0:
                            terms.append(int(C[i, j, c]) * yv[(i, j)])
                model.Add(sum(terms) >= 1)
                model.Add(sum(terms) <= 7)
            solver = cp_model.CpSolver()
            solver.parameters.max_time_in_seconds = 2.0
            solver.parameters.num_search_workers = 4
            assert solver.Solve(model) == cp_model.INFEASIBLE, f"Even m={m}, |H|={len(H)} not INFEASIBLE"
            cnt_unsat += 1
    assert cnt_unsat == 123
    print(f"  PASS: 3/3 lifts (103->206, 127->254, 133->266) and {cnt_unsat}/{cnt_unsat} even subgroups UNSAT.")


def main():
    parser = argparse.ArgumentParser(description="Zero-float64 verifier for barriers.tex PD/Paley extensions.")
    parser.add_argument("--cpsat", action="store_true", help="Also run OR-Tools CP-SAT checks on even moduli and 2m'-lifts.")
    args = parser.parse_args()
    t0 = time.time()
    verify_prop1_singer_mod()
    verify_prop2_pinch()
    verify_barrier15_eps()
    verify_thm3_pd5_quant()
    verify_thm4_mellin_jacobi()
    if args.cpsat:
        verify_cpsat_even_and_lifts()
    print(f"\nALL VERIFICATION BLOCKS PASSED (ZERO float64 in certification paths) in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
