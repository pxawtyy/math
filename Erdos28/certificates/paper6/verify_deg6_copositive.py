"""
Independent verifier for the degree-6 copositive certificate of
``M_deg6`` (data file ``cert_deg6_N120.json``, produced by
``generate_deg6_cert.py``; generation may use numpy/SDP, nothing below does).

Kernel and diagonal symbol (exact rational data, transcribed from the
generator and asserted against the JSON):
    M_deg6 = K0 - (1/4) A1 - (1/10) A3a - 3 A3b,
    fM(w) = 37/32 - (1339/1800) w^2 + (11/90) w^4 - (2/225) w^6.

Criterion (adaptation of paper1, ``main.tex``, Theorem "Spectral
Contradiction Criterion", to the degree-6 symbol).  For even
r_A(n) in {0,2,4} (K=5) resp. {0,2,4,6} (K=7) outside 2A, paper1's
pointwise bounds read
    r^2 = 6r - 8 + 8*1_E            (K=5: a=6, b=8),
    r^2 <= 8r - 12 + 12*1_E         (K=7: a=8, b=12).
The degree-6 quadruple/window identity (companion framework of
paper1/paper2, with the diagonal symbol fM above in place of the
degree-2 symbol A+4w^2) gives the master inequality, in the
normalisation of the generator,
    X^2 <= int_R (a - fM(w)) (pi/cosh(pi w)) S(w) dw/(2pi) - b(1-p0) + o(1),
where X = <nu_bar_in, psi_*> for psi_* = P_cont sigma0 normalised as
in paper1, S(w) >= 0 is the log-scale power spectrum, and
p0 = Dbar(E).  Its proof is paper1's proof with (A+4w^2, C) replaced
by (a-fM(w), b(1-p0)): if 0 <= P_cont <= M_deg6 pointwise (P_cont PSD
spline), L < H_* pointwise (exponential minorant for the profile of
psi_*), and for some rational alpha > 0
    alpha^2 < b(1-p0),
    2 alpha Lhat(w) >= (a-fM(w)) pi/cosh(pi w)  for all w,
then X^2 >= 2 alpha X - alpha^2 and the spectral representations of
the mean and of the diagonal M_deg6 term give
int (a-fM) w0 S/(2pi) - alpha^2 <= X^2
  <= int (a-fM) w0 S/(2pi) - b(1-p0) + o(1),
a contradiction.  Hence limsup r_A(n) exceeds 4 (K=5 case, i.e. >= 6
as r_A is even outside 2A) resp. 6 (K=7 case, i.e. >= 8) whenever
Dbar(E) < p0.  This verifier certifies the two displayed hypotheses
(and P_cont <= M_deg6) for
    K=5: alpha = 2449/1000,  p0 = 1/4   (alpha^2 = 5997601/10^6 < 6),
    K=7: alpha = 173/50,     p0 = 1/425 (alpha^2 = 29929/2500 < 12*424/425),
both exact in QQ.  No threshold is copied from a grid: alpha is a
chosen rational and the spectral inequality is proved for all w
(adaptive interval subdivision on [0,50] plus an analytic tail).

Checks (int / Fraction / SymPy QQ / mpmath.iv at 25 dps only;
no binary64 and no numpy anywhere in this file):
  1. P = Q Q^T >= 0 in exact integers, Q from the JSON.
  2. Nodal Peano inequality P_cont <= M_deg6: with
     Mtilde(z,w) = sqrt(cosh z cosh w) M_deg6(cosh z, cosh w), the
     bilinear-interpolation error on each cell is bounded by
     (h^2/8)(sup max(0,d_zz Mtilde) + sup max(0,d_ww Mtilde)).
     d_zz Mtilde has the exact closed form
        sqrt(v/u) * N(u,v) / (20 u (u+v)^9),   u=cosh z, v=cosh w,
     with N the polynomial DZZ_NUM_TERMS below; the identity is
     rechecked symbolically over QQ with SymPy (differentiating
     sqrt(u v) M_deg6(u,v) and using d_zz = (u^2-1) d_uu + u d_u).
     Cell suprema are bounded by interval evaluation over adaptively
     subdivided subrectangles until every nodal slack is > 0.
  3. Weights w_hat, B = <sigma0,P_cont sigma0> and the normalised
     nodal values psi_i of psi_* in mpmath.iv (trapezoid rule with
     the analytic error bound of paper1's verifier, same w_hat).
  4. H_*(Delta) > L(Delta) for all Delta >= 0: adaptive subdivision
     of [0,30] with midpoint enclosures G(m) - M(b-a)/2, where M is a
     rigorous bound on |G'| for G=H_*-L from the spline derivative
     formula and the exponential-sum derivative (direct interval
     evaluation on the few intervals crossing DN), plus the analytic
     tail bound for Delta >= 30.  L has signed coefficients (as
     generated), so no monotonicity of either side is assumed.
  5. Spectral inequality 2 alpha Lhat(w) >= (a-fM(w)) pi/cosh(pi w)
     for all w, for (a,alpha) = (6,2449/1000) and (8,173/50):
     adaptive interval subdivision of [0,50] plus an analytic tail
     for w >= 50 based on grouping the signed exponentials in
     consecutive pairs (proof in the tail code below).
"""

import json
import os
import time
from fractions import Fraction

import mpmath as mp
import sympy as sp

mp.iv.dps = 25
iv = mp.iv

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(SCRIPT_DIR, "cert_deg6_N120.json")

EXPECTED_A = [Fraction(-1, 4), Fraction(0), Fraction(-1, 10), Fraction(-3)]
EXPECTED_FM = [Fraction(37, 32), Fraction(-1339, 1800),
               Fraction(11, 90), Fraction(-2, 225)]  # coeff of w^0,w^2,w^4,w^6

# Numerator polynomial N(u,v) of d_zz Mtilde = sqrt(v/u) N(u,v)/(20u(u+v)^9):
# terms (i, j, coeff) for coeff * u^i v^j.
DZZ_NUM_TERMS = [
    (0, 2, -128), (0, 4, -960), (0, 6, 220), (0, 8, 27),
    (1, 1, -3840), (1, 3, -34560), (1, 5, 9720), (1, 7, 456),
    (2, 0, 24960), (2, 2, 351232), (2, 4, -144780), (2, 6, -716), (2, 8, 27),
    (3, 1, -373248), (3, 3, 399440), (3, 5, -14264), (3, 7, -396),
    (4, 0, 73408), (4, 2, -642300), (4, 4, 158130), (4, 6, 1596),
    (5, 1, 438840), (5, 3, -324712), (5, 5, -7412),
    (6, 0, -85460), (6, 2, 253524), (6, 4, 9810),
    (7, 1, -76584), (7, 3, -7412),
    (8, 0, 5419), (8, 2, 1596),
    (9, 1, -396),
    (10, 0, 27),
]


def iv_frac(num, den=1):
    return iv.mpf(num) / iv.mpf(den)


def iv_of_fraction(fr):
    return iv_frac(fr.numerator, fr.denominator)


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / iv.mpf(2)


def iv_sinh(x):
    return (iv.exp(x) - iv.exp(-x)) / iv.mpf(2)


def iv_tanh(x):
    e2 = iv.exp(iv.mpf(2) * x)
    return (e2 - iv.mpf(1)) / (e2 + iv.mpf(1))


def _iv_tanh_mono(x_iv):
    """Tight interval tanh via endpoint evaluations (tanh increasing)."""
    lo = iv_tanh(x_iv.a)
    hi = iv_tanh(x_iv.b)
    return iv.mpf([lo.a, hi.b])


def _iv_sinh_mono(x_iv):
    """Tight interval sinh via endpoint evaluations (sinh increasing)."""
    def _point(x):
        return (iv.exp(x) - iv.exp(-x)) / iv.mpf(2)
    lo = _point(x_iv.a)
    hi = _point(x_iv.b)
    return iv.mpf([lo.a, hi.b])


def _iv_cosh_mono(x_iv):
    """Tight interval cosh for x_iv subset of [0,inf) via endpoints."""
    def _point(x):
        return (iv.exp(x) + iv.exp(-x)) / iv.mpf(2)
    lo = _point(x_iv.a)
    hi = _point(x_iv.b)
    return iv.mpf([lo.a, hi.b])


def check_dzz_formula_symbolic():
    """Recheck d_zz Mtilde closed form over QQ with SymPy (exact)."""
    u, v = sp.symbols("u v", positive=True)
    S = u + v
    T = (u - v) ** 2 / 4
    a1, _a2, a3a, a3b = [sp.Rational(f.numerator, f.denominator) for f in EXPECTED_A]
    M = (4 / S + a1 * 16 * (1 - T) / S**3
         + a3a * 256 * (1 - T**3) / S**7 + a3b * 256 * T * (1 - T) / S**7)
    F = sp.sqrt(u * v) * M
    dzz = (u**2 - 1) * sp.diff(F, u, 2) + u * sp.diff(F, u)
    R = sp.together(dzz * sp.sqrt(u / v))
    num_expected = sum(sp.Integer(c) * u**i * v**j for i, j, c in DZZ_NUM_TERMS)
    expected = num_expected / (20 * u * (u + v) ** 9)
    assert sp.simplify(R - expected) == 0, "dzz closed form mismatch"
    print("  [PASS] symbolic d_zz Mtilde_deg6 = sqrt(v/u) N(u,v)/(20u(u+v)^9) in QQ")


class Deg6Verifier:
    def __init__(self, cert):
        self.cert = cert
        self.N = cert["N"]
        self.z_max = cert["z_max"]
        self.h = Fraction(cert["h_num"], cert["h_den"])
        self.Q_scale = cert["Q_scale"]
        self.Q_int = cert["Q_int"]
        self.c_scale = cert["c_scale"]
        self.c_int = cert["c_int"]
        self.beta_scale = cert["beta_scale"]
        self.beta_int = cert["beta_int"]
        self.n = self.N + 1
        self.R = len(self.Q_int[0])
        self.a_fracs = [Fraction(cert["a_num"][i], cert["a_den"][i]) for i in range(4)]
        self.fm_fracs = [Fraction(cert["fM_num"][i], cert["fM_den"][i]) for i in range(4)]
        self.c_fracs = [Fraction(x, self.c_scale) for x in self.c_int]
        self.beta_fracs = [Fraction(x, self.beta_scale) for x in self.beta_int]

    # ------------------------------------------------------------------
    def check_transcription(self):
        assert self.N == 120 and self.z_max == 12
        assert self.h == Fraction(1, 10)
        assert self.a_fracs == EXPECTED_A, self.a_fracs
        assert self.fm_fracs == EXPECTED_FM, self.fm_fracs
        assert self.Q_scale == 10**6 and self.c_scale == 10**6 and self.beta_scale == 100
        assert len(self.Q_int) == 121 and all(len(r) == 18 for r in self.Q_int)
        assert len(self.c_int) == 18 and len(self.beta_int) == 18
        assert self.beta_fracs[0] == Fraction(1, 2)
        assert all(self.beta_fracs[i] < self.beta_fracs[i + 1] for i in range(17))
        print("  [PASS] transcription: a = (-1/4,0,-1/10,-3), "
              "fM = 37/32 -1339/1800 w^2 +11/90 w^4 -2/225 w^6 (exact QQ)")

    # ------------------------------------------------------------------
    def pillar1_psd(self):
        n, R = self.n, self.R
        P_num = [[0] * n for _ in range(n)]
        for i in range(n):
            Qi = self.Q_int[i]
            for j in range(i, n):
                Qj = self.Q_int[j]
                val = sum(Qi[m] * Qj[m] for m in range(R))
                P_num[i][j] = val
                P_num[j][i] = val
        self.P_num = P_num
        self.P_scale2 = self.Q_scale * self.Q_scale
        print(f"  [PILLAR 1] P = Q Q^T exact in Z^({n}x{n}), Q in (1/{self.Q_scale})Z -> PSD")

    # ------------------------------------------------------------------
    # Pillar 2: Peano nodal inequalities with interval cell bounds.
    def _eval_dzz_iv(self, u_iv, v_iv):
        up = [iv.mpf(1)]
        for _ in range(10):
            up.append(up[-1] * u_iv)
        vp = [iv.mpf(1)]
        for _ in range(8):
            vp.append(vp[-1] * v_iv)
        num = iv.mpf(0)
        for i, j, c in DZZ_NUM_TERMS:
            num += iv.mpf(c) * up[i] * vp[j]
        den = iv.mpf(20) * u_iv * ((u_iv + v_iv) ** 9)
        return iv.sqrt(v_iv / u_iv) * num / den

    def _cosh_interval(self, zlo_frac, zhi_frac):
        lo = iv_cosh(iv_of_fraction(zlo_frac))
        hi = iv_cosh(iv_of_fraction(zhi_frac))
        return iv.mpf([lo.a, hi.b])

    def _bzz_bound(self, a, b, level):
        """Upper bound (mpf) for sup max(0, d_zz Mtilde) on cell (a,b),
        by interval evaluation over (2^level)^2 subrectangles."""
        s = 1 << level
        h = self.h
        u_list = []
        for p in range(s):
            zlo = h * a + h * Fraction(p, s)
            zhi = zlo + h / s
            u_list.append(self._cosh_interval(zlo, zhi))
        v_list = []
        for q in range(s):
            wlo = h * b + h * Fraction(q, s)
            whi = wlo + h / s
            v_list.append(self._cosh_interval(wlo, whi))
        best = None
        for p in range(s):
            for q in range(s):
                hi = self._eval_dzz_iv(u_list[p], v_list[q]).b
                if best is None or hi > best:
                    best = hi
        return best if best > 0 else mp.mpf(0)

    def _mtilde_node_iv(self, i, j, u_nodes):
        u = u_nodes[i]
        v = u_nodes[j]
        S = u + v
        T = (u - v) ** 2 / iv.mpf(4)
        a1, a2, a3a, a3b = [iv_of_fraction(f) for f in self.a_fracs]
        M = (iv.mpf(4) / S + a1 * iv.mpf(16) * (iv.mpf(1) - T) / S**3
             + a2 * iv.mpf(64) * (iv.mpf(1) - T**2) / S**5
             + a3a * iv.mpf(256) * (iv.mpf(1) - T**3) / S**7
             + a3b * iv.mpf(256) * T * (iv.mpf(1) - T) / S**7)
        return iv.sqrt(u * v) * M

    def pillar2_peano(self):
        N, n = self.N, self.n
        # Node values Mtilde(z_i,z_j) - P_ij as intervals (i <= j, symmetric).
        u_nodes = [iv_cosh(iv_of_fraction(self.h * i)) for i in range(n)]
        base = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(i, n):
                val = self._mtilde_node_iv(i, j, u_nodes) - iv_frac(self.P_num[i][j], self.P_scale2)
                base[i][j] = val
                base[j][i] = val
        # Cell bounds B[a][b] with per-cell subdivision levels.
        levels = [[0] * N for _ in range(N)]
        B = [[self._bzz_bound(a, b, 0) for b in range(N)] for a in range(N)]
        h2o8 = iv_of_fraction(Fraction(1, 800))  # h^2/8, h=1/10
        max_level = 7
        for _iteration in range(30):
            E_hi = [[None] * N for _ in range(N)]
            for a in range(N):
                for b in range(N):
                    E_hi[a][b] = (h2o8 * (iv.mpf(B[a][b]) + iv.mpf(B[b][a]))).b
            failing = []
            min_slack = None
            for i in range(n):
                ar = [a for a in (i - 1, i) if 0 <= a < N]
                for j in range(i, n):
                    br = [b for b in (j - 1, j) if 0 <= b < N]
                    delta_hi = max(E_hi[a][b] for a in ar for b in br)
                    slack_a = (base[i][j] - iv.mpf(delta_hi)).a
                    if min_slack is None or slack_a < min_slack:
                        min_slack = slack_a
                    if slack_a <= 0:
                        failing.append((i, j))
            print(f"    Peano iteration: failing nodes = {len(failing)}, "
                  f"min slack lower endpoint = {mp.nstr(min_slack, 5)}")
            if not failing:
                print(f"  [PILLAR 2] Mtilde_nodes - delta_Peano - P > 0 at all {n}x{n} nodes "
                      f"(min slack.a = {mp.nstr(min_slack, 5)}, max subdivision level used = "
                      f"{max(max(r) for r in levels)})")
                return
            refine = set()
            for (i, j) in failing:
                for a in (i - 1, i):
                    if 0 <= a < N:
                        for b in (j - 1, j):
                            if 0 <= b < N:
                                refine.add((a, b))
                                refine.add((b, a))
            progressed = False
            for (a, b) in refine:
                if levels[a][b] < max_level:
                    levels[a][b] += 1
                    B[a][b] = self._bzz_bound(a, b, levels[a][b])
                    progressed = True
            assert progressed, "PILLAR 2 FAILED: failing nodes remain at max subdivision level"
        raise AssertionError("PILLAR 2 FAILED: too many refinement iterations")

    # ------------------------------------------------------------------
    # Pillar 3: weights, B and psi in mpmath.iv (paper1's w_hat).
    def pillar3_weights(self):
        N, n = self.N, self.n
        m_tr = 400
        h_iv = iv_of_fraction(self.h)
        dz_iv = h_iv / iv.mpf(m_tr)
        # Trapezoid error bound of paper1's verifier for the same
        # w_hat_i = int phi_i(z)/(pi sqrt(cosh z)) dz (kernel-independent).
        err_tr_hi = ((h_iv * dz_iv * dz_iv / iv.mpf(12)) * ((iv.mpf(1) / h_iv + iv_frac(1, 2)) / iv.pi)).b
        err_iv = iv.mpf([-err_tr_hi, err_tr_hi])
        w_iv = [iv.mpf(0) for _ in range(n)]
        for k in range(N):
            s_dec = iv.mpf(0)
            s_asc = iv.mpf(0)
            for j in range(m_tr + 1):
                t_j = iv_frac(j, m_tr)
                z_j = iv_of_fraction(self.h * k) + h_iv * t_j
                g_j = iv.mpf(1) / (iv.pi * iv.sqrt(iv_cosh(z_j)))
                wt = dz_iv / iv.mpf(2) if (j == 0 or j == m_tr) else dz_iv
                s_dec += wt * (iv.mpf(1) - t_j) * g_j
                s_asc += wt * t_j * g_j
            w_iv[k] += s_dec + err_iv
            w_iv[k + 1] += s_asc + err_iv
        tail_pref = (iv.sqrt(iv.mpf(2)) / iv.pi) * iv.exp(-iv_frac(self.z_max, 2))
        tail_fac_lo = (iv.mpf(1) / iv.sqrt(iv.mpf(1) + iv.exp(iv.mpf(-2 * self.z_max)))).a
        w_iv[N] += tail_pref * iv.mpf([tail_fac_lo, iv.mpf(1).b])
        self.w_iv = w_iv
        # B = sum_m (sum_i Q_im w_i / Q_scale)^2 ; psi = (P w)/(Q_scale^2 sqrt(B))
        B_iv = iv.mpf(0)
        for m in range(self.R):
            s_m = iv.mpf(0)
            for i in range(n):
                if self.Q_int[i][m] != 0:
                    s_m += iv_frac(self.Q_int[i][m], self.Q_scale) * w_iv[i]
            B_iv += s_m * s_m
        assert B_iv.a > 0
        self.B_iv = B_iv
        sqrt_B = iv.sqrt(B_iv)
        psi_iv = []
        for i in range(n):
            num = iv.mpf(0)
            for j in range(n):
                num += iv_frac(self.P_num[i][j], self.P_scale2) * w_iv[j]
            psi_iv.append(num / sqrt_B)
        self.psi_iv = psi_iv
        print(f"  [PILLAR 3] w_hat, B in [{mp.nstr(B_iv.a, 8)}, {mp.nstr(B_iv.b, 8)}], "
              f"psi_i in mpmath.iv")

    # ------------------------------------------------------------------
    # Pillar 4: H_*(Delta) > L(Delta) for all Delta >= 0.
    def _eval_H_interval(self, a_frac, b_frac):
        """Interval enclosure of H_* on [a_frac, b_frac] (Fractions, 0<=a<b)."""
        A = iv_of_fraction(a_frac)
        Bp = iv_of_fraction(b_frac)
        D_iv = iv.mpf([A.a, Bp.b])
        DN = self.DN_iv
        if D_iv.b < DN.a:
            return self._H_tail_interval(D_iv)
        if D_iv.a > DN.b:
            return self._H_direct_interval(D_iv)
        # Crossing DN: union of the two formula enclosures on the parts.
        left = self._H_tail_interval(iv.mpf([D_iv.a, DN.b]))
        right = self._H_direct_interval(iv.mpf([DN.a, D_iv.b]))
        return iv.mpf([min(left.a, right.a), max(left.b, right.b)])

    def _H_tail_interval(self, D_iv):
        return self.tail_pref / (_iv_cosh_mono(D_iv / iv.mpf(4)) * iv.sqrt(_iv_cosh_mono(D_iv / iv.mpf(2))))

    def _psi_tilde_interval(self, z_iv):
        """Enclosure of psi_tilde(z) for z in the interval z_iv, by linear
        interpolation on each node segment intersecting z_iv (and the
        exponential tail past z_N).  This converges as z_iv shrinks."""
        zN_iv = iv_frac(self.z_max)
        lo_ep = z_iv.a if z_iv.a > iv.mpf(0).a else iv.mpf(0).a
        hi_ep = z_iv.b if z_iv.b > lo_ep else lo_ep
        h_iv = iv_of_fraction(self.h)
        ratio_lo = iv.mpf([lo_ep, lo_ep]) / h_iv
        ratio_hi = iv.mpf([hi_ep, hi_ep]) / h_iv
        k_lo = max(0, int(mp.floor(ratio_lo.a)))
        k_hi = min(self.N - 1, int(mp.floor(ratio_hi.a)))
        psi_lo = None
        psi_hi = None

        def _update(sub):
            nonlocal psi_lo, psi_hi
            if psi_lo is None or sub.a < psi_lo:
                psi_lo = sub.a
            if psi_hi is None or sub.b > psi_hi:
                psi_hi = sub.b

        for k in range(k_lo, k_hi + 1):
            node_lo = iv_of_fraction(self.h * k)
            node_hi = iv_of_fraction(self.h * (k + 1))
            seg_lo = lo_ep if lo_ep > node_lo.a else node_lo.a
            seg_hi = hi_ep if hi_ep < node_hi.b else node_hi.b
            if seg_hi < seg_lo:
                continue
            z_sub = iv.mpf([seg_lo, seg_hi])
            t_iv = (z_sub - node_lo) / h_iv
            # psi_k + t*(psi_{k+1}-psi_k): avoids the (1-t)/t dependency blow-up.
            _update(self.psi_iv[k] + t_iv * (self.psi_iv[k + 1] - self.psi_iv[k]))
        if hi_ep > zN_iv.a:
            tail_lo_ep = lo_ep if lo_ep > zN_iv.a else zN_iv.a
            z_sub = iv.mpf([tail_lo_ep, hi_ep])
            _update(self.psi_iv[self.N] * iv.exp(-(z_sub - zN_iv) / iv.mpf(2)))
        return iv.mpf([psi_lo, psi_hi])

    def _H_direct_interval(self, D_iv):
        z_iv = -iv.log(_iv_tanh_mono(D_iv / iv.mpf(4)))
        return self._psi_tilde_interval(z_iv) / iv.sqrt(iv.mpf(2) * _iv_sinh_mono(D_iv))

    def _eval_L_interval(self, D_iv):
        s = iv.mpf(0)
        for cf, bf in zip(self.c_fracs, self.beta_fracs):
            s += iv_of_fraction(cf) * iv.exp(-iv_of_fraction(bf) * D_iv)
        return s

    @staticmethod
    def _abs_hi(x_iv):
        """Upper bound (point endpoint) for |x| over interval x_iv."""
        if x_iv.a >= 0:
            return x_iv.b
        if x_iv.b <= 0:
            return -x_iv.a
        return -x_iv.a if -x_iv.a > x_iv.b else x_iv.b

    def _L_deriv_bound(self, D_iv):
        """Bound for |L'(Delta)|, Delta in D_iv, from the interval
        enclosure of L'(Delta) = -sum c_j beta_j exp(-beta_j Delta)."""
        s = iv.mpf(0)
        for cf, bf in zip(self.c_fracs, self.beta_fracs):
            s += iv_of_fraction(cf * bf) * iv.exp(-iv_of_fraction(bf) * D_iv)
        return self._abs_hi(-s)

    def _H_deriv_bound(self, a_f, b_f, D_iv):
        """Bound for |H_*'(Delta)|, Delta in [a_f,b_f] not crossing DN.
        Tail region: |H'/H| = (tanh(Delta/4)+tanh(Delta/2))/4.
        Direct region: H'/H = (psi_tilde'(z)/psi_tilde(z)) z' - coth(Delta)/2
        with z' = -1/(2 sinh(Delta/2)), psi_tilde' the segment slope
        (or -psi_tilde/2 in the exponential tail past z_N); each factor is
        bounded by its endpoint extremum on the interval."""
        if D_iv.b < self.DN_iv.a:
            Hmax = self._H_tail_interval(D_iv).b
            t1 = iv_tanh(iv_of_fraction(b_f / 4)).b
            t2 = iv_tanh(iv_of_fraction(b_f / 2)).b
            factor = (iv.mpf([t1, t1]) + iv.mpf([t2, t2])) / iv.mpf(4)
            return iv.mpf([Hmax, Hmax]) * factor
        # Direct region (a_f > 0 here since a_f >= DN > 0).
        assert a_f > 0
        z_iv = -iv.log(_iv_tanh_mono(D_iv / iv.mpf(4)))
        psi_iv = self._psi_tilde_interval(z_iv)
        assert psi_iv.a > 0
        h_iv = iv_of_fraction(self.h)
        lo_ep = z_iv.a if z_iv.a > iv.mpf(0).a else iv.mpf(0).a
        hi_ep = z_iv.b if z_iv.b > lo_ep else lo_ep
        ratio_lo = iv.mpf([lo_ep, lo_ep]) / h_iv
        ratio_hi = iv.mpf([hi_ep, hi_ep]) / h_iv
        k_lo = max(0, int(mp.floor(ratio_lo.a)))
        k_hi = min(self.N - 1, int(mp.floor(ratio_hi.a)))
        slope_bound = iv.mpf(0).a
        for k in range(k_lo, k_hi + 1):
            cand = self._abs_hi((self.psi_iv[k + 1] - self.psi_iv[k]) / h_iv)
            if cand > slope_bound:
                slope_bound = cand
        zN_iv = iv_frac(self.z_max)
        if hi_ep > zN_iv.a:
            cand = (psi_iv.b / iv.mpf(2))
            cand = cand.b if hasattr(cand, "b") else cand
            if cand > slope_bound:
                slope_bound = cand
        xa2 = iv_of_fraction(a_f / 2)
        sinh_half_lo = ((iv.exp(xa2) - iv.exp(-xa2)) / iv.mpf(2)).a
        term1 = iv.mpf([slope_bound, slope_bound]) / iv.mpf([psi_iv.a, psi_iv.a]) / (iv.mpf(2) * iv.mpf([sinh_half_lo, sinh_half_lo]))
        xa = iv_of_fraction(a_f)
        cosh_a_hi = iv_cosh(xa).b
        sinh_a_lo = ((iv.exp(xa) - iv.exp(-xa)) / iv.mpf(2)).a
        term2 = (iv.mpf([cosh_a_hi, cosh_a_hi]) / iv.mpf([sinh_a_lo, sinh_a_lo])) / iv.mpf(2)
        Hmax = self._H_direct_interval(D_iv).b
        return iv.mpf([Hmax, Hmax]) * (term1 + term2)

    def _gap_proven(self, a_f, b_f):
        """Prove H_*(Delta) > L(Delta) on [a_f,b_f] by the midpoint
        enclosure G(m) - M*(b-a)/2, M a bound on |G'| over the interval
        (valid across the finitely many slope kinks of H_*, which is
        absolutely continuous and piecewise smooth).  Intervals crossing
        DN fall back to direct interval evaluation."""
        A = iv_of_fraction(a_f)
        Bp = iv_of_fraction(b_f)
        D_iv = iv.mpf([A.a, Bp.b])
        if not (D_iv.b < self.DN_iv.a or D_iv.a > self.DN_iv.b):
            gap = self._eval_H_interval(a_f, b_f) - self._eval_L_interval(D_iv)
            return gap.a > 0
        m = (a_f + b_f) / 2
        Mpt = iv_of_fraction(m)
        Dpt = iv.mpf([Mpt.a, Mpt.b])
        G_m = self._eval_H_interval(m, m) - self._eval_L_interval(Dpt)
        lb = self._L_deriv_bound(D_iv)
        M_bound = self._H_deriv_bound(a_f, b_f, D_iv) + iv.mpf([lb, lb])
        lower = G_m - M_bound * iv_of_fraction((b_f - a_f) / 2)
        return lower.a > 0

    def pillar4_HgtL(self):
        self.DN_iv = -iv.mpf(2) * iv.log(iv_tanh(iv_frac(self.z_max, 2)))
        self.tail_pref = (self.psi_iv[self.N] * iv.exp(iv_frac(self.z_max, 2))) / (iv.mpf(2) * iv.sqrt(iv.mpf(2)))
        D_max = Fraction(30)
        # Tail Delta >= 30: H >= psi_min_first * exp(-Delta/2) and
        # L <= bracket * exp(-Delta/2) (see module docstring code path).
        psi_min_first = min(self.psi_iv[0].a, self.psi_iv[1].a)
        bracket = iv_of_fraction(self.c_fracs[0])
        for cf, bf in zip(self.c_fracs[1:], self.beta_fracs[1:]):
            assert bf > Fraction(1, 2)
            bracket += iv.mpf(abs(cf.numerator)) / iv.mpf(cf.denominator) * iv.exp(
                -(iv_of_fraction(bf) - iv_frac(1, 2)) * iv.mpf(30))
        assert psi_min_first > bracket.b, f"tail bracket failed: {psi_min_first} vs {bracket}"
        # Adaptive subdivision of [0,30] with interval enclosures.
        pts = {Fraction(0), D_max}
        for p in range(24, 0, -1):
            pts.add(Fraction(1, 2**p))
        k = 1
        while Fraction(k, 4) <= D_max:
            pts.add(Fraction(k, 4))
            k += 1
        pts = sorted(pts)
        stack = []
        for idx in range(len(pts) - 1):
            stack.append((pts[idx], pts[idx + 1], 0))
        checked = 0
        max_depth = 60
        while stack:
            a_f, b_f, dep = stack.pop()
            if self._gap_proven(a_f, b_f):
                checked += 1
                if checked % 20000 == 0:
                    print(f"    Pillar 4 progress: {checked} intervals proved, "
                          f"stack={len(stack)}", flush=True)
                continue
            assert dep < max_depth, f"PILLAR 4 FAILED on [{a_f}, {b_f}] at max depth"
            mid = (a_f + b_f) / 2
            stack.append((a_f, mid, dep + 1))
            stack.append((mid, b_f, dep + 1))
        print(f"  [PILLAR 4] H_*(Delta) > L(Delta) on [0,inf): PASSED "
              f"({checked} subintervals of [0,30] + analytic tail >= 30)")

    # ------------------------------------------------------------------
    # Pillar 5: spectral inequality + exact alpha^2 < C, per (K,a,b).
    def _eval_Lhat_interval(self, w_iv):
        x = w_iv * w_iv
        s = iv.mpf(0)
        for cf, bf in zip(self.c_fracs, self.beta_fracs):
            cb = iv_of_fraction(cf * bf)
            s += cb / (iv_of_fraction(bf * bf) + x)
        return s

    def _eval_rhs_interval(self, w_iv, acoef):
        x = w_iv * w_iv
        f0, f2, f4, f6 = [iv_of_fraction(f) for f in self.fm_fracs]
        fM = f0 + f2 * x + f4 * x**2 + f6 * x**3
        return (iv.mpf(acoef) - fM) * iv.pi / _iv_cosh_mono(iv.pi * w_iv)

    def _tail_pair_constant(self):
        """Ksum > 0 with Lhat(w) >= Ksum/(w^2+20000^2) for w >= 50.

        Pair consecutive exponentials (indices (0,1),(2,3),...,(16,17)).
        Signed contributions s_j = c_j*beta_j.  A both-nonnegative pair
        obeys sum >= (s1+s2)/(beta2^2+w^2).  A (-a,+b) pair (beta1<beta2,
        b>a) obeys, with x=w^2 and C=(b*beta1^2-a*beta2^2)/(b-a),
            sum = (b-a)/(beta2^2+x) * (x+C)/(x+beta1^2),
        and (x+C)/(x+beta1^2) is monotone in x, hence >= kappa :=
        min(1,(2500+C)/(2500+beta1^2)) > 0 for x >= 2500.
        Summing the 9 pair bounds and using beta2 <= 20000 gives
        Lhat(w) >= Ksum/(w^2+20000^2), Ksum = sum kappa_p (s1+s2)_p (QQ).
        """
        X0 = Fraction(2500)
        Ksum = Fraction(0)
        for p in range(0, 18, 2):
            s1 = self.c_fracs[p] * self.beta_fracs[p]
            s2 = self.c_fracs[p + 1] * self.beta_fracs[p + 1]
            b1 = self.beta_fracs[p]
            b2 = self.beta_fracs[p + 1]
            assert b1 < b2
            if s1 >= 0 and s2 >= 0:
                kappa = Fraction(1)
                Spair = s1 + s2
            else:
                assert s1 < 0 < s2, (p, s1, s2)
                acoef = -s1
                bcoef = s2
                Spair = bcoef - acoef
                assert Spair > 0
                Ccoef = (bcoef * b1 * b1 - acoef * b2 * b2) / Spair
                phi0 = (X0 + Ccoef) / (X0 + b1 * b1)
                kappa = min(Fraction(1), phi0)
                assert kappa > 0, (p, kappa)
            Ksum += kappa * Spair
        assert self.beta_fracs[-1] == 20000
        assert Ksum > 0
        return Ksum

    def _check_spectral_tail(self, acoef, alpha_frac, Ksum):
        # For w >= 50: a-fM(w) <= w^6 (exact QQ bounds below), and
        # pi/cosh(pi w) <= 2 pi exp(-pi w).  It suffices that
        #   exp(pi w) >= (pi/(alpha*Ksum)) * w^6 * (w^2+20000^2),
        # whose RHS/LHS ratio decreases for w>=50 since
        # pi - 6/w - 2w/(w^2+20000^2) >= pi - 6/50 - 2/50 > 0;
        # hence the check at w=50 in interval arithmetic suffices.
        assert iv.pi.a > 3
        assert Fraction(6, 50) + Fraction(2, 50) < 3
        # a-fM(w) <= w^6 for w>=50: drop -(11/90)w^4 <= 0, then
        # (1339/1800)w^2 + (a-37/32) <= (223/225) w^6 follows from
        # w^6 >= 50^4 w^2 /2 + 50^6/2 split (both bounds asserted).
        assert Fraction(1339, 1800) < Fraction(223, 225) * Fraction(50**4, 2)
        assert Fraction(acoef) < Fraction(223, 225) * Fraction(50**6, 2)
        lhs50 = iv.exp(iv.mpf(50) * iv.pi)
        rhs50 = (iv.pi / (iv_of_fraction(alpha_frac) * iv_of_fraction(Ksum))) * iv.mpf(50**6 * (50**2 + 20000**2))
        assert lhs50.a > rhs50.b, "spectral tail at w=50 failed"
        print(f"         tail w>=50: exp(50 pi).a > RHS.b (Ksum = {Ksum})")

    def pillar5_spectral(self):
        theorems = [
            ("K=5 (a=6,b=8, p0=1/4 => limsup>=6)", 6, 8, Fraction(2449, 1000), Fraction(1, 4)),
            ("K=7 (a=8,b=12, p0=1/425 => limsup>=8)", 8, 12, Fraction(173, 50), Fraction(1, 425)),
        ]
        Ksum = self._tail_pair_constant()
        print(f"    tail pair constant Ksum = {Ksum} (exact QQ)")
        for (name, acoef, bcoef, alpha_frac, p0) in theorems:
            Cval = Fraction(bcoef) * (1 - p0)
            slack = Cval - alpha_frac * alpha_frac
            assert slack > 0, f"{name}: alpha^2 >= C ({slack})"
            print(f"  {name}: alpha = {alpha_frac}, alpha^2 = {alpha_frac**2}, "
                  f"C - alpha^2 = {slack} > 0 in QQ")
            alpha_iv = iv_of_fraction(alpha_frac)
            # Adaptive subdivision of [0,50].
            pts = [Fraction(k, 4) for k in range(201)]
            stack = [(pts[i], pts[i + 1], 0) for i in range(len(pts) - 1)]
            checked = 0
            max_depth = 40
            while stack:
                a_f, b_f, dep = stack.pop()
                A = iv_of_fraction(a_f)
                Bp = iv_of_fraction(b_f)
                w_iv = iv.mpf([A.a, Bp.b])
                gap = iv.mpf(2) * alpha_iv * self._eval_Lhat_interval(w_iv) - self._eval_rhs_interval(w_iv, acoef)
                if gap.a > 0:
                    checked += 1
                    continue
                assert dep < max_depth, f"PILLAR 5 FAILED ({name}) on [{a_f},{b_f}]"
                mid = (a_f + b_f) / 2
                stack.append((a_f, mid, dep + 1))
                stack.append((mid, b_f, dep + 1))
            print(f"         spectral on [0,50]: {checked} subintervals")
            self._check_spectral_tail(acoef, alpha_frac, Ksum)
            print(f"  [PILLAR 5 PASS] {name}")


def main():
    t0_ns = time.perf_counter_ns()
    with open(CERT_PATH, "r") as fh:
        cert = json.load(fh)
    print("=" * 80)
    print("AUDIT: degree-6 copositive certificate M_deg6 (mpmath.iv 25 dps, QQ exact)")
    print("=" * 80)
    check_dzz_formula_symbolic()
    ver = Deg6Verifier(cert)
    ver.check_transcription()
    ver.pillar1_psd()
    ver.pillar2_peano()
    ver.pillar3_weights()
    ver.pillar4_HgtL()
    ver.pillar5_spectral()
    elapsed_ms = (time.perf_counter_ns() - t0_ns) // 1000000
    print(f"\nALL DEGREE-6 COPOSITIVE CHECKS VERIFIED (elapsed {elapsed_ms} ms, "
          f"integer timing display only)")


if __name__ == "__main__":
    main()
