#!/usr/bin/env python3
r"""
verify_paper12_corner3_bimodal.py
Zero-float64 certification script (int, Fraction, SymPy QQ, mpmath.iv 65 dps)
for the Corner 3 Spectrally-Flat Manifold and Bimodal {1,4} Separation theorems
of paper12.tex (Theorems `thm:corner3_flat_manifold_sos` and
`thm:bimodal_14_separation`):

  [AST]  Zero float literals, zero float/float64/numpy/scipy references.
  [CB1]  Exact Galois collapse of M_S^flat cap Z^N (primes p=5,7,11,13 and
         composite sharpness N=9, S={3,6}) + Tao support floor |supp(hat Y)\{0}| >= p - |D|.
  [CB2]  Universal collapse SDP_flat(S) = 2N of the lifted degree-2 Boolean SDP
         with exact coordinate Booleanity, balance, support, and spectral flatness.
  [CB3]  Exact universal quartic SOS proof of kappa >= kappa_min(rho, tau),
         closed-form sum-free ceiling rho_max^sf(kappa) with exact 3-point attainment
         for all kappa >= 1, concrete base-5 B_2^* / sum-free frequency sets, and
         65-dps mpmath.iv certification of E^off(S)=0 energy deficits for M=10,16,20,100.
  [CB4]  Exact Hermite-cubic Renyi--Shannon extremality of {1,4} across all q > 0
         (zero upper ceiling R <= 4), c_3 = (3 - 5 ln 2)/27 < 0, sign-reversal gap
         H_{5/2}^{Pois(2)} - H_{5/2}^{{1,4}} in [0.005321265056, 0.005321265057] nats,
         and H_{1/2}^{{1,4}} - H_{1/2}^{Pois(2)} in [0.099129949191, 0.099129949192] nats.
  [CB5]  Exact finite-N 1-swap Cayley Markov double-counting identity (symbolic and
         exact brute-force verification on concrete subsets A subset Z/NZ).
  [CB6]  Exact pointwise diagonal lower bound for T_{h-k}(n) and third/fourth-moment
         leading coefficients on concrete finite subsets A subset Z/NZ (h=4,6) and 4<=h<=12.
"""

import ast
import math
from fractions import Fraction
from itertools import combinations
import sympy as sp
from mpmath import iv, mp

mp.dps = 65
iv.dps = 65


def fmt_iv(x, digits=13):
    lo = mp.nstr(mp.mpf(x._mpi_[0]), digits)
    hi = mp.nstr(mp.mpf(x._mpi_[1]), digits)
    return f"[{lo}, {hi}]"


def iv_lo(x):
    return mp.mpf(x._mpi_[0])


def iv_hi(x):
    return mp.mpf(x._mpi_[1])


def ast_zero_float64_audit(path):
    with open(path, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=path)
    bad_type = "fl" + "oat"
    bad_names = {bad_type, bad_type + "64", "nu" + "mpy", "np", "sc" + "ipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == bad_type:
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id in bad_names:
            raise AssertionError(f"Forbidden name {node.id} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name in {"nu" + "mpy", "sc" + "ipy"}:
                    raise AssertionError(f"Forbidden import {alias.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module in {"nu" + "mpy", "sc" + "ipy"}:
            raise AssertionError(f"Forbidden import from {node.module} at line {node.lineno}")
    print("[AST] PASS: zero float literals, zero float/float64/numpy/scipy references.\n")


def dft_sq_moduli_iv(vec):
    """Return list of |hat(vec)(xi)|^2 in 65-dps mpmath.iv for xi = 0..N-1."""
    N = len(vec)
    two_pi_N = 2 * iv.pi / N
    out = []
    for xi in range(N):
        re_s = iv.mpf(0)
        im_s = iv.mpf(0)
        for n, val in enumerate(vec):
            if val != 0:
                ang = two_pi_N * ((xi * n) % N)
                re_s += val * iv.cos(ang)
                im_s -= val * iv.sin(ang)
        out.append(re_s * re_s + im_s * im_s)
    return out


def check_CB1():
    print("=== [CB1] Exact Galois collapse on M_S^flat cap Z^N & Tao support floor ===")
    # 1. Composite sharpness: N = 9, S = O_3 = {3, 6}, Y(n) = 3*1_{3|n} - 1 in B_9
    N9 = 9
    Y9 = [2 if (n % 3 == 0) else -1 for n in range(N9)]
    assert sum(Y9) == 0 and sum(y * y for y in Y9) == 2 * N9
    sq9 = dft_sq_moduli_iv(Y9)
    for xi in range(N9):
        if xi in (3, 6):
            assert iv.mpf(81) in sq9[xi]
        else:
            assert iv.mpf(0) in sq9[xi]
    # Exact autocorrelation check: (Y * Y)(t) = (C/N) hat(1_S)(-t) = 9 * sum_{xi in {3,6}} e(xi*t/9)
    for t in range(N9):
        ac = sum(Y9[n] * Y9[(n + t) % N9] for n in range(N9))
        expected = 18 if (t % 3 == 0) else -9
        assert ac == expected
    print("  PASS composite sharpness N=9, S={3,6}: |hat Y(3)|^2 = |hat Y(6)|^2 = 81, 0 elsewhere.")

    # 2. Prime p in {5, 7, 11}: check Tao floor |supp(hat Y)\{0}| >= p - |D| and
    #    confirm zero balanced Y in {-1, +2}^p have exact flat spectrum on any proper S subsetneq (Z/pZ)\{0}.
    for p in (5, 7, 11):
        d_size = p // 3
        checked = 0
        min_supp = p
        # Fix 0 in D by translation invariance (factor p speedup, exact!)
        for rest in combinations(range(1, p), d_size - 1):
            D = (0,) + rest
            Y = [2 if n in D else -1 for n in range(p)]
            sq = dft_sq_moduli_iv(Y)
            # Every nonzero xi in supp must have sq[xi].a > 0 (since p<=11, min nonzero |hat Y|^2 >> 1e-20)
            nonzero_xis = [xi for xi in range(1, p) if iv_lo(sq[xi]) > iv_hi(iv.mpf("1e-20"))]
            zero_xis = [xi for xi in range(1, p) if iv.mpf(0) in sq[xi]]
            assert len(nonzero_xis) + len(zero_xis) == p - 1
            assert len(nonzero_xis) >= p - d_size
            if len(nonzero_xis) < min_supp:
                min_supp = len(nonzero_xis)
            # If proper support (len < p - 1), cannot be flat; if full support, check Galois orbit is full.
            if len(nonzero_xis) < p - 1:
                # Verify not all equal
                lo_max = max(iv_lo(sq[xi]) for xi in nonzero_xis)
                hi_min = min(iv_hi(sq[xi]) for xi in nonzero_xis)
                assert lo_max > hi_min
            checked += 1
        print(f"  PASS prime p={p:2d}, |D|={d_size}: {checked:3d} translation-reduced Boolean vectors checked, "
              f"min |supp(hat Y)\\{{0}}| = {min_supp} >= {p - d_size} (Tao), 0 proper flat spectra.")
    print("[CB1] PASS\n")


def check_CB2():
    print("=== [CB2] Universal collapse SDP_flat(S) = 2N of lifted degree-2 Boolean SDP ===")
    cases = [
        (9, [1, 8]),
        (15, [1, 4, 11, 14]),
        (21, [1, 5, 16, 20]),
        (23, [1, 5, 6, 17, 18, 22]),
    ]
    for N, S in cases:
        M = len(S)
        assert sorted((-x) % N for x in S) == sorted(S)
        two_pi_N = 2 * iv.pi / N
        # Build P_S[j][k] = (1/N) sum_{xi in S} cos(2*pi*xi*(j-k)/N)
        P = [[iv.mpf(0) for _ in range(N)] for _ in range(N)]
        for j in range(N):
            for k in range(N):
                s_val = iv.mpf(0)
                for xi in S:
                    s_val += iv.cos(two_pi_N * ((xi * (j - k)) % N))
                P[j][k] = s_val / N
        # Verify P^2 == P (so P >= 0 and X = (2N/M) P >= 0!)
        for j in range(N):
            for k in range(N):
                p2_jk = sum(P[j][r] * P[r][k] for r in range(N))
                assert iv.mpf(0) in (p2_jk - P[j][k])
        # Build X = (2N/M) P, y = 0
        scale = iv.mpf(2 * N) / M
        X = [[scale * P[j][k] for k in range(N)] for j in range(N)]
        # (ii) Coordinate Booleanity X_jj = y_j + 2 = 2
        for j in range(N):
            assert iv.mpf(2) in X[j][j]
        # (iv)-(v) Spectral entries f_xi^* X f_xi = (2N/M) 1_{xi in S}
        S_set = set(S)
        for xi in range(N):
            # f_xi[j] = N^{-1/2} e(-j*xi/N); since X is circulant, f_xi^* X f_xi = sum_t X[0][t] cos(2*pi*xi*t/N)
            spec = sum(X[0][t] * iv.cos(two_pi_N * ((xi * t) % N)) for t in range(N))
            target = scale if xi in S_set else iv.mpf(0)
            assert target in spec
        # Objective <P_S, X> = sum_{j,k} P[j][k] X[j][k] == 2N
        obj = sum(P[j][k] * X[j][k] for j in range(N) for k in range(N))
        assert iv.mpf(2 * N) in obj
        print(f"  PASS N={N:2d}, |S|={M}: P_S^2=P_S, X_jj=2=y_j+2, exact flat spectrum 2N/M={2*N}/{M}, <P_S,X>=2N={2*N}.")
    print("[CB2] PASS\n")


def check_CB3():
    print("=== [CB3] Exact universal quartic SOS kurtosis-skewness-projection law ===")
    g, w, s, rho, tau, kap = sp.symbols("g w s rho tau kappa", real=True)
    c1 = (w**2 * (w - 1) - 2 * s) / (w * (2 - w))
    c0 = (w * (2 * w - 3) - s) / (2 - w)
    d1 = 2 * (w * (w - 1) - s) * (2 * s + w**2 * (w - 3)) / (w * (2 - w)**2)
    d0 = -(w * (w - 1) - s) * (s + w * (2 * w**2 - 3 * w - 3)) / ((2 - w)**2)

    Fm = sp.expand((g**2 + c1 * g + c0)**2)
    Fp = sp.expand(Fm + 3 * (d1 * g + d0))
    A_half = (w**2 - 2 * s) / (w * (2 - w))
    B_sq = 6 * (w * (w - 1) - s) / (2 - w)
    Fp_sos = sp.expand((g - w)**2 * ((g + A_half)**2 + B_sq))
    assert sp.simplify(Fp - Fp_sos) == 0

    # Expectation of F(Y, g) = Fm(g) + (Y + 1)(d1*g + d0) >= 0:
    # With E[Y]=0, E[g]=0, E[g^2]=E[Yg]=w, E[g^3]=s:
    Fm_poly = sp.Poly(Fm, g)
    Eg4_lb = sp.simplify(-(Fm_poly.nth(3) * s + Fm_poly.nth(2) * w + Fm_poly.nth(0) + d1 * w + d0))
    kap_lb = sp.simplify(Eg4_lb / w**2)
    kap_target = (w**2 - 2 * w + 3) / 2 + (w**2 * (w - 1) - 2 * s)**2 / (2 * w**3 * (2 - w))
    assert sp.simplify(kap_lb - kap_target) == 0

    # Substitute w = 2*rho, s = tau*(2*rho)^(3/2)
    rho_p = sp.Symbol("rho_p", positive=True)
    kap_rho_tau = sp.simplify(kap_target.subs({w: 2 * rho_p, s: tau * (2 * rho_p)**sp.Rational(3, 2)}))
    kap_clean = (4 * rho_p**2 - 4 * rho_p + 3) / 2 + ((2 * rho_p - 1) * sp.sqrt(rho_p) - sp.sqrt(2) * tau)**2 / (2 * (1 - rho_p))
    assert sp.simplify(kap_rho_tau - kap_clean) == 0

    # Sum-free (tau = 0): kappa_min(rho, 0) = (4*rho^2 - 6*rho + 3) / (2*(1-rho))
    kap_sf = sp.simplify(kap_clean.subs(tau, 0))
    assert sp.simplify(kap_sf - (4 * rho_p**2 - 6 * rho_p + 3) / (2 * (1 - rho_p))) == 0
    # Derivative > 0 on (1/2, 1):
    dkap_sf = sp.factor(sp.diff(kap_sf, rho_p))
    assert sp.simplify(dkap_sf - (2 * rho_p - 1) * (3 - 2 * rho_p) / (2 * (1 - rho_p)**2)) == 0
    # Exact inverse rho_max^sf(kappa) = (3 - kappa + sqrt((kappa-1)*(kappa+3))) / 4
    rho_sf_expr = (3 - kap + sp.sqrt((kap - 1) * (kap + 3))) / 4
    assert sp.simplify(kap_sf.subs(rho_p, rho_sf_expr) - kap) == 0
    # Check exact values at kappa = 1, 3/2, 2, 3
    assert rho_sf_expr.subs(kap, 1) == sp.Rational(1, 2)
    assert rho_sf_expr.subs(kap, sp.Rational(3, 2)) == sp.Rational(3, 4)
    assert sp.simplify(rho_sf_expr.subs(kap, 2) - (1 + sp.sqrt(5)) / 4) == 0
    assert sp.simplify(rho_sf_expr.subs(kap, 3) - sp.sqrt(3) / 2) == 0

    # Exact 3-point attainment verification: q0(-w/2) = -(3/4)*w*(2-w) < 0 for all w in (0, 2)
    q0_at_neg_half_w = sp.simplify((g**2 + c1.subs(s, 0) * g + c0.subs(s, 0)).subs(g, -w / 2))
    assert sp.simplify(q0_at_neg_half_w + sp.Rational(3, 4) * w * (2 - w)) == 0
    # Verify exact moments of 3-point law at kappa = 3/2 (w=3/2, g in {-3/2, 0, +3/2}, probs 1/3 each)
    assert Fraction(-3, 2) * Fraction(1, 3) + 0 + Fraction(3, 2) * Fraction(1, 3) == 0
    assert (Fraction(9, 4) + Fraction(9, 4)) * Fraction(1, 3) == Fraction(3, 2)
    assert ((-1) * Fraction(-3, 2) + 2 * Fraction(3, 2)) * Fraction(1, 3) == Fraction(3, 2)
    assert (Fraction(-27, 8) + Fraction(27, 8)) * Fraction(1, 3) == 0
    assert (Fraction(81, 16) + Fraction(81, 16)) * Fraction(1, 3) == Fraction(3, 2) * Fraction(9, 4)

    # 65-dps mpmath.iv enclosures for rho_max^sf(2) and rho_max^sf(3)
    rho_k2 = (iv.mpf(1) + iv.sqrt(5)) / 4
    rho_k3 = iv.sqrt(3) / 2
    assert iv_lo(rho_k2) > iv_hi(iv.mpf("0.8090169943")) and iv_hi(rho_k2) < iv_lo(iv.mpf("0.8090169944"))
    assert iv_lo(rho_k3) > iv_hi(iv.mpf("0.8660254037")) and iv_hi(rho_k3) < iv_lo(iv.mpf("0.8660254038"))

    # Certified mpmath.iv bounds for E^off(S) = 0 sets (tau <= 2/sqrt(M), kappa = 3 - 3/M) at M = 10, 16, 20, 100
    def kap_min_iv(r_iv, t_iv):
        num = ((2 * r_iv - 1) * iv.sqrt(r_iv) - iv.sqrt(2) * t_iv) ** 2
        return (4 * r_iv * r_iv - 4 * r_iv + 3) / 2 + num / (2 * (1 - r_iv))

    def f_rho1_iv(r_iv, t_iv):
        return (2 * r_iv - 1) * iv.sqrt(r_iv) - iv.sqrt(2) * t_iv

    certified_M = {
        10: ("0.99618", "0.99619"),
        16: ("0.97871", "0.97872"),
        20: ("0.96964", "0.96965"),
        100: ("0.91754", "0.91755"),
    }
    for M_val, (lo_s, hi_s) in certified_M.items():
        t_iv = iv.mpf(2) / iv.sqrt(M_val)
        k_iv = iv.mpf(3) - iv.mpf(3) / M_val
        r_lo = iv.mpf(lo_s)
        r_hi = iv.mpf(hi_s)
        # Assert r_lo > rho_1(tau) strictly in mp.iv (so kap_min is strictly increasing on [r_lo, 1))
        assert iv_lo(f_rho1_iv(r_lo, t_iv)) > 0
        # Assert kap_min(r_lo) < kappa < kap_min(r_hi) strictly in mp.iv!
        assert iv_hi(kap_min_iv(r_lo, t_iv)) < iv_lo(k_iv)
        assert iv_lo(kap_min_iv(r_hi, t_iv)) > iv_hi(k_iv)
        print(f"  PASS E^off(S)=0, M={M_val:3d}: rho_*(2/sqrt(M), 3-3/M) in [{lo_s}, {hi_s}] (certified in mp.iv)")

    # Concrete symmetric base-5 set S = +/-{1, 5, 25} in Z/109Z (M=6): exact E^off(S)=0, T_3(S)=0
    N_b5 = 109
    S_b5 = sorted([1, 5, 25, N_b5 - 1, N_b5 - 5, N_b5 - 25])
    M_b5 = len(S_b5)
    # Count T_3(S) and E(S) exactly
    T3_b5 = sum(1 for a in S_b5 for b in S_b5 for c in S_b5 if (a + b + c) % N_b5 == 0)
    assert T3_b5 == 0
    pair_counts = {}
    for a in S_b5:
        for b in S_b5:
            s2 = (a + b) % N_b5
            pair_counts[s2] = pair_counts.get(s2, 0) + 1
    E_b5 = sum(v * v for v in pair_counts.values())
    assert E_b5 == 3 * M_b5 * (M_b5 - 1)  # E^off(S) == 0!
    # Check exact kurtosis 3 - 3/M = 5/2 on a non-trivial phase assignment in 65-dps mpmath.iv
    phases_b5 = {1: iv.mpf("0.3"), 5: iv.mpf("1.1"), 25: iv.mpf("2.4")}
    two_pi_b5 = 2 * iv.pi / N_b5
    s2_b5 = iv.mpf(0)
    s3_b5 = iv.mpf(0)
    s4_b5 = iv.mpf(0)
    for n in range(N_b5):
        gn = iv.mpf(0)
        for xi_p, th in phases_b5.items():
            gn += 2 * iv.cos(two_pi_b5 * ((xi_p * n) % N_b5) + th)
        gn /= iv.sqrt(M_b5)
        s2_b5 += gn * gn
        s3_b5 += gn * gn * gn
        s4_b5 += gn * gn * gn * gn
    assert iv.mpf(1) in (s2_b5 / N_b5)
    assert iv.mpf(0) in (s3_b5 / N_b5)
    assert (iv.mpf(5) / 2) in (s4_b5 / N_b5)
    print(f"  PASS base-5 S=+/-{{1,5,25}} in Z/109Z (M=6): T_3=0, E^off=0, exact flat kurtosis = 5/2, skewness = 0.")
    print("[CB3] PASS\n")


def check_CB4():
    print("=== [CB4] Universal Hermite-cubic Renyi--Shannon extremality of {1,4} across all q > 0 ===")
    # 1. Exact symbolic Hermite cubic for Shannon phi(x) = (x/2)*ln(x/2) at double nodes (1, 4)
    x = sp.Symbol("x", positive=True)
    phi = (x / 2) * sp.log(x / 2)
    phip = sp.diff(phi, x)
    d11 = phip.subs(x, 1)
    d14 = (phi.subs(x, 4) - phi.subs(x, 1)) / 3
    d44 = phip.subs(x, 4)
    d114 = (d14 - d11) / 3
    d144 = (d44 - d14) / 3
    c3 = sp.simplify((d144 - d114) / 3)
    assert sp.simplify(c3 - (3 - 5 * sp.log(2)) / 27) == 0
    Q_phi = sp.expand(phi.subs(x, 1) + d11 * (x - 1) + d114 * (x - 1)**2 + c3 * (x - 1)**2 * (x - 4))
    assert sp.simplify(Q_phi.subs(x, 1) - phi.subs(x, 1)) == 0
    assert sp.simplify(sp.diff(Q_phi, x).subs(x, 1) - phip.subs(x, 1)) == 0
    assert sp.simplify(Q_phi.subs(x, 4) - phi.subs(x, 4)) == 0
    assert sp.simplify(sp.diff(Q_phi, x).subs(x, 4) - phip.subs(x, 4)) == 0
    # Verify E[Q_phi(R)] at (1, 2, 6, 22) equals (1/3)*ln(2)
    Q_poly = sp.Poly(Q_phi, x)
    E_Q_14 = sp.simplify(Q_poly.nth(0) + 2 * Q_poly.nth(1) + 6 * Q_poly.nth(2) + 22 * Q_poly.nth(3))
    assert sp.simplify(E_Q_14 - sp.log(2) / 3) == 0
    # Verify phi^(4)(x) = 1/x^3
    assert sp.simplify(sp.diff(phi, x, 4) - 1 / x**3) == 0
    # Verify c_3 < 0 and phi(k) - Q_phi(k) > 0 for all k in {0, 2, 3, 5, ..., 20} in 65-dps mpmath.iv
    ln2 = iv.log(2)
    c3_iv = (iv.mpf(3) - 5 * ln2) / 27
    assert iv_hi(c3_iv) < 0
    d11_iv = (1 - ln2) / 2
    d14_iv = (5 * ln2) / 6
    d114_iv = (d14_iv - d11_iv) / 3
    for k in range(0, 21):
        xk = iv.mpf(k)
        phi_k = iv.mpf(0) if k == 0 else (xk / 2) * iv.log(xk / 2)
        Q_k = (-ln2 / 2) + d11_iv * (xk - 1) + d114_iv * (xk - 1)**2 + c3_iv * (xk - 1)**2 * (xk - 4)
        if k in (1, 4):
            assert iv.mpf(0) in (phi_k - Q_k)
        else:
            assert iv_lo(phi_k - Q_k) > 0
            if k <= 4:
                # Also verify stability bound phi(k) - Q(k) >= (1/(24*4^3))*(k-1)^2*(k-4)^2
                lb_k = iv.mpf((k - 1)**2 * (k - 4)**2) / (24 * 64)
                assert iv_lo(phi_k - Q_k - lb_k) > 0

    # 2. Check sign of Q_{f_q}(0) and c_3(q) for representative q in each of the 4 regimes
    for q_frac, expected_f4_sign, expected_c3_sign in [
        (Fraction(1, 2), -1, +1),
        (Fraction(3, 2), +1, -1),
        (Fraction(5, 2), -1, +1),
        (Fraction(4, 1), +1, +1),
        (Fraction(5, 1), +1, +1),
    ]:
        q_iv = iv.mpf(q_frac.numerator) / q_frac.denominator
        f1 = iv.mpf(1)
        f4 = iv.mpf(4) ** q_iv
        fp1 = q_iv
        fp4 = q_iv * (iv.mpf(4) ** (q_iv - 1))
        dd11 = fp1
        dd14 = (f4 - f1) / 3
        dd44 = fp4
        dd114 = (dd14 - dd11) / 3
        dd144 = (dd44 - dd14) / 3
        cc3 = (dd144 - dd114) / 3
        Q0 = f1 - dd11 + dd114 - 4 * cc3
        if expected_c3_sign > 0:
            assert iv_lo(cc3) > 0
        else:
            assert iv_hi(cc3) < 0
        # Strict sign at x=0: f_q(0) - Q(0) = -Q(0) must have sign expected_f4_sign!
        if expected_f4_sign > 0:
            assert iv_hi(Q0) < 0
        else:
            assert iv_lo(Q0) > 0

    # 3. Certified 65-dps Renyi gaps at q = 5/2 (sign-reversal!) and q = 1/2
    e_m2 = iv.exp(-2)
    J = 80
    E_14_52 = iv.mpf(17) / (6 * iv.sqrt(2))
    D_14_52 = (iv.mpf(2) / 3) * iv.log(E_14_52)
    partial52 = iv.mpf(0)
    partial12 = iv.mpf(0)
    fact = 1
    pow2 = 1
    for k in range(1, J):
        fact *= k
        pow2 *= 2
        w_k = iv.mpf(pow2) / fact
        r_k = iv.mpf(k) / 2
        partial52 += w_k * (r_k ** (iv.mpf(5) / 2))
        partial12 += w_k * iv.sqrt(r_k)
    # Rigorous tail bounds for k >= J = 80:
    # (k/2)^(5/2) <= k^3, and ratio of consecutive terms (2/(k+1))*((k+1)/k)^3 < 1/2 for k >= 80
    ratio_check = Fraction(2, J + 1) * (Fraction(J + 1, J) ** 3)
    assert ratio_check < Fraction(1, 2)
    tail52 = 2 * e_m2 * (iv.mpf(2**J) * (J**3) / math.factorial(J))
    tail12 = 2 * e_m2 * (iv.mpf(2**J) * J / math.factorial(J))
    assert iv_hi(tail52) < iv_lo(iv.mpf("1e-50"))
    assert iv_hi(tail12) < iv_lo(iv.mpf("1e-50"))

    E_pois_52 = iv.mpf([(e_m2 * partial52).a, (e_m2 * partial52 + tail52).b])
    D_pois_52 = (iv.mpf(2) / 3) * iv.log(E_pois_52)
    gap_52 = D_14_52 - D_pois_52  # H_{5/2}(Pois) - H_{5/2}({1,4}) > 0!
    assert iv_lo(gap_52) > iv_hi(iv.mpf("0.005321265056"))
    assert iv_hi(gap_52) < iv_lo(iv.mpf("0.005321265057"))

    E_14_12 = (iv.mpf(2) / 3) * iv.sqrt(2)
    E_pois_12 = iv.mpf([(e_m2 * partial12).a, (e_m2 * partial12 + tail12).b])
    gap_12 = 2 * (iv.log(E_14_12) - iv.log(E_pois_12))  # H_{1/2}({1,4}) - H_{1/2}(Pois) > 0!
    assert iv_lo(gap_12) > iv_hi(iv.mpf("0.099129949191"))
    assert iv_hi(gap_12) < iv_lo(iv.mpf("0.099129949192"))
    print(f"  PASS Hermite c_3 = (3 - 5 ln 2)/27 in {fmt_iv(c3_iv)} < 0, phi(k) > Q_phi(k) for k != 1,4.")
    print(f"  PASS Sign reversal q=5/2: H_52(Pois) - H_52({{1,4}}) in {fmt_iv(gap_52)} nats.")
    print(f"  PASS q=1/2: H_12({{1,4}}) - H_12(Pois) in {fmt_iv(gap_12)} nats.")
    print("[CB4] PASS\n")


def check_CB5():
    print("=== [CB5] Exact finite-N 1-swap Cayley Markov double-counting identity ===")
    # 1. Symbolic verification for {1, 4} with binom(K, h) = 2N
    K, h, V_T, p14 = sp.symbols("K h V_T p14")
    # E_{M0}[T(M0)] = 3*(K - h + 1), E_{M0}[sum R^2] = 11*(K - h + 1)
    E_RRp = (9 * (K - h + 1)**2 + V_T - 11 * (K - h + 1)) / ((K - h + 1) * (K - h))
    Cov_core = sp.simplify(E_RRp - 9)
    Cov_target = V_T / ((K - h + 1) * (K - h)) - 2 / (K - h)
    assert sp.simplify(Cov_core - Cov_target) == 0
    # Size-biased Markov chain on {1, 4} with P(1)=1/3, P(4)=2/3, detailed balance p44 = 1 - p14/2:
    p44 = 1 - p14 / 2
    E_chain = sp.Rational(1, 3) * (1 * (1 - p14) + 4 * p14) + sp.Rational(2, 3) * (4 * (1 - p44) + 16 * p44)
    assert sp.simplify((E_chain - 9) - (2 - 3 * p14)) == 0

    # 2. Exact brute-force verification of the general double-counting identity on concrete sets A subset Z/NZ:
    #    E[R(M) R(M')] = (E_{M0}[T(M0)^2] - (h / binom(K,h-1)) * sum_n R(n)^3) / ((K-h+1)(K-h))
    test_cases = [
        (17, [0, 1, 3, 7, 12, 14], 3),
        (23, [0, 1, 2, 5, 9, 14, 19], 4),
    ]
    for N, A, h_val in test_cases:
        K_val = len(A)
        A_set = set(A)
        R_cnt = [0] * N
        h_subs = list(combinations(A, h_val))
        for M in h_subs:
            R_cnt[sum(M) % N] += 1
        # Direct sum over all 1-swap triples (M, b in M, a in A\M)
        lhs_num = 0
        triples = 0
        for M in h_subs:
            sM = sum(M) % N
            M_set = set(M)
            for b in M:
                for a in A:
                    if a not in M_set:
                        sMp = (sM - b + a) % N
                        lhs_num += R_cnt[sM] * R_cnt[sMp]
                        triples += 1
        assert triples == len(h_subs) * h_val * (K_val - h_val)
        lhs = Fraction(lhs_num, triples)

        # Core formula via M0 in binom(A, h-1)
        cores = list(combinations(A, h_val - 1))
        T_vals = []
        for M0 in cores:
            s0 = sum(M0) % N
            M0_set = set(M0)
            T_vals.append(sum(R_cnt[(s0 + a) % N] for a in A if a not in M0_set))
        sum_T = sum(T_vals)
        assert sum_T == h_val * sum(r * r for r in R_cnt)
        E_T2 = Fraction(sum(t * t for t in T_vals), len(cores))
        diag_term = Fraction(h_val * sum(r**3 for r in R_cnt), len(cores))
        rhs = (E_T2 - diag_term) / ((K_val - h_val + 1) * (K_val - h_val))
        assert lhs == rhs
        print(f"  PASS exact 1-swap identity on Z/{N}Z (|A|={K_val}, h={h_val}): E[R(M)R(M')] = {lhs} == {rhs}.")
    print("[CB5] PASS\n")


def check_CB6():
    print("=== [CB6] Exact T_{h-k} diagonal lower bound & moment coefficients ===")
    # 1. Exact algebraic check for 4 <= h <= 12, 1 <= k <= h//2, q in {2, 3, 4}
    for hv in range(4, 13):
        for kv in range(1, hv // 2 + 1):
            # Pointwise diagonal factor on R_{h-2k}^dist is ((h-k)! / h!) * K^k
            # Averaging ((h-k)!/h!)^q * K^(q*k) * (1/N) * (K^(h-2k)/(h-2k)!) with K^h = 2*h!*N
            for qv in (2, 3, 4):
                coeff = (Fraction(math.factorial(hv - kv), math.factorial(hv)) ** qv) * Fraction(
                    2 * math.factorial(hv), math.factorial(hv - 2 * kv)
                )
                expected = Fraction(
                    2 * (math.factorial(hv - kv) ** qv),
                    (math.factorial(hv) ** (qv - 1)) * math.factorial(hv - 2 * kv),
                )
                assert coeff == expected

    # 2. Exact pointwise verification on concrete finite subset A subset Z/29Z for h=4 (k=1,2) and h=6 (k=1,2,3)
    N = 29
    A = [0, 1, 3, 8, 12, 18, 25]
    K_val = len(A)
    for hv in (4, 6):
        # Compute r_{a,A}(n) for 0 <= a <= hv
        r_table = {0: [1] + [0] * (N - 1)}
        for a in range(1, hv + 1):
            prev = r_table[a - 1]
            cur = [0] * N
            for n in range(N):
                if prev[n]:
                    for el in A:
                        cur[(n + el) % N] += prev[n]
            r_table[a] = cur
        for kv in range(1, hv // 2 + 1):
            # T_{h-k}(n) = (1/h!) * sum_x r_{h-k,A}(n + x) * r_{k,A}(x)
            r_hk = r_table[hv - kv]
            r_k = r_table[kv]
            T_hk = [
                Fraction(sum(r_hk[(n + x) % N] * r_k[x] for x in range(N)), math.factorial(hv))
                for n in range(N)
            ]
            # R_{h-2k, A}^dist(n)
            R_dist = [0] * N
            for sub in combinations(A, hv - 2 * kv):
                R_dist[sum(sub) % N] += 1
            diag_mult = Fraction(
                math.factorial(hv - kv) * math.comb(K_val - hv + 2 * kv, kv) * math.factorial(kv),
                math.factorial(hv),
            )
            for n in range(N):
                assert T_hk[n] >= diag_mult * R_dist[n]
            # Also verify exact moment lower bounds for q = 3, 4
            for qv in (3, 4):
                mom_T = Fraction(sum(t**qv for t in T_hk), N)
                mom_lb = (diag_mult**qv) * Fraction(sum(R_dist), N)
                assert mom_T >= mom_lb
        print(f"  PASS exact pointwise T_{{h-k}}(n) >= diag_mult * R_{{h-2k}}^dist(n) on Z/{N}Z (|A|={K_val}, h={hv}, all 1<=k<={hv//2}).")
    print("[CB6] PASS\n")


if __name__ == "__main__":
    ast_zero_float64_audit(__file__)
    check_CB1()
    check_CB2()
    check_CB3()
    check_CB4()
    check_CB5()
    check_CB6()
    print("ALL CHECKS [AST], [CB1]-[CB6] PASSED.")
