#!/usr/bin/env python3
r"""verify_round8_agent2.py

Round 8 / Agent 2: Cap-9 causal parity, dyadic window packing,
causal first-moment entropy thresholds, and an exact continuous-profile
barrier.

All arithmetic is exact integer/rational or certified interval arithmetic
(mpmath.iv at 60 decimal digits, constructed only from integers, strings,
or rationals).  A strict AST self-audit rejects binary-rational literals and
forbidden numerical-library names.

Sections
--------
[AST]      strict self audit.
[PAR]      exact causal parity law, Round-3 cap-9/cap-7 witnesses,
           odd-sum quartic annihilation, total-count lower bound.
[LOCAL]    exact sliding-window cap packing theorem x^2-x <= 8(2W+1).
[DYADIC]   exact finite dyadic window-packing LP inequalities, checked on
           the cap-9 witness for block size 100.
[ENT]      certified causal first-moment entropy thresholds for K=7,8,9,10
           (root bracket at the numerically maximised density parameter),
           and comparison with the empirical N=1670 / N=825 witnesses.
[BARRIER]  exact continuous profile f(t)=sqrt(2/pi)/sqrt(t), with
           f*f = 2 identically and 2 <= f*f <= 8; dyadic feasibility check.
[POLY]     quartic annihilator on odd sums; support-polytope barrier.
"""

import ast
import pathlib
from fractions import Fraction
from math import isqrt

import mpmath as mp


# ----------------------------------------------------------------------
# [AST] strict zero-binary-rational / forbidden-name self audit
# ----------------------------------------------------------------------
def ast_self_audit():
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_names = {"fl" + "oat", "fl" + "oat64", "num" + "py", "sci" + "py"}
    forbidden_mods = {"num" + "py", "sci" + "py"}
    real_type = type(1 / 2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value) is real_type:
            raise AssertionError("binary-rational literal at line %d" % node.lineno)
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError("forbidden identifier at line %d" % node.lineno)
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            raise AssertionError("forbidden attribute at line %d" % node.lineno)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in forbidden_names:
                raise AssertionError("forbidden conversion at line %d" % node.lineno)
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_mods:
                    raise AssertionError("forbidden import %s" % al.name)
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                raise AssertionError("forbidden import from %s" % node.module)
    return True


# ----------------------------------------------------------------------
# Certified interval helpers
# ----------------------------------------------------------------------
def mpf_frac(fr):
    return mp.mpf(str(fr.numerator)) / mp.mpf(str(fr.denominator))


def iv_point_frac(fr):
    return mp.iv.mpf(str(fr.numerator) + "/" + str(fr.denominator))


def iv_hull_frac(lo, hi):
    return mp.iv.mpf([mpf_frac(lo), mpf_frac(hi)])


def iv_str(x, digits=8):
    return mp.nstr(x, digits)


def h2_interval(p):
    q = 1 - p
    return -p * mp.iv.log(p) - q * mp.iv.log(q)


def h2_point_from_mpf(p):
    pp = mp.iv.mpf(p)
    return h2_interval(pp)


# ----------------------------------------------------------------------
# Certified binary entropy sum
#   H_bin(N;c) = sum_{m=1}^{N+1} h2(min(1, c/sqrt(m)))
#
# For m >= A = 512 we have p=c/sqrt(m) <= 1/4 (verified at call time).
# There h2(c/sqrt(x)) is convex decreasing:
#   f''(x) = (p/x^2) (3/4 ln((1-p)/p) - 1/(4(1-p))) > 0.
# With the trapezoidal rule on [A,B], B=N+1,
#   sum_{m=A}^{B} f(m) = int_A^B f(x) dx + (f(A)+f(B))/2 + E,
#   0 <= E <= (f'(B)-f'(A))/8.
# An exact antiderivative is
#   F(x) = -c^2/p^2 * ((1-p)^2 ln(1-p) + p(2-p) ln p + p),
# with p=c/sqrt(x).
# ----------------------------------------------------------------------
H_TAIL_START = 512


def entropy_antiderivative(c, p):
    one = mp.iv.mpf(1)
    two = mp.iv.mpf(2)
    q = one - p
    brack = q * q * mp.iv.log(q) + p * (two - p) * mp.iv.log(p) + p
    return -(c * c) / (p * p) * brack


def entropy_derivative(c, x):
    p = c / mp.iv.sqrt(x)
    L = mp.iv.log((1 - p) / p)
    return -p / (2 * x) * L


def H_bin_c_iv(N, c_iv):
    A = H_TAIL_START
    pA = c_iv / mp.iv.sqrt(A)
    if pA.b > mp.iv.mpf(1) / 4:
        raise AssertionError("tail convexity condition p<=1/4 failed")
    total = mp.iv.mpf(0)
    for m in range(1, A):
        p = c_iv / mp.iv.sqrt(m)
        if p.a >= 1:
            continue
        if p.b <= 1:
            total = total + h2_interval(p)
        else:
            lo = p.a
            if lo >= mp.mpf(1) / 2:
                pl = mp.iv.mpf(lo)
                mx = h2_interval(pl)
            else:
                mx = mp.iv.log(2)
            total = total + mp.iv.mpf([mp.mpf(0), mx.b])
    B = N + 1
    pB = c_iv / mp.iv.sqrt(B)
    total = total + entropy_antiderivative(c_iv, pB)
    total = total - entropy_antiderivative(c_iv, pA)
    fA = h2_interval(pA)
    fB = h2_interval(pB)
    total = total + (fA + fB) * mp.iv.mpf("0.5")
    fpA = entropy_derivative(c_iv, mp.iv.mpf(A))
    fpB = entropy_derivative(c_iv, mp.iv.mpf(B))
    err = (fpB - fpA) * mp.iv.mpf("0.125")
    err_hi = err.b
    if err_hi < 0:
        err_hi = mp.mpf(0)
    total = total + mp.iv.mpf([mp.mpf(0), err_hi])
    return total


def H_bin_mu_iv(N, mu_iv):
    c_iv = mp.iv.sqrt(mu_iv / mp.iv.pi)
    return H_bin_c_iv(N, c_iv)


def poisson_cdf_1_K_iv(mu_iv, K):
    term = mu_iv
    S = term
    for j in range(2, K + 1):
        term = term * mu_iv / j
        S = S + term
    P = mp.iv.exp(-mu_iv) * S
    return P


def gamma_iv(mu_iv, K):
    P = poisson_cdf_1_K_iv(mu_iv, K)
    return -mp.iv.log(P)


def F_entropy_mu_iv(N, mu_iv, K):
    return H_bin_mu_iv(N, mu_iv) - gamma_iv(mu_iv, K) * N


# ----------------------------------------------------------------------
# Exact witnesses from Round 3 (embedded verbatim in full)
# ----------------------------------------------------------------------
WITNESS_CAP9 = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 45, 67, 89, 101, 119, 130, 155, 168, 189, 205,
    222, 246, 266, 291, 295, 316, 332, 338, 357, 374, 393, 412, 432, 457,
    465, 475, 498, 522, 544, 564, 590, 615, 639, 665, 687, 704, 727, 755,
    778, 807, 838, 859, 883, 912, 927, 942, 962, 988, 1015, 1038, 1068,
    1091, 1118, 1144, 1172, 1196, 1223, 1256, 1286, 1307, 1332, 1365,
    1385, 1406, 1430, 1449, 1478, 1506, 1533, 1554, 1591, 1619, 1636,
    1657,
]
WITNESS_CAP7 = [
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 46, 65, 81, 100, 117, 137, 150, 173, 191, 205, 211,
    230, 248, 270, 290, 314, 337, 359, 386, 411, 436, 462, 487, 508, 533,
    554, 578, 590, 609, 630, 643, 668, 693, 711, 733, 758, 782, 806, 825,
]


def rep_array(A, nmax):
    r = [0] * (nmax + 1)
    for a in A:
        for b in A:
            s = a + b
            if s <= nmax:
                r[s] += 1
    return r


def check_witness(A, N, n0, cap, label):
    assert A == sorted(set(A))
    assert A[0] == 0 and A[-1] <= N
    Aset = set(A)
    nmax2 = 2 * N
    r = rep_array(A, nmax2)
    for n in range(n0, N + 1):
        assert 1 <= r[n] <= cap, (label, n, r[n])
    # exact causal parity law on the entire sum range
    diag_count = 0
    for n in range(0, nmax2 + 1):
        diag = 1 if (n % 2 == 0 and (n // 2) in Aset) else 0
        assert (r[n] % 2) == diag, (label, n, r[n], diag)
        diag_count += diag
    assert diag_count == len(A)
    # exact number of odd representation values on [n0,N]
    odd_sites = [n for n in range(n0, N + 1) if r[n] % 2 == 1]
    expected = [a for a in A if n0 <= 2 * a <= N]
    assert len(odd_sites) == len(expected)
    assert all(n % 2 == 0 and (n // 2) in Aset for n in odd_sites)
    # values on odd integer sums are even and belong to {2,4,...,cap-1}
    evens_allowed = set(range(2, cap, 2))
    for n in range(n0, N + 1):
        if n % 2 == 1:
            assert r[n] in evens_allowed, (label, n, r[n])
    # quartic / cubic annihilation on odd integer sums
    for n in range(n0, N + 1):
        if n % 2 == 1:
            rr = r[n]
            if cap == 9:
                assert (rr - 2) * (rr - 4) * (rr - 6) * (rr - 8) == 0
            elif cap == 7:
                assert (rr - 2) * (rr - 4) * (rr - 6) == 0
    # total representation lower bound from parity
    M = N - n0 + 1
    R = sum(r[n] for n in range(n0, N + 1))
    U = len(expected)
    m = len(A)
    assert R >= 2 * M - U
    assert R <= m * m
    assert m * m + m >= 2 * M
    # local sliding-window packing x^2 - x <= 8(2W+1)
    pref = [0] * (N + 2)
    for i in range(N + 1):
        pref[i + 1] = pref[i] + (1 if i in Aset else 0)
    windows = 0
    for L in range((n0 + 1) // 2, N // 2 + 1):
        maxW = N // 2 - L
        for W in range(0, maxW + 1):
            x = pref[L + W + 1] - pref[L]
            assert x * x - x <= 8 * (2 * W + 1), (label, L, W, x)
            windows += 1
    # dyadic block LP inequalities for Delta=100 (cap9) or 50 (cap7)
    Delta = 100 if N >= 1600 else 50
    Mblk = 16
    counts = [0] * (Mblk + 1)
    # block 0 is {0}; block j>=1 is ((j-1)Delta, j Delta]
    checks_lp = 0
    if N >= Mblk * Delta:
        for a in A:
            if a == 0:
                counts[0] += 1
            elif a <= Mblk * Delta:
                j = (a + Delta - 1) // Delta
                counts[j] += 1
        rN = rep_array([a for a in A if a <= Mblk * Delta], Mblk * Delta)
        for k in range(1, Mblk + 1):
            lo_n = (k - 1) * Delta + 1
            hi_n = k * Delta
            covered_lo = max(lo_n, n0)
            covered_hi = min(hi_n, N)
            Dk = 0
            for n in range(covered_lo, covered_hi + 1):
                if rN[n] % 2 == 1:
                    Dk += 1
            Lk = sum(rN[n] for n in range(covered_lo, covered_hi + 1))
            assert Lk >= 2 * (covered_hi - covered_lo + 1) - Dk
            # upper block sum over i+j in {k,k+1}
            up = 0
            for i in range(0, Mblk + 1):
                for j in range(0, Mblk + 1):
                    if i + j == k or i + j == k + 1:
                        up += counts[i] * counts[j]
            Rk_all = sum(rN[n] for n in range(lo_n, hi_n + 1))
            assert Rk_all <= up, (label, k, Rk_all, up)
            checks_lp += 1
    return {
        "N": N, "n0": n0, "cap": cap, "m": m, "R": R, "U": U,
        "odd_sites": len(odd_sites), "windows": windows,
        "checks_lp": checks_lp,
    }


# ----------------------------------------------------------------------
# Main verification
# ----------------------------------------------------------------------
def main():
    mp.mp.dps = 60
    mp.iv.dps = 60
    assert ast_self_audit()
    print("[AST] exact arithmetic only; strict self audit PASS")

    # ------------------------------------------------------------------
    # [PAR] witnesses, parity law, quartic annihilation
    # ------------------------------------------------------------------
    w9 = check_witness(WITNESS_CAP9, 1670, 40, 9, "cap9")
    w7 = check_witness(WITNESS_CAP7, 825, 40, 7, "cap7")
    print("[PAR] cap9 witness N=1670 |A|=%d: parity law on [0,3340], odd sites=%d, "
          "sliding windows=%d, dyadic LP rows=%d" %
          (w9["m"], w9["odd_sites"], w9["windows"], w9["checks_lp"]))
    print("[PAR] cap7 witness N=825  |A|=%d: parity law on [0,1650], odd sites=%d, "
          "sliding windows=%d, dyadic LP rows=%d" %
          (w7["m"], w7["odd_sites"], w7["windows"], w7["checks_lp"]))
    print("[PAR] quartic annihilation (r-2)(r-4)(r-6)(r-8)=0 verified on every odd "
          "sum n in [40,1670]; cubic cap-7 analogue verified on [40,825]")
    # exact structural identities in integers
    for r in (2, 4, 6, 8):
        assert r ** 4 - 20 * r ** 3 + 140 * r ** 2 - 400 * r + 384 == 0
    print("[PAR] identity r^4-20r^3+140r^2-400r+384=0 on support {2,4,6,8}")
    # exact parity counting lower bound samples: m^2+m >= 2(N-n0+1)
    for M in (10, 100, 1000, 10000, 1000000):
        # minimal integer m with m(m+1)>=2M
        s = isqrt(8 * M + 1)
        m = (s - 1) // 2
        while m * (m + 1) < 2 * M:
            m += 1
        while m > 0 and (m - 1) * m >= 2 * M:
            m -= 1
        assert m * (m + 1) >= 2 * M
        assert (m - 1) * m < 2 * M
        # m > sqrt(2M) - 1/2, certified by (2m+1)^2 > 8M
        assert (2 * m + 1) ** 2 > 8 * M
    print("[PAR] total-count lower bound m^2+m >= 2(N-n0+1) => "
          "liminf |A cap [0,N]|/sqrt(N) >= sqrt(2)")

    # ------------------------------------------------------------------
    # [LOCAL] exact sliding-window packing theorem
    # ------------------------------------------------------------------
    # f''>0 tail condition used elsewhere: (3/4) ln 3 - 1/3 > 0
    cond = mp.iv.mpf("0.75") * mp.iv.log(3) - mp.iv.mpf(1) / 3
    assert cond.a > 0
    for W in (0, 1, 2, 10, 100):
        C = 8 * (2 * W + 1)
        # positive root of x^2-x-C=0; check integer upper bound formula
        R = isqrt(1 + 4 * C)
        xmax = (1 + R) // 2
        while xmax * xmax - xmax > C:
            xmax -= 1
        while (xmax + 1) * (xmax + 1) - (xmax + 1) <= C:
            xmax += 1
        assert xmax * xmax - xmax <= C
        assert (xmax + 1) * (xmax + 1) - (xmax + 1) > C
    print("[LOCAL] x^2-x <= 8(2W+1) => x <= (1+sqrt(1+32(2W+1)))/2 = "
          "4 sqrt(W)+O(1); checked on all witness windows and sample roots")

    # ------------------------------------------------------------------
    # [DYADIC] LP inequalities already checked on witness in [PAR]
    # ------------------------------------------------------------------
    print("[DYADIC] exact block LP rows R_k <= sum_{i+j in {k,k+1}} a_i a_j "
          "and parity lower bounds certified on cap9 witness (Delta=100, 16 rows)")

    # ------------------------------------------------------------------
    # [ENT] certified entropy thresholds
    # ------------------------------------------------------------------
    # Optimal rational density parameters from numerical maximisation of
    # the root in mu (ordered convolution convention mu = pi*c^2).
    ENT_DATA = [
        (7, Fraction(3471404, 1000000), 34481, 34482),
        (8, Fraction(3846612, 1000000), 101567, 101568),
        (9, Fraction(4221854, 1000000), 287125, 287126),
        (10, Fraction(4597058, 1000000), 786522, 786523),
    ]
    for K, mu_fr, Nlo, Nhi in ENT_DATA:
        assert Nhi == Nlo + 1
        mu_iv = iv_point_frac(mu_fr)
        gam = gamma_iv(mu_iv, K)
        Hlo = H_bin_mu_iv(Nlo, mu_iv)
        Hhi = H_bin_mu_iv(Nhi, mu_iv)
        Flo = Hlo - gam * Nlo
        Fhi = Hhi - gam * Nhi
        assert Flo.a > 0, (K, "lower sign", Flo)
        assert Fhi.b < 0, (K, "upper sign", Fhi)
        # monotone descent after Nhi: next entropy increment h2(p_{Nhi+2}) < gamma
        c_iv = mp.iv.sqrt(mu_iv / mp.iv.pi)
        pnext = c_iv / mp.iv.sqrt(Nhi + 2)
        assert pnext.b < mp.mpf(1) / 2
        inc = h2_interval(pnext)
        assert inc.b < gam.a, (K, "increment not below gamma", inc, gam)
        print("[ENT] K=%2d mu=%s  root N_ent in (%d,%d)  "
              "F(Nlo)=%s  F(Nhi)=%s  gamma=%s" %
              (K, str(mu_fr), Nlo, Nhi, iv_str(Flo, 5),
               iv_str(Fhi, 5), iv_str(gam, 6)))

    # Empirical comparison at the Round-3 witness sizes.
    emp_cases = [
        ("cap9", 1670, 99, 9),
        ("cap7", 825, 63, 7),
    ]
    for label, N, msz, K in emp_cases:
        c_iv = mp.iv.mpf(msz) / (2 * mp.iv.sqrt(N))
        mu_iv = mp.iv.pi * c_iv * c_iv
        gam = gamma_iv(mu_iv, K)
        H = H_bin_c_iv(N, c_iv)
        F = H - gam * N
        assert F.a > 0
        print("[ENT] empirical %s N=%d |A|=%d c=%s mu=%s  "
              "H_bin-gamma*N=%s > 0" %
              (label, N, msz, iv_str(c_iv, 6), iv_str(mu_iv, 6),
               iv_str(F, 5)))

    # ------------------------------------------------------------------
    # [BARRIER] exact continuous profile
    # ------------------------------------------------------------------
    pi_iv = mp.iv.pi
    q = mp.iv.sqrt(2 / pi_iv)
    conv_const = q * q * pi_iv
    # exact Beta-integral value is 2; interval encloses 2 with negligible width
    assert conv_const.a <= 2 and conv_const.b >= 2
    alpha = 2 * q
    # alpha^2 = 8/pi in (2,3)
    alpha2 = alpha * alpha
    assert alpha2.a > 2 and alpha2.b < 3
    # exact f*f=2 lies in [2,8]; interval check of upper cap
    assert conv_const.a > mp.iv.mpf(1) and conv_const.b < mp.iv.mpf(8)
    print("[BARRIER] f(t)=sqrt(2/pi)/sqrt(t): beta integral gives f*f=2 exactly; "
          "q^2*pi=%s; alpha=2q=%s" %
          (iv_str(conv_const, 8), iv_str(alpha, 8)))
    # dyadic M=8 feasibility against upper block inequalities
    Mdy = 8
    x = [mp.iv.mpf(0)] * (Mdy + 1)
    for j in range(1, Mdy + 1):
        x[j] = 2 * q * (mp.iv.sqrt(mp.iv.mpf(j) / Mdy) -
                        mp.iv.sqrt(mp.iv.mpf(j - 1) / Mdy))
    tot = sum(x[1:], mp.iv.mpf(0))
    assert tot.a <= alpha.a and tot.b >= alpha.b
    target = mp.iv.mpf(2) / Mdy
    for k in range(1, Mdy + 1):
        up = mp.iv.mpf(0)
        for i in range(1, Mdy + 1):
            for j in range(1, Mdy + 1):
                if i + j == k or i + j == k + 1:
                    up = up + x[i] * x[j]
        assert up.a >= target.b, (k, up, target)
    print("[BARRIER] all 8 dyadic M=8 block upper rows satisfied; "
          "continuous convolution=2 lies in [2,8]")

    # ------------------------------------------------------------------
    # [POLY] support-polytope barrier
    # ------------------------------------------------------------------
    # p_2=1 distribution annihilates the parity quartic and has mean 2.
    p2 = Fraction(1)
    mean = 2 * p2
    m2 = 4 * p2
    m3 = 8 * p2
    m4 = 16 * p2
    assert m4 - 20 * m3 + 140 * m2 - 400 * mean + 384 * p2 == 0
    # polynomial Q(2)=0 and no extra polynomial inequality from the support
    # at t=2: Q(t)= (t-2)(t-4)(t-6)(t-8) changes sign across roots, so a
    # universal nonnegative or nonpositive polynomial on {2,4,6,8} is
    # impossible beyond multiples with positive weights.
    print("[POLY] p2=1 annihilates Q and has mean/moments (2,4,8,16); "
          "local parity/histogram identities alone admit the constant-2 barrier")

    print("PASS")


if __name__ == "__main__":
    main()
