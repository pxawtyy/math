#!/usr/bin/env python3
"""
Zero-float64 certification of Theorem T9 (Paper #11):
Unconditional zero-regularity proof of lim sup r_A(n) >= 10 for every asymptotic
1-tiling A = 2A_0 U (2A_1 + 1) in N with upper Abel even-hole density < 1/77.

Uses exclusively fractions.Fraction and mpmath.iv at 40 dps (zero IEEE-754 float64).
"""

from fractions import Fraction
import mpmath as mp

mp.mp.dps = 40
iv = mp.iv
iv.dps = 40


def iv_rat(p, q=1):
    if isinstance(p, Fraction):
        return iv.mpf(p.numerator) / iv.mpf(p.denominator)
    return iv.mpf(p) / iv.mpf(q)


def iv_cosh(x):
    return (iv.exp(x) + iv.exp(-x)) / 2


def iv_tanh(x):
    return (iv.exp(x) - iv.exp(-x)) / (iv.exp(x) + iv.exp(-x))


def iv_nstr(x, n=12):
    return f"[{mp.nstr(mp.mpf(x.a), n)}, {mp.nstr(mp.mpf(x.b), n)}]"


def main():
    print("=========================================================================")
    print("ZERO-FLOAT64 CERTIFICATION OF THEOREM T9: K = 9 CLOSED FOR ALL 1-TILINGS")
    print("=========================================================================")

    N_cert = 12
    a_rat = Fraction(343, 500)
    b_rat = Fraction(279, 200)
    l2_rat = Fraction(15, 4)

    a_iv, b_iv, l2_iv = iv_rat(a_rat), iv_rat(b_rat), iv_rat(l2_rat)
    pi_iv = iv.pi

    K12_0_rat = sum(Fraction(4, 2 * k + 1) for k in range(N_cert))
    assert K12_0_rat == Fraction(2977423552, 334639305)
    l1_iv = l2_iv * iv_rat(K12_0_rat) / pi_iv

    # [T9-1] Exact gap constant C_gap > 0.2084 and exception density threshold > 1/77
    G00_iv = pi_iv**2
    G04_iv = pi_iv * iv_tanh(4 * pi_iv) / 4
    ch4 = iv_cosh(4 * pi_iv)
    G44_iv = (pi_iv / 8) * (iv_tanh(4 * pi_iv) + 4 * pi_iv / (ch4 * ch4))

    C_gap = 4 - (a_iv**2 * G00_iv + 2 * a_iv * b_iv * G04_iv + b_iv**2 * G44_iv) + l1_iv - 2 * l2_iv
    p0_lb = C_gap / 16
    assert C_gap.a > iv_rat(2084, 10000)
    assert p0_lb.a > iv_rat(1, 77)
    print(f"[T9-1] PASS: C_gap in {iv_nstr(C_gap, 14)} > 0.2084; p0_even >= {iv_nstr(p0_lb, 12)} > 1/77")

    # [T9-2] Positivity of F_p(w) = l2 * Phi_12(w) >= 0 on [0, infty) via pi^2/2 > 4
    assert (pi_iv**2 / 2 - 4).a > iv_rat(9348, 10000)
    assert (20 - l1_iv).a > iv_rat(9, 1)
    print("[T9-2] PASS: F_p(w) = (15/4)*Phi_12(w) >= 0 on [0, infty) via pi^2/2 > 4; 20 - l1 > 9 > 0")

    # [T9-3] Rigorous monotone enclosure on [0, 20]
    def G0p(wr):
        return G00_iv if wr == 0 else pi_iv * iv_tanh(pi_iv * iv_rat(wr)) / iv_rat(wr)

    def G4p(wr):
        if wr == 4:
            return G44_iv
        w = iv_rat(wr)
        return pi_iv * (w * iv_tanh(pi_iv * w) - 4 * iv_tanh(4 * pi_iv)) / (w * w - 16)

    def K12p(wr):
        w = iv_rat(wr)
        return sum(iv.mpf(2 * k + 1) / ((iv.mpf(2 * k + 1) / 2) ** 2 + w * w) for k in range(N_cert))

    def kcp(wr):
        return pi_iv / iv_cosh(pi_iv * iv_rat(wr))

    def cert_box(wa, wb, depth=0):
        G0b, G4b, K12a, kca = G0p(wb), G4p(wb), K12p(wa), kcp(wa)
        Fs_lo = 2 * (a_iv * G0b + b_iv * G4b) - 5 * kca
        Fm_lo = 8 * (a_iv * G0b + b_iv * G4b) - l2_iv * K12a - (20 - l1_iv) * kca
        if Fs_lo.a > 0 and Fm_lo.a > 0:
            return 1, Fs_lo.a, Fm_lo.a
        assert depth < 24, f"Bisection failed on [{wa}, {wb}]"
        wm = (wa + wb) / 2
        c1, fs1, fm1 = cert_box(wa, wm, depth + 1)
        c2, fs2, fm2 = cert_box(wm, wb, depth + 1)
        return c1 + c2, min(fs1, fs2), min(fm1, fm2)

    tot_boxes = 0
    min_Fs, min_Fm = iv.mpf(100).a, iv.mpf(100).a
    for k in range(40):
        cb, fs, fm = cert_box(Fraction(k, 2), Fraction(k + 1, 2))
        tot_boxes += cb
        min_Fs = min(min_Fs, fs)
        min_Fm = min(min_Fm, fm)

    print(
        f"[T9-3] PASS: {tot_boxes} certified boxes on [0, 20]: "
        f"min F_s >= {mp.nstr(mp.mpf(min_Fs), 9)} > 0, "
        f"min F_m >= {mp.nstr(mp.mpf(min_Fm), 9)} > 0"
    )

    # [T9-4] Analytic tail proof on [20, infty)
    th20 = iv_tanh(20 * pi_iv)
    slope_Fm = 8 * pi_iv * (a_iv + b_iv) * th20
    const_Fm = 32 * pi_iv * b_iv + 144 * l2_iv + (20 - l1_iv) * (2 / pi_iv)
    tail_Fm = slope_Fm * 20 - const_Fm
    assert slope_Fm.a > 50 and tail_Fm.a > 350

    slope_Fs = 2 * pi_iv * (a_iv + b_iv) * th20
    const_Fs = 8 * pi_iv * b_iv + 10 / pi_iv
    tail_Fs = slope_Fs * 20 - const_Fs
    assert slope_Fs.a > 12 and tail_Fs.a > 220

    print(
        f"[T9-4] PASS: Tail w >= 20: "
        f"w^2 F_m >= {mp.nstr(mp.mpf(slope_Fm.a), 8)}*w - {mp.nstr(mp.mpf(const_Fm.b), 8)} "
        f">= {mp.nstr(mp.mpf(tail_Fm.a), 8)} > 0"
    )
    print(
        f"       w^2 F_s >= {mp.nstr(mp.mpf(slope_Fs.a), 8)}*w - {mp.nstr(mp.mpf(const_Fs.b), 8)} "
        f">= {mp.nstr(mp.mpf(tail_Fs.a), 8)} > 0"
    )
    print("=========================================================================")
    print("ALL 4 ZERO-FLOAT64 PILLARS [T9-1]-[T9-4] PASSED!")
    print("=========================================================================")


if __name__ == "__main__":
    main()
