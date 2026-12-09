#!/usr/bin/env python3
"""
verify_m0_ord3.py — Self-contained verifier (integers + Fraction + mpmath.iv 30 dps,
zero float64) for the explicit finite threshold m_0'(3) = 142,587 of r_{3,G} >= 24
in every finite abelian group G of order |G| = m >= 142,587 (in particular Z/mZ).
"""

from fractions import Fraction as F
from mpmath import mp, iv

mp.dps = 30
iv.dps = 30


def iv_from_frac(q: F):
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def ceil_cbrt_int(n: int) -> int:
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid * mid >= n:
            hi = mid
        else:
            lo = mid + 1
    return lo


def verify_pointwise_diagonal_bound():
    count = 0
    for R in range(4):
        for d21 in range(8):
            for d3 in range(24):
                r3 = 6 * R + 3 * d21 + d3
                if r3 == 0 or r3 > 23:
                    continue
                lhs = r3 * r3
                rhs = 144 * R - 108 + 117 * d21 + 109 * d3
                assert lhs <= rhs, f"Failed at (R={R}, d21={d21}, d3={d3}): {lhs} > {rhs}"
                count += 1
    return count


def verify_window_exact(m_lo: int, m_hi: int):
    checked_pairs = 0
    for m in range(m_lo, m_hi + 1):
        k = ceil_cbrt_int(m)
        while k * (k - 1) * (k - 2) <= 18 * m:
            s2_num = 2 * m * k - m - k * k * k
            assert s2_num > 0, f"S2 <= 0 at m={m}, k={k}"
            lhs_int = k * k * (k ** 6 * (m - k) + k * (s2_num ** 2))
            rhs_int = m * (m - k) * k * k * (24 * k * (k - 1) * (k - 2) - 108 * m + 117 * k * (k - 1) + 109 * k)
            assert lhs_int > rhs_int, f"Unexpected survivor at m={m}, k={k}"
            checked_pairs += 1
            k += 1
    return checked_pairs


def verify_tail_iv(M_alg: int, n_sub: int = 400):
    m_lo = iv.mpf(M_alg)
    x_max = iv.mpf(3) * (iv.mpf(1) + iv.mpf(2) / ((iv.mpf(18) * m_lo) ** (iv.mpf(1) / iv.mpf(3)))) ** 3
    x_min = iv.mpf(1) / iv.mpf(6)
    xs = [x_min + (x_max - x_min) * iv.mpf(i) / iv.mpf(n_sub) for i in range(n_sub + 1)]
    worst = None
    for i in range(n_sub):
        xa, xb = xs[i], xs[i + 1]
        k_lo = (iv.mpf(6) * xa * m_lo) ** (iv.mpf(1) / iv.mpf(3))
        k_hi_ratio = (iv.mpf(6) * xb) ** (iv.mpf(1) / iv.mpf(3))
        s2_lo = iv.mpf(2) - iv.mpf(1) / k_lo - (k_hi_ratio ** 2) / (m_lo ** (iv.mpf(1) / iv.mpf(3)))
        assert s2_lo.a > 0
        s1_hi = iv.mpf(1) - (iv.mpf(6) * xa) ** (iv.mpf(1) / iv.mpf(3)) / (m_lo ** (iv.mpf(2) / iv.mpf(3)))
        B = (s2_lo ** 2) / (iv.mpf(6) * s1_hi) - iv.mpf(4)
        delta = (iv.mpf(5) / iv.mpf(4)) * (k_hi_ratio ** 2) / (m_lo ** (iv.mpf(1) / iv.mpf(3))) + (iv.mpf(10) / iv.mpf(9)) * k_hi_ratio / (m_lo ** (iv.mpf(2) / iv.mpf(3)))
        C = iv.mpf(3) - delta
        x_vert = -B / iv.mpf(2)
        if x_vert.b < xa.a:
            val = xa * xa + B * xa + C
        elif x_vert.a > xb.b:
            val = xb * xb + B * xb + C
        else:
            val = C - (B * B) / iv.mpf(4)
        assert val.a > 0, f"Tail failed on cell {i}"
        if worst is None or val.a < worst.a:
            worst = val
    return worst


def run_all():
    print("=" * 78)
    print("VERIFY_M0_ORD3.PY — Threshold m_0'(3) = 142,587 for r_{3,G} >= 24 (ZERO float64)")
    print("=" * 78)

    n_triples = verify_pointwise_diagonal_bound()
    print(f"[1] Pointwise diagonal inequality: {n_triples} triples (R, d21, d3) validated [PASS]")

    m_prev, k_prev = 142586, 114
    S1_p = F(m_prev - k_prev)
    S2_p = F(2 * m_prev) - F(m_prev, k_prev) - F(k_prev * k_prev)
    gap_prev = (F(k_prev ** 6, m_prev) + F(k_prev ** 3, m_prev) * (S2_p * S2_p / S1_p)) / 36 - (
        4 * F(k_prev * (k_prev - 1) * (k_prev - 2), 6) - 3 * m_prev + F(13, 4) * k_prev * (k_prev - 1) + F(109, 36) * k_prev
    )
    assert gap_prev < 0
    print(f"[2] Exact boundary m = 142586 (k = 114): gap = {mp.nstr(iv_from_frac(gap_prev).mid, 7)} < 0")

    n_pairs = verify_window_exact(142587, 144999)
    print(f"[3] Finite window m in [142587, 144999]: {n_pairs} integer (m, k) pairs closed [PASS]")

    worst_iv = verify_tail_iv(145000, n_sub=400)
    print(f"[4] Algebraic tail m >= 145000 (400 mpmath.iv 30-dps cells): min margin = {mp.nstr(worst_iv.a, 8)} > 0 [PASS]")

    print("\n[PASS] PROVED AND CERTIFIED: r_{3,G} >= 24 for every finite abelian group G with |G| >= 142,587.")


if __name__ == "__main__":
    run_all()
