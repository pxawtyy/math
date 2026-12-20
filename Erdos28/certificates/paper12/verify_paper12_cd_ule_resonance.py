#!/usr/bin/env python3
"""
verify_paper12_cd_ule_resonance.py
Self-contained zero-float64 verifier (mpmath.iv at 45 dps) for the
Christoffel-Darboux Laguerre Excision (C-ULE) curve C_ULE(gamma) and its
three critical phase transitions in Erdos28/papers/paper12/paper12.tex:

  C_ULE(gamma) = max(1, 2 * exp(2*sqrt(gamma) - 1) * ((1 - sqrt(gamma))/(1 + sqrt(gamma)))^(1 - gamma))

Audits:
  [V1] Benchmark gamma = 1/2: C_ULE(1/2) = 2*(sqrt(2)-1)*exp(sqrt(2)-1) in [1.253559564, 1.253559565].
  [V2] Three critical phase transitions:
       gamma_1 in [0.355713239, 0.355713241] (C_ULE = 1; kills Barrier XXIII-A at gamma = 1/3)
       gamma_2 in [0.721370403, 0.721370405] (C_ULE = 2)
       gamma_3 in [0.832016905, 0.832016907] (C_ULE = e)
  [V3] Exact Gershgorin row-sum upper bound r_max(D_h) <= 2h - 3 for h = 2..30.

Zero float / float64 arithmetic is used in any bound or assertion.
"""

import time
from mpmath import iv, mp

mp.dps = 50
iv.dps = 50


def iv_c_ule_raw(g_iv):
    """Interval enclosure of 2 * exp(2*sqrt(g) - 1) * ((1 - sqrt(g))/(1 + sqrt(g)))^(1 - g)."""
    sg = iv.sqrt(g_iv)
    one = iv.mpf(1)
    ratio = (one - sg) / (one + sg)
    return iv.mpf(2) * iv.exp(iv.mpf(2) * sg - one + (one - g_iv) * iv.log(ratio))


def audit_v1():
    half = iv.mpf(1) / iv.mpf(2)
    c_half = iv_c_ule_raw(half)
    s2 = iv.sqrt(iv.mpf(2))
    closed = iv.mpf(2) * (s2 - iv.mpf(1)) * iv.exp(s2 - iv.mpf(1))
    assert c_half.a > iv.mpf("1.253559564") and c_half.b < iv.mpf("1.253559565")
    assert abs(mp.mpf(c_half.a) - mp.mpf(closed.a)) < mp.mpf("1e-40")
    print(f"[V1 PASS] C_ULE(1/2) = {mp.nstr(mp.mpf(c_half.a), 14)} < 2 < e.")


def audit_v2():
    # Phase I: gamma_1 where C_ULE_raw(g) = 1
    assert iv_c_ule_raw(iv.mpf("0.355713239")).b < iv.mpf(1)
    assert iv_c_ule_raw(iv.mpf("0.355713241")).a > iv.mpf(1)
    # Barrier XXIII-A has gamma = 1/3 < gamma_1
    assert iv_c_ule_raw(iv.mpf(1) / iv.mpf(3)).b < iv.mpf(1)

    # Phase II: gamma_2 where C_ULE_raw(g) = 2
    assert iv_c_ule_raw(iv.mpf("0.721370403")).b < iv.mpf(2)
    assert iv_c_ule_raw(iv.mpf("0.721370405")).a > iv.mpf(2)

    # Phase III: gamma_3 where C_ULE_raw(g) = e
    e_iv = iv.exp(iv.mpf(1))
    assert iv_c_ule_raw(iv.mpf("0.832016905")).b < e_iv.a
    assert iv_c_ule_raw(iv.mpf("0.832016907")).a > e_iv.b

    print("[V2 PASS] Phase transitions certified: gamma_1 in [0.355713239, 0.355713241] (> 1/3), "
          "gamma_2 in [0.721370403, 0.721370405], gamma_3 in [0.832016905, 0.832016907].")


def audit_v3():
    """Verify Gershgorin row-sum bound for Jacobi matrix of L_p^(alpha) for h = 2..30."""
    for h in range(2, 31):
        p = h // 2
        alpha = h % 2
        max_row = iv.mpf(0)
        for k in range(p):
            a_k = iv.mpf(2 * k + alpha + 1)
            b_k = iv.sqrt(iv.mpf(k * (k + alpha))) if k > 0 else iv.mpf(0)
            b_k1 = iv.sqrt(iv.mpf((k + 1) * (k + 1 + alpha))) if k + 1 < p else iv.mpf(0)
            row = a_k + b_k + b_k1
            if row.b > max_row.b:
                max_row = row
        assert max_row.b <= iv.mpf(2 * h - 3), f"Gershgorin bound failed at h={h}: {max_row}"
    print("[V3 PASS] Gershgorin bound r_max(D_h) <= 2h - 3 certified for all h = 2..30.")


def audit_v4():
    """Certify c_elem = 1 / (e * (exp(W(e^{-1})) - 1)) in [1.14568581, 1.14568582] at 50 dps."""
    e_iv = iv.exp(iv.mpf(1))
    inv_e = iv.exp(iv.mpf(-1))
    # Bracket w = W(e^{-1}) via monotonicity of w * exp(w) on [0, 1]
    w_lo = iv.mpf("0.278464542761073795109")
    w_hi = iv.mpf("0.278464542761073795110")
    assert (w_lo * iv.exp(w_lo)).b < inv_e.a
    assert (w_hi * iv.exp(w_hi)).a > inv_e.b
    w_iv = iv.mpf([w_lo.a, w_hi.b])
    c_elem = iv.mpf(1) / (e_iv * (iv.exp(w_iv) - iv.mpf(1)))
    assert c_elem.a > iv.mpf("1.14568581") and c_elem.b < iv.mpf("1.14568582")
    print(f"[V4 PASS] c_elem = {mp.nstr(mp.mpf(c_elem.a), 14)} in [1.14568581, 1.14568582].")


def main():
    t0 = time.time()
    audit_v1()
    audit_v2()
    audit_v3()
    audit_v4()
    print(f"ALL 4 AUDITS [V1]-[V4] PASSED (zero float64, 50 dps iv) in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
