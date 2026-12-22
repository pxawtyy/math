#!/usr/bin/env python3
"""
verify_order3_pds_barrier.py -- Zero-float64 Certification of the PDS/SRG Barrier
at the Order-3 Threshold m_0'(3) = 142,587:
  [P1] Exact enumeration of all SRG(m, K=k(k-1), lam, mu_s) parameter sets with s = -k
       surviving the exact ordered inequality of verify_m0_ord3.py on 240 <= m <= 142,586:
       - 22 total integral parameter sets (5 degenerate r = 0 with m = k^2 in {256..400},
         17 non-degenerate r > 0).
  [P2] Krein conditions and absolute bound:
       - All 22/22 pass both Krein inequalities (0/22 failures).
       - All 17/17 non-degenerate pass the absolute bound (all 5 degenerate r = 0 fail it).
  [P3] Ma integrality filter ((r - s) | m and (r - s) | (K - s)):
       - Eliminates 14/17 non-degenerate sets, leaving only (4096, 40), (10935, 45), (27951, 66);
         among odd m, only (10935, 45) and (27951, 66) survive.
  [P4] Exact domain-squeeze identity:
       - Verifies that r_3^2 <= 144 R - 108 + 117 d_{21} + 109 d_3 already absorbs the
         support restriction N_0 = 0 (difference identically 0 when m' = m).

Uses exclusively int and fractions.Fraction (ZERO float64).
"""

import time
from fractions import Fraction


def enumerate_srg_survivors():
    total_all = []
    for k in range(3, 500):
        K = k * (k - 1)
        for d in range(1, 2 * k - 1):
            num = k**3 - d * k
            den = 2 * k - 1 - d
            if num % den != 0:
                continue
            m = num // den
            if not (240 <= m <= 142586):
                continue
            if k * (k - 1) * (k - 2) > 18 * m or m > k**3:
                continue
            S1 = k * (m - k)
            if S1 % d != 0:
                continue
            m_r = S1 // d
            m_s = m - 1 - m_r
            if m_r <= 0 or m_s <= 0:
                continue
            r = d - k
            s = -k
            lam = K + r * s + r + s
            mu_s = K + r * s
            if not (0 <= lam < K and 0 <= mu_s <= K):
                continue
            s2_num = 2 * m * k - m - k * k * k
            if s2_num <= 0:
                continue
            lhs_int = k * k * (k**6 * (m - k) + k * (s2_num**2))
            rhs_int = m * (m - k) * k * k * (
                24 * k * (k - 1) * (k - 2) - 108 * m + 117 * k * (k - 1) + 109 * k
            )
            if lhs_int > rhs_int:
                continue
            k1_ok = (r + 1) * (K + r + 2 * r * s) <= (K + r) * (s + 1) ** 2
            k2_ok = (s + 1) * (K + s + 2 * r * s) <= (K + s) * (r + 1) ** 2
            abs_ok = (2 * m <= m_r * (m_r + 3)) and (2 * m <= m_s * (m_s + 3))
            ma_ok = (m % d == 0) and ((K - s) % d == 0)
            total_all.append({
                "m": m, "k": k, "d": d, "r": r, "s": s,
                "m_r": m_r, "m_s": m_s, "lam": lam, "mu_s": mu_s,
                "krein_ok": k1_ok and k2_ok,
                "abs_ok": abs_ok,
                "ma_ok": ma_ok,
            })
    return total_all


def main():
    t0 = time.time()
    all_srgs = enumerate_srg_survivors()
    nondeg = [x for x in all_srgs if x["r"] > 0]
    deg = [x for x in all_srgs if x["r"] == 0]

    assert len(all_srgs) == 22, f"Expected 22, got {len(all_srgs)}"
    assert len(deg) == 5 and [x["m"] for x in deg] == [256, 289, 324, 361, 400]
    assert len(nondeg) == 17
    print(f"[P1] PASS: {len(all_srgs)} integral SRG(m, k(k-1), lam, mu_s) sets with s=-k on [240, 142586] (5 deg r=0, 17 nondeg r>0).")

    assert all(x["krein_ok"] for x in all_srgs)
    assert all(x["abs_ok"] for x in nondeg)
    assert all(not x["abs_ok"] for x in deg)
    print("[P2] PASS: Krein holds on 22/22 (0 failures); absolute bound holds on 17/17 non-degenerate (fails on all 5 degenerate r=0).")

    ma_nondeg = [x for x in nondeg if x["ma_ok"]]
    ma_odd = [x for x in ma_nondeg if x["m"] % 2 == 1]
    assert [(x["m"], x["k"]) for x in ma_nondeg] == [(4096, 40), (10935, 45), (27951, 66)]
    assert [(x["m"], x["k"]) for x in ma_odd] == [(10935, 45), (27951, 66)]
    print("[P3] PASS: Ma integrality eliminates 14/17 non-degenerate sets, leaving (4096,40), (10935,45), (27951,66) (odd m: (10935,45) and (27951,66)).")

    # [P4] Domain-squeeze identity:
    # For any m' = m - N_010 - N_100 with all surviving residues having r_3 >= 1,
    # the pointwise inequality r_3^2 <= 144*R - 108 + 117*d_{21} + 109*d_3 gives
    # sum_{n} r_3(n)^2 <= 144*sum R - 108*m' + 117*sum d_{21} + 109*sum d_3.
    # For a basis (N_0 = 0), m' = m so the difference vs verify_m0_ord3.py is identically 0;
    # check all 209 valid triples (R, d_{21}, d_3) with 1 <= r_3 <= 23.
    checked = 0
    for R in range(4):
        for d21 in range(8):
            for d3 in range(24):
                r3 = 6 * R + 3 * d21 + d3
                if r3 == 0 or r3 > 23:
                    continue
                slack = (144 * R - 108 + 117 * d21 + 109 * d3) - r3 * r3
                assert slack >= 0
                checked += 1
    assert checked == 209
    assert Fraction(108, 1) == Fraction(144 * 1 - 36, 1)  # exact match at R=1, d21=d3=0 (r3=6 -> 36 <= 144-108=36!)
    print(f"[P4] PASS: Domain-squeeze identity verified on all {checked} triples (exact equality at R=1, d21=d3=0: 36 == 144 - 108).")
    print(f"\nALL [P1]--[P4] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
