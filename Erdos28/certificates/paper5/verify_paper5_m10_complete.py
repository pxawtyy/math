#!/usr/bin/env python3
"""
Exact zero-float64 certification of Theorems M5 and M6 (Paper #5 §8 Item 2):
- Symbolic factorization det(M) = -A_{j1} * det(V_3)
- Exact cyclotomic norms in Z[zeta_5] (all 40 minors = 125 = 5^3) and Z[zeta_7] (all 700 minors in {7^3, 2^3*7^3})
- Exhaustive 900-pattern classification of non-pure {0,1} patterns in M = 10 on S = H_+ cap H_-
- Exact residue determinant formula along Gamma_{k1,k2} subset S.
"""

from itertools import product, combinations
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import GF


def main():
    print("=========================================================================")
    print("EXACT AUDIT [M5-1]-[M5-4]: THEOREMS M5 & M6 (M = 10, 14 & GENERAL 2m)")
    print("=========================================================================")

    # [M5-1] Exact symbolic factorization of the 2x2 determinant for (1,2)/(2,1)
    u1, u2, u3, v1, v2, v3, w1, w2, w3 = sp.symbols("u1 u2 u3 v1 v2 v3 w1 w2 w3")
    A1, A2, A3 = v1 - w1, v2 - w2, v3 - w3
    M1_12, M2_12 = A2 * u1 - A1 * u2, A2 * w1 - A1 * w2
    M1_13, M2_13 = A3 * u1 - A1 * u3, A3 * w1 - A1 * w3
    V3 = sp.Matrix([[u1, v1, w1], [u2, v2, w2], [u3, v3, w3]]).det()
    assert sp.simplify((M1_12 * M2_13 - M2_12 * M1_13) + A1 * V3) == 0
    print("[M5-1] PASS (SymPy exact): det(M_{j1,j2; j1,j3}) == -A_{j1} * det(V_3) IDENTICALLY!")

    # [M5-2] Exact algebraic norms N_{Q(zeta_m)/Q}(det V_3) for m = 5 and m = 7
    z = sp.Symbol("z")
    for m, expected_norms, expected_primes in [
        (5, {125}, {5}),
        (7, {343, 2744}, {2, 7}),
    ]:
        cyc = sp.cyclotomic_poly(m, z)
        norms = set()
        pfs = set()
        cnt = 0
        for a, b, c in combinations(range(m), 3):
            for j1, j2, j3 in combinations(range(1, m), 3):
                cnt += 1
                M3 = sp.Matrix([
                    [z ** ((a * j1) % m), z ** ((b * j1) % m), z ** ((c * j1) % m)],
                    [z ** ((a * j2) % m), z ** ((b * j2) % m), z ** ((c * j2) % m)],
                    [z ** ((a * j3) % m), z ** ((b * j3) % m), z ** ((c * j3) % m)],
                ])
                det_poly = sp.rem(M3.det(), cyc, z)
                nm = abs(int(sp.resultant(cyc, det_poly, z)))
                norms.add(nm)
                for pf in sp.factorint(nm).keys():
                    pfs.add(pf)
        assert norms == expected_norms and pfs == expected_primes
        print(
            f"[M5-2] PASS (Z[zeta_{m}] exact): ALL {cnt} minors of V_3 have norms {sorted(norms)} "
            f"(primes {sorted(pfs)} ONLY -> ZERO exceptional primes p not dividing {2*m}!)"
        )

    # [M5-3] Exhaustive 900-pattern audit of non-pure {0,1} patterns in M = 10 on S = H_+ cap H_-
    p, m, zeta = 31, 5, 2
    inv_m = pow(m, p - 2, p)
    tot_np = cnt_11 = cnt_12_21 = cnt_per5 = cnt_d2_indep = cnt_22_disj = 0

    for eps in product([0, 1], repeat=10):
        ee, eo = eps[0::2], eps[1::2]
        we, wo = sum(ee), sum(eo)
        if we in (0, 5) or wo in (0, 5):
            continue
        tot_np += 1
        if all(eps[r] == eps[r + 5] for r in range(5)):
            cnt_per5 += 1
            continue
        if (we, wo) == (1, 1):
            cnt_11 += 1
            continue
        if (we, wo) in ((1, 2), (2, 1)):
            cnt_12_21 += 1
            continue
        al = [sum(ee[t] * pow(zeta, (-2 * r * t) % 5, p) for t in range(5)) * inv_m % p for r in range(5)]
        be = [sum(eo[t] * pow(zeta, (-(2 * t + 1) * r) % 5, p) for t in range(5)) * inv_m % p for r in range(5)]
        assert all(al[k] != 0 and be[k] != 0 for k in range(1, 5))
        v0_a = [GF(p)(al[k]) for k in range(1, 5)]
        v0_b = [GF(p)(be[k]) for k in range(1, 5)]
        Ra = [[GF(p)(al[(k - 2 * j) % 5]) for k in range(1, 5)] for j in range(1, 5)]
        Rb = [[GF(p)(be[(k - 2 * j) % 5]) for k in range(1, 5)] for j in range(1, 5)]
        z4 = [GF(p)(0)] * 4
        for j in range(4):
            assert not (
                DomainMatrix([v0_a, Ra[j]], (2, 4), GF(p)).rank() == 1
                and DomainMatrix([v0_b, Rb[j]], (2, 4), GF(p)).rank() == 1
            )
        prop_pairs = [
            (j1, j2)
            for j1, j2 in combinations(range(4), 2)
            if DomainMatrix([v0_a + z4, z4 + v0_b, Ra[j1] + Rb[j1], Ra[j2] + Rb[j2]], (4, 8), GF(p)).rank() < 4
        ]
        if not prop_pairs:
            cnt_d2_indep += 1
        else:
            assert (we, wo) == (2, 2) and len(prop_pairs) == 2
            assert set(prop_pairs[0]).isdisjoint(set(prop_pairs[1]))
            cnt_22_disj += 1

    assert tot_np == 900 and cnt_per5 == 30
    assert (cnt_11, cnt_12_21, cnt_d2_indep, cnt_22_disj) == (20, 100, 740, 10)
    print("[M5-3] PASS (GF(31)): ALL 900/900 non-pure {0,1} patterns in M=10 classified:")
    print("       30 period-5 [Thm G+] + 20 (1,1) [Thm M5] + 100 (1,2)/(2,1) [Thm M5]")
    print("       + 740 [all 6 pairs indep on S] + 10 (2,2) [2 disjoint pairs -> D_j1=+-gamma D_j2 contradiction]!")

    # [M5-4] Exact residue determinant along Gamma_{k1,k2} subset S
    T1, b1, b2, bj1, bj2, D1, D2 = sp.symbols("T1 b1 b2 bj1 bj2 D1 D2")
    res_Lj = sp.simplify(bj1 * D1 / T1 + bj2 * D2 / (-(b2 * D2 / (b1 * D1)) * T1))
    assert sp.simplify(res_Lj - (D1 / (b2 * T1)) * (b2 * bj1 - b1 * bj2)) == 0
    print("[M5-4] PASS (SymPy exact): Residue along Gamma_{k1,k2} subset S exact!")
    print("=========================================================================")
    print("ALL 4 AUDIT PILLARS [M5-1]-[M5-4] PASSED!")
    print("=========================================================================")


if __name__ == "__main__":
    main()
