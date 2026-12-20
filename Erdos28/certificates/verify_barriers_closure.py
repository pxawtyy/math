#!/usr/bin/env python3
"""
Zero-float64 certification suite (SymPy QQ/Sturm + exact integers/Fraction +
55 dps mpmath.iv) for Section "Structural Obstruction Closure" of
Erdos28/papers/barriers/barriers.tex:
  [B1] Symbolic SymPy QQ audit: E[W^4]-3 < 0, K=7 isolation, Swamping Conservation, C_PD(mu)
  [B2] Exact integer + 55-dps mpmath.iv audit of deterministic F_401 Hankel counterexamples
  [B3] Exact integer + 55-dps spectral audit of real witnesses A_103 (E_delta=0) and A_133
  [B4] Ruzsa conditional entropies H(X1-X2) - H(X1+X2) in mpmath.iv (55 dps)
"""

import os
os.environ.setdefault("SYMPY_GROUND_TYPES", "python")

import time
from fractions import Fraction
import sympy as sp
import mpmath as mp

mp.mp.dps = 55
mp.iv.dps = 55


def check_B1():
    print("[B1] Symbolic SymPy QQ audit: E[W^4]-3 < 0, K=7 isolation, Swamping Conservation, C_PD(mu)...")
    mu = sp.Symbol('mu')
    v = (mu - 3) * (4 - mu) / mu
    rho2 = 1 / (1 + v)
    s2 = 1 - rho2
    # S_6^* binary standardized with p = (mu - 2)/4:
    # E[tilde 1_S^4] = (1 - 3p + 3p^2) / (p(1-p))
    p = (mu - 2) / 4
    k4_S = (1 - 3 * p + 3 * p ** 2) / (p * (1 - p))
    # W = s * tilde 1_S + rho * U, U ~ N(0,1) indep of S => E[W^4] = s^4 k4_S + 6 s^2 rho^2 + 3 rho^4
    EW4_m3 = sp.factor(s2 ** 2 * k4_S + 6 * s2 * rho2 + 3 * rho2 ** 2 - 3)
    expected = -2 * (mu - 4) ** 2 * (mu - 3) ** 2 * (3 * mu ** 2 - 24 * mu + 44) / ((mu - 6) ** 3 * (mu - 2) ** 3)
    assert sp.simplify(EW4_m3 - expected) == 0

    poly = sp.Poly(3 * mu ** 2 - 24 * mu + 44, mu)
    assert sp.count_roots(poly, 3, 4) == 0
    assert poly.eval(3) == -1 and poly.eval(4) == -4

    # K = 7 isolation: excess = M_even*(M_even - 6)/4
    for K, exc in [(7, 0), (8, 4), (9, 4)]:
        Me = 2 * (K // 2)
        assert Me * (Me - 6) // 4 == exc

    # Swamping floors > 1/2
    assert mp.iv.sqrt(15) / 4 > mp.iv.mpf('0.5')
    assert mp.iv.mpf(3) / 4 > mp.iv.mpf('0.5')
    assert mp.iv.sqrt(3) / 2 > mp.iv.mpf('0.5')

    # C_PD(2*sqrt(3)) and corner series
    v_s = sp.Symbol('v_s')
    rho_v = 1 / sp.sqrt(1 + v_s)
    C_v = 3 - 2 * rho_v - rho_v ** 2
    ser = sp.series(C_v, v_s, 0, 4).removeO()
    assert sp.simplify(ser - (2 * v_s - sp.Rational(7, 4) * v_s ** 2 + sp.Rational(13, 8) * v_s ** 3)) == 0
    v_max = 7 - 4 * mp.iv.sqrt(3)
    rho_max = 1 / mp.iv.sqrt(1 + v_max)
    C_max = 3 - 2 * rho_max - rho_max ** 2
    assert C_max.a > mp.mpf('0.1351356') and C_max.b < mp.mpf('0.1351357')
    print("  [B1] PASS")


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    r = pow(a, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def check_B2():
    print("[B2] Exact integer + mpmath.iv (55 dps) audit of deterministic F_401 Hankel counterexamples...")
    p = 401
    chi = [legendre(x, p) for x in range(p)]
    cos_tab = [mp.iv.cos(2 * mp.iv.pi * k / p) for k in range(p)]

    # Interior D4
    D4_int = [x for x in range(1, p) if legendre(x - 1, p) * legendre(x + 1, p) == 1]
    assert len(D4_int) == 198
    # Corner D4
    excl = set()
    for t in range(1, 11):
        val = pow(t, 5, p)
        excl.add(val)
        excl.add((-val) % p)
    D4_cor = [x for x in range(1, p) if x not in excl]
    assert len(D4_cor) == 380

    for label, D4, exp_EW4, exp_rho2 in [
        ("Interior", D4_int, Fraction(60824081, 29917734), Fraction(46600, 49933)),
        ("Corner", D4_cor, Fraction(4407391, 1768900), Fraction(1580, 1599)),
    ]:
        t4 = len(D4)
        mu = Fraction(3 * (p - 1) + t4, p - 1)
        v = (mu - 3) * (4 - mu) / mu
        rho2 = Fraction(1, 1) / (1 + v)
        assert rho2 == exp_rho2

        # Exact integer hc(x) = sum_{y in D4} chi(x + y)
        hc = [sum(chi[(x + y) % p] for y in D4) for x in range(p)]
        EW4 = Fraction(p * sum(val ** 4 for val in hc), (t4 * (p - t4)) ** 2)
        assert EW4 == exp_EW4 and EW4 < 3

        # Certified E[U^4] and min_{xi != 0} Z_xi in mpmath.iv (55 dps)
        rho_iv = mp.iv.sqrt(mp.iv.mpf(rho2.numerator) / mp.iv.mpf(rho2.denominator))
        s_iv = mp.iv.sqrt(1 - rho_iv ** 2)
        denom_W = mp.iv.sqrt(mp.iv.mpf(t4 * (p - t4)) / p)
        W_iv = [mp.iv.mpf(val) / denom_W for val in hc]
        U_iv = [-s_iv * chi[x] + rho_iv * W_iv[x] for x in range(p)]
        EU4 = sum(u ** 4 for u in U_iv) / p

        v_iv = mp.iv.mpf(v.numerator) / mp.iv.mpf(v.denominator)
        scale_Z = mp.iv.sqrt(v_iv * p) / mp.iv.sqrt(mp.iv.mpf(t4 * (p - t4)))
        min_Z = mp.mpf('1e9')
        for xi in range(1, p):
            # D4 is symmetric => D4_hat(xi) = sum_{y in D4} cos(2*pi*xi*y/p)
            d4_hat = sum(cos_tab[(xi * y) % p] for y in D4)
            z_xi = 1 + scale_Z * d4_hat
            if z_xi.a < min_Z:
                min_Z = z_xi.a
        assert min_Z > 0
        print(f"  {label} F_401: |D4|={t4}, EXACT E[W^4]={EW4}<3, E[U^4]~{mp.nstr(EU4.a,6)}, min Z_xi>={mp.nstr(min_Z,6)}>0")
    print("  [B2] PASS")


def check_B3():
    print("[B3] Exact integer + 55-dps spectral audit of real witnesses A_103 (E_delta=0) and A_133...")
    A103 = [0, 1, 2, 9, 12, 22, 23, 28, 31, 37, 46, 52, 54, 56, 85, 87, 88, 92, 99]
    A133 = [0, 1, 2, 19, 22, 30, 38, 39, 53, 60, 62, 71, 73, 76, 86, 102, 106, 116, 121, 127, 128, 131]

    for m, A, exp_Edelta, exp_S6 in [(103, A103, 0, 15), (133, A133, 12, 24)]:
        k = len(A)
        rA = [0] * m
        dA = [0] * m
        for a in A:
            for b in A:
                rA[(a + b) % m] += 1
                dA[(a - b) % m] += 1
        assert min(rA) >= 1 and max(rA) <= 7
        Edelta = sum((dA[h] - 3) * (dA[h] - 4) for h in range(1, m))
        S6 = {n for n in range(m) if rA[n] == 6}
        assert Edelta == exp_Edelta and len(S6) == exp_S6

        # Adjacency matrix M of G_{S6} and difference matrix D_A
        M_mat = mp.matrix(k, k)
        D_mat = mp.matrix(k, k)
        for i in range(k):
            for j in range(k):
                if i != j and (A[i] + A[j]) % m in S6:
                    M_mat[i, j] = 1
                D_mat[i, j] = dA[(A[i] - A[j]) % m]

        eigs_M, _ = mp.eigh(M_mat)
        eigs_D, _ = mp.eigh(D_mat)
        lam_min_D = min(eigs_D)
        assert lam_min_D > 10
        # Exact Fraction LDL^T certification of D_A - 10*I > 0 (zero rounding error)
        mat_q = [[Fraction(dA[(A[i] - A[j]) % m]) - (Fraction(10) if i == j else Fraction(0)) for j in range(k)] for i in range(k)]
        D_piv = [Fraction(0)] * k
        L_mat = [[Fraction(0)] * k for _ in range(k)]
        for i in range(k):
            L_mat[i][i] = Fraction(1)
            for j in range(i):
                L_mat[i][j] = (mat_q[i][j] - sum(L_mat[i][t] * L_mat[j][t] * D_piv[t] for t in range(j))) / D_piv[j]
            D_piv[i] = mat_q[i][i] - sum(L_mat[i][t] ** 2 * D_piv[t] for t in range(i))
        assert all(piv > 0 for piv in D_piv), f"LDL^T failed for m={m}"
        print(f"  Witness m={m}, k={k}, E_delta={Edelta}, |S6|={len(S6)}, lam_min(M)={mp.nstr(min(eigs_M),6)}, lam_min(D_A)={mp.nstr(lam_min_D,6)}>10 (LDL^T min_piv={float(min(D_piv)):.4f}>0)")
    print("  [B3] PASS")


def check_B4():
    print("[B4] Ruzsa conditional entropies H(X1-X2) - H(X1+X2) in mpmath.iv (55 dps)...")
    # At mu in [3, 4]:
    # S_2 has fraction (6-mu)/4 (mult 2), S_6 has fraction (mu-2)/4 (mult 6)
    # => P(X1+X2 in S_2) = (6-mu)/(2*mu), P(X1+X2 in S_6) = 3*(mu-2)/(2*mu)
    # => H(X1 | X1+X2) = ((6-mu)/(2*mu))*log2(2) + (3*(mu-2)/(2*mu))*log2(6)
    # D_3 has fraction 4-mu (mult 3), D_4 has fraction mu-3 (mult 4)
    # => P(X1-X2 in D_3) = 3*(4-mu)/mu, P(X1-X2 in D_4) = 4*(mu-3)/mu
    # => H(X1 | X1-X2) = (3*(4-mu)/mu)*log2(3) + (4*(mu-3)/mu)*log2(4)
    l2 = mp.iv.log(2)
    log2_3 = mp.iv.log(3) / l2
    log2_6 = mp.iv.log(6) / l2
    assert 3 ** 15 < 2 ** 24  # certifies strict monotonicity on [3, 4]

    for mu_str, lo_b, hi_b in [
        ('3', '0.20751874', '0.20751876'),
        ('3.5', '0.19677767', '0.19677769'),
        ('4', '0.18872187', '0.18872189'),
    ]:
        mu = mp.iv.mpf(mu_str)
        H_sum = ((6 - mu) / (2 * mu)) * 1 + (3 * (mu - 2) / (2 * mu)) * log2_6
        H_dif = (3 * (4 - mu) / mu) * log2_3 + (4 * (mu - 3) / mu) * 2
        diff = H_sum - H_dif
        assert diff.a > mp.mpf(lo_b) and diff.b < mp.mpf(hi_b)
        print(f"  mu={mu_str}: diff in [{mp.nstr(diff.a, 8)}, {mp.nstr(diff.b, 8)}] bits")
    print("  [B4] PASS")


if __name__ == "__main__":
    t0 = time.time()
    check_B1()
    check_B2()
    check_B3()
    check_B4()
    print(f"\nALL [B1]-[B4] PASSED in {time.time() - t0:.2f}s (zero float64).")
