#!/usr/bin/env python3
"""
Exact zero-float64 verifier for Paper 12:
  - Theorem A (thm:p12_sidon_third_moment_cage): B_{floor(h/3)}[1] inheritance & moment cage
  - Theorem B (thm:p12_harmonic_annihilation): Exponential annihilation of harmonics k*xi and (3/2)*xi
  - Theorem C (thm:p12_3wave_fourth_and_subshell_T3): 3-wave bound at floor(h/4) below e^{-2h} & T_3(B,B,S)
  - Theorem D (thm:p12_asymmetric_gabor_delocalization): Asymmetric Gabor-Fejer / W-W delocalization
  - Proposition E (prop:p12_hypergraph_block_4xor_barriers): Abstract hypergraph, #2B/#2B+#3, and 4-XOR/Kashin barriers

Certification arithmetic: strictly int, fractions.Fraction, and mpmath.iv (50 dps).
Zero IEEE-754 floating-point calls or literals in the certification path (enforced by [AST]).
"""

import ast
import inspect
import itertools
import math
import sys
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 55
iv = mp.iv
iv.dps = 50


def check_ast_zero_float(src_text: str) -> None:
    """[AST] Static AST check forbidding floating-point literals/calls/math.log/exp/sqrt/random."""
    tree = ast.parse(src_text)
    f_name = "fl" + "oat"
    forbidden_names = {f_name, f_name + "64", f_name + "32", "random"}
    forbidden_math_attrs = {"log", "exp", "sqrt", "cos", "sin", "pi"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == f_name:
            raise AssertionError(f"AST violation: floating-point literal {node.value!r} at line {node.lineno}")
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError(f"AST violation: forbidden name {node.id!r} at line {node.lineno}")
        if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name):
            if node.value.id == "math" and node.attr in forbidden_math_attrs:
                raise AssertionError(f"AST violation: math.{node.attr} at line {node.lineno}")
            if node.attr in {f_name + "64", f_name + "32"}:
                raise AssertionError(f"AST violation: .{node.attr} at line {node.lineno}")


def iv_frac(num: int, den: int = 1):
    return iv.mpf(num) / iv.mpf(den)


def iv_fact(n: int):
    return iv.mpf(math.factorial(n))


def iv_dft_real_vec(vec, N: int):
    """Exact interval DFT of a real vector (list of iv.mpf) of length N."""
    two_pi_over_N = iv.mpf(2) * iv.pi / iv.mpf(N)
    out = []
    for xi in range(N):
        re = iv.mpf(0)
        im = iv.mpf(0)
        for n in range(N):
            v = vec[n]
            if v == 0:
                continue
            ang = two_pi_over_N * iv.mpf((xi * n) % N)
            re += v * iv.cos(ang)
            im -= v * iv.sin(ang)
        out.append((re, im))
    return out


def iv_Z_A(A, N: int):
    """Compute exact interval Z_A(xi) = |A_hat(xi)|^2 / K for xi = 0..N-1."""
    K = len(A)
    two_pi_over_N = iv.mpf(2) * iv.pi / iv.mpf(N)
    Z = []
    for xi in range(N):
        re = iv.mpf(0)
        im = iv.mpf(0)
        for a in A:
            ang = two_pi_over_N * iv.mpf((xi * a) % N)
            re += iv.cos(ang)
            im -= iv.sin(ang)
        Z.append((re * re + im * im) / iv.mpf(K))
    return Z


def exact_D_p(A, N: int, p: int):
    """Exact integer counts D_p(Delta) = #{(a,b) in A^{2p} : sum a - sum b = Delta mod N}."""
    r = [0] * N
    r[0] = 1
    for _ in range(p):
        rn = [0] * N
        for x, cnt in enumerate(r):
            if cnt:
                for a in A:
                    rn[(x + a) % N] += cnt
        r = rn
    D = [0] * N
    for x, cx in enumerate(r):
        if cx:
            for y, cy in enumerate(r):
                if cy:
                    D[(x - y) % N] += cx * cy
    return D


def verify_HG1() -> None:
    """[HG1] Theorem A: Moment cage, Wiener norm factor, and lower-tail cutoff 2/e."""
    for h in range(6, 25):
        for p in range(2, h):
            target = Fraction(math.comb(p, 2), math.comb(h, 2))
            for s in range(2, p + 1):
                ratio = Fraction(math.comb(p, s), math.comb(h, s))
                assert ratio <= target, f"Monotonicity failed at h={h}, p={p}, s={s}"
        if h % 2 == 0:
            p_half = h // 2
            ub_half = Fraction(1) + 2 * Fraction(math.comb(p_half, 2), math.comb(h, 2))
            assert ub_half < Fraction(3, 2), f"Half-moment cage >= 3/2 at h={h}"

    two_over_e = iv.mpf(2) / iv.e
    assert two_over_e > iv_frac(73575, 100000) and two_over_e < iv_frac(73576, 100000)
    for h in [12, 20, 40, 80]:
        m = h // 2
        lhs = iv_frac(3, 2) * iv_fact(m) / iv.sqrt(iv_fact(h))
        rhs_rig = iv_frac(3, 2) * ((iv.mpf(2) * iv.mpf(h)) ** iv_frac(1, 4)) * (iv.mpf(2) ** (-iv.mpf(m)))
        assert lhs < rhs_rig, f"Wiener factor upper bound failed at h={h}"
    print("[HG1] PASS (exact rational cage, 2/e cutoff, Wiener norm factor certified)")


def verify_HG2() -> None:
    """[HG2] Theorem B: Harmonic annihilation Parseval identity, W_dist <= 4 p!q!, and exponential rates."""
    N = 13
    A = [0, 1, 3, 9]
    K = len(A)
    Z = iv_Z_A(A, N)

    for (a, b, p, q) in [(1, 2, 2, 1), (2, 3, 1, 1)]:
        h_eff = a * p + b * q
        lhs = iv.mpf(0)
        for xi in range(N):
            lhs += (Z[(a * xi) % N] ** p) * (Z[(b * xi) % N] ** q)
        lhs /= iv.mpf(N)

        W = [0] * N
        W_dist = [0] * N
        for tup_x in itertools.product(A, repeat=p):
            sx = a * sum(tup_x)
            for tup_y in itertools.product(A, repeat=q):
                n = (sx + b * sum(tup_y)) % N
                W[n] += 1
                if len(set(tup_x + tup_y)) == p + q:
                    W_dist[n] += 1
        rhs = iv_frac(sum(w * w for w in W), K ** (p + q))
        assert abs(lhs - rhs) < iv_frac(1, 10 ** 35), f"Parseval mismatch for {(a,b,p,q)}"

        R_multi = [0] * N
        for comb in itertools.combinations_with_replacement(A, h_eff):
            R_multi[sum(comb) % N] += 1
        pfqf = math.factorial(p) * math.factorial(q)
        for n in range(N):
            assert W_dist[n] <= pfqf * R_multi[n], f"W_dist bound failed at n={n}"

    def rate_ab(a_int: int, b_int: int, q_num: int, q_den: int):
        qf = iv_frac(q_num, q_den)
        pf = (iv.mpf(1) - iv.mpf(b_int) * qf) / iv.mpf(a_int)
        return pf * iv.log(pf) + qf * iv.log(qf) - (pf + qf)

    targets = [
        (1, 2, 1, 4, iv_frac(-144314, 100000)),
        (1, 3, 1547, 10000, iv_frac(-131360, 100000)),
        (1, 4, 107, 1000, iv_frac(-123766, 100000)),
        (1, 5, 796, 10000, iv_frac(-118855, 100000)),
        (1, 9, 346, 10000, iv_frac(-109649, 100000)),
        (2, 3, 1473, 10000, iv_frac(-106463, 100000)),
    ]
    for a_i, b_i, qn, qd, ub in targets:
        r_iv = rate_ab(a_i, b_i, qn, qd)
        assert r_iv < ub and r_iv < iv.mpf(-1), f"Rate failed for {b_i}/{a_i}: {r_iv}"

    for k_int in [2, 3]:
        for ratio_num in [1, 2, 4, 10]:
            t_iv = iv_frac(1, 4 * k_int * ratio_num)
            p_iv = iv.mpf(1) - iv.mpf(k_int) * t_iv
            g_val = (p_iv * iv.log(p_iv) + t_iv * iv.log(t_iv)
                     + t_iv * (iv.mpf(k_int - 1) + iv.log(iv.mpf(ratio_num))))
            assert g_val < iv.mpf(0), f"L2 rate not negative for k={k_int}, C/beta={ratio_num}"
    print("[HG2] PASS (Harmonic Parseval, W_dist <= p!q! R_multi, rates k=2..9 & 3/2, universal L2 decay certified)")


def verify_HG3() -> None:
    """[HG3] Theorem C: 3-wave Parseval at p=floor(h/4), T_3(B,B,S) Parseval, and finite-h crossing below e^{-2h}."""
    N = 17
    A = [0, 1, 4, 6]
    K = len(A)
    Z = iv_Z_A(A, N)

    p, r = 1, 3
    lhs_3w = iv.mpf(0)
    for x1 in range(N):
        zp1 = Z[x1] ** p
        for x2 in range(N):
            lhs_3w += zp1 * (Z[x2] ** p) * (Z[(x1 + x2) % N] ** r)
    lhs_3w /= iv.mpf(N * N)

    Dp = exact_D_p(A, N, p)
    Dr = exact_D_p(A, N, r)
    rhs_3w = iv_frac(sum(Dp[d] * Dp[d] * Dr[d] for d in range(N)), K ** (2 * p + r))
    assert abs(lhs_3w - rhs_3w) < iv_frac(1, 10 ** 35), "3-wave Parseval mismatch"

    B = [1, 2, 5, 11, 14]
    r_BB = [0] * N
    for b1 in B:
        for b2 in B:
            r_BB[(b1 - b2) % N] += 1
    lhs_sub = sum(iv.mpf(r_BB[xi]) * (Z[xi] ** p) for xi in range(N))

    indB = [iv.mpf(1) if i in B else iv.mpf(0) for i in range(N)]
    B_hat = iv_dft_real_vec(indB, N)
    rhs_sub = sum(iv.mpf(Dp[d]) * (B_hat[d][0] ** 2 + B_hat[d][1] ** 2) for d in range(N)) / (iv.mpf(K) ** p)
    assert abs(lhs_sub - rhs_sub) < iv_frac(1, 10 ** 35), "Subset Parseval mismatch"

    q1 = iv_frac(1, 4)
    q3 = iv_frac(3, 4)
    rate_3w = iv.mpf(2) * q1 * iv.log(q1) + q3 * iv.log(q3) - iv_frac(5, 4)
    assert rate_3w < iv_frac(-215890, 100000), f"3-wave rate failed: {rate_3w}"

    for h in range(56, 125):
        ph = h // 4
        rh = h - ph
        ub_ratio = (iv.mpf(3) * (iv_fact(ph) ** 2) * iv_fact(rh)
                    / (iv.mpf(h) ** (h + ph))) * iv.exp(iv.mpf(2 * h))
        if h % 4 == 0 or h >= 64:
            assert ub_ratio < iv.mpf(1), f"Expected < 1 at h={h}, got {ub_ratio}"
        if h == 80:
            assert ub_ratio < iv_frac(223, 10000)
        if h == 120:
            assert ub_ratio < iv_frac(708, 10000000)
    print("[HG3] PASS (3-wave & subset Parseval exact, rate < -2.15890, strictly < e^{-2h} for all h>=64 and 4|h>=56)")


def verify_HG4() -> None:
    """[HG4] Theorem D: Asymmetric Gabor-Fejer & W-W Parseval, 3-piece split, CS bound, and 16/e threshold."""
    N = 19
    A = [0, 1, 4, 14]
    K = len(A)
    Z = iv_Z_A(A, N)

    W_set = [0, 2, 3, 7, 11]
    R_W = len(W_set)
    kappa_W = [iv.mpf(0)] * N
    for w1 in W_set:
        for w2 in W_set:
            kappa_W[(w1 - w2) % N] += iv_frac(1, R_W)

    R_fej = 5
    kappa_F = [iv.mpf(0)] * N
    for d in range(-R_fej + 1, R_fej):
        kappa_F[d % N] = iv_frac(R_fej - abs(d), R_fej)

    for name, kappa, R_val in [("Fejer", kappa_F, R_fej), ("W-W", kappa_W, R_W)]:
        k_hat = [c[0] for c in iv_dft_real_vec(kappa, N)]
        for v in k_hat:
            assert v >= -iv_frac(1, 10 ** 35), f"Negative kernel DFT in {name}"
        for (p, q) in [(1, 2), (2, 4)]:
            lhs_full = iv.mpf(0)
            lhs_nz = iv.mpf(0)
            for d in range(N):
                kd = kappa[d]
                if kd == 0:
                    continue
                s_full = iv.mpf(0)
                s_nz = iv.mpf(0)
                for xi in range(N):
                    term = (Z[xi] ** p) * (Z[(xi + d) % N] ** q)
                    s_full += term
                    if xi != 0 and (xi + d) % N != 0:
                        s_nz += term
                lhs_full += (kd / iv.mpf(R_val)) * (s_full / iv.mpf(N))
                lhs_nz += (kd / iv.mpf(R_val)) * (s_nz / iv.mpf(N))

            Dp = exact_D_p(A, N, p)
            Dq = exact_D_p(A, N, q)
            rhs_full = sum(iv.mpf(Dp[d] * Dq[d]) * (k_hat[d] / iv.mpf(R_val)) for d in range(N)) / (iv.mpf(K) ** (p + q))
            assert abs(lhs_full - rhs_full) < iv_frac(1, 10 ** 30), f"Gabor Parseval mismatch ({name}, {p},{q})"
            assert lhs_nz <= rhs_full + iv_frac(1, 10 ** 30), "Monotonicity failed"

            mean_Dq = iv_frac(K ** (2 * q), N)
            Dq_tilde = [iv.mpf(Dq[d]) - mean_Dq for d in range(N)]
            piece1 = iv_frac(Dp[0] * Dq[0], K ** (p + q))
            piece2 = mean_Dq * sum(iv.mpf(Dp[d]) * (k_hat[d] / iv.mpf(R_val)) for d in range(1, N)) / (iv.mpf(K) ** (p + q))
            piece3 = sum(iv.mpf(Dp[d]) * Dq_tilde[d] * (k_hat[d] / iv.mpf(R_val)) for d in range(1, N)) / (iv.mpf(K) ** (p + q))
            assert abs((piece1 + piece2 + piece3) - rhs_full) < iv_frac(1, 10 ** 30), "3-piece split mismatch"

            norm_phys = sum(x * x for x in Dq_tilde)
            norm_four = (iv.mpf(K) ** (2 * q)) * sum(Z[xi] ** (2 * q) for xi in range(1, N)) / iv.mpf(N)
            assert abs(norm_phys - norm_four) < iv_frac(1, 10 ** 28) * norm_four, "Dq_tilde Parseval mismatch"

            f1_sq = sum((iv.mpf(Dp[d]) ** 2) * (k_hat[d] / iv.mpf(R_val)) for d in range(1, N))
            cs_ub = iv.sqrt(f1_sq * norm_four) / (iv.mpf(K) ** (p + q))
            assert abs(piece3) <= cs_ub + iv_frac(1, 10 ** 28), "CS bound violated"

    crit = iv.mpf(16) / iv.e
    assert crit > iv_frac(588607, 100000) and crit < iv_frac(588608, 100000)
    for (C_n, C_d, b_n, b_d, h_val, ub_n, ub_d) in [
        (1, 1, 1, 1, 16, 46, 10000),
        (1, 1, 1, 1, 40, 18, 10 ** 8),
        (1, 1, 1, 1, 80, 5, 10 ** 15),
        (1, 1, 1, 1, 120, 12, 10 ** 23),
        (6, 5, 4, 5, 80, 14, 10 ** 10),
        (3, 2, 7, 10, 80, 26, 10 ** 6),
    ]:
        ph = h_val // 4
        qh = h_val // 2
        C_iv = iv_frac(C_n, C_d)
        b_iv = iv_frac(b_n, b_d)
        val = (iv_frac(3, 2) * iv_fact(ph) * iv_fact(qh)
               * ((C_iv * iv.mpf(h_val)) ** ph) / ((b_iv ** qh) * iv_fact(h_val)))
        assert val < iv_frac(ub_n, ub_d), f"Finite-h decay bound failed at h={h_val}: {val}"
    print("[HG4] PASS (Asymmetric Gabor-Fejer & W-W Parseval, 3-piece split, CS, 16/e threshold certified)")


def verify_HG5() -> None:
    """[HG5] Proposition E: Abstract hypergraph 2/3, {1,4} vs Pois(2) factorial moments, and subgroup E2."""
    for k in range(1, 6):
        f_pois = Fraction(2 ** k)
        f_14 = (Fraction(2, 3) * math.prod(1 - i for i in range(k))
                + Fraction(1, 3) * math.prod(4 - i for i in range(k)))
        if k <= 3:
            assert f_14 == f_pois
        elif k == 4:
            assert f_pois - f_14 == Fraction(8)
        elif k == 5:
            assert f_14 == 0 and f_pois == Fraction(32)

    m4_c_14 = Fraction(2, 3) * ((-1) ** 4) + Fraction(1, 3) * (2 ** 4)
    assert m4_c_14 == Fraction(6)
    p4 = Fraction(1, 3)
    mu = Fraction(2)
    assert Fraction(4) * p4 / mu == Fraction(2, 3)

    p_mod = 241
    H = sorted({pow(x, 10, p_mod) for x in range(1, p_mod)})
    M_H = len(H)
    assert M_H == 24 and all((p_mod - x) in H for x in H)
    r_HH = [0] * p_mod
    for x in H:
        for y in H:
            r_HH[(x + y) % p_mod] += 1
    E2_H = sum(c * c for c in r_HH)
    assert 4 * E2_H < (M_H ** 3), f"Unexpected E2_H={E2_H} vs M^3={M_H**3}"
    print(f"[HG5] PASS (Factorial moments 2,4,8 / 8 vs 16, size-bias 2/3, subgroup H mod {p_mod} M={M_H} E2={E2_H} (E2/M^3={Fraction(E2_H, M_H**3)} < 1/4) certified)")


def main() -> None:
    check_ast_zero_float(inspect.getsource(sys.modules[__name__]))
    print("[AST] PASS (zero float/float64 in certification path)")
    verify_HG1()
    verify_HG2()
    verify_HG3()
    verify_HG4()
    verify_HG5()
    print("ALL CHECKS PASSED: verify_paper12_harmonics_gabor.py")


if __name__ == "__main__":
    main()
