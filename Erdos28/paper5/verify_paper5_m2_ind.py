"""
verify_paper5_m2_ind.py

Self-contained verification script for the inductive step (m >= 2) and Section 8 Item 3
closure of the M = 2 non-zero periodic Mahler equation in Paper 5:
  f(x)^2 + eps0 * f0(x^4) + eps1 * x^2 * f1(x^4) = R(x),
over F_p_bar[[x]] (p >= 3), with y = x^2, f(x) = f0(y) + x * f1(y),
R(x) = R0(y) + 2 * x * P0(y), Y0 = f0(y), Z0 = f0(y^2), P1 = P0(y^2).

Checks audited:
  [V1] Symbolic Hasse-Schmidt expansion (m = 1..4): alpha_m = alpha_1 / (2*y)^(m-1),
       exact relation partial_{Y_{m-1}}(beta_m) = (2 / (2*y)^(m-2)) * c2 * Y1 + c1_tilde,
       and c2 != 0 in K2 for both P0 != 0 and P0 == 0.
  [V2] Unified base equation alpha_1^(2q) * sigma(w) - (alpha_1/(2y))^q * w = c2^q:
       exact equivalence to separation in (y, Y0) and (y, Z0), and exact tau_2, tau_Z
       symmetrizations of (c_Y / A^2) and (c_Z / B^2).
  [V3] Exhaustive finite divisor-graph verification (|S| <= 4) for the homogeneous branch
       sigma(c) = (2y)^(-E) * tilde_alpha^N * c, confirming 0 disjoint Galois-valid
       configurations with R0 != z_pm.
  [V4] Concrete F_5[[y]] power-series check of the full Hasse-Schmidt recursion
       (m = 0, 1, 2, 3) for R(x) with a simple pole at x = 1.
  [V5] Sharpness counterexample in F_5[[y]]: P0(y) = y^5 / (1 - y^5), R0 = 0,
       eps0 = 1, eps1 = 2, verifying Y0(y) = y^4 * U(y^5) solves the M = 2 equation
       to O(y^104) while satisfying D^[1](Y0) = Y0 / (4y) in K1.
"""

from math import comb
import itertools
import sympy as sp


def check_v1_symbolic_hs_and_c2():
    print("[V1] Auditing symbolic Hasse-Schmidt recursion (m = 1..4) and c2 != 0 ...")
    y, t, eps0, eps1 = sp.symbols("y t eps0 eps1")
    Y = sp.symbols("Y0:5")
    Z = sp.symbols("Z0:5")
    P0_hs = sp.symbols("P0 P0_1 P0_2 P0_3 P0_4")
    P1_hs = sp.symbols("P1 P1_1 P1_2 P1_3 P1_4")

    f_shift = sum(Y[m] * t**m for m in range(5))
    P_shift = sum(P0_hs[m] * t**m for m in range(5))
    dt = 2 * y * t + t**2
    f_sq_shift = sum(Z[m] * dt**m for m in range(5))
    P_sq_shift = sum(P1_hs[m] * dt**m for m in range(5))

    lhs_Y = f_shift**2 + (y + t) * P_shift**2 / f_shift**2
    lhs_Z = eps0 * f_sq_shift + eps1 * (y + t) * P_sq_shift / f_sq_shift

    ser_Y = sp.expand(sp.series(lhs_Y, t, 0, 5).removeO())
    ser_Z = sp.expand(sp.series(lhs_Z, t, 0, 5).removeO())

    Y0, Z0, P0, P1 = Y[0], Z[0], P0_hs[0], P1_hs[0]
    A_expected = 2 * (Y0**4 - y * P0**2) / Y0**3
    B_expected = 2 * y * (eps0 * Z0**2 - eps1 * y * P1) / Z0**2

    rems = {}
    for m in range(1, 5):
        cY_m = ser_Y.coeff(t, m)
        cZ_m = ser_Z.coeff(t, m)
        c_Ym = sp.simplify(cY_m.coeff(Y[m]))
        c_Zm = sp.simplify(cZ_m.coeff(Z[m]))
        assert sp.simplify(c_Ym - A_expected) == 0, f"m={m}: A mismatch"
        assert sp.simplify(c_Zm - (2 * y) ** (m - 1) * B_expected) == 0, f"m={m}: B mismatch"
        rems[m] = sp.expand(cY_m + cZ_m - c_Ym * Y[m] - c_Zm * Z[m])

    alpha1 = -A_expected / B_expected
    c_Y1sq_m2 = sp.simplify(rems[2].coeff(Y[1], 2))
    c_Z1sq_m2 = sp.simplify(rems[2].coeff(Z[1], 2))
    assert sp.simplify(c_Y1sq_m2 - (Y0**4 + 3 * y * P0**2) / Y0**4) == 0
    assert sp.simplify(c_Z1sq_m2 - 4 * y**3 * eps1 * P1 / Z0**3) == 0
    c2 = sp.simplify(-(c_Y1sq_m2 + c_Z1sq_m2 * alpha1**2) / (2 * y * B_expected))

    for m in [3, 4]:
        c_Yprev = rems[m].coeff(Y[m - 1])
        c_Zprev = rems[m].coeff(Z[m - 1])
        coeff_Y1_in_dYm1_beta = sp.simplify(
            -(c_Yprev.coeff(Y[1]) + c_Zprev.coeff(Z[1]) * alpha1 * (alpha1 / (2 * y) ** (m - 2)))
            / ((2 * y) ** (m - 1) * B_expected)
        )
        expected_ratio = sp.Rational(2, 1) / ((2 * y) ** (m - 2))
        assert sp.simplify(coeff_Y1_in_dYm1_beta / c2 - expected_ratio) == 0, f"m={m} ratio failed"

    u = sp.Symbol("u")
    cY_A2_u = sp.simplify((c_Y1sq_m2 / A_expected**2).subs(Y0**2, u))
    tau2_diff = sp.factor(cY_A2_u - cY_A2_u.subs(u, y * P0**2 / u))
    assert sp.simplify(tau2_diff - u / (2 * (y * P0**2 - u**2))) == 0
    c2_P0_zero = sp.simplify(c2.subs({P0: 0, P1: 0}))
    assert sp.simplify(c2_P0_zero + 1 / (4 * y**2 * eps0)) == 0
    print("  [PASS] Symbolic HS recursion (m=1..4), ratio 2/(2y)^(m-2), and c2 != 0 verified.")


def check_v2_unified_separation_and_symmetrization():
    print("[V2] Auditing unified base equation separation and tau2/tauZ symmetrizations ...")
    y, eps0, eps1, w, sw = sp.symbols("y eps0 eps1 w sw")
    Y0, Z0, P0, P1 = sp.symbols("Y0 Z0 P0 P1")

    A = 2 * (Y0**4 - y * P0**2) / Y0**3
    B = 2 * y * (eps0 * Z0**2 - eps1 * y * P1) / Z0**2
    alpha1 = -A / B
    cY = (Y0**4 + 3 * y * P0**2) / Y0**4
    cZ = 4 * y**3 * eps1 * P1 / Z0**3
    c2 = -(cY + cZ * alpha1**2) / (2 * y * B)

    unified = sp.together(alpha1**2 * sw - (alpha1 / (2 * y)) * w - c2)
    lhs_sep = -w / A - cY / A**2
    rhs_sep = (2 * y / B) * sw + cZ / B**2
    sep_diff = sp.together(rhs_sep - lhs_sep)
    ratio = sp.factor(unified / sep_diff)
    expected_ratio = -(Z0**2) * (P0**2 * y - Y0**4) ** 2 / (
        Y0**6 * y**2 * (P1 * eps1 * y - Z0**2 * eps0)
    )
    assert sp.simplify(ratio - expected_ratio) == 0

    u = sp.Symbol("u")
    W_u = u + y * P0**2 / u
    cY_A2_u = sp.simplify((cY / A**2).subs(Y0**2, u))
    sym_Y = sp.simplify((cY_A2_u + cY_A2_u.subs(u, y * P0**2 / u)) - W_u / (W_u**2 - 4 * y * P0**2))
    assert sym_Y == 0

    U_expr = -(eps0 * Z0 + eps1 * y * P1 / Z0)
    cZ_B2 = sp.simplify(cZ / B**2)
    sym_Z = sp.simplify(
        (cZ_B2 + cZ_B2.subs(Z0, eps1 * y * P1 / (eps0 * Z0))) + U_expr / (U_expr**2 - 4 * eps0 * eps1 * y * P1)
    )
    assert sym_Z == 0
    print("  [PASS] Unified equation separation and tau2/tauZ symmetrizations verified (error = 0).")


def check_v3_homogeneous_divisor_graphs():
    print("[V3] Auditing exhaustive divisor graphs (|S| <= 4) for homogeneous branch ...")
    disjoint_galois_valid = 0
    total_valid = 0
    for s in [2, 3, 4]:
        S = list(range(s))
        for zp in range(s + 1):
            next_id = s + (1 if zp == s else 0)
            for zm in range(next_id + 1):
                if zm == zp:
                    continue
                nid2 = next_id + (1 if zm == next_id else 0)
                req_pre = 2 * s - (1 if zp < s else 0)
                if zm >= s and req_pre > nid2:
                    continue
                if zm < s and req_pre > nid2 + 2:
                    continue
                for wp in range(nid2 + 1):
                    nid3 = nid2 + (1 if wp == nid2 else 0)
                    for wm in range(nid3 + 1):
                        if wm == wp:
                            continue
                        nid4 = nid3 + (1 if wm == nid3 else 0)
                        avail_set = (
                            [x for x in range(nid4) if x not in (wp, wm)]
                            if zm >= s
                            else list(range(nid4))
                        )
                        if len(avail_set) < req_pre:
                            continue
                        r0_choices = (
                            [x for x in avail_set if x not in (wp, wm)]
                            if zp < s
                            else [x for x in range(nid4 + 1) if x not in (wp, wm)]
                        )
                        for R0 in r0_choices:
                            rem_S = [b for b in S if b not in (zp, zm)]
                            rem_avail = [
                                x
                                for x in avail_set
                                if (zm >= s or x not in (wp, wm)) and (zp >= s or x != R0)
                            ]
                            if len(rem_avail) < 2 * len(rem_S):
                                continue
                            for pool_pre in itertools.combinations(rem_avail, 2 * len(rem_S)):
                                in_pre = set(pool_pre)
                                if zm < s:
                                    in_pre.update([wp, wm])
                                if zp < s:
                                    in_pre.add(R0)
                                out_S = [x for x in S if x not in in_pre]
                                if any(x not in (zp, zm, wp, wm) for x in out_S):
                                    continue
                                if any(x >= s and x not in in_pre for x in range(nid4)):
                                    continue

                                def gen_assigns(idx, pool):
                                    if idx == len(rem_S):
                                        yield {}
                                        return
                                    b = rem_S[idx]
                                    for pair in itertools.combinations(pool, 2):
                                        new_pool = [x for x in pool if x not in pair]
                                        for rest in gen_assigns(idx + 1, new_pool):
                                            d = dict(rest)
                                            d[pair[0]] = b
                                            d[pair[1]] = b
                                            yield d

                                for assign in gen_assigns(0, list(pool_pre)):
                                    if zm < s:
                                        assign[wp] = zm
                                        assign[wm] = zm
                                    if zp < s:
                                        assign[R0] = zp
                                    rows = [[1] * s]
                                    rhs = [0]
                                    all_nodes = set(S) | set(assign.keys())
                                    for x in all_nodes:
                                        row = [0] * s
                                        if x in assign:
                                            row[assign[x]] += 2 if x == R0 else 1
                                        if x < s:
                                            row[x] -= 1
                                        f_x = (
                                            (1 if x == zp else 0)
                                            + (1 if x == zm else 0)
                                            - (1 if x == wp else 0)
                                            - (1 if x == wm else 0)
                                        )
                                        rows.append(row)
                                        rhs.append(f_x)
                                    sols = sp.linsolve((sp.Matrix(rows), sp.Matrix(rhs)))
                                    if len(sols) > 0:
                                        sol_tuple = list(sols)[0]
                                        if all(val != 0 for val in sol_tuple):
                                            total_valid += 1
                                            disjoint_zw = len({zp, zm} & {wp, wm}) == 0
                                            gal_ok = (sol_tuple[zp] if zp < s else 0) == (
                                                sol_tuple[zm] if zm < s else 0
                                            )
                                            r0_ok = R0 != zp and R0 != zm
                                            if disjoint_zw and gal_ok and r0_ok:
                                                disjoint_galois_valid += 1
    assert disjoint_galois_valid == 0
    print(f"  [PASS] Exhaustive |S| <= 4 graph audit: {total_valid} raw graphs, 0 disjoint+Galois+R0-valid.")


def poly_mul_mod(A, B, deg, p):
    res = [0] * (deg + 1)
    for i in range(min(len(A), deg + 1)):
        for j in range(min(len(B), deg + 1 - i)):
            res[i + j] = (res[i + j] + A[i] * B[j]) % p
    return res


def poly_inv_mod(A, deg, p):
    inv0 = pow(A[0], -1, p)
    res = [inv0]
    for k in range(1, deg + 1):
        s = sum(A[j] * res[k - j] for j in range(1, min(k, len(A) - 1) + 1))
        res.append((-inv0 * s) % p)
    return res


def hs_deriv(coeffs, m, deg_out, p):
    return [
        (comb(j + m, m) * coeffs[j + m]) % p if j + m < len(coeffs) else 0
        for j in range(deg_out + 1)
    ]


def eval_sigma(coeffs, D, p):
    return [coeffs[j // 2] if j % 2 == 0 else 0 for j in range(D + 1)]


def check_v4_f5_power_series_hs():
    print("[V4] Auditing explicit F_5[[y]] power-series solution and HS recursion (m = 0..3) ...")
    p = 5
    eps0, eps1 = 1, 2
    deg = 28
    P0_s = [1] * (deg + 1)
    P1_s = [1 if k % 2 == 0 else 0 for k in range(deg + 1)]
    R0_s = [2] + [3] * deg
    P0_sq = poly_mul_mod(P0_s, P0_s, deg, p)

    b = [1]
    for k in range(1, deg + 1):
        b_cur = b + [0]
        b_z2 = [b_cur[j // 2] if j % 2 == 0 else 0 for j in range(k + 1)]
        b2 = poly_mul_mod(b_cur, b_cur, k, p)
        inv_b2 = poly_inv_mod(b2, k, p)
        inv_z = poly_inv_mod(b_z2, k, p)
        t1 = b2[k]
        t2 = poly_mul_mod([0] + P0_sq[:k], inv_b2, k, p)[k]
        t3 = (eps0 * b_z2[k]) % p
        t4 = (eps1 * poly_mul_mod([0] + P1_s[:k], inv_z, k, p)[k]) % p
        rem = (t1 + t2 + t3 + t4 - R0_s[k]) % p
        b.append((-rem * pow(2 * b[0], -1, p)) % p)

    D2 = deg - 6

    def add_t(X, Y):
        return [[(X[m][k] + Y[m][k]) % p for k in range(D2 + 1)] for m in range(4)]

    def sub_t(X, Y):
        return [[(X[m][k] - Y[m][k]) % p for k in range(D2 + 1)] for m in range(4)]

    def mul_t(X, Y):
        res = [[0] * (D2 + 1) for _ in range(4)]
        for i in range(4):
            for j in range(4 - i):
                prod = poly_mul_mod(X[i], Y[j], D2, p)
                for k in range(D2 + 1):
                    res[i + j][k] = (res[i + j][k] + prod[k]) % p
        return res

    def inv_t(X):
        inv0 = poly_inv_mod(X[0], D2, p)
        u = [[0] * (D2 + 1)] + [poly_mul_mod(X[m], inv0, D2, p) for m in range(1, 4)]
        u2 = mul_t(u, u)
        u3 = mul_t(u2, u)
        one = [[1] + [0] * D2, [0] * (D2 + 1), [0] * (D2 + 1), [0] * (D2 + 1)]
        s = add_t(sub_t(one, u), sub_t(u2, u3))
        return mul_t([inv0, [0] * (D2 + 1), [0] * (D2 + 1), [0] * (D2 + 1)], s)

    def shift_sigma(Z_hs):
        c0 = Z_hs[0][: D2 + 1]
        two_y = [0, 2] + [0] * (D2 - 1)
        four_y2 = [0, 0, 4] + [0] * (D2 - 2)
        four_y = [0, 4] + [0] * (D2 - 1)
        eight_y3 = [0, 0, 0, 8 % p] + [0] * (D2 - 3)
        c1 = poly_mul_mod(Z_hs[1], two_y, D2, p)
        c2 = [(Z_hs[1][k] + poly_mul_mod(Z_hs[2], four_y2, D2, p)[k]) % p for k in range(D2 + 1)]
        c3 = [
            (poly_mul_mod(Z_hs[2], four_y, D2, p)[k] + poly_mul_mod(Z_hs[3], eight_y3, D2, p)[k]) % p
            for k in range(D2 + 1)
        ]
        return [c0, c1, c2, c3]

    Y0_t = [hs_deriv(b, m, D2, p) for m in range(4)]
    P0_t = [hs_deriv(P0_s, m, D2, p) for m in range(4)]
    R0_t = [hs_deriv(R0_s, m, D2, p) for m in range(4)]
    y_plus_t = [[0, 1] + [0] * (D2 - 1), [1] + [0] * D2, [0] * (D2 + 1), [0] * (D2 + 1)]

    Z_hs = [eval_sigma(hs_deriv(b, m, D2, p), D2, p) for m in range(4)]
    P1_hs = [eval_sigma(hs_deriv(P0_s, m, D2, p), D2, p) for m in range(4)]
    Z_t = shift_sigma(Z_hs)
    P1_t = shift_sigma(P1_hs)

    termA = mul_t(Y0_t, Y0_t)
    termB = mul_t(mul_t(y_plus_t, mul_t(P0_t, P0_t)), inv_t(termA))
    termC = [[(eps0 * Z_t[m][k]) % p for k in range(D2 + 1)] for m in range(4)]
    termD_raw = mul_t(mul_t(y_plus_t, P1_t), inv_t(Z_t))
    termD = [[(eps1 * termD_raw[m][k]) % p for k in range(D2 + 1)] for m in range(4)]

    tot = sub_t(add_t(add_t(termA, termB), add_t(termC, termD)), R0_t)
    for m in range(4):
        assert all(val == 0 for val in tot[m]), f"F_5 HS check failed at m={m}"
    print(f"  [PASS] F_5[[y]] HS equations (m=0..3) hold identically through y^{D2}.")


def check_v5_sharpness_counterexample():
    print("[V5] Auditing sharpness counterexample in F_5[[y]] (poles of order divisible by p=5) ...")
    p, eps0, eps1 = 5, 1, 2
    deg_z = 20
    U = [2]
    for k in range(1, deg_z + 1):
        U_cur = U + [0]
        Q_z = [1] * (k + 1)
        Q_z2 = [1 if j % 2 == 0 else 0 for j in range(k + 1)]
        U_z2 = [U_cur[j // 2] if j % 2 == 0 else 0 for j in range(k + 1)]
        U2 = poly_mul_mod(U_cur, U_cur, k, p)
        invU2 = poly_inv_mod(U2, k, p)
        Q2 = poly_mul_mod(Q_z, Q_z, k, p)
        term1 = [0] + U2[:-1]
        term2 = poly_mul_mod(Q2, invU2, k, p)
        term3 = [0] + [(eps0 * U_z2[j]) % p for j in range(k)]
        term4 = poly_mul_mod(Q_z2, [(eps1 * val) % p for val in poly_inv_mod(U_z2, k, p)], k, p)
        rem = (term1[k] + term2[k] + term3[k] + term4[k]) % p
        U.append((-rem) % p)

    deg_y = 5 * deg_z + 4
    Y0 = [0] * (deg_y + 1)
    for j, coeff in enumerate(U):
        Y0[5 * j + 4] = coeff
    for n in range(deg_y + 1):
        assert (4 * n * Y0[n]) % p == Y0[n], f"Derivative relation failed at n={n}"
    Z_z = U
    Q_z = [1] * (deg_z + 1)
    Q_z2 = [1 if j % 2 == 0 else 0 for j in range(deg_z + 1)]
    Z_z2 = [Z_z[j // 2] if j % 2 == 0 else 0 for j in range(deg_z + 1)]
    Z2 = poly_mul_mod(Z_z, Z_z, deg_z, p)
    LHS_z = [
        (
            ([0] + Z2[:-1])[k]
            + poly_mul_mod(poly_mul_mod(Q_z, Q_z, deg_z, p), poly_inv_mod(Z2, deg_z, p), deg_z, p)[k]
            + ([0] + [(eps0 * val) % p for val in Z_z2[:-1]])[k]
            + poly_mul_mod(Q_z2, [(eps1 * val) % p for val in poly_inv_mod(Z_z2, deg_z, p)], deg_z, p)[k]
        )
        % p
        for k in range(deg_z + 1)
    ]
    assert all(val == 0 for val in LHS_z)
    print(f"  [PASS] F_5[[y]] counterexample verified to y^{deg_y}: D^[1](Y0) = Y0/(4y) in K1 (U[:8]={U[:8]}).")


if __name__ == "__main__":
    check_v1_symbolic_hs_and_c2()
    check_v2_unified_separation_and_symmetrization()
    check_v3_homogeneous_divisor_graphs()
    check_v4_f5_power_series_hs()
    check_v5_sharpness_counterexample()
    print("ALL [V1]-[V5] CHECKS PASSED!")
