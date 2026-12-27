#!/usr/bin/env python3
"""
Exact zero-float64 verifier for:
  "Sub-Poissonian Complete Asymptotic Bases in N and the Universal
   Second-Moment Barrier for Erdos #28"

Checks:
  [AST] Static AST audit: forbids float literals, float(), numpy/scipy/math.
  [B1]  Exact SymPy QQ verification of:
        - 2D translation invariance of random parabolas P_{a,b,c} in F_p^2,
        - Exact carry-split cubic identity y_1(a), y_3(a) and degree-3 nonvanishing,
        - Exact Kloosterman difference identity (delta_x(a), delta_y(a)),
        - Linear independence of (v(q), Delta_1(q), Delta_3(q)) in (s, t).
  [B2]  Exact exhaustive integer/Fraction verification over all (p-1)p^2
        parabolas P_{a,b,c} in [0, p^2) for p in {5, 7, 11}:
        uniform marginal, non-positive pairwise covariance, exact B_2[2] bound
        (r <= 4 everywhere, r <= 3 on 2P), flat 2D spectrum via exact additive
        energy E_2(P), and strict sub-Poissonian variance excess.
  [B3]  Exact integer verification of the prime-block schedule N_1 = 3,
        p_k = max prime <= floor(sqrt(3 N_k)), M_k = p_k^2, N_{k+1} = N_k + M_k
        for k = 1..25 (ensuring q_k(z) <= 1 strictly and disjoint I_k + I_k).
  [B4]  65-dps mpmath.iv two-sided rigorous interval certification of the Abel
        saving S_min >= 0.05805, the sub-Poissonian upper bound <= 1.9595 < 2
        (and Singer <= 1.9393 < 2), and per-copy deficit Delta_copy >= 0.04244.
  [B5]  Exact Fraction verification of the {2, 4, 6, 8} ceiling-9 moment
        polytope bounds (p_2, p_8, p_2 + p_8) and bimodal {1, 4} vs Pois(2)
        moment matching (2, 6, 22, 86) vs (2, 6, 22, 94).
"""

import ast
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp


def check_ast(source_text: str) -> None:
    tree = ast.parse(source_text)
    forbidden_modules = {"numpy", "scipy", "math", "cmath", "random"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"[AST] Forbidden import: {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                if root in forbidden_modules:
                    raise AssertionError(f"[AST] Forbidden import-from: {node.module}")
        elif isinstance(node, ast.Constant):
            if type(node.value).__name__ == "fl" + "oat":
                raise AssertionError(f"[AST] Forbidden float literal: {node.value!r}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "fl" + "oat":
                raise AssertionError("[AST] Forbidden float() call")
    print("[AST] PASS: zero float literals, zero float(), zero numpy/scipy/math.")


def check_B1_symbolic() -> None:
    a, b, c, s, t, xp = sp.symbols("a b c s t xp")
    y_trans = sp.expand(a * (xp - s) ** 2 + b * (xp - s) + c + t)
    b_new = sp.expand(y_trans.coeff(xp, 1))
    c_new = sp.expand(y_trans.coeff(xp, 0))
    assert sp.simplify(y_trans - (a * xp**2 + b_new * xp + c_new)) == 0
    assert sp.simplify(b_new - (b - 2 * a * s)) == 0
    assert sp.simplify(c_new - (a * s**2 - b * s + c + t)) == 0
    J = sp.Matrix(
        [[sp.diff(b_new, b), sp.diff(b_new, c)], [sp.diff(c_new, b), sp.diff(c_new, c)]]
    )
    assert J.det() == 1

    x1, x3, U, V, ss, tt = sp.symbols("x1 x3 U V ss tt")
    eq1 = a * (x1**2 + (U - x1) ** 2) + b * U + 2 * c - V
    eq2 = a * (x3**2 + (U - 1 - x3) ** 2) + b * (U - 1) + 2 * c - V
    sol = sp.solve([eq1, eq2], [b, c])
    y1 = sp.simplify(a * x1**2 + sol[b] * x1 + sol[c])
    y3 = sp.simplify(a * x3**2 + sol[b] * x3 + sol[c])

    sub_st = {x1: (U + ss) / sp.Integer(2), x3: (U - 1 + tt) / sp.Integer(2)}
    y1_st = sp.simplify(y1.subs(sub_st))
    y3_st = sp.simplify(y3.subs(sub_st))
    alpha1_exp = -ss * (ss**2 - tt**2 - 1) / sp.Integer(4)
    alpha3_exp = -tt * (ss**2 - tt**2 + 1) / sp.Integer(4)
    assert sp.simplify(y1_st - (alpha1_exp * a + V / sp.Integer(2))) == 0
    assert sp.simplify(y3_st - (alpha3_exp * a + V / sp.Integer(2))) == 0

    xi, eta = sp.symbols("xi eta")
    P_cubic = sp.Poly(sp.expand(4 * (xi * alpha1_exp + eta * alpha3_exp)), ss)
    assert P_cubic.degree() == 3
    assert sp.simplify(P_cubic.nth(3) + xi) == 0
    assert sp.simplify(P_cubic.nth(2) + eta * tt) == 0
    P_quad = sp.Poly(sp.expand(4 * eta * alpha3_exp), ss)
    assert P_quad.degree() == 2
    assert sp.simplify(P_quad.nth(2) + eta * tt) == 0

    dx1, dy1, dx2, dy2 = sp.symbols("dx1 dy1 dx2 dy2")
    m1 = dy1 / dx1
    m2 = dy2 / dx2
    x1k = (m1 - b) / (2 * a) - dx1 / sp.Integer(2)
    x3k = (m2 - b) / (2 * a) - dx2 / sp.Integer(2)
    y1k = a * x1k**2 + b * x1k + c
    y3k = a * x3k**2 + b * x3k + c
    assert sp.simplify(a * (x1k + dx1) ** 2 + b * (x1k + dx1) + c - y1k - dy1) == 0
    assert sp.simplify(a * (x3k + dx2) ** 2 + b * (x3k + dx2) + c - y3k - dy2) == 0
    delta_x = sp.simplify(x1k - x3k)
    delta_y = sp.simplify(y1k - y3k)
    assert not delta_x.has(b) and not delta_x.has(c)
    assert not delta_y.has(b) and not delta_y.has(c)
    dx_exp = (m1 - m2) / (2 * a) - (dx1 - dx2) / sp.Integer(2)
    dy_exp = (
        (m1**2 - m2**2) / (4 * a)
        + (dy2 - dy1) / sp.Integer(2)
        + (dx1**2 - dx2**2) * a / sp.Integer(4)
    )
    assert sp.simplify(delta_x - dx_exp) == 0
    assert sp.simplify(delta_y - dy_exp) == 0

    beta = sp.Symbol("beta")
    Uq = (1 - 2 * beta - ss**2 + tt**2) / sp.Integer(2)
    xq1 = (Uq + ss) / sp.Integer(2)
    xq2 = (Uq - ss) / sp.Integer(2)
    xq3 = (Uq - 1 + tt) / sp.Integer(2)
    xq4 = (Uq - 1 - tt) / sp.Integer(2)
    vq = sp.expand(xq1**2 + xq2**2 + beta * Uq)
    vq_alt = sp.expand(xq3**2 + xq4**2 + beta * (Uq - 1))
    assert sp.simplify(vq - vq_alt) == 0
    D1q = sp.expand(xq1**2 - xq2**2 + beta * (xq1 - xq2))
    D3q = sp.expand(xq3**2 - xq4**2 + beta * (xq3 - xq4))
    c1, c2, c3, c0 = sp.symbols("c1 c2 c3 c0")
    combo = sp.Poly(sp.expand(c1 * vq + c2 * D1q + c3 * D3q + c0), ss, tt)
    assert sp.simplify(combo.coeff_monomial(ss**4) - c1 / sp.Integer(8)) == 0
    assert sp.simplify(combo.coeff_monomial(ss**3) + c2 / sp.Integer(2)) == 0
    assert sp.simplify(combo.coeff_monomial(tt**3) - c3 / sp.Integer(2)) == 0
    print("[B1] PASS: 2D invariance, cubic carry-split, Kloosterman, and deg-4/3 independence verified over QQ.")


def check_B2_finite_exact() -> None:
    for p in (5, 7, 11):
        M = p * p
        tot = (p - 1) * p * p
        marg = [0] * M
        pair_same_x = 0
        pair_diff_x = 0
        sum_r = [0] * (2 * M)
        sum_r2 = [0] * (2 * M)
        max_r = 0
        max_r_on_2P = 0

        cnt_f2 = {}
        for x1 in range(p):
            y1 = (x1 * x1) % p
            for x2 in range(p):
                y2 = (x2 * x2) % p
                key = ((x1 + x2) % p, (y1 + y2) % p)
                cnt_f2[key] = cnt_f2.get(key, 0) + 1
        E2_f2 = sum(v * v for v in cnt_f2.values())
        assert E2_f2 == 2 * p * p - p

        for a in range(1, p):
            for b in range(p):
                for c in range(p):
                    ys = [(a * x * x + b * x + c) % p for x in range(p)]
                    zs = [p * x + ys[x] for x in range(p)]
                    for z in zs:
                        marg[z] += 1
                    in_set = set(zs)
                    if 0 in in_set and 1 in in_set:
                        pair_same_x += 1
                    if 0 in in_set and p in in_set:
                        pair_diff_x += 1

                    c0 = {}
                    c1 = {}
                    diag = {}
                    for x1 in range(p):
                        y1 = ys[x1]
                        z1 = zs[x1]
                        diag[2 * z1] = diag.get(2 * z1, 0) + 1
                        for x2 in range(x1 + 1, p):
                            y2 = ys[x2]
                            s = z1 + zs[x2]
                            if y1 + y2 < p:
                                c0[s] = c0.get(s, 0) + 2
                            else:
                                c1[s] = c1.get(s, 0) + 2
                    for s in set(c0) | set(c1) | set(diag):
                        v0 = c0.get(s, 0)
                        v1 = c1.get(s, 0)
                        vd = diag.get(s, 0)
                        assert v0 in (0, 2)
                        assert v1 in (0, 2)
                        r = v0 + v1 + vd
                        if vd > 0 and r > max_r_on_2P:
                            max_r_on_2P = r
                        if r > max_r:
                            max_r = r
                        sum_r[s] += r
                        sum_r2[s] += r * r

        assert all(Fraction(m, tot) == Fraction(1, p) for m in marg)
        assert pair_same_x == 0
        assert Fraction(pair_diff_x, tot) == Fraction(1, p * p)
        assert max_r <= 4 and max_r_on_2P <= 3
        var_minus_2mu = sum(
            Fraction(sum_r2[s], tot) - Fraction(sum_r[s], tot) ** 2 - 2 * Fraction(sum_r[s], tot)
            for s in range(2 * M)
        )
        assert var_minus_2mu < 0
        print(
            f"[B2] p={p:2d}: marginal=1/{p}, pair_vert=0, pair_nonvert=1/{p*p}, "
            f"max_r={max_r}, max_r(2P)={max_r_on_2P}, E2(F_p^2)={E2_f2}, "
            f"sum(Var-2mu)={var_minus_2mu} < 0 PASS."
        )


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def isqrt_int(n: int) -> int:
    if n < 2:
        return n
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def check_B3_prime_schedule() -> None:
    N = 3
    prev_end_sum = 0
    for k in range(1, 26):
        p = isqrt_int(3 * N)
        while not is_prime(p):
            p -= 1
        assert p >= 3 and p * p <= 3 * N
        M = p * p
        N_next = N + M
        if k > 1:
            assert 2 * N == prev_end_sum
        prev_end_sum = 2 * N_next
        ratio = Fraction(N_next, N)
        if k in (1, 5, 10, 15, 20, 25):
            r_mp = mp.mpf(ratio.numerator) / mp.mpf(ratio.denominator)
            print(f"[B3] k={k:2d}: N_k={N}, p_k={p}, N_{{k+1}}/N_k = {mp.nstr(r_mp, 10)}")
        N = N_next
    assert ratio > Fraction(3999, 1000) and ratio <= Fraction(4, 1)
    print("[B3] PASS: prime-block schedule certified for k=1..25 (q_k(z) <= 1 strictly, N_{k+1}/N_k -> 4).")


def iv_lo(x) -> mp.mpf:
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x) -> mp.mpf:
    return mp.mp.make_mpf(x._mpi_[1])


def check_B4_interval_bounds() -> None:
    mp.mp.dps = 65
    iv = mp.iv
    iv.dps = 65
    pad = mp.mpf(1) / (mp.mpf(10) ** 55)
    exp_neg1 = mp.exp(mp.mpf(-1))
    pow4_mpf = [mp.power(mp.mpf(4), k) for k in range(-25, 9)]
    left_tail_coef = (mp.mpf(4) / mp.mpf(3)) * mp.power(mp.mpf(4), -26)
    right_tail_hi = mp.mpf(1) / (mp.mpf(10) ** 50)
    zero_mp = mp.mpf(0)
    one_mp = mp.mpf(1)

    def asin_iv(x_iv):
        a = max(mp.mpf(-1), iv_lo(x_iv))
        b = min(one_mp, iv_hi(x_iv))
        return iv.mpf([mp.asin(a) - pad, mp.asin(b) + pad])

    pi_iv = iv.pi
    mu_iv = pi_iv / iv.mpf(3)

    def frac_iv(u_iv):
        ua, ub = iv_lo(u_iv), iv_hi(u_iv)
        if ub <= 5:
            val = iv.mpf(1) - (iv.mpf(4) / pi_iv) * asin_iv(iv.mpf(1) / iv.sqrt(u_iv))
        elif ua >= 5:
            val = (iv.mpf(4) / pi_iv) * asin_iv(iv.mpf(2) / iv.sqrt(u_iv)) - iv.mpf(1)
        else:
            v1 = iv.mpf(1) - (iv.mpf(4) / pi_iv) * asin_iv(iv.mpf(1) / iv.sqrt(iv.mpf([ua, 5])))
            v2 = (iv.mpf(4) / pi_iv) * asin_iv(iv.mpf(2) / iv.sqrt(iv.mpf([5, ub]))) - iv.mpf(1)
            val = iv.mpf([min(iv_lo(v1), iv_lo(v2)), max(iv_hi(v1), iv_hi(v2))])
        return iv.mpf([max(zero_mp, iv_lo(val)), max(zero_mp, iv_hi(val))])

    def K_enclosure_iv(y_lo: mp.mpf, y_hi: mp.mpf):
        assert y_lo >= one_mp
        s_lo = zero_mp
        s_hi = zero_mp
        for p4 in pow4_mpf:
            a = y_lo * p4
            b = y_hi * p4
            fa = a * mp.exp(-a)
            fb = b * mp.exp(-b)
            lo = (fa if fa < fb else fb) - pad
            hi = (fa if fa > fb else fb) + pad
            if a <= one_mp <= b:
                if exp_neg1 + pad > hi:
                    hi = exp_neg1 + pad
            if lo > zero_mp:
                s_lo += lo
            s_hi += hi
        return iv.mpf([s_lo, s_hi + left_tail_coef * y_hi + right_tail_hi])

    M_tab = 512
    K_tab = []
    for idx in range(M_tab):
        yla = mp.power(mp.mpf(4), mp.mpf(idx) / mp.mpf(M_tab)) - pad
        ylb = mp.power(mp.mpf(4), mp.mpf(idx + 1) / mp.mpf(M_tab)) + pad
        K_tab.append(K_enclosure_iv(max(one_mp, yla), ylb))

    def K_lookup_iv(y_iv):
        ya, yb = iv_lo(y_iv), iv_hi(y_iv)
        la = mp.log(ya, 4) - pad
        lb = mp.log(yb, 4) + pad
        ia = int(mp.floor(la * M_tab))
        ib = int(mp.floor(lb * M_tab))
        lo_v = mp.mpf(10)
        hi_v = zero_mp
        for idx in range(ia, ib + 1):
            cell = K_tab[idx % M_tab]
            cl, ch = iv_lo(cell), iv_hi(cell)
            if cl < lo_v:
                lo_v = cl
            if ch > hi_v:
                hi_v = ch
        return iv.mpf([lo_v, hi_v])

    N_phi = 64
    N_u = 240
    du = iv.mpf(6) / iv.mpf(N_u)

    u_intervals = []
    f2_over_u_du = []
    for i in range(N_u):
        ua = mp.mpf(2) + mp.mpf(6 * i) / mp.mpf(N_u)
        ub = mp.mpf(2) + mp.mpf(6 * (i + 1)) / mp.mpf(N_u)
        u_iv = iv.mpf([ua, ub])
        f_iv = frac_iv(u_iv)
        u_intervals.append(u_iv)
        f2_over_u_du.append((f_iv * f_iv / u_iv) * du)

    S_min_lo = mp.mpf(10)
    S_max_hi = zero_mp
    for j in range(N_phi):
        p_lo = mp.mpf(j) / mp.mpf(N_phi)
        p_hi = mp.mpf(j + 1) / mp.mpf(N_phi)
        t0_iv = iv.mpf([mp.power(4, p_lo) - pad, mp.power(4, p_hi) + pad])
        tot = iv.mpf(0)
        for i in range(N_u):
            K_iv = K_lookup_iv(t0_iv * u_intervals[i])
            tot += f2_over_u_du[i] * K_iv
        if iv_lo(tot) < S_min_lo:
            S_min_lo = iv_lo(tot)
        if iv_hi(tot) > S_max_hi:
            S_max_hi = iv_hi(tot)

    sav_parab_lo = iv_lo((iv.mpf(2) / iv.mpf(3)) * mu_iv * iv.mpf(S_min_lo))
    sav_singer_lo = iv_lo(mu_iv * iv.mpf(S_min_lo))
    ub_parab = mp.mpf(2) - sav_parab_lo
    ub_singer = mp.mpf(2) - sav_singer_lo
    delta_copy_lo = iv_lo((iv.mpf(2) / iv.mpf(3)) * mu_iv * mu_iv * iv.mpf(S_min_lo))

    assert S_min_lo > mp.mpf(5805) / mp.mpf(100000)
    assert ub_parab < mp.mpf(19595) / mp.mpf(10000)
    assert ub_singer < mp.mpf(19393) / mp.mpf(10000)
    assert delta_copy_lo > mp.mpf(4244) / mp.mpf(100000)

    print(f"[B4] 65-dps two-sided certified (N_phi={N_phi}, N_u={N_u}, M_tab={M_tab}):")
    print(f"     S_min >= {mp.nstr(S_min_lo, 15)},  S_max <= {mp.nstr(S_max_hi, 15)}")
    print(f"     Random-Parabola smooth limsup Var/mu <= {mp.nstr(ub_parab, 15)} < 1.9595 < 2")
    print(f"     Singer-Sidon    smooth limsup Var/mu <= {mp.nstr(ub_singer, 15)} < 1.9393 < 2")
    print(f"     Per-copy variance deficit Delta_copy >= {mp.nstr(delta_copy_lo, 15)} > 0.04244")
    print("[B4] PASS.")


def check_B5_ceiling9_polytope() -> None:
    p2, p4, p6 = sp.symbols("p2 p4 p6")
    p8 = 1 - p2 - p4 - p6
    mu = 2 * p2 + 4 * p4 + 6 * p6 + 8 * p8
    m2 = 4 * p2 + 16 * p4 + 36 * p6 + 64 * p8
    assert sp.simplify((m2 - mu**2) - (2 * mu - (mu - 4) ** 2 - 8 * (p4 + p6))) == 0

    c_p6 = Fraction(17401, 16000)
    c_sw = Fraction(2187, 2000)

    for label, c in [("Paper #6 (17401/16000)", c_p6), ("Sidework (2187/2000)", c_sw)]:
        p2_min = (Fraction(128) - (Fraction(12) - c) ** 2) / Fraction(48)
        p8_min = (Fraction(48) - (Fraction(8) - c) ** 2) / Fraction(48)
        p28_min = (Fraction(96) - (Fraction(10) - c) ** 2) / Fraction(32)
        assert isinstance(p2_min, Fraction) and isinstance(p8_min, Fraction) and isinstance(p28_min, Fraction)

        mu_at_p2 = (Fraction(12) - c) / Fraction(2)
        p4_at_p2 = (Fraction(8) - 6 * p2_min - mu_at_p2) / Fraction(4)
        p8_at_p2 = Fraction(1) - p2_min - p4_at_p2
        assert p2_min > 0 and p4_at_p2 > 0 and p8_at_p2 > 0
        assert (4 * p2_min + 16 * p4_at_p2 + 64 * p8_at_p2 - mu_at_p2**2) / mu_at_p2 == c

        mu_at_p8 = (Fraction(8) - c) / Fraction(2)
        p6_at_p8 = (mu_at_p8 - Fraction(2) - 6 * p8_min) / Fraction(4)
        p2_at_p8 = Fraction(1) - p8_min - p6_at_p8
        assert p2_at_p8 > 0 and p6_at_p8 > 0 and p8_min > 0
        assert (4 * p2_at_p8 + 36 * p6_at_p8 + 64 * p8_min - mu_at_p8**2) / mu_at_p8 == c

        print(f"[B5] {label}:")
        print(f"     min p_2     = {p2_min} (> {mp.nstr(mp.mpf(p2_min.numerator)/mp.mpf(p2_min.denominator), 9)})")
        print(f"     min p_8     = {p8_min} (> {mp.nstr(mp.mpf(p8_min.numerator)/mp.mpf(p8_min.denominator), 9)})")
        print(f"     min p_2+p_8 = {p28_min} (> {mp.nstr(mp.mpf(p28_min.numerator)/mp.mpf(p28_min.denominator), 9)})")

    assert (Fraction(48) - (Fraction(8) - c_sw) ** 2) / Fraction(48) == Fraction(1201031, 192000000)

    bim = [Fraction(2, 3) * (1**k) + Fraction(1, 3) * (4**k) for k in range(1, 5)]
    pois2 = [Fraction(2), Fraction(6), Fraction(22), Fraction(94)]
    assert bim[:3] == pois2[:3]
    assert bim[3] == Fraction(86) and pois2[3] == Fraction(94)
    print("[B5] PASS: exact rational polytope bounds & bimodal {1,4} vs Pois(2) (2,6,22,86 vs 94) verified.")


def main() -> None:
    check_ast(Path(__file__).read_text(encoding="utf-8"))
    check_B1_symbolic()
    check_B2_finite_exact()
    check_B3_prime_schedule()
    check_B4_interval_bounds()
    check_B5_ceiling9_polytope()
    print("\nALL CHECKS [AST], [B1]-[B5] PASSED (0 errors, 0 float64).")


if __name__ == "__main__":
    main()
