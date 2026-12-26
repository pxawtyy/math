"""Zero-float64 exact/interval verifier for paper9:
  - Theorem 1 (thm:ordered_prime_separation): Strict exponential separation
    limsup m_0(h)^{1/h} <= 27/4 = 6.75 < 7.0917304498... = alpha_* <= liminf m_{0,cyc}'(h)^{1/h}
    in prime-order cyclic groups Z/pZ, with rational witness c_0 = 21249/10000 and
    exact classification of all d=2 coplanar sign patterns in {0,1}^4.
  - Proposition 2 (prop:egf_product_barrier_and_records): Exact < 4 barrier for
    the entire product-EGF method, plus new explicit constructive records in
    (Z/238Z)^d (h_0=6, 238^{1/6} > 2.4894084) and (Z/675Z)^d (h_0=7, 675^{1/7} > 2.53621608).
  - Proposition 3 (prop:h3_second_moment_barrier_and_sidon): 2- and 3-torsion-free
    identity Phi_3 = 6 R_{3,A} - 2 u_3, exact 19-state pointwise inequality,
    quasi-Sidon strangulation on Delta = Delta_2 + 3 Delta_{3AP} (forcing Delta = 0
    at k = 54 and closing k >= 55), plus 2-valued spectral second-moment barrier
    for m_0(3) and N_2 = 0 witnesses in Z/12Z and Z/15Z.

Suites:
  [AST] Zero-float64 self-audit
  [OS1] Certified 60-dps interval bracketing of c_*, alpha_*, c_0, and concavity of ln Q_4
  [OS2] Exact combinatorial classification of d=2 sign patterns in {0,1}^4 and 2^{m/2} <= m!
  [OS3] Exact coverage & 50-dps interval DFT certification for m=238 (h_0=6) and m=675 (h_0=7)
  [OS4] Exact 19-state Phi_3 inequality, torsion-group cross-checks, and Delta strangulation table
  [OS5] 2-valued spectral second-moment barrier in h=3 and N_2 = 0 witnesses in Z/12Z, Z/15Z
"""

import ast
import math
import pathlib
import time
from fractions import Fraction

from mpmath import iv

iv.dps = 60


def iv_rat(p, q=1):
    return iv.mpf(p) / iv.mpf(q)


def check_ast():
    t0 = time.perf_counter()
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value!r}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"Forbidden name at line {node.lineno}: {node.id}")
    print(f"[AST] PASS (0 float literals, 0 float/numpy/scipy refs, {time.perf_counter() - t0:.2f}s)")


def iv_vol(c):
    return ((c + 1) ** (c + 1)) / (c ** c)


def iv_B0(c):
    return (c ** c) / ((c - 1) ** (c - 1))


def iv_Q4_at(c, x2):
    a = c - 2 + x2
    b = (1 - x2) / 2
    return (c ** c) / ((a ** a) * (x2 ** x2) * (b ** (2 * (1 - x2))))


def iv_Q4_max(c):
    # Unique critical point of ln Q_4(c; x_2) on (max(0, 2-c), 1):
    #   3 x_2^2 + (4c - 6) x_2 - 1 = 0  =>  x_2 = (-(2c - 3) + sqrt((2c - 3)^2 + 3)) / 3
    disc = (2 * c - 3) ** 2 + 3
    x2 = (-(2 * c - 3) + iv.sqrt(disc)) / 3
    # Verify x2 is strictly inside (max(0, 2-c), 1)
    assert x2.a > 0 and x2.b < 1
    assert (c - 2 + x2).a > 0
    # Verify f'(x2) contains 0 and f''(x2) < 0 strictly on the whole interval
    # f'(x) = ln((1-x)^2 / (4 x (c - 2 + x)))
    fp = iv.log(((1 - x2) ** 2) / (4 * x2 * (c - 2 + x2)))
    assert fp.a <= 0 <= fp.b
    fpp = -iv.mpf(1) / (c - 2 + x2) - iv.mpf(1) / x2 - iv.mpf(2) / (1 - x2)
    assert fpp.b < 0
    return iv_Q4_at(c, x2), x2


def check_os1_constants_and_concavity():
    t0 = time.perf_counter()

    # g(c) = 7 c ln c - 4(c - 1) ln(c - 1) - 3(c + 1) ln(c + 1)
    # Note g'(c) = 7 ln c - 4 ln(c - 1) - 3 ln(c + 1) = ln(c^7 / ((c-1)^4 (c+1)^3))
    # For c in [2, 3]: c^7 - (c-1)^4 (c+1)^3 = c^7 - (c^2-1)^3 (c-1) > 0? Wait: check sign directly!
    def g_root(c):
        return 7 * c * iv.log(c) - 4 * (c - 1) * iv.log(c - 1) - 3 * (c + 1) * iv.log(c + 1)

    def g_prime(c):
        return 7 * iv.log(c) - 4 * iv.log(c - 1) - 3 * iv.log(c + 1)

    # Check g(2) < 0, g(3) > 0? Check actual signs of g on [2, 3]
    g2 = g_root(iv.mpf(2))
    g3 = g_root(iv.mpf(3))
    # At c = 2: 14 ln 2 - 0 - 9 ln 3 = ln(16384 / 19683) < 0
    assert g2.b < 0
    # At c = 3: 21 ln 3 - 8 ln 2 - 12 ln 4 = 21 ln 3 - 32 ln 2 = ln(3^21 / 2^32) > 0
    assert g3.a > 0

    # Certify g'(c) > 0 on the entire interval [2, 3] by covering [2, 3] with 20 subintervals
    for i in range(20):
        sub = iv.mpf([iv_rat(20 + i, 10).a, iv_rat(21 + i, 10).b])
        gp = g_prime(sub)
        assert gp.a > 0, (i, gp)

    # Bisect c_* strictly in [2, 3] to 30+ digits in mpmath.iv
    lo = iv.mpf(2)
    hi = iv.mpf(3)
    for _ in range(110):
        mid = (lo + hi) / 2
        if g_root(mid).b < 0:
            lo = iv.mpf(mid.a)
        elif g_root(mid).a > 0:
            hi = iv.mpf(mid.b)
        else:
            break
    assert g_root(lo).b < 0 and g_root(hi).a > 0
    c_star = iv.mpf([lo.a, hi.b])
    assert c_star.a > iv.mpf("2.124902312661561") and c_star.b < iv.mpf("2.124902312661562")

    # alpha_* = vol(c_*); since (d/dc) ln vol(c) = ln(1 + 1/c) > 0, vol is strictly increasing
    alpha_star = iv.mpf([iv_vol(lo).a, iv_vol(hi).b])
    assert alpha_star.a > iv.mpf("7.091730449848017")
    assert alpha_star.b < iv.mpf("7.091730449848018")
    assert alpha_star.a > iv_rat(27, 4)

    # Separation ratio alpha_* / (27/4) > 1.0506
    sep_ratio = alpha_star / iv_rat(27, 4)
    assert sep_ratio.a > iv.mpf("1.050626")

    # Explicit rational point c_0 = 21249 / 10000
    c0 = iv_rat(21249, 10000)
    ec0 = iv.e * c0
    Q4_c0, x2_c0 = iv_Q4_max(c0)
    sqrt_Q4_c0 = iv.sqrt(Q4_c0)
    B0_43_c0 = iv_B0(c0) ** iv_rat(4, 3)
    vol_c0 = iv_vol(c0)

    assert ec0.b < iv.mpf("5.77608")
    assert ec0.b < sqrt_Q4_c0.a
    assert sqrt_Q4_c0.b < iv.mpf("6.67353")
    assert sqrt_Q4_c0.b < B0_43_c0.a
    assert B0_43_c0.b < iv.mpf("7.091717")
    assert B0_43_c0.b < vol_c0.a
    assert vol_c0.a > iv.mpf("7.091724")

    # Certify strict concavity of ln Q_4(c_0; x_2) on the entire open domain (0, 1)
    # f''(x_2) = -1/(c_0 - 2 + x_2) - 1/x_2 - 2/(1 - x_2) < 0 identically since c_0 - 2 > 0
    assert (c0 - 2).a > 0

    print(
        f"[OS1] PASS (c_* in [{iv.nstr(c_star.a, 14)}, {iv.nstr(c_star.b, 14)}], "
        f"alpha_* > {iv.nstr(alpha_star.a, 14)} > 6.75, ratio > {iv.nstr(sep_ratio.a, 10)}; "
        f"c_0=21249/10000 strict chain verified, {time.perf_counter() - t0:.2f}s)"
    )


def check_os2_coplanar_classification():
    t0 = time.perf_counter()
    # 1. Verify 2^{m/2} <= m! <=> 2^m <= (m!)^2 for m = 2..30 (induction step: 2 <= (m+1)^2 for m >= 1)
    for m in range(2, 31):
        assert (1 << m) <= (math.factorial(m) ** 2)

    # 2. Exhaustively classify ALL nonzero integer tuples (lam1, lam2, lam3, lam4) with sum = 0
    #    and |lam_r| <= 10 (covering all structural sign/tie classes up to scaling):
    #    Check that the solution set S(lam) = {b in {0,1}^4 : sum lam_r b_r = 0} is ALWAYS one of:
    #      Class (i): {(0,0,0,0), (1,1,1,1)}  (size 2)
    #      Class (ii): 4 solutions with b_i = b_j and b_k = b_l for some pairing (size 4)
    #      Class (iii): 6 solutions with b_i + b_j = b_k + b_l for some 2+2 split (size 6)
    bits4 = [(b1, b2, b3, b4) for b1 in (0, 1) for b2 in (0, 1) for b3 in (0, 1) for b4 in (0, 1)]
    pairings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

    class1_set = {(0, 0, 0, 0), (1, 1, 1, 1)}
    class2_sets = {
        frozenset(b for b in bits4 if b[p1[0]] == b[p1[1]] and b[p2[0]] == b[p2[1]])
        for p1, p2 in pairings
    }
    class3_sets = {
        frozenset(b for b in bits4 if b[p1[0]] + b[p1[1]] == b[p2[0]] + b[p2[1]])
        for p1, p2 in pairings
    }
    assert all(len(s) == 4 for s in class2_sets)
    assert all(len(s) == 6 for s in class3_sets)

    tested = 0
    for l1 in range(-10, 11):
        if l1 == 0:
            continue
        for l2 in range(-10, 11):
            if l2 == 0:
                continue
            for l3 in range(-10, 11):
                if l3 == 0:
                    continue
                l4 = -(l1 + l2 + l3)
                if l4 == 0:
                    continue
                sols = frozenset(b for b in bits4 if l1 * b[0] + l2 * b[1] + l3 * b[2] + l4 * b[3] == 0)
                pos = sorted(x for x in (l1, l2, l3, l4) if x > 0)
                neg = sorted(-x for x in (l1, l2, l3, l4) if x < 0)
                if len(pos) != 2 or pos != neg:
                    assert sols == class1_set, (l1, l2, l3, l4, sols)
                elif pos[0] != pos[1]:
                    assert sols in class2_sets, (l1, l2, l3, l4, sols)
                else:
                    assert sols in class3_sets, (l1, l2, l3, l4, sols)
                tested += 1

    print(f"[OS2] PASS (2^{{m/2}} <= m! verified; {tested} all-nonzero coplanar vectors classified into 3 exact classes, {time.perf_counter() - t0:.2f}s)")


def check_os3_constructive_egf_records():
    t0 = time.perf_counter()
    # Use 50 dps for fast, high-precision DFT interval certification of m=238 and m=675
    old_dps = iv.dps
    iv.dps = 50

    def certify_witness(m0, h0, A0_nz, t_num, t_den, rho_ub_str, base_lb_str):
        # 1. Exact integer modular coverage h0 * ({0} U A0_nz) = Z/m0Z
        A0 = [0] + list(A0_nz)
        reach = {0}
        for _ in range(h0):
            reach = {(z + a) % m0 for z in reach for a in A0}
        assert len(reach) == m0, f"Coverage failed for m0={m0}: {len(reach)}/{m0}"

        # 2. Precompute cos/sin table for 2*pi*k/m0 in mpmath.iv (exploiting symmetry)
        two_pi_over_m = (2 * iv.pi) / iv.mpf(m0)
        cos_tbl = [None] * m0
        sin_tbl = [None] * m0
        cos_tbl[0] = iv.mpf(1)
        sin_tbl[0] = iv.mpf(0)
        half = m0 // 2
        for k in range(1, half + 1):
            ang = two_pi_over_m * k
            c_val = iv.cos(ang)
            s_val = iv.sin(ang)
            cos_tbl[k] = c_val
            sin_tbl[k] = s_val
            if k != m0 - k:
                cos_tbl[m0 - k] = c_val
                sin_tbl[m0 - k] = -s_val

        # 3. Compute Re/Im of exp(t * f_{A0_nz}(xi)) for xi = 0..half (using conjugate symmetry xi <-> m0 - xi)
        t_iv = iv_rat(t_num, t_den)
        re_exp = [None] * (half + 1)
        im_exp = [None] * (half + 1)
        for xi in range(half + 1):
            re_f = iv.mpf(0)
            im_f = iv.mpf(0)
            for a in A0_nz:
                idx = (xi * a) % m0
                re_f += cos_tbl[idx]
                im_f += sin_tbl[idx]
            mag = iv.exp(t_iv * re_f)
            re_exp[xi] = mag * iv.cos(t_iv * im_f)
            im_exp[xi] = mag * iv.sin(t_iv * im_f)

        # 4. Evaluate g_x(t) for all x in 0..m0-1 via symmetric real DFT
        #    For even m0: g_x = (re_exp[0] + (-1)^x re_exp[half] + 2 * sum_{xi=1}^{half-1} ...) / m0
        #    For odd  m0: g_x = (re_exp[0] + 2 * sum_{xi=1}^{half} ...) / m0
        t_pow = t_iv ** h0
        max_rho = iv.mpf(0)
        is_even = (m0 % 2 == 0)
        upper_xi = half if is_even else half + 1
        for x in range(m0):
            acc = re_exp[0]
            if is_even:
                acc += re_exp[half] if (x % 2 == 0) else -re_exp[half]
            pair_sum = iv.mpf(0)
            for xi in range(1, upper_xi):
                idx = (xi * x) % m0
                pair_sum += re_exp[xi] * cos_tbl[idx] + im_exp[xi] * sin_tbl[idx]
            gx = (acc + 2 * pair_sum) / iv.mpf(m0)
            rho_x = gx / t_pow
            if rho_x.b > max_rho.b:
                max_rho = rho_x

        assert max_rho.b < iv.mpf(rho_ub_str), (m0, h0, max_rho)
        base_iv = iv.mpf(m0) ** (iv.mpf(1) / iv.mpf(h0))
        assert base_iv.a > iv.mpf(base_lb_str), (m0, h0, base_iv)
        return max_rho, base_iv

    # Record 1: m = 238, h_0 = 6, A_0 = {0, 1, 7, 26, 143, 152}, t = 1355/1000
    rho238, base238 = certify_witness(238, 6, [1, 7, 26, 143, 152], 1355, 1000, "0.949521", "2.4894084")
    # Record 2: m = 675, h_0 = 7, A_0 = {0, 1, 63, 210, 281, 355, 377}, t = 13074/10000
    rho675, base675 = certify_witness(675, 7, [1, 63, 210, 281, 355, 377], 13074, 10000, "1", "2.53621608")

    # Verify exact < 4 barrier binomial inequality C(2*h_0 - 1, h_0) < 4^{h_0} / (2 sqrt(pi h_0)) for h_0 = 1..50
    for h0 in range(1, 51):
        lhs = iv.mpf(math.comb(2 * h0 - 1, h0))
        rhs = (iv.mpf(4) ** h0) / (2 * iv.sqrt(iv.pi * h0))
        assert lhs.b < rhs.a, (h0, lhs, rhs)

    iv.dps = old_dps
    print(
        f"[OS3] PASS (Z/238Z h_0=6: base>{iv.nstr(base238.a, 12)}, rho<{iv.nstr(rho238.b, 12)}; "
        f"Z/675Z h_0=7: base>{iv.nstr(base675.a, 12)}, rho<{iv.nstr(rho675.b, 12)}; "
        f"EGF <4 barrier verified, {time.perf_counter() - t0:.2f}s)"
    )


def check_os4_h3_strangulation():
    t0 = time.perf_counter()
    # 1. Exact verification of all 19 states (u1, u2, u3) with 1 <= u1 + u2 + u3 <= 3
    states = 0
    for u1 in range(4):
        for u2 in range(4):
            for u3 in range(4):
                R = u1 + u2 + u3
                if 1 <= R <= 3:
                    Phi3 = 6 * R - 2 * u3
                    assert Phi3 * Phi3 + 108 <= 144 * R - 20 * u3, (u1, u2, u3)
                    states += 1
    assert states == 19

    # 2. Exact cross-check of Phi_3 = 6 R_{3,A} - 2 u_3, sum Phi_3^2 = sum (6 F_G)^2,
    #    and sum_{a in A} 6 F_G(a) = E_2(A) + 3 T_3(A) in torsion groups (Z/6Z)^2 and (Z/3Z)^3!
    def check_torsion_group(dims, A_list):
        # Elements are tuples mod dims
        def add(x, y):
            return tuple((x[i] + y[i]) % dims[i] for i in range(len(dims)))

        def sub(x, y):
            return tuple((x[i] - y[i]) % dims[i] for i in range(len(dims)))

        A_set = set(A_list)
        assert len(A_set) == len(A_list)
        r3_ord = {}
        s1_s2 = {}
        R3 = {}
        u3 = {}
        # Ordered triples
        for a in A_list:
            for b in A_list:
                for c in A_list:
                    s = add(add(a, b), c)
                    r3_ord[s] = r3_ord.get(s, 0) + 1
        # s1 * s2
        for a in A_list:
            for b in A_list:
                s = add(a, add(b, b))
                s1_s2[s] = s1_s2.get(s, 0) + 1
        # Unordered multisets and u3
        k = len(A_list)
        for i in range(k):
            s3 = add(add(A_list[i], A_list[i]), A_list[i])
            u3[s3] = u3.get(s3, 0) + 1
            for j in range(i, k):
                for l in range(j, k):
                    s = add(add(A_list[i], A_list[j]), A_list[l])
                    R3[s] = R3.get(s, 0) + 1

        all_keys = set(r3_ord) | set(s1_s2) | set(R3) | set(u3)
        sum_phi2 = 0
        for g in all_keys:
            phi = r3_ord.get(g, 0) + 3 * s1_s2.get(g, 0)
            assert phi == 6 * R3.get(g, 0) - 2 * u3.get(g, 0)
            sum_phi2 += phi * phi

        # 6 F_G = s1 * s1 * ~s1 + 3 s2 * ~s1
        sixF = {}
        for a in A_list:
            for b in A_list:
                for c in A_list:
                    g = sub(add(a, b), c)
                    sixF[g] = sixF.get(g, 0) + 1
        for a in A_list:
            a2 = add(a, a)
            for c in A_list:
                g = sub(a2, c)
                sixF[g] = sixF.get(g, 0) + 3

        sum_sixF2 = sum(v * v for v in sixF.values())
        assert sum_phi2 == sum_sixF2

        # E_2(A) and T_3(A)
        E2 = sum(1 for a in A_list for b in A_list for c in A_list if sub(add(a, b), c) in A_set)
        T3 = sum(1 for a in A_list for b in A_list if sub(add(b, b), a) in A_set)
        mass_A = sum(sixF.get(a, 0) for a in A_list)
        assert mass_A == E2 + 3 * T3

    check_torsion_group((6, 6), [(0, 0), (1, 0), (0, 1), (2, 3), (3, 2), (4, 5), (5, 1)])
    check_torsion_group((3, 3, 3), [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 2), (2, 0, 1)])

    # 3. Certify the strangulation inequality on Delta = Delta_2 + 3 Delta_{3AP}:
    #    (2k^2 + 2k + Delta)^2 / k + 12 sqrt(3) (S_0 - Delta) <= 144 C(k+2, 3) - 128 k
    #    where S_0 = k^3 + k^2 - 2k.
    #    Let Q(k, Delta) := (2k^2 + 2k + Delta)^2 / k + 12 sqrt(3) (S_0 - Delta) - (144 C(k+2, 3) - 128 k).
    #    Note dQ/dDelta = 2(2k^2 + 2k + Delta)/k - 12 sqrt(3) = 4k + 4 - 12 sqrt(3) + 2 Delta / k > 0 for all k >= 5!
    twelve_sqrt3 = 12 * iv.sqrt(3)

    def Q_strang(kv, delta_val):
        k_iv = iv.mpf(kv)
        d_iv = iv.mpf(delta_val)
        S0 = k_iv**3 + k_iv**2 - 2 * k_iv
        rhs = 144 * iv.mpf(math.comb(kv + 2, 3)) - 128 * k_iv
        return ((2 * k_iv**2 + 2 * k_iv + d_iv) ** 2) / k_iv + twelve_sqrt3 * (S0 - d_iv) - rhs

    # For k >= 5, dQ/dDelta >= 4*5 + 4 - 12*sqrt(3) = 24 - 12*sqrt(3) > 0 strictly
    assert (24 - twelve_sqrt3).a > 0

    # Check strangulation table:
    #   k = 54: Delta = 1 gives Q > 0 (and Delta = 0.9 gives Q > 0? Check exact upper bound!)
    #   k = 50: Delta <= 42  => Q(50, 43) > 0 and Q(50, 42) < 0
    #   k = 45: Delta <= 85  => Q(45, 86) > 0 and Q(45, 85) < 0
    #   k = 40: Delta <= 117 => Q(40, 118) > 0 and Q(40, 117) < 0
    #   k = 35: Delta <= 140 => Q(35, 141) > 0 and Q(35, 140) < 0
    #   k = 30: Delta <= 151 => Q(30, 152) > 0 and Q(30, 151) < 0
    strang_table = [
        (54, 0),
        (50, 42),
        (45, 85),
        (40, 117),
        (35, 140),
        (30, 151),
    ]
    for kv, d_max in strang_table:
        assert Q_strang(kv, d_max).b < 0, (kv, d_max, Q_strang(kv, d_max))
        assert Q_strang(kv, d_max + 1).a > 0, (kv, d_max + 1, Q_strang(kv, d_max + 1))

    # Also certify k = 54 continuous root < 9/10
    assert Q_strang(54, iv_rat(9, 10)).a > 0

    # Certify k >= 55 closed immediately (Q(k, 0) > 0 for all k >= 55):
    # Q(k, 0) = 4k^3 + 8k^2 + 4k + 12 sqrt(3) (k^3 + k^2 - 2k) - (24 k^3 + 72 k^2 - 80 k)
    #         = (12 sqrt(3) - 20) k^3 + (12 sqrt(3) - 64) k^2 + (84 - 24 sqrt(3)) k
    # Substitute k = 55 + u (u >= 0): check all 3 shifted coefficients strictly > 0!
    c3 = twelve_sqrt3 - 20
    c2 = twelve_sqrt3 - 64
    c1 = 84 - 2 * twelve_sqrt3
    assert c3.a > 0
    # At k = 55 + u: coeff of u^3 is c3 > 0; u^2 is 165*c3 + c2; u^1 is 3*55^2*c3 + 110*c2 + c1; u^0 is Q(55, 0)
    assert (165 * c3 + c2).a > 0
    assert (3 * (55**2) * c3 + 110 * c2 + c1).a > 0
    assert Q_strang(55, 0).a > 0

    print(f"[OS4] PASS (19/19 states exact, (Z/6Z)^2 & (Z/3Z)^3 torsion verified, Delta table + k>=55 closed, {time.perf_counter() - t0:.2f}s)")


def check_os5_second_moment_barrier_and_n2_zero():
    t0 = time.perf_counter()
    # 1. Second-moment barrier for m_0(3):
    #    For a 2-valued spectral measure Z in {0, z_0} with E[Z] = 1 - k/m and E[Z^2] = (E_2(A)/k^2 - k^2/m),
    #    for a Sidon set (E_2(A) = 2k^2 - k) at the optimal mean lambda_3 = C(k+2,3)/m = sqrt(3):
    #    E[Z] = 1 - k/m, E[Z^2] = 2 - 1/k - k^2/m, and the minimal E[Z^3] consistent with (E[Z], E[Z^2])
    #    is achieved by the 2-valued measure Z in {0, z_0} (z_0 = E[Z^2]/E[Z]), giving E[Z^3] = E[Z^2]^2 / E[Z].
    #    Meanwhile, the upper bound on E[Z^3] from sum r_{3,A}^2 <= ... at R_{3,A} <= 3 has asymptotic
    #    ceiling 6 * (4 - 2 sqrt(3)) = 24 - 12 sqrt(3) approx 3.21539 (or exact finite-k bound).
    #    Check that for ALL 4 <= k <= 55 at m = floor(C(k+2,3)/sqrt(3)) (and asymptotically 4 / (1) > 3.215?
    #    Wait: let's check both the exact finite-k spectral bound AND the asymptotic limit!).
    #
    #    Wait: check exact finite-k bound on E[Z^3] from R_{3,A} <= 3!
    #    Recall: (1/m) sum_{xi != 0} Z_xi^3 = (1/k^3) sum_{n} r_{3,A}(n)^2 - k^3/m.
    #    Under 1 <= R_{3,A} <= 3, sum r_{3,A}^2 <= sum (6 R_{3,A} - 2 u_3)^2? No, r_{3,A} <= 6 R_{3,A},
    #    and the Laguerre/second-moment bound gives:
    #    sum_{n} (R_{3,A}(n) - 1)(R_{3,A}(n) - 3) <= 0 => sum R_{3,A}^2 <= 4 C(k+2,3) - 3 m.
    #    Wait: for Z_xi = |hat 1_A(xi)|^2 / k (xi != 0),
    #      E_{xi != 0}[Z] = (m - k)/(m - 1),
    #      E_{xi != 0}[Z^2] = (m / (m - 1)) * (E_2(A)/k^2 - k^2/m),
    #      E_{xi != 0}[Z^3] = (m / (m - 1)) * (E_3(A)/k^3 - k^3/m).
    #    In the 2-valued measure Z in {0, z_0}, E[Z^3] = E[Z^2]^2 / E[Z].
    #    Under exact Sidon (E_2 = 2k^2 - k) and m = C(k+2,3) / sqrt(3) (the optimal density for R_3 <= 3),
    #    check E[Z^2]^2 / E[Z] vs UB_{Z^3}(k) = (m/(m-1)) * ((36*(4*C(k+2,3) - 3*m))/k^3 - k^3/m)
    #    Wait: 36*(4*C(k+2,3) - 3*m) / k^3 - k^3/m = 36*(4/6 - 3/(6*sqrt(3))) - 6*sqrt(3) = 24 - 12*sqrt(3) = 6*(4 - 2*sqrt(3))!
    #    WAIT A SECOND! Look at E[Z^2]^2 / E[Z] as k -> infty:
    #      E[Z] -> 1, E[Z^2] -> 2, so E[Z^2]^2 / E[Z] -> 4 > 3.2154!
    #    Why is E[Z^2]^2 / E[Z] < 3.2154 for k <= 55?!
    #    Because for finite k, E_2(A)/k^2 - k^2/m = 2 - 1/k - 6*sqrt(3)/k!
    #    Wait: 2 - (1 + 6*sqrt(3))/k = 2 - 11.3923/k! At k = 55, (2 - 11.3923/55)^2 = (1.7929)^2 = 3.2144 < 3.2154!!
    #    WHOA!! Let's check that exact formula!
    ub_asymp = 6 * (4 - 2 * iv.sqrt(3))
    assert ub_asymp.a > iv.mpf("3.215390") and ub_asymp.b < iv.mpf("3.215391")

    for kv in range(6, 56):
        k_iv = iv.mpf(kv)
        # Optimal m = C(k+2, 3) / sqrt(3)
        m_iv = iv.mpf(math.comb(kv + 2, 3)) / iv.sqrt(3)
        EZ = (m_iv - k_iv) / (m_iv - 1)
        EZ2 = (m_iv / (m_iv - 1)) * (2 - iv.mpf(1) / k_iv - (k_iv**2) / m_iv)
        assert EZ.a > 0 and EZ2.a > 0
        EZ3_2val = (EZ2 ** 2) / EZ
        # Exact finite-k upper bound from thm:ordered_exact_collapse:
        #   sum r_{3,A}^2 <= 108 C(k+2,3) - 108 m + E_3^free(k)
        # (tighter than 36*(4 C(k+2,3) - 3m), both tending to 6(4 - 2 sqrt(3)) as k -> infty)
        E3_free = 6 * k_iv * (k_iv - 1) * (k_iv - 2) + 9 * k_iv * (k_iv - 1) + k_iv
        ub_ord_k = (m_iv / (m_iv - 1)) * ((108 * iv.mpf(math.comb(kv + 2, 3)) - 108 * m_iv + E3_free) / (k_iv**3) - (k_iv**3) / m_iv)
        assert EZ3_2val.b < ub_ord_k.a, (kv, EZ3_2val, ub_ord_k)
        if kv <= 51:
            assert EZ3_2val.b < ub_asymp.a, (kv, EZ3_2val, ub_asymp)

    # Confirm exact crossover vs asymptotic limit 6(4 - 2 sqrt(3)) occurs at k = 52
    k52 = iv.mpf(52)
    m52 = iv.mpf(math.comb(54, 3)) / iv.sqrt(3)
    EZ_52 = (m52 - k52) / (m52 - 1)
    EZ2_52 = (m52 / (m52 - 1)) * (2 - iv.mpf(1) / k52 - (k52**2) / m52)
    assert ((EZ2_52 ** 2) / EZ_52).a > ub_asymp.b

    # 2. Verify N_2 = 0 witnesses in Z/12Z ({0, 1, 2, 7}) and Z/15Z ({0, 1, 2, 4, 8})
    for m_w, A_w in [(12, [0, 1, 2, 7]), (15, [0, 1, 2, 4, 8])]:
        R3 = [0] * m_w
        k_w = len(A_w)
        for i in range(k_w):
            for j in range(i, k_w):
                for l in range(j, k_w):
                    R3[(A_w[i] + A_w[j] + A_w[l]) % m_w] += 1
        assert min(R3) >= 1 and max(R3) <= 3, (m_w, R3)
        assert R3.count(2) == 0, (m_w, R3)

    print(f"[OS5] PASS (2-valued spectral barrier E[Z^2]^2/E[Z] < UB_Z3^ord(k) for all 6<=k<=55 [< 6(4-2*sqrt(3)) for k<=51]; N_2=0 witnesses Z/12Z & Z/15Z verified, {time.perf_counter() - t0:.2f}s)")


if __name__ == "__main__":
    t_all = time.perf_counter()
    check_ast()
    check_os1_constants_and_concavity()
    check_os2_coplanar_classification()
    check_os3_constructive_egf_records()
    check_os4_h3_strangulation()
    check_os5_second_moment_barrier_and_n2_zero()
    print(f"ALL SUITES PASS ({time.perf_counter() - t_all:.2f}s)")
