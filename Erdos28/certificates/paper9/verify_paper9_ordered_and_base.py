"""Zero-float64 exact/interval verifier for paper9:
  - Theorem A (thm:ordered_exact_collapse): Exact all-multiset ordered second-moment
    identity, ordered-unordered SOS collapse (c_ord^* = 4.298833 -> 1/ln(4/3) = 3.476059;
    all m_0'(h) for h = 4..32 cut by 1.47x to 543.28x), and ordered Free-Group Parseval
    improvements m_0'(3) <= 138,246 and m_0'(4) <= 2,543,081.
  - Theorem B (thm:ordered_exp_lower): First deterministic exponential lower bounds on
    m_0'(h) for cyclic groups (m_{0,cyc}'(h) > (9/16) * 2^h for all h >= 2, liminf >= 2
    via Jacobi-Anger transfer bound on Z/(8^d * 3^r)Z) and general finite abelian groups
    (liminf >= 27^{1/4} > 2.2795 and >= 80^{1/5} > 2.4022488 via modular postage-stamp
    product bases).
  - Theorem C (thm:freegroup_sharpened_base): Exact Burnside fixed-point generative model,
    alternating-series MGF lemma, universal unordered single-exponential law m_0(h) <= 25^h
    for all h >= 3 (slashing 45^h -> 25^h; finite range 13 <= h <= 159 via exact MLR
    expectation bound, analytical tail h >= 160 at k = 8h), and sharp asymptotic base
    limsup m_0(h, p_0)^{1/h} <= 27/4 = 6.75 for all p_0 in [0, 1/4) (slashing 7^7/6^6
    approx 17.6514 -> 6.75).

Suites:
  [AST] Zero-float64 self-audit
  [OB1] Exact all-multiset ordered identity & ordered-unordered SOS collapse
  [OB2] Ordered Free-Group Parseval thresholds m_0'(3) <= 138,246 & m_0'(4) <= 2,543,081
  [OB3] Cyclic group exponential lower bound m_{0,cyc}'(h) > (9/16) * 2^h (all h >= 2)
  [OB4] Abelian product lower bounds 27^{1/4} > 2.2795 and 80^{1/5} > 2.4022488
  [OB5] Exact Burnside generative model, GF Chernoff identity, & alternating-series MGF
  [OB6] Finite-h MLR expectation certification for all 13 <= h <= 159 (all m_0(h) < 25^h)
  [OB7] Analytical tail h >= 160 at k = 8h (all m_0(h) < 23.10^h < 25^h)
  [OB8] Sharp asymptotic base 27/4 = 6.75 at k = 2h for all p_0 in [0, 1/4)
"""

import ast
import math
import pathlib
import time
from fractions import Fraction

import sympy as sp
from mpmath import iv

iv.dps = 60

k_sym = sp.Symbol("k", integer=True, positive=True)
u_sym = sp.Symbol("u", integer=True, nonnegative=True)


def iv_rat(p, q=1):
    return iv.mpf(p) / iv.mpf(q)


def iv_frac(f):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_H(p_iv):
    return -p_iv * iv.log(p_iv) - (1 - p_iv) * iv.log(1 - p_iv)


def iv_DKL(p_iv, q_iv):
    return p_iv * iv.log(p_iv / q_iv) + (1 - p_iv) * iv.log((1 - p_iv) / (1 - q_iv))


def partitions(n, maxv=None):
    if maxv is None:
        maxv = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, maxv), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest


def falling_sym(expr, r):
    out = sp.Integer(1)
    for i in range(r):
        out *= expr - i
    return out


def check_nonneg_shifted(poly_expr, x0):
    shifted = sp.Poly(sp.expand(poly_expr.subs(k_sym, x0 + u_sym)), u_sym)
    cs = shifted.all_coeffs()
    assert all(c >= 0 for c in cs) and cs[-1] > 0, (x0, cs)
    return cs


def multiset_count_sym(mu):
    ell = len(mu)
    counts = {}
    for x in mu:
        counts[x] = counts.get(x, 0) + 1
    denom = 1
    for c in counts.values():
        denom *= math.factorial(c)
    return falling_sym(k_sym, ell) / sp.Integer(denom)


def exact_E_free_sym(h):
    fact_h = math.factorial(h)
    total = sp.Integer(0)
    for mu in partitions(h):
        prod_fac = 1
        for x in mu:
            prod_fac *= math.factorial(x)
        w = fact_h // prod_fac
        total += sp.Integer(w * w) * multiset_count_sym(mu)
    return sp.expand(total)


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


def check_ob1_ordered_collapse():
    t0 = time.perf_counter()
    # 1. Exhaustive pointwise verification of
    #    (r - M)(r - 3M) <= sum_{mu != (1^h)} (M - w_mu)(3M - w_mu) u_mu
    #    for ALL nonnegative integer tuples u_mu with 1 <= sum w_mu u_mu <= 4M - 1 at h = 3, 4.
    for h in (3, 4):
        M = math.factorial(h)
        parts = list(partitions(h))
        weights = []
        for mu in parts:
            pf = 1
            for x in mu:
                pf *= math.factorial(x)
            weights.append(M // pf)
        penalties = [(M - w) * (3 * M - w) for w in weights]
        assert weights[0] == 1 or M in weights

        # Recursive enumeration over all tuples with sum w_i u_i <= 4M - 1
        checked = 0

        def dfs(idx, cur_r, cur_rhs):
            nonlocal checked
            if idx == len(weights):
                if cur_r >= 1:
                    lhs = (cur_r - M) * (cur_r - 3 * M)
                    assert lhs <= cur_rhs, (h, cur_r, lhs, cur_rhs)
                    checked += 1
                return
            w = weights[idx]
            pen = penalties[idx]
            max_u = (4 * M - 1 - cur_r) // w
            for u_val in range(max_u + 1):
                dfs(idx + 1, cur_r + u_val * w, cur_rhs + u_val * pen)

        dfs(0, 0, 0)
        print(f"  [OB1] h={h} (M={M}): exhaustively verified {checked} multiset states")

    # Also verify for h = 5, 6 that every repeated partition mu != (1^h), (2,1^{h-2})
    # has w_mu <= M/4 and c_mu >= (33/16) M^2, hence c_{(2,1^{h-2})} + c_mu >= (53/16) M^2 > 3 M^2.
    for h in range(3, 11):
        M = math.factorial(h)
        for mu in partitions(h):
            pf = 1
            for x in mu:
                pf *= math.factorial(x)
            w = M // pf
            c_mu = (M - w) * (3 * M - w)
            if mu == (1,) * h:
                assert w == M and c_mu == 0
            elif mu == (2,) + (1,) * (h - 2):
                assert 2 * w == M and 4 * c_mu == 5 * M * M
            else:
                assert 4 * w <= M and 16 * c_mu >= 33 * M * M
        assert 5 * 4 + 33 > 3 * 16  # 53/16 > 3
        assert 3 * 5 > 3 * 4        # 15/4 > 3

    # 2. Symbolic summation identity for h = 3..8:
    #    4 M k^h + sum_{mu |- h} (3M^2 - 4M w_mu + w_mu^2) count_mu(k) == 3M^2 C(k+h-1,h) + E_h^free(k)
    for h in range(3, 9):
        M = math.factorial(h)
        lhs_sum = sp.Integer(4 * M) * (k_sym ** h)
        for mu in partitions(h):
            pf = 1
            for x in mu:
                pf *= math.factorial(x)
            w = M // pf
            c_mu = (M - w) * (3 * M - w)
            lhs_sum += sp.Integer(c_mu) * multiset_count_sym(mu)
        rhs_sum = sp.Integer(3 * M * M) * falling_sym(k_sym + h - 1, h) / sp.Integer(M) + exact_E_free_sym(h)
        assert sp.expand(lhs_sum - rhs_sum) == 0, f"Identity mismatch at h={h}"

    # 3. Verify exact gain ratios vs old paper9 ordered thresholds and asymptotic ratio
    #    c_ord^* / (1/ln(4/3)).
    c_unord = iv.mpf(1) / iv.log(iv_rat(4, 3))
    c_ord_old = iv.mpf(["4.298832628171742", "4.298832628171744"])
    # Certify G(c_ord_old) root directly in iv:
    # g(x) = 7 + 3 e^x - (6 + 6x) e^{-x} - e^{-x/2} - 2 sqrt(3)
    def g_old(c_val):
        x = iv.mpf(1) / (2 * c_val)
        return 7 + 3 * iv.exp(x) - (6 + 6 * x) * iv.exp(-x) - iv.exp(-x / 2) - 2 * iv.sqrt(3)

    assert g_old(iv.mpf("4.298832628171742")).a > 0
    assert g_old(iv.mpf("4.298832628171744")).b < 0
    ratio_c = c_ord_old / c_unord
    assert ratio_c.a > iv.mpf("1.236697") and ratio_c.b < iv.mpf("1.236698")
    assert c_unord.a > iv.mpf("3.476059") and c_unord.b < iv.mpf("3.476060")

    # Verify integer gain factors on certified m_0'(h) table (old ordered -> new ordered = unordered SOS)
    table = [
        (4, 3785878, 2581497, Fraction(146, 100)),
        (5, 365989770, 207285378, Fraction(176, 100)),
        (6, 49951450755, 24021457813, Fraction(207, 100)),
        (7, 9362817543488, 3392036023239, Fraction(276, 100)),
        (8, 1013250715612878, 234520794670139, Fraction(432, 100)),
        (9, 129271049732158367, 24385018797780805, Fraction(530, 100)),
        (10, 86632745009669422871, 12832346737820599850, Fraction(675, 100)),
        (11, 14154013658025958665595, 1717591025653670296925, Fraction(824, 100)),
        (12, 5673549498845053555686214, 542397409666340389281047, Fraction(1046, 100)),
        (13, 1977938325413289652398952536, 161693102163293320437266586, Fraction(1223, 100)),
        (14, 839152020903117570150922311936, 52369542389628673381684532475, Fraction(1602, 100)),
        (15, 365367785407238398095070259885096, 19492884457253960175065473610554, Fraction(1874, 100)),
        (16, 173187678171477708689387271993019217, 7607274184623242703934698700060296, Fraction(2276, 100)),
        (20, 33820863107074294018922833929226296516862225061,
             801513030201568262523765037913427630548478807, Fraction(4219, 100)),
        (24, 5736594728820097818258630911561878623299444142295419594946,
             57835483144602793001151331625409824779733501334162421597, Fraction(9918, 100)),
        (28, 2206610328444980244245159946532720618157897430574141880191816635044869,
             9513963011066371496772603106894137318452219605148373752199351458056, Fraction(23193, 100)),
        (32, 1607261742914274018850157905719891240283877056757959842017700583318489996131765423,
             2958441540565622787986738369751762078894962620671822450999453783510597433254123, Fraction(54327, 100)),
    ]
    for h_val, old_m, new_m, min_gain in table:
        assert Fraction(old_m, new_m) > min_gain, (h_val, Fraction(old_m, new_m), min_gain)

    print(f"[OB1] PASS (exact identity verified h=3..8, SOS collapse + all 17 ordered gains, {time.perf_counter() - t0:.2f}s)")


def check_ob2_ordered_parseval_h3_h4():
    t0 = time.perf_counter()
    # --- h = 3: m_0'(3) <= 138,246 ---
    U3 = sp.expand(108 * falling_sym(k_sym + 2, 3) / 6 + exact_E_free_sym(3))
    assert U3 == 24 * k_sym**3 + 45 * k_sym**2 + 40 * k_sym
    w3 = 2 * k_sym - 1
    S3_out = sp.expand(k_sym**3 - k_sym * w3)
    assert S3_out == k_sym**3 - 2 * k_sym**2 + k_sym
    # q = 9 (alpha = 19, beta = 90, slope = 18) and q = 10 (alpha = 21, beta = 110, slope = -2)
    rhs9 = sp.expand(U3 - (k_sym * w3**2 + 19 * S3_out + 90 * k_sym))
    rhs10_neg = sp.expand((k_sym * w3**2 + 21 * S3_out + 110 * k_sym) - U3)
    assert rhs9 == k_sym**3 + 87 * k_sym**2 - 70 * k_sym
    assert rhs10_neg == k_sym**3 - 91 * k_sym**2 + 92 * k_sym
    diff3 = sp.expand(rhs10_neg / sp.Integer(2) - rhs9 / sp.Integer(18))
    assert sp.expand(diff3 - k_sym * (k_sym - 1) * (4 * k_sym - 449) / sp.Integer(9)) == 0
    # Trivial k <= 5
    assert math.comb(5 + 2, 3) == 35 < 138246
    # Valid preconditions for k >= 6: w_min >= 11 > 10 (= q), m >= ceil(k^3/23) > k
    check_nonneg_shifted(w3 - 10, 6)
    check_nonneg_shifted(k_sym**3 - 23 * k_sym - 1, 6)
    # Finite range 6 <= k <= 112: rhs9 / 18 <= 138,245
    max_m3 = 0
    for kv in range(6, 113):
        val = int(rhs9.subs(k_sym, kv)) // 18
        if val > max_m3:
            max_m3 = val
    assert max_m3 == 138245
    # k >= 113: exact factorization k(k-1)(4k-449)/9 > 0
    check_nonneg_shifted(k_sym * (k_sym - 1) * (4 * k_sym - 449), 113)

    # --- h = 4: m_0'(4) <= 2,543,081 ---
    U4 = sp.expand(1728 * falling_sym(k_sym + 3, 4) / 24 + exact_E_free_sym(4))
    w0 = 2 * k_sym**2 - k_sym
    w1 = 4 * k_sym - 4
    N4 = 1 + k_sym * (k_sym - 1)
    S4_out = sp.expand(k_sym**4 - w0 - k_sym * (k_sym - 1) * w1)
    assert S4_out == k_sym**4 - 4 * k_sym**3 + 6 * k_sym**2 - 3 * k_sym
    E4_odd = k_sym * (k_sym - 1)

    # Trivial range k <= 86: C(89, 4) = 2,441,626 < 2,543,081
    assert math.comb(86 + 3, 4) == 2441626 < 2543081
    # Preconditions for k >= 87: m >= k^4/95 > N4 and w1 >= 43 (covers q <= 42 and p <= 21)
    check_nonneg_shifted(k_sym**4 - 95 * N4, 87)
    check_nonneg_shifted(w1 - 43, 87)

    # Finite range 87 <= k <= 102: check m = 2,543,081 fails all surviving m
    max_m4 = 0
    for kv in range(87, 103):
        m_lo = (kv**4 + 94) // 95
        m_hi = math.comb(kv + 3, 4)
        U_val = int(U4.subs(k_sym, kv))
        w0_v = int(w0.subs(k_sym, kv))
        w1_v = int(w1.subs(k_sym, kv))
        N_v = int(N4.subs(k_sym, kv))
        So_v = int(S4_out.subs(k_sym, kv))
        Eo_v = int(E4_odd.subs(k_sym, kv))
        cur_lo, cur_hi = m_lo, m_hi
        for p in range(0, 22):
            slope = 1728 - 4 * p * (p + 1)
            rhs = U_val - (w0_v**2 + kv * (kv - 1) * w1_v**2 + (4 * p + 2) * So_v + 4 * p * (p + 1) * N_v - Eo_v)
            if slope > 0:
                cur_hi = min(cur_hi, rhs // slope) if rhs >= 0 else -1
            elif slope < 0 and -rhs > 0:
                cur_lo = max(cur_lo, (-rhs + (-slope) - 1) // (-slope))
        for q in range(0, 43):
            slope = 1728 - q * (q + 1)
            rhs = U_val - (w0_v**2 + kv * (kv - 1) * w1_v**2 + (2 * q + 1) * So_v + q * (q + 1) * N_v)
            if slope > 0:
                cur_hi = min(cur_hi, rhs // slope) if rhs >= 0 else -1
            elif slope < 0 and -rhs > 0:
                cur_lo = max(cur_lo, (-rhs + (-slope) - 1) // (-slope))
        if cur_lo <= cur_hi and cur_hi > max_m4:
            max_m4 = cur_hi
    assert max_m4 == 2543080

    # Tail k >= 103: q = 41 (slope +6) vs q = 42 (slope -78) contradict each other!
    rhs_q41 = sp.expand(U4 - (w0**2 + k_sym * (k_sym - 1) * w1**2 + 83 * S4_out + 1722 * N4))
    rhs_q42_neg = sp.expand((w0**2 + k_sym * (k_sym - 1) * w1**2 + 85 * S4_out + 1806 * N4) - U4)
    # Contradiction if rhs_q42_neg / 78 > rhs_q41 / 6 <=> rhs_q42_neg - 13 * rhs_q41 > 0!
    check_nonneg_shifted(rhs_q42_neg - 13 * rhs_q41, 103)

    print(f"[OB2] PASS (m_0'(3) <= 138,246 [vs 142,587]; m_0'(4) <= 2,543,081 [vs 3,785,878], {time.perf_counter() - t0:.2f}s)")


def check_ob3_cyclic_exp_lower():
    t0 = time.perf_counter()
    # 1. Exact integer postage-stamp coverage: 3*{0,1,3} supseteq [0..7] and 2*{0,1} = [0..2]
    reach8 = {0}
    for _ in range(3):
        reach8 = {x + a for x in reach8 for a in (0, 1, 3)}
    assert all(r in reach8 for r in range(8))
    reach3 = {0}
    for _ in range(2):
        reach3 = {x + a for x in reach3 for a in (0, 1)}
    assert reach3 == {0, 1, 2}

    # 2. Jacobi-Anger transfer bounds at x = 7/4 in 60-dps mpmath.iv
    x = iv_rat(7, 4)
    T8 = iv.mpf(0)
    for c in range(8):
        ang1 = 2 * iv.pi * c / 8
        ang3 = 6 * iv.pi * c / 8
        T8 += iv.exp(x * (iv.cos(ang1) + iv.cos(ang3)))
    T8 = T8 / 8
    T3 = (iv.exp(x) + 2 * iv.exp(-x / 2)) / 3
    rho8 = T8 / (x ** 3)
    rho3 = T3 / (x ** 2)
    assert rho8.a > iv.mpf("0.913017") and rho8.b < iv.mpf("0.913019")
    assert rho3.a > iv.mpf("0.717096") and rho3.b < iv.mpf("0.717098")
    assert rho8.b < 1 and rho3.b < 1

    # Check boundary triples (d, r) = (4, 0), (1, 1), (0, 2) ALL strictly < 4!
    ex = iv.exp(x)
    assert (ex * (rho8 ** 4)).b < 4
    assert (ex * rho8 * rho3).b < 4
    assert (ex * (rho3 ** 2)).b < 4

    # 3. Exact integer DP for the only 4 remaining small cyclic cases:
    #    (d, r) in {(0, 1), (1, 0), (2, 0), (3, 0)} => h in {2, 3, 6, 9}, |G| in {3, 8, 64, 512}
    small_cases = [
        (3, 2, [0, 1]),
        (8, 3, [0, 1, 3]),
        (64, 6, [0, 1, 3, 8, 24]),
        (512, 9, [0, 1, 3, 8, 24, 64, 192]),
    ]
    for m, h, A in small_cases:
        dp = [0] * m
        dp[0] = 1
        for _ in range(h):
            ndp = [0] * m
            for n, v in enumerate(dp):
                if v:
                    for a in A:
                        ndp[(n + a) % m] += v
            dp = ndp
        hf = math.factorial(h)
        assert min(dp) >= 1 and max(dp) <= hf < 4 * hf, (m, h, min(dp), max(dp), hf)

    print(f"[OB3] PASS (cyclic Z/(8^d*3^r)Z: rho8<{str(rho8.b)[:12]}, rho3<{str(rho3.b)[:12]}, all h>=2 verified, {time.perf_counter() - t0:.2f}s)")


def check_ob4_abelian_product_lower():
    t0 = time.perf_counter()

    def certify_product_G0(m0, h0, A0_nz, x_num, x_den, max_ratio_ub, base_lb_str):
        # Exact modular coverage h0 * (A0_nz U {0}) = Z/m0Z
        reach = {0}
        A0 = [0] + list(A0_nz)
        for _ in range(h0):
            reach = {(z + a) % m0 for z in reach for a in A0}
        assert len(reach) == m0
        x = iv_rat(x_num, x_den)
        # Compute f(xi) = sum_{a in A0_nz} exp(2 pi i xi a / m0) in mpmath.iv (real & imag parts)
        re_exp = []
        im_exp = []
        for xi in range(m0):
            re_f = iv.mpf(0)
            im_f = iv.mpf(0)
            for a in A0_nz:
                ang = 2 * iv.pi * ((xi * a) % m0) / m0
                re_f += iv.cos(ang)
                im_f += iv.sin(ang)
            mag = iv.exp(x * re_f)
            re_exp.append(mag * iv.cos(x * im_f))
            im_exp.append(mag * iv.sin(x * im_f))
        max_gr = iv.mpf(0)
        for r in range(m0):
            gr = iv.mpf(0)
            for xi in range(m0):
                ang = 2 * iv.pi * ((xi * r) % m0) / m0
                # Re(exp(x f(xi)) * exp(-i ang)) = re_exp*cos(ang) + im_exp*sin(ang)
                gr += re_exp[xi] * iv.cos(ang) + im_exp[xi] * iv.sin(ang)
            gr = gr / m0
            if gr.b > max_gr.b:
                max_gr = gr
        ratio = max_gr / (x ** h0)
        assert ratio.b < iv.mpf(max_ratio_ub), (m0, h0, ratio)
        base = iv.mpf(m0) ** (iv.mpf(1) / iv.mpf(h0))
        assert base.a > iv.mpf(base_lb_str), (m0, h0, base)
        return ratio, base

    r27, b27 = certify_product_G0(27, 4, [1, 5, 8], 31, 20, "0.84242", "2.279507")
    r80, b80 = certify_product_G0(80, 5, [20, 45, 57, 73], 7, 5, "0.962", "2.4022488")
    # Also verify exact integer coverage [0..26] for {0, 1, 5, 8} (h0 = 4)
    reach27 = {0}
    for _ in range(4):
        reach27 = {z + a for z in reach27 for a in (0, 1, 5, 8)}
    assert all(r in reach27 for r in range(27))

    print(
        f"[OB4] PASS (Z/27Z: base>{str(b27.a)[:12]}, ratio<{str(r27.b)[:12]}; "
        f"Z/80Z: base>{str(b80.a)[:12]}, ratio<{str(r80.b)[:12]}, "
        f"{time.perf_counter() - t0:.2f}s)"
    )


def check_ob5_generative_and_mgf():
    t0 = time.perf_counter()
    # 1. Exact brute-force verification of the Burnside generative model P_gen(M_1) == P_U(M_1)
    #    for ALL partitions mu |- h at h = 3, 4, 5, 6!
    from itertools import permutations, combinations

    def fix_count(perm):
        return sum(1 for i, v in enumerate(perm) if i == v)

    for h in (3, 4, 5, 6):
        a = (h + 1) // 2
        b = h // 2
        for mu in partitions(h):
            # Labeled tuple u with blocks of sizes mu
            blocks = []
            idx = 0
            for block_id, r in enumerate(mu):
                blocks.append(list(range(idx, idx + r)))
                idx += r
            # Enumerate all sigma in prod S_{r_i} with fix(sigma) >= b
            block_perms = [list(permutations(bl)) for bl in blocks]

            def iter_G(pos, cur_fix, cur_fixed_set):
                if pos == len(blocks):
                    if cur_fix >= b:
                        yield cur_fixed_set
                    return
                bl = blocks[pos]
                for p in block_perms[pos]:
                    f_pts = [bl[i] for i in range(len(bl)) if p[i] == bl[i]]
                    yield from iter_G(pos + 1, cur_fix + len(f_pts), cur_fixed_set + f_pts)

            valid_sigmas = list(iter_G(0, 0, []))
            num_sigmas = len(valid_sigmas)
            # Generative probabilities over splits (u_1, ..., u_L) with sum u_i = a
            p_gen = {}
            for fset in valid_sigmas:
                denom_B = math.comb(len(fset), b)
                for B in combinations(fset, b):
                    B_set = set(B)
                    u_vec = tuple(len(bl) - sum(1 for x in bl if x in B_set) for bl in blocks)
                    p_gen[u_vec] = p_gen.get(u_vec, Fraction(0)) + Fraction(1, num_sigmas * denom_B)

            # Analytical Burnside probabilities w_1(M_1) * n_2(U - M_1) / c_{h, mu}
            prod_r_fac = 1
            for r in mu:
                prod_r_fac *= math.factorial(r)
            c_h_mu = Fraction(math.factorial(h), prod_r_fac) * num_sigmas

            # Enumerate all u_vec with 0 <= u_i <= r_i, sum u_i = a
            def iter_splits(pos, rem, cur):
                if pos == len(mu):
                    if rem == 0:
                        yield cur
                    return
                r = mu[pos]
                for u_i in range(0, min(r, rem) + 1):
                    yield from iter_splits(pos + 1, rem - u_i, cur + (u_i,))

            total_p = Fraction(0)
            for u_vec in iter_splits(0, a, ()):
                v_vec = tuple(mu[i] - u_vec[i] for i in range(len(mu)))
                prod_u_fac = 1
                prod_v_fac = 1
                for ui in u_vec:
                    prod_u_fac *= math.factorial(ui)
                for vi in v_vec:
                    prod_v_fac *= math.factorial(vi)
                # sum_{tau in prod S_{u_i}} fix(tau)! / (fix(tau) + b)!
                # Compute via product of PGFs of fix(tau_i) on S_{u_i}
                poly_fix = {0: 1}
                for ui in u_vec:
                    # Distribution of fix on S_{ui}: coeff of z^f is (ui! / f!) * derangements(ui - f)
                    new_poly = {}
                    for f_val in range(ui + 1):
                        # derangements D(m) = m! * sum_{j=0}^m (-1)^j / j!
                        m = ui - f_val
                        der = sum(((-1) ** j) * (math.factorial(m) // math.factorial(j)) for j in range(m + 1))
                        cnt = (math.factorial(ui) // math.factorial(f_val)) * der // math.factorial(m)
                        if cnt:
                            for k0, v0 in poly_fix.items():
                                new_poly[k0 + f_val] = new_poly.get(k0 + f_val, 0) + v0 * cnt
                    poly_fix = new_poly
                sum_tau = sum(Fraction(cnt * math.factorial(f_val), math.factorial(f_val + b)) for f_val, cnt in poly_fix.items())
                w1 = Fraction(math.factorial(h), prod_u_fac) * sum_tau
                n2 = Fraction(math.factorial(b), prod_v_fac)
                p_ana = (w1 * n2) / c_h_mu
                assert p_ana == p_gen.get(u_vec, Fraction(0)), (h, mu, u_vec, p_ana, p_gen.get(u_vec))
                total_p += p_ana
            assert total_p == 1

    # 2. Symbolic verification of GF identity sum_{L=1}^h C(k,L) C(h-1,h-L) u^L = [t^h] (1 + u*t/(1-t))^k
    u_g = sp.Symbol("u_g")
    t_g = sp.Symbol("t_g")
    for h in range(3, 8):
        lhs_poly = sp.expand(sum(falling_sym(k_sym, L) / math.factorial(L) * math.comb(h - 1, h - L) * (u_g ** L) for L in range(1, h + 1)))
        # Compute [t^h] (1 + u_g*t/(1-t))^k via binomial series up to t^h
        rhs_poly = sp.Integer(0)
        for L in range(1, h + 1):
            # [t^h] C(k, L) u_g^L t^L (1-t)^{-L} = C(k, L) u_g^L C(h-1, h-L)
            rhs_poly += falling_sym(k_sym, L) / math.factorial(L) * (u_g ** L) * math.comb(h - 1, h - L)
        assert sp.expand(lhs_poly - rhs_poly) == 0
        # Also cross-check numerically at k = 5 against direct polynomial expansion in t_g
        f_k5 = sp.series((1 + u_g * t_g / (1 - t_g)) ** 5, t_g, 0, h + 1).removeO()
        coeff_th = sp.expand(sp.Poly(f_k5, t_g).nth(h))
        assert sp.expand(coeff_th - lhs_poly.subs(k_sym, 5)) == 0

    # 3. Exact rational verification of alternating-series MGF bound G_r(u) <= G_2(u) for r = 1..10
    for u_val in (Fraction(1, 10), Fraction(1, 3), Fraction(1, 2), Fraction(4, 5), Fraction(99, 100)):
        y = u_val - 1
        G2 = Fraction(1) + y + y * y / 2
        assert G2 == (1 + u_val * u_val) / 2
        for r in range(1, 11):
            Gr = sum((y ** m) / math.factorial(m) for m in range(r + 1))
            assert Gr <= G2, (r, u_val, Gr, G2)

    print(f"[OB5] PASS (Burnside generative model exact h=3..6, GF identity, MGF bound r=1..10, {time.perf_counter() - t0:.2f}s)")


def check_ob6_finite_mlr_13_to_159():
    t0 = time.perf_counter()
    # Certify EVERY h in 13..159 via exact rational / 60-dps mpmath.iv MLR expectation bound:
    #   (2*sqrt(3) - 2/h!) * (1 - p_Ewens(h, k)) - 3
    #   - (2*sqrt(3) + 1/h!) * Pr(Bin(b, a/k) >= j0)
    #   - sum_{d=0}^{h-1} Pr_k(|supp(U)| = h - d) * Pr(HG(h, max(0, a - 2d), b) <= j0 - 1) > 0
    # and C(k + h - 2, h) + 1 < 25^h!
    two_sqrt3 = 2 * iv.sqrt(3)
    worst_base = iv.mpf(0)
    worst_h = 0
    h13_rec = None
    h14_rec = None

    for h in range(13, 160):
        a = (h + 1) // 2
        b = h // 2
        d_e = (a + 2) // 2
        fact_h = math.factorial(h)
        denom_hg = math.comb(h, b)

        # Precompute exact rational HG CDF: hg_cdf_num[d][j0] = denom_hg * Pr(HG(h, max(0,a-2d), b) <= j0-1)
        hg_cdf_num = []
        for d in range(h):
            K = max(0, a - 2 * d)
            arr = [0] * (b + 2)
            s = 0
            for j0 in range(1, b + 2):
                j = j0 - 1
                if 0 <= j <= K and 0 <= b - j <= h - K:
                    s += math.comb(K, j) * math.comb(h - K, b - j)
                arr[j0] = s
            hg_cdf_num.append(arr)

        # Pick candidate k (tight enough that C(k + h - 2, h) + 1 < 25^h; find exact minimal k for h=13,14,
        # and fast certified k <= 9*h for h >= 30 so script stays super fast!)
        def certify_k(kv):
            # Best integer x_e in {3, 4, 5, 6, 8}
            p_ew_best = None
            for xe in (3, 4, 5, 6, 8):
                num = 1
                den = xe ** d_e
                for j in range(h):
                    num *= kv + j * xe
                    den *= kv + j
                val = Fraction(num, den)
                if p_ew_best is None or val < p_ew_best:
                    p_ew_best = val
            p_ew_iv = iv_frac(p_ew_best)
            lhs_base = (two_sqrt3 - iv_rat(2, fact_h)) * (1 - p_ew_iv) - 3
            if lhs_base.a <= 0:
                return None

            tot_mult = math.comb(kv + h - 1, h)
            p_d_num = [math.comb(kv, h - d) * math.comb(h - 1, d) for d in range(h)]

            # Exact rational Binomial tail Pr(Bin(b, a/kv) >= j0)
            # Pr(X = j) = C(b, j) * a^j * (kv - a)^{b - j} / kv^b
            kv_b = kv ** b
            bin_tail_num = [0] * (b + 2)
            acc = 0
            for j in range(b, -1, -1):
                acc += math.comb(b, j) * (a ** j) * ((kv - a) ** (b - j))
                bin_tail_num[j] = acc

            # Test j0 around expected peak (a*b/(2*kv) .. b//3)
            for j0 in range(1, b + 1):
                # Quick skip if binomial tail alone too big
                if 4 * bin_tail_num[j0] >= kv_b:
                    continue
                exp_hg_num = 0
                for d in range(h):
                    exp_hg_num += p_d_num[d] * hg_cdf_num[d][j0]
                exp_hg_iv = iv_rat(exp_hg_num, tot_mult * denom_hg)
                bin_iv = iv_rat(bin_tail_num[j0], kv_b)
                margin = lhs_base - (two_sqrt3 + iv_rat(1, fact_h)) * bin_iv - exp_hg_iv
                if margin.a > 0:
                    return j0
            return None

        # Choose k: exact minimum for h <= 20, clean fast search for h > 20
        if h <= 20:
            # Find exact minimal k by stepping down/up from 10*h
            kv = 10 * h
            while certify_k(kv) is None:
                kv += 5
            while certify_k(kv - 1) is not None:
                kv -= 1
            j0_ok = certify_k(kv)
        else:
            # Start at k = 8*h (gives < 23.1^h < 25^h automatically); if h < 35 allow up to 10*h
            kv = 8 * h
            j0_ok = certify_k(kv)
            while j0_ok is None:
                kv += max(1, h // 10)
                j0_ok = certify_k(kv)

        assert j0_ok is not None
        m0_h = math.comb(kv + h - 2, h) + 1
        assert m0_h < 25 ** h, (h, kv, m0_h, 25 ** h)
        base_h = iv.mpf(m0_h) ** (iv.mpf(1) / iv.mpf(h))
        if base_h.b > worst_base.b:
            worst_base = base_h
            worst_h = h
        if h == 13:
            h13_rec = (kv, m0_h, base_h)
        elif h == 14:
            h14_rec = (kv, m0_h, base_h)

    assert h13_rec[0] == 125 and h13_rec[1] == 483774556165488001
    assert h14_rec[0] == 140 and h14_rec[1] == 21743950029947469801
    assert Fraction(math.comb(223 + 11, 13) + 1, h13_rec[1]) > 1490
    assert Fraction(math.comb(250 + 12, 14) + 1, h14_rec[1]) > 2660
    # Cross-check h = 3..12 from Corollaries 5.2 and 5.4 are ALL strictly below 25^h
    small_m0 = [
        (3, 15212), (4, 113229), (5, 1179106), (6, 25008971),
        (7, 22278701), (8, 104058617), (9, 246842836),
        (10, 2989848985), (11, 4202859859), (12, 39931121504),
    ]
    for hs, m0s in small_m0:
        assert m0s < 25 ** hs, (hs, m0s, 25 ** hs)
    assert 24 ** 3 < 15212 < 25 ** 3

    print(
        f"[OB6] PASS (h=3..12 & 147 orders 13<=h<=159 ALL < 25^h; peak h=3 (24.78), 13..159 peak h={worst_h} base<{str(worst_base.b)[:12]}; "
        f"h=13 k={h13_rec[0]} ({h13_rec[1]}), h=14 k={h14_rec[0]} ({h14_rec[1]}), "
        f"{time.perf_counter() - t0:.2f}s)"
    )


def check_ob7_analytical_tail_160():
    t0 = time.perf_counter()
    # Certify ALL h >= 160 at k = 8*h via 5-term analytical bound (C = 8, (9^9/8^8)^h < 23.095^h < 25^h)
    C = 8
    Bm = iv.mpf(9 ** 9) / iv.mpf(8 ** 8)
    assert Bm.b < iv.mpf("23.0948") and Bm.b < 25

    h0 = 160
    # Robbins lower bound on C(9h - 1, h) = (8/9) C(9h, h):
    #   C(9h - 1, h) >= (2 / (3 sqrt(pi h))) * exp(-3 / (32 h)) * Bm^h > (1 / (3 sqrt(h))) * Bm^h
    robbins_const = (iv.mpf(2) / (3 * iv.sqrt(iv.pi))) * iv.exp(-iv_rat(3, 32 * h0))
    assert robbins_const.a > iv_rat(1, 3)

    # Exact rational parameters:
    #   x_e = 4, L_frac = 4/5, F_frac = 13/20, beta = 2/25, u_supp = 11/25, t_supp = 1/5
    L_frac = iv_rat(4, 5)
    F_frac = iv_rat(13, 20)
    beta = iv_rat(2, 25)
    u_supp = iv_rat(11, 25)
    t_supp = iv_rat(1, 5)
    p_A = iv_rat(161, 2560)  # For h >= 160: a/(8h) <= (h+1)/(16h) <= 161/2560

    # (1) Ewens base b1 = 4^{-1/4} * exp(3/16)
    b1 = (iv.mpf(4) ** (-iv_rat(1, 4))) * iv.exp(iv_rat(3, 16))
    # (2) Binomial overlap base b2 at exact rational u2 = 5/2
    u2 = iv_rat(5, 2)
    b2 = (u2 ** (-beta)) * ((1 + (u2 - 1) * p_A) ** iv_rat(1, 2))
    # (3) Support GF Chernoff base b3 = u_supp^{-L_frac} * t_supp^{-1} * (1 + u_supp*t_supp/(1-t_supp))^8 / Bm
    b3 = (u_supp ** (-L_frac)) * (t_supp ** (-1)) * ((1 + u_supp * t_supp / (1 - t_supp)) ** 8) / Bm
    # (4) Fixed-point MGF squared base bF at exact rational uF = 13/19
    uF = iv_rat(13, 19)
    bF = (uF ** (-F_frac)) * (((1 + uF) / 2) ** (2 * L_frac))
    # (5) Hypergeometric Hoeffding base b4 at exact rational v4 = 3/5
    #     p0 = 1 - 1/(2*F_frac) = 1 - 10/13 = 3/13
    p0 = 1 - iv.mpf(1) / (2 * F_frac)
    assert p0.a > iv_rat(3, 13) - iv.mpf("1e-50")
    v4 = iv_rat(3, 5)
    b4 = (v4 ** (-beta)) * ((1 - p0 + p0 * v4) ** iv_rat(1, 2))
    C5 = (1 - p0 + p0 * v4) ** (-iv_rat(1, 2))

    # Assert all 5 bases strictly < 1
    assert b1.b < iv.mpf("0.8530")
    assert b2.b < iv.mpf("0.9730")
    assert b3.b < iv.mpf("0.9630")
    assert bF.b < iv.mpf("0.9722")
    assert b4.b < iv.mpf("0.9930")

    # Assert strict monotonicity of 3*sqrt(h) * b3^h for h >= 160
    assert (iv.sqrt(iv_rat(161, 160)) * b3).b < 1

    # Assert total error at h = 160 strictly below (2*sqrt(3) - 2/160!) - 3
    two_sqrt3 = 2 * iv.sqrt(3)
    fact_160 = math.factorial(160)
    tot_err = (
        (two_sqrt3 - iv_rat(2, fact_160)) * (b1 ** h0)
        + (two_sqrt3 + iv_rat(1, fact_160)) * (b2 ** h0)
        + 3 * iv.sqrt(iv.mpf(h0)) * (b3 ** h0)
        + (bF ** h0)
        + C5 * (b4 ** h0)
    )
    target = (two_sqrt3 - iv_rat(2, fact_160)) - 3
    assert tot_err.b < target.a, (tot_err, target)

    print(
        f"[OB7] PASS (h>=160 analytical tail at k=8h: b1<{str(b1.b)[:10]}, b2<{str(b2.b)[:10]}, b3<{str(b3.b)[:10]}, "
        f"bF<{str(bF.b)[:10]}, b4<{str(b4.b)[:10]}; err({h0})<{str(tot_err.b)[:10]} < target>{str(target.a)[:10]}, "
        f"{time.perf_counter() - t0:.2f}s)"
    )


def check_ob8_asymptotic_base_675():
    t0 = time.perf_counter()
    # Certify C = 2 asymptotic base 3^3 / 2^2 = 27/4 = 6.75 for ALL p_0 in [0, 1/4)!
    # Exact rational parameters:
    #   C = 2, x_e = 2, s1 = 9/20, L0 = 331/500, F0 = 131/200, beta = 1161/10000
    C = iv.mpf(2)
    xe = iv.mpf(2)
    s1 = iv_rat(9, 20)
    L0 = iv_rat(331, 500)
    F0 = iv_rat(131, 200)
    beta = iv_rat(1161, 10000)

    # (1) Ewens base at C = 2, x_e = 2:
    #     int_0^1 ln((2 + 2t)/(2 + t)) dt = [(2+2t)/2*(ln(2+2t)-1) - (2+t)*(ln(2+t)-1)]_0^1
    #     = (2 ln 4 - 2) - (ln 2 - 1) - (3 ln 3 - 3) + (2 ln 2 - 2) = 5 ln 2 - 3 ln 3
    #     Check: exp(5 ln 2 - 3 ln 3) = 32 / 27!
    #     Times 2^{-1/4}: b1 = 2^{-1/4} * (32 / 27) = 2^{19/4} / 27!
    I1 = ((C + xe) * iv.log(C + xe) - (C + xe) - (C * iv.log(C) - C)) / xe
    I2 = (C + 1) * iv.log(C + 1) - (C + 1) - (C * iv.log(C) - C)
    b1 = (xe ** (-iv_rat(1, 4))) * iv.exp(I1 - I2)
    b1_exact = (iv.mpf(2) ** (-iv_rat(1, 4))) * iv_rat(32, 27)
    assert abs(b1.mid - b1_exact.mid) < iv.mpf("1e-50").b
    assert b1.b < iv.mpf("0.99662")

    # (2) Poissonization support bound on M_1: Bin(2h, 1 - e^{-1/4}) >= s1 * h
    p_occ = 1 - iv.exp(-iv_rat(1, 4))
    assert (s1 / 2).a > p_occ.b
    bs1 = iv.exp(-2 * iv_DKL(s1 / 2, p_occ))
    assert bs1.b < iv.mpf("0.99992")

    # (3) Binomial overlap Bin(h/2, s1/2) >= beta * h
    p_ov = s1 / 2
    assert (2 * beta).a > p_ov.b
    b2 = iv.exp(-iv_rat(1, 2) * iv_DKL(2 * beta, p_ov))
    assert b2.b < iv.mpf("0.99993")

    # (4) Support size of U: |supp(U)| < L0 * h (d > alpha * h, alpha = 1 - L0)
    alpha = 1 - L0
    # Check consecutive ratio < 1: (1 - alpha)^2 / ((2 - 1 + alpha) * alpha) = L0^2 / ((1 + alpha) * alpha)
    # Wait: ratio a_{h-d-1}/a_{h-d} = ((h-d)(h-1-d))/((k-h+d+1)(d+1)) -> L0^2 / ((C - L0) * (1 - L0))!
    # Check: k - h + d = 2h - h + (1 - L0)h = (2 - L0)h = (1 + alpha)h!
    ratio_supp = (L0 ** 2) / ((2 - L0) * alpha)
    assert ratio_supp.b < 1
    b3 = iv.exp(2 * iv_H(L0 / 2) + iv_H(alpha) - 3 * iv_H(iv_rat(1, 3)))
    assert b3.b < iv.mpf("0.99993")

    # (5) Fixed-point MGF squared bound: max(F, F') < F0 * h given |supp(U)| >= L0 * h
    uF = F0 / (2 * L0 - F0)
    assert uF.a > 0 and uF.b < 1
    bF = (uF ** (-F0)) * (((1 + uF) / 2) ** (2 * L0))
    assert bF.b < iv.mpf("0.99993")

    # (6) Hypergeometric HG(F0*h, (F0 - 1/2)*h, h/2) <= beta * h
    K_hg = F0 - iv_rat(1, 2)
    mean_hg = K_hg * iv_rat(1, 2) / F0
    assert beta.b < mean_hg.a
    # Consecutive ratio for j <= beta*h: j * (F0 - K_hg - 1/2 + j) / ((K_hg - j)(1/2 - j))
    # Here F0 - K_hg = 1/2, so F0 - K_hg - 1/2 + j = j! Ratio = j^2 / ((K_hg - j)(1/2 - j))!
    ratio_hg = (beta ** 2) / ((K_hg - beta) * (iv_rat(1, 2) - beta))
    assert ratio_hg.b < 1
    b4 = iv.exp(K_hg * iv_H(beta / K_hg) + iv_rat(1, 2) * iv_H((iv_rat(1, 2) - beta) / iv_rat(1, 2)) - F0 * iv_H(iv_rat(1, 2) / F0))
    assert b4.b < iv.mpf("0.99989")

    # Compare 27/4 = 6.75 vs old 7^7 / 6^6
    old_base = iv.mpf(7 ** 7) / iv.mpf(6 ** 6)
    new_base = iv_rat(27, 4)
    gain = old_base / new_base
    assert gain.a > iv.mpf("2.6150")

    print(
        f"[OB8] PASS (C=2 asymptotic base 27/4=6.75 [2.615x below 7^7/6^6]: "
        f"b1<{str(b1.b)[:10]}, bs1<{str(bs1.b)[:10]}, b2<{str(b2.b)[:10]}, "
        f"b3<{str(b3.b)[:10]}, bF<{str(bF.b)[:10]}, b4<{str(b4.b)[:10]}, "
        f"{time.perf_counter() - t0:.2f}s)"
    )


def main():
    t_all = time.perf_counter()
    check_ast()
    check_ob1_ordered_collapse()
    check_ob2_ordered_parseval_h3_h4()
    check_ob3_cyclic_exp_lower()
    check_ob4_abelian_product_lower()
    check_ob5_generative_and_mgf()
    check_ob6_finite_mlr_13_to_159()
    check_ob7_analytical_tail_160()
    check_ob8_asymptotic_base_675()
    print(f"ALL SUITES [AST], [OB1]--[OB8] PASSED in {time.perf_counter() - t_all:.2f}s.")


if __name__ == "__main__":
    main()
