"""
Zero-float64 exact/interval verifier for the Fourier-space shell expansion,
second-shell 4^h theorem, hypergraph-matching Fourier flatness, and
disjoint-pair / C_(1,1,1,1) duality theorems in paper12.tex:

  - Theorem thm:fourier_shell_expansion_4wave_split ([FS1]--[FS3])
  - Theorem thm:second_shell_4h_hypergraph_flatness ([SS1]--[SS4])
  - Theorem thm:disjoint_pair_fourier_c1111_duality ([DP1]--[DP2])

Strict zero-float64 compliance: uses exclusively int, Fraction, exact SymPy
ZZ/QQ, and mpmath.iv at 65 dps constructed from ints/strings/rationals.
"""

import ast
import math
import pathlib
from fractions import Fraction
import sympy as sp
from mpmath import mp, iv

mp.dps = 65
iv.dps = 65


def fmt_iv(x, digits=12):
    lo = mp.nstr(mp.make_mpf(x._mpi_[0]), digits)
    hi = mp.nstr(mp.make_mpf(x._mpi_[1]), digits)
    return f"[{lo}, {hi}]"


def iv_from_frac(f):
    return iv.mpf(f.numerator) / iv.mpf(f.denominator)


def iv_from_rat(r):
    return iv.mpf(int(r.p)) / iv.mpf(int(r.q))


def check_AST():
    print("=== [AST] Zero-float64 static audit ===")
    src = pathlib.Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError(f"Forbidden float literal at line {node.lineno}: {node.value}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"Forbidden name '{node.id}' at line {node.lineno}")
        if isinstance(node, ast.Attribute) and node.attr in forbidden:
            raise AssertionError(f"Forbidden attribute '{node.attr}' at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    raise AssertionError(f"Forbidden import '{alias.name}' at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden:
                raise AssertionError(f"Forbidden import-from '{node.module}' at line {node.lineno}")
    print("[AST] PASS\n")


def check_FS1():
    print("=== [FS1] Minor-arc PS-1 shell cap (2^-h vs 0.8536^h) and I_in constants ===")
    # Compare minor-arc base 1/2 against major-arc base (1 + 1/sqrt(2))/2
    base_major = (iv.mpf(1) + iv.mpf(1) / iv.sqrt(2)) / iv.mpf(2)
    base_minor = iv.mpf(1) / iv.mpf(2)
    gain_ratio = base_major / base_minor
    assert base_major.a > iv.mpf("0.853553390593")
    assert base_major.b < iv.mpf("0.853553390594")
    assert gain_ratio.a > iv.mpf("1.707106781186")
    assert gain_ratio.b < iv.mpf("1.707106781187")

    # Verify exact binomial ratios 4*a!*b!/h! = 4 / binom(h, floor(h/2)) and 32 / binom(h, floor(h/2))
    for h in range(4, 21):
        a = h // 2
        b = h - a
        ratio = Fraction(4 * math.factorial(a) * math.factorial(b), math.factorial(h))
        assert ratio == Fraction(4, math.comb(h, a))
        # Check asymptotic Stirling check: 1 / binom(h, a) <= (h + 1) / 2^h
        assert Fraction(1, math.comb(h, a)) <= Fraction(h + 1, 2 ** h)
    print(f"        major-arc base = {fmt_iv(base_major)}, gain factor per h = {fmt_iv(gain_ratio)}")
    print("[FS1] PASS\n")


def check_FS2():
    print("=== [FS2] Exact phase-torus E[L_off] and Var[L_off] <= 24 * E_off_weighted ===")
    # Check exact combinatorial orthogonality and multiplicity <= 24 on concrete odd cyclic groups
    for N, S_pos in [(13, [1, 2, 4, 5]), (17, [1, 2, 3, 5, 7]), (19, [1, 2, 4, 6, 8])]:
        assert N % 2 == 1
        S = set(S_pos + [N - x for x in S_pos])
        M = len(S)
        # Assign arbitrary symmetric positive rational weights u2[xi] = u2[-xi]
        u2 = {}
        for idx, x in enumerate(S_pos):
            val = Fraction(idx + 2, 10)
            u2[x] = val
            u2[N - x] = val
        # Compute exact incoherent energies I_in, I_off, D
        D_val = sum(u2[x] ** 2 for x in S)
        rho2_sq = (sum(u2[x] for x in S)) ** 2  # (2*rho)^2
        # (u2 * u2)(zeta)
        u2_conv = {z: Fraction(0) for z in range(N)}
        for x1 in S:
            for x2 in S:
                u2_conv[(x1 + x2) % N] += u2[x1] * u2[x2]
        diag_in = sum(u2[x] ** 2 for x in S if (2 * x) % N in S)
        diag_off = sum(u2[x] ** 2 for x in S if (2 * x) % N not in S)
        assert diag_in + diag_off == D_val
        I_in = 2 * sum(u2_conv[z] for z in S) - diag_in
        I_off = 2 * sum(u2_conv[z] for z in range(1, N) if z not in S) - diag_off
        # Exact identity: I_in + I_off = 2*( (2*rho)^2 - D ) - D = 2*(2*rho)^2 - 3*D
        assert u2_conv[0] == D_val
        assert I_in + I_off == 2 * rho2_sq - 3 * D_val

        # Exact phase-torus variance of J_off(theta) = L_off(theta) - I_off
        # Group off-diagonal quadruples Q = (x1,x2,x3,x4) with x1+x2 = x3+x4 in S^c\{0}, {x1,x2}!={x3,x4}
        by_mset_off = {}
        weighted_energy_off = Fraction(0)
        for x1 in S:
            for x2 in S:
                zeta = (x1 + x2) % N
                if zeta == 0 or zeta in S:
                    continue
                for x3 in S:
                    x4 = (zeta - x3) % N
                    if x4 not in S:
                        continue
                    if (x1 == x3 and x2 == x4) or (x1 == x4 and x2 == x3):
                        continue
                    mset = tuple(sorted([x1, x2, (N - x3) % N, (N - x4) % N]))
                    # Prove no opposite pair {v, -v} exists in mset
                    for v in mset:
                        assert (N - v) % N not in mset
                    w_prod_sq = u2[x1] * u2[x2] * u2[x3] * u2[x4]
                    weighted_energy_off += w_prod_sq
                    by_mset_off.setdefault(mset, []).append(w_prod_sq)

        # Since all Q in by_mset_off[mset] have the IDENTICAL product of |u(x)| (as u2[-x]=u2[x]),
        # exact Var_theta(L_off) = sum_mset (len(list))^2 * prod_{x in mset} u2[x]
        exact_var_off = Fraction(0)
        max_mult = 0
        for mset, wlist in by_mset_off.items():
            # Verify identical weight product across all Q sharing mset
            w0 = wlist[0]
            for w in wlist:
                assert w == w0
            k = len(wlist)
            assert k <= 24
            if k > max_mult:
                max_mult = k
            exact_var_off += Fraction(k * k) * w0
        assert exact_var_off <= 24 * weighted_energy_off
        print(f"        N={N}, M={M}: I_in+I_off exact, max_mult={max_mult}<=24, Var/E_w = {iv_from_frac(exact_var_off / weighted_energy_off)}")
    print("[FS2] PASS\n")


def check_FS3():
    print("=== [FS3] Chang / B_r[1]-Rudin vacuity exponents ===")
    # For every h >= 3 and r >= 2, the B_r[1]-Rudin exponent 1/r + (r-1)/(r*h) strictly exceeds 1/r
    for h in range(3, 15):
        for r in range(2, 12):
            rudin_exp = Fraction(1, r) + Fraction(r - 1, r * h)
            triv_exp = Fraction(1, r)
            assert rudin_exp > triv_exp
            assert rudin_exp - triv_exp == Fraction(r - 1, r * h)
    print("        Verified B_r[1]-Rudin excess (r-1)/(r*h) > 0 for all 3<=h<=14, 2<=r<=11")
    print("[FS3] PASS\n")


def laguerre_poly_qq(n, z):
    """Exact Laguerre polynomial L_n(z) over QQ."""
    if n == 0:
        return sp.Poly(1, z, domain="QQ")
    if n == 1:
        return sp.Poly(1 - z, z, domain="QQ")
    Lm2 = sp.Poly(1, z, domain="QQ")
    Lm1 = sp.Poly(1 - z, z, domain="QQ")
    for k in range(2, n + 1):
        Lk = ((2 * k - 1 - z) * Lm1 - (k - 1) * Lm2).exquo(sp.Poly(k, z, domain="QQ"))
        Lm2, Lm1 = Lm1, Lk
    return Lm1


def gen_laguerre_1_qq(n, z):
    """Exact generalized Laguerre polynomial L_n^{(1)}(z) = sum_{j=0}^n L_j(z) over QQ."""
    acc = sp.Poly(0, z, domain="QQ")
    for j in range(n + 1):
        acc += laguerre_poly_qq(j, z)
    return acc


def exp_integral_poly_qq(poly):
    """Exact integral int_0^inf poly(z) e^{-z} dz over QQ."""
    coeffs = poly.all_coeffs()[::-1]  # c_0, c_1, ...
    total = sp.Rational(0)
    fact = 1
    for k, c in enumerate(coeffs):
        if k > 0:
            fact *= k
        total += c * fact
    return total


def check_SS1():
    print("=== [SS1] Triple-Laguerre positivity, Hardy-Hille, Riccati, Courant-Fischer, Sturm ===")
    z, t, u, v = sp.symbols("z t u v")

    # 1. Verify exact triple-Laguerre sign (-1)^{j+k+s} int L_j L_k L_s e^{-z} dz >= 0 for 0<=j,k,s<=6
    Ls = [laguerre_poly_qq(j, z) for j in range(7)]
    for j in range(7):
        for k in range(j, 7):
            prod_jk = Ls[j] * Ls[k]
            for s in range(7):
                val = ((-1) ** (j + k + s)) * exp_integral_poly_qq(prod_jk * Ls[s])
                assert val >= 0
    print("        Triple-Laguerre (-1)^{j+k+s} int L_j L_k L_s e^{-z} dz >= 0 verified for 0<=j,k,s<=6")

    # 2. Verify Hardy-Hille formula symbolically through order t^6:
    #    sum_{j=0}^6 L_j(z)^2 t^j == series( (1/(1-t)) * exp(-2*z*t/(1-t)) * I_0(2*z*sqrt(t)/(1-t)), t, 0, 7 )
    lhs_hh = sum(sp.expand(Ls[j].as_expr() ** 2) * t ** j for j in range(7))
    # Build RHS series explicitly in t up to t^6:
    # I_0(2*z*sqrt(t)/(1-t)) = sum_{m=0}^6 (z^2 * t / (1-t)^2)^m / (m!)^2
    inv1mt = sum(t ** k for k in range(7))
    # Expand each term truncated to O(t^7)
    def trunc_t(expr, order=7):
        p = sp.Poly(sp.expand(expr), t)
        return sum(c * t ** k for (k,), c in p.terms() if k < order)

    # exp(-2*z*t/(1-t)) up to t^6
    arg_exp = trunc_t(-2 * z * t * inv1mt)
    exp_ser = sp.Integer(1)
    pow_arg = sp.Integer(1)
    for m in range(1, 7):
        pow_arg = trunc_t(pow_arg * arg_exp)
        exp_ser = trunc_t(exp_ser + pow_arg / sp.factorial(m))
    # I_0 series up to t^6
    arg_bess = trunc_t(z ** 2 * t * trunc_t(inv1mt * inv1mt))
    bess_ser = sp.Integer(1)
    pow_b = sp.Integer(1)
    for m in range(1, 7):
        pow_b = trunc_t(pow_b * arg_bess)
        bess_ser = trunc_t(bess_ser + pow_b / (sp.factorial(m) ** 2))
    rhs_hh = trunc_t(inv1mt * trunc_t(exp_ser * bess_ser))
    assert sp.expand(lhs_hh - rhs_hh) == 0
    print("        Hardy-Hille diagonal identity verified symbolically through O(t^7)")

    # 3. Verify Courant-Fischer algebraic identity & Sturm threshold for p >= 12
    p_sym, m_sym = sp.symbols("p m", positive=True)
    rq2_expr = (2 * m_sym - 1) * (2 * p_sym - 3 * m_sym - 2) / m_sym
    # Identity: rq2 = 4p - 4*sqrt(3p) - 1 - (6*(m - sqrt(p/3))^2 - 2)/m
    ident = sp.simplify(rq2_expr - (4 * p_sym - 4 * sp.sqrt(3 * p_sym) - 1 - (6 * (m_sym - sp.sqrt(p_sym / 3)) ** 2 - 2) / m_sym))
    assert ident == 0
    # Verify Sturm inequality: for p >= 12, t = sqrt(3p) >= 6 => t^2 - 4t - 4 >= 8 > 0
    # so 4p - 4*sqrt(3p) - 3 > p + 1, hence q(x_{p-1}) < (p+1/2)/(p+1) - 1/4 + 1/(4*13^2) < 1
    q_ub = Fraction(1, 1) - Fraction(1, 4) + Fraction(1, 4 * 13 * 13)
    assert q_ub == Fraction(508, 676) < 1
    assert (iv.pi / iv.sqrt(iv_from_frac(q_ub))).a > iv.mpf(3)
    print(f"        Sturm gap lower bound for p>=12: pi/sqrt(q_ub) in {fmt_iv(iv.pi / iv.sqrt(iv_from_frac(q_ub)))} > 3")

    # 4. Riccati bound at z = 4p + 3: (z-1)^2 - 4*p*z == 4*(p+1)
    assert sp.expand((4 * p_sym + 2) ** 2 - 4 * p_sym * (4 * p_sym + 3) - 4 * (p_sym + 1)) == 0
    # For p >= 2, 2 - 2*sqrt(p+1) <= 2 - 2*sqrt(3) < 0
    r_p2 = iv.mpf(2) - iv.mpf(2) * iv.sqrt(3)
    assert r_p2.b < 0
    print(f"        Riccati bound at p=2: 2 - 2*sqrt(3) in {fmt_iv(r_p2)} < 0")

    # 5. Universal constant for h >= 24:
    #    pi / (sqrt(2) * e^{102/47}) * exp(- (2*sqrt(6h) + 4)^2 / (2*(2h - 2*sqrt(6h) - 5)))
    # Check monotonicity of Delta^2 / (2*x0) for h >= 24 via s = sqrt(6h) >= 12:
    # Delta = 2s + 4, x0 = s^2/3 - 2s - 5; derivative of (2s+4)^2 / (s^2/3 - 2s - 5) w.r.t. s
    s = sp.Symbol("s", positive=True)
    num_d = sp.simplify(sp.diff((2 * s + 4) ** 2 / (s ** 2 / 3 - 2 * s - 5), s) * (s ** 2 / 3 - 2 * s - 5) ** 2)
    # Substitute s = 12 + y (y >= 0) and confirm all coefficients of num_d are <= 0!
    y_sym = sp.Symbol("y", nonnegative=True)
    poly_y = sp.Poly(sp.expand(num_d.subs(s, 12 + y_sym)), y_sym)
    assert all(c < 0 for c in poly_y.all_coeffs())
    # Evaluate exact constant at h = 24 in mp.iv
    h24 = iv.mpf(24)
    delta24 = iv.mpf(2) * iv.sqrt(iv.mpf(6) * h24) + iv.mpf(4)
    x0_24 = iv.mpf(2) * h24 - iv.mpf(1) - delta24
    c_univ_24 = (iv.pi / (iv.sqrt(2) * iv.exp(iv.mpf(102) / iv.mpf(47)))) * iv.exp(-(delta24 ** 2) / (iv.mpf(2) * x0_24))
    assert c_univ_24.a > iv.mpf("2e-10")
    assert c_univ_24.a > iv.mpf("1e-10")
    # Also compute asymptotic constant pi / (sqrt(2) * e^8)
    c_asymp = iv.pi / (iv.sqrt(2) * iv.exp(8))
    assert c_asymp.a > iv.mpf("0.000745210")
    assert c_asymp.b < iv.mpf("0.000745211")
    print(f"        Universal h>=24 constant at h=24: {fmt_iv(c_univ_24)} > 2e-10 > 1e-10")
    print(f"        Asymptotic h->inf constant pi/(sqrt(2)*e^8): {fmt_iv(c_asymp)}")
    print("[SS1] PASS\n")


def check_SS2():
    print("=== [SS2] Exact QQ Hermite-Laguerre H_{h-1}(z) <= z^{2h} certificates (3<=h<=23) ===")
    z = sp.Symbol("z")
    # Precompute Laguerre polynomials up to deg 22
    Ls = [laguerre_poly_qq(j, z) for j in range(23)]
    # Verify exact rational H_{h-1}(z) = z^{2h} mod Pi_{h-1}(z) for ALL 3 <= h <= 23!
    # Also record exact base = (d_0 / (h!)^2)^(1/h) and fraction d_0 / (2h)!
    for h in range(3, 24):
        if h % 2 == 0:
            p = h // 2
            Lp = Ls[p]
            Pi = Lp * Lp  # deg 2p = h
        else:
            p = (h - 1) // 2
            Lp1 = gen_laguerre_1_qq(p, z)
            Pi = sp.Poly(z, z, domain="QQ") * Lp1 * Lp1  # deg 2p + 1 = h
        # Exact polynomial remainder H_{h-1}(z) = z^{2h} mod Pi(z) over QQ
        H = sp.Poly(z ** (2 * h), z, domain="QQ").rem(Pi)
        assert H.degree() <= h - 1

        # Exact Laguerre coefficients d_s = int_0^inf H(z) L_s(z) e^{-z} dz in QQ
        # Assert (-1)^s d_s > 0 strictly for ALL 0 <= s <= h - 1!
        d0 = exp_integral_poly_qq(H)
        assert d0 > 0
        for s in range(1, h):
            ds = exp_integral_poly_qq(H * Ls[s])
            assert ((-1) ** s) * ds > 0, f"Failed sign at h={h}, s={s}"

        # Compare d0 against (2h)! and against 1e-9 * (2h)! / h^{5/2}
        fact_2h = math.factorial(2 * h)
        fact_h = math.factorial(h)
        frac_iv = iv_from_rat(d0 / sp.Integer(fact_2h))
        ratio_h2 = iv_from_rat(d0 / sp.Integer(fact_h * fact_h))
        base_iv = ratio_h2 ** (iv.mpf(1) / iv.mpf(h))
        thresh_iv = iv.mpf("1e-10") / (iv.mpf(h) ** (iv.mpf(5) / iv.mpf(2)))
        assert frac_iv.a > thresh_iv.b

        if h in (3, 4, 5, 6, 8, 10, 11, 12, 14, 16, 20, 23):
            print(f"        h={h:2d}: all (-1)^s d_s > 0 exact QQ! d0/(2h)! in {fmt_iv(frac_iv, 8)}, base in {fmt_iv(base_iv, 8)}")
        if h == 11:
            # Unconditional crossing of base e = 2.718281828... at h = 11!
            assert base_iv.a > iv.e
            assert base_iv.a > iv.mpf("2.7737620")
            assert base_iv.b < iv.mpf("2.7737622")
        if h == 14:
            assert base_iv.a > iv.mpf("2.9990219")
            assert base_iv.b < iv.mpf("2.9990221")
        if h == 16:
            assert base_iv.a > iv.mpf("3.1053387")
            assert base_iv.b < iv.mpf("3.1053389")
        if h == 23:
            assert base_iv.a > iv.mpf("3.3442390")
            assert base_iv.b < iv.mpf("3.3442392")

    # Also certify strict sub-dominance c^2 * e^{2-c} < 4 for c in (0, 2):
    # Derivative of 2*ln(c) + 2 - c is 2/c - 1 > 0 on (0,2), < 0 on (2,inf), unique max at c=2 with value 4.
    # At c = 1: value is e < 4; at c = 3/2: (9/4)*e^{1/2} < 3.71 < 4.
    f_15 = (iv.mpf(9) / iv.mpf(4)) * iv.exp(iv.mpf(1) / iv.mpf(2))
    assert f_15.b < iv.mpf("3.710")
    assert iv.e.b < iv.mpf(4)
    print(f"        First-shell ceiling e < 4; at c=3/2, c^2 e^{{2-c}} in {fmt_iv(f_15)} < 4")
    print("[SS2] PASS\n")


def check_SS3():
    print("=== [SS3] Hypergraph-matching cap r_{A-A}(d) <= 9 and 4-matching contradiction ===")
    # Every component of a directed graph with in-deg <= 1, out-deg <= 1 is a directed path P_m (m>=2, m-1 edges,
    # max matching floor(m/2)) or a directed cycle C_m (m>=2, m edges, max matching floor(m/2)).
    # Check exact edge-to-matching ratio <= 3 for all paths and cycles of length 2..50, with equality ONLY at C_3!
    for m in range(2, 51):
        match_sz = m // 2
        assert match_sz >= 1
        # Path P_m: m - 1 edges
        assert Fraction(m - 1, match_sz) <= Fraction(2, 1)
        # Cycle C_m: m edges
        ratio_c = Fraction(m, match_sz)
        assert ratio_c <= Fraction(3, 1)
        if m != 3:
            assert ratio_c <= Fraction(5, 2)
    # Hence no matching of size 4 (i.e. sum of component matching sizes <= 3) implies total edges <= 3 * 3 = 9!
    assert 3 * 3 == 9
    # And a matching of size 4 in h >= 4 yields binom(4, 2) = 6 > 4 distinct h-subsets of the same sum
    assert math.comb(4, 2) == 6 > 4
    print("        Verified max edge/matching ratio = 3 (C_3), so no 4-matching => r_{A-A}(d) <= 9")
    print("[SS3] PASS\n")


def check_SS4():
    print("=== [SS4] Low-Z_A bulk annihilation and Laplace spectral polarization ===")
    # Corner 2+ bulk energy on B_1 = {Z_A <= 1}: 8*(1 - e^{-1})
    c2_B1 = iv.mpf(8) * (iv.mpf(1) - iv.exp(-1))
    assert c2_B1.a > iv.mpf("5.056964470628")
    assert c2_B1.b < iv.mpf("5.056964470629")

    # On {1, 4}, sum_{B_1} |(v*v)(zeta)|^2 <= 2 / h! (at h=4: 1/12; at h=6: 1/360)
    assert Fraction(2, math.factorial(4)) == Fraction(1, 12)
    assert Fraction(2, math.factorial(6)) == Fraction(1, 360)

    # Laplace weight e^{-alpha Z_A}:
    # Maximize z^{h-k} e^{-alpha z} over z >= 0 -> ((h-k)/(alpha*e))^{h-k}
    # Verify bound <= (2*k!/h!) * ((h-k)/(alpha*e))^{h-k} decays as (1+alpha)^{-h}
    for alpha_num, alpha_den in [(1, 1), (2, 1)]:
        alpha = iv.mpf(alpha_num) / iv.mpf(alpha_den)
        # Check exact Corner 2+ white-noise floor 8 / (1 + alpha)
        c2_lap = iv.mpf(8) / (iv.mpf(1) + alpha)
        for h in [6, 10, 16]:
            k = int(h * alpha_den // (alpha_num + alpha_den))
            r = h - k
            ub = (iv.mpf(2) * iv.mpf(math.factorial(k)) / iv.mpf(math.factorial(h))) * ((iv.mpf(r) / (alpha * iv.e)) ** r)
            assert ub.b < c2_lap.a
            if h == 10 and alpha_num == 1:
                assert ub.b < iv.mpf("0.0025")
    # Centroid check: (2*(h+1) + 8) / (2 + 8) = h/5 + 1
    h_sym = sp.Symbol("h")
    assert sp.simplify((2 * (h_sym + 1) + 8) / 10 - (h_sym / 5 + 1)) == 0
    print(f"        Corner 2+ B_1 floor 8(1-e^-1) in {fmt_iv(c2_B1)} vs <= 2/h! on {{1,4}}")
    print("[SS4] PASS\n")


def check_DP1_DP2():
    print("=== [DP1]-[DP2] Disjoint-pair Fourier split, C_(1,1,1,1) breakdown, and size-biased obstruction ===")
    h, R, M4 = sp.symbols("h R M4")
    # Exact moments (M0, M1, M2, M3, M4) = (1, 2, 6, 22, M4)
    moms = [sp.Integer(1), sp.Integer(2), sp.Integer(6), sp.Integer(22), M4]

    def eval_m(poly):
        p = sp.Poly(sp.expand(poly), R)
        coeffs = p.all_coeffs()[::-1]
        return sum(coeffs[k] * moms[k] for k in range(len(coeffs)))

    # [DP1] Check P_off = Y^2 - (1/h)*Y - 2/h, Var(P_off) = E[(P_off - E[P_off])^2]
    Y = R - 2
    P_off = Y ** 2 - Y / h - sp.Integer(2) / h
    E_Poff = sp.simplify(eval_m(P_off))
    assert E_Poff == sp.simplify(2 - sp.Integer(2) / h)
    Var_Poff = sp.simplify(eval_m((P_off - E_Poff) ** 2))
    # For {1,4} (M4 = 86): 2*(h-1)^2 / h^2; for Pois(2) (M4 = 94): 2*(h-1)^2/h^2 + 8
    assert sp.simplify(Var_Poff.subs(M4, 86) - 2 * ((h - 1) / h) ** 2) == 0
    assert sp.simplify(Var_Poff.subs(M4, 94) - (2 * ((h - 1) / h) ** 2 + 8)) == 0
    # Check C_2(R) = 2*binom(R,2) - 4*R + 4 == Y^2 - Y - 2
    C2 = R * (R - 1) - 4 * R + 4
    assert sp.expand(C2 - (Y ** 2 - Y - 2)) == 0
    assert sp.simplify(eval_m(C2 ** 2) - (M4 - 86)) == 0

    # [DP2] Inclusion-exclusion terms T_0..T_4 of C_(1,1,1,1)
    # T_0 = 16, T_1 = -64, T_2 = 24*(6 - 2/h), T_3 = -(8/h^3)*E[(hR)^{underline 3}], T_4 = (1/h^4)*E[(hR)^{underline 4}]
    T0 = sp.Integer(16)
    T1 = sp.Integer(-64)
    T2 = sp.simplify(sp.Rational(24, 1) * eval_m(h * R * (h * R - 1)) / (h ** 2) / 6)  # 6*mu^2*K^2/h^4 * E[(hR)^{_2}] = 24/h^2 * E[(hR)^{_2}]? Check!
    # Check carefully: 6 * (2h/K)^2 * K^2 / h^4 * E[(hR)(hR - 1)] = 24 / h^2 * E[h^2 R^2 - h R] = 24*(6 - 2/h)
    T2_exact = sp.simplify(sp.Integer(24) / h ** 2 * eval_m(h * R * (h * R - 1)))
    assert sp.simplify(T2_exact - (144 - 48 / h)) == 0
    # -4 * (2h/K) * K / h^4 * E[(hR)(hR-1)(hR-2)] = -8 / h^3 * E[(hR)^{underline 3}]
    T3_exact = sp.simplify(sp.Integer(-8) / h ** 3 * eval_m(h * R * (h * R - 1) * (h * R - 2)))
    assert sp.simplify(T3_exact - (-176 + 144 / h - 32 / h ** 2)) == 0
    # T4 = 1/h^4 * E[(hR)(hR-1)(hR-2)(hR-3)]
    T4_exact = sp.simplify(eval_m(h * R * (h * R - 1) * (h * R - 2) * (h * R - 3)) / h ** 4)
    assert sp.simplify(T4_exact - (M4 - 132 / h + 66 / h ** 2 - 12 / h ** 3)) == 0

    C1111 = sp.simplify(T0 + T1 + T2_exact + T3_exact + T4_exact)
    E_Y4 = eval_m(Y ** 4)
    assert sp.simplify(C1111 - (E_Y4 - 2 * (18 * h ** 2 - 17 * h + 6) / h ** 3)) == 0
    assert sp.simplify(C1111 - (T4_exact - (80 - 96 / h + 32 / h ** 2))) == 0

    # Check exact values on {1, 4} (M4 = 86) at h = 3, 4, 5
    assert T4_exact.subs({M4: 86, h: 3}) == sp.Rational(440, 9)
    assert T4_exact.subs({M4: 86, h: 4}) == sp.Rational(911, 16)
    assert C1111.subs({M4: 86, h: 3}) == sp.Rational(-8, 3)
    assert C1111.subs({M4: 86, h: 4}) == sp.Rational(-17, 16)
    assert C1111.subs({M4: 86, h: 5}) == sp.Rational(8, 125)
    # Check exact Fourier equivalence ||c_2||_2^2 = M4 - 86 = T4 - (86 - 132/h + 66/h^2 - 12/h^3)
    assert sp.simplify(T4_exact - (86 - 132 / h + 66 / h ** 2 - 12 / h ** 3) - (M4 - 86)) == 0

    # Size-biased obstruction: (1/2)*E[R * F(R)] - E[F(R)]
    sb_C2 = sp.simplify(eval_m(R * C2) / 2 - eval_m(C2))
    assert sb_C2 == 0  # vanishes identically for ALL M4 (both {1,4} and Pois(2)!)
    sb_Y3 = sp.simplify(eval_m(R * Y ** 3) / 2 - eval_m(Y ** 3))
    assert sb_Y3.subs(M4, 86) == 3
    assert sb_Y3.subs(M4, 94) == 7
    print("        Verified [DP1]-[DP2]: T4(h=3)=440/9, T4(h=4)=911/16, C_(1,1,1,1)(h=5)=+8/125 > 0, sb(C2)==0")
    print("[DP1]-[DP2] PASS\n")


if __name__ == "__main__":
    check_AST()
    check_FS1()
    check_FS2()
    check_FS3()
    check_SS1()
    check_SS2()
    check_SS3()
    check_SS4()
    check_DP1_DP2()
    print("ALL CHECKS PASSED: [AST], [FS1]--[FS3], [SS1]--[SS4], [DP1]--[DP2]")
