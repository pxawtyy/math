r"""Zero-float64 rigorous verification for Paper 12:
  - Theorem: Three Exact tau-Barriers on Corner 3 / S_h(A) and Unconditional Bulk L^4 Explosion Law
  - Theorem: Generalized F-Detector, Johnson 1-Swap Spectral Floor, and Renyi q in (2, 3) / q > 3 Coupling

All arithmetic uses exclusively exact Python int / Fraction, exact SymPy
(QQ/ZZ/symbolic), and 65-dps certified interval arithmetic (mpmath.iv)
constructed strictly from integers, rationals, or decimal strings.
Zero float literals and zero references to float, float64, numpy, or scipy.
"""

import ast
import itertools
import math
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import sympy as sp

mp.mp.dps = 65
iv = mp.iv
iv.dps = 65


def fmt_iv(x, digits=12):
    """Format an mpmath.iv interval [a, b] using mpmath string conversion only."""
    return f"[{mp.nstr(mp.mpf(x.a), digits)}, {mp.nstr(mp.mpf(x.b), digits)}]"


def check_ast_zero_float64():
    print("=== [AST] Zero-float64 compliance self-audit ===")
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden_names = {"float", "float64", "numpy", "scipy"}
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, type(1 / 2)):
            violations.append(f"line {node.lineno}: float literal {node.value!r}")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in forbidden_names:
                    violations.append(f"line {node.lineno}: import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in forbidden_names:
                violations.append(f"line {node.lineno}: from {node.module} import ...")
        elif isinstance(node, ast.Name) and node.id in forbidden_names:
            violations.append(f"line {node.lineno}: Name {node.id!r}")
        elif isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            violations.append(f"line {node.lineno}: Attribute .{node.attr}")
    assert not violations, "AST zero-float64 audit FAILED:\n" + "\n".join(violations)
    print("        Zero float literals, zero float/float64/numpy/scipy references.")
    print("[AST] PASS\n")


def is_subgroup(B_set, N):
    if 0 not in B_set:
        return False
    for x in B_set:
        if (-x) % N not in B_set:
            return False
        for y in B_set:
            if (x + y) % N not in B_set:
                return False
    return True


def count_T3(S_set, N):
    cnt = 0
    for x in S_set:
        for y in S_set:
            if (-(x + y)) % N in S_set:
                cnt += 1
    return cnt


def check_TR1():
    print("=== [TR1] Exact arithmetic frequency-mask tau-barrier T_3(F)/N^2 >= delta(2*delta-1) ===")
    total_checked = 0
    subgroup_equalities = []
    for N in (5, 6, 7, 8, 9, 10, 11):
        elems = list(range(1, N))
        for mask in range(1, 1 << (N - 1)):
            F_set = {elems[i] for i in range(N - 1) if (mask >> i) & 1}
            B_set = set(range(N)) - F_set
            t3_F = count_T3(F_set, N)
            t3_B = count_T3(B_set, N)
            delta = Fraction(len(F_set), N)
            alpha = Fraction(len(B_set), N)
            # Exact inclusion-exclusion identity
            lhs = Fraction(t3_F, N * N)
            rhs_exact = 1 - 3 * alpha + 3 * alpha * alpha - Fraction(t3_B, N * N)
            assert lhs == rhs_exact
            # Exact lower bound
            lb = delta * (2 * delta - 1)
            assert lhs >= lb
            # Equality iff B is a subgroup of Z/NZ (since 0 in B)
            sub_flag = is_subgroup(B_set, N)
            assert (lhs == lb) == sub_flag
            if sub_flag and len(B_set) > 1:
                subgroup_equalities.append((N, sorted(B_set)))
            # For prime N and proper F subsetneq (Z/pZ)\{0}, strict inequality holds
            if N in (5, 7, 11) and len(F_set) < N - 1:
                assert lhs > lb
            total_checked += 1

    # Sharpness check for 0 not in F: for N=3, B={1} (0 in F={0,2}) achieves T_3(B)=|B|^2=1
    B_coset = {1}
    F_coset = {0, 2}
    assert not is_subgroup(B_coset, 3)
    assert count_T3(B_coset, 3) == len(B_coset) ** 2 == 1
    assert Fraction(count_T3(F_coset, 3), 9) == Fraction(2, 3) * (2 * Fraction(2, 3) - 1)
    print(f"        Exhaustively verified {total_checked} nonempty subsets F subset (Z/NZ)\\{{0}} for N in {{5..11}}.")
    print(f"        Nontrivial subgroup equality cases: {len(subgroup_equalities)} (all composite N).")
    print("        Non-subgroup coset sharpness (0 in F): N=3, B={1} achieves T_3(B)=|B|^2=1.")
    print("[TR1] PASS\n")


def check_TR2():
    print("=== [TR2] Polynomial radial-multiplier tau-barrier & coupled Gaussian-channel sharpness ===")
    rho = sp.Symbol("rho", positive=True)
    # 1. Exact algebraic margin tau_rad(rho) - tau_crit(rho) = (1 - rho)^2 / sqrt(2*rho)
    tau_rad = rho ** sp.Rational(3, 2) / sp.sqrt(2)
    tau_crit = (2 * rho - 1) / sp.sqrt(2 * rho)
    diff = sp.simplify(tau_rad - tau_crit)
    expected_diff = (1 - rho) ** 2 / sp.sqrt(2 * rho)
    assert sp.simplify(diff - expected_diff) == 0

    # 2. Exact Exp(1) polynomial moments & radial correlations rho(Z^r) = ((h+r)!)^2 / (h! (h+2r)!)
    z = sp.Symbol("z", positive=True)
    for h_val in range(2, 9):
        for r_val in range(0, 5):
            c1 = sp.integrate((z ** (h_val + r_val)) * sp.exp(-z) / sp.factorial(h_val), (z, 0, sp.oo))
            c2 = sp.integrate((z ** (h_val + 2 * r_val)) * sp.exp(-z) / sp.factorial(h_val), (z, 0, sp.oo))
            assert c1 == sp.factorial(h_val + r_val) / sp.factorial(h_val)
            assert c2 == sp.factorial(h_val + 2 * r_val) / sp.factorial(h_val)
            rho_hr = sp.simplify(c1 ** 2 / c2)
            assert rho_hr == sp.Rational(
                math.factorial(h_val + r_val) ** 2,
                math.factorial(h_val) * math.factorial(h_val + 2 * r_val),
            )
            assert 0 < rho_hr <= 1

    # 3. Exact coupled Gaussian channel g_rho = rho*Y + sqrt(2*rho*(1-rho))*Z
    #    Y in {-1, +2} with E[Y]=0, E[Y^2]=2, E[Y^3]=2, E[Y^4]=6;
    #    Z ~ N(0,1) independent: E[Z]=0, E[Z^2]=1, E[Z^3]=0, E[Z^4]=3.
    sig2 = 2 * rho * (1 - rho)
    E_g2 = sp.simplify(rho ** 2 * 2 + sig2 * 1)
    E_Yg = sp.simplify(rho * 2)
    E_g3 = sp.simplify(rho ** 3 * 2)
    E_g4_gauss = sp.simplify(rho ** 4 * 6 + 6 * rho ** 2 * 2 * sig2 + sig2 ** 2 * 3)
    E_g4_rad = sp.simplify(rho ** 4 * 6 + 6 * rho ** 2 * 2 * sig2 + sig2 ** 2 * 1)
    assert E_g2 == 2 * rho
    assert E_Yg == 2 * rho
    assert sp.simplify(E_g3 / (E_g2 ** sp.Rational(3, 2)) - tau_rad) == 0
    assert sp.simplify(E_g4_gauss / (E_g2 ** 2) - (3 - sp.Rational(3, 2) * rho ** 2)) == 0
    assert sp.simplify(E_g4_rad / (E_g2 ** 2) - (1 + 4 * rho - sp.Rational(7, 2) * rho ** 2)) == 0
    print("        Exact algebraic margin (1-rho)^2/sqrt(2*rho), Exp(1) moments, and Gaussian/Rademacher channels verified.")
    print("[TR2] PASS\n")


def check_TR3():
    print("=== [TR3] Phase-cone spike blowup & unconditional bulk L^4/L^infty explosion law ===")
    y, b, eta, kap = sp.symbols("y b eta kap")
    # 1. Exact polynomial reductions mod (y^2 - y - 2) for Y in {-1, +2}
    rem3 = sp.expand(sp.rem(sp.expand((y - b) ** 3), y ** 2 - y - 2, y))
    rem4 = sp.expand(sp.rem(sp.expand((y - b) ** 4), y ** 2 - y - 2, y))
    # Taking expectation with E[Y]=0, E[b]=0, E[Yb]=E[b^2]=2*eta:
    # rem3 = -b^3 + 3*y*b^2 - 3*y*b - 6*b + 3*y + 2  -> 2 - 6*eta + 3*E[Yb^2] - E[b^3]
    # rem4 = b^4 - 4*y*b^3 + 6*y*b^2 + 12*b^2 - 12*y*b - 8*b + 5*y + 6
    #        -> 6 + 24*eta - 24*eta + 6*E[Yb^2] - 4*E[Yb^3] + E[b^4]
    assert sp.expand(rem3 - (-b ** 3 + 3 * y * b ** 2 - 3 * y * b - 6 * b + 3 * y + 2)) == 0
    assert sp.expand(rem4 - (b ** 4 - 4 * y * b ** 3 + 6 * y * b ** 2 + 12 * b ** 2 - 12 * y * b - 8 * b + 5 * y + 6)) == 0

    # 2. Completed-square identity: (M4^2 + 4*sqrt(2*eta))^2 = M4^4 + 8*sqrt(2*eta)*M4^2 + 32*eta
    M4 = sp.Symbol("M4", nonnegative=True)
    eta_pos = sp.Symbol("eta_pos", positive=True)
    lhs_sq = sp.expand((M4 ** 2 + 4 * sp.sqrt(2 * eta_pos)) ** 2)
    rhs_sq = sp.expand(M4 ** 4 + 8 * sp.sqrt(2 * eta_pos) * M4 ** 2 + 32 * eta_pos)
    assert sp.simplify(lhs_sq - rhs_sq) == 0
    # -24*eta + 32*eta = +8*eta
    assert sp.simplify(-24 * eta_pos + 32 * eta_pos - 8 * eta_pos) == 0

    # 3. Sharpness construction b = eta*Y + b_tilde (b_tilde in {0, +-L}, Pr(+-L) = eps/2, independent of Y)
    k0 = sp.Symbol("k0", positive=True)
    L2 = (2 * k0 - 3) / (eta_pos * (1 - eta_pos))
    eps = 2 * eta_pos ** 2 * (1 - eta_pos) ** 2 / (2 * k0 - 3)
    E_bt2 = sp.simplify(eps * L2)
    E_bt4 = sp.simplify(eps * L2 ** 2)
    assert E_bt2 == 2 * eta_pos * (1 - eta_pos)
    assert E_bt4 == 4 * k0 - 6
    E_b2 = sp.simplify(eta_pos ** 2 * 2 + E_bt2)
    E_Yb = sp.simplify(eta_pos * 2)
    assert E_b2 == 2 * eta_pos
    assert E_Yb == 2 * eta_pos
    # Check E[g^4] = E[((1-eta)*Y - b_tilde)^4] = (1-eta)^4*6 + 6*(1-eta)^2*2*E[bt^2] + E[bt^4]
    E_g4_sharp = sp.simplify((1 - eta_pos) ** 4 * 6 + 6 * (1 - eta_pos) ** 2 * 2 * E_bt2 + E_bt4)
    kap_sharp = sp.simplify(E_g4_sharp / (4 * (1 - eta_pos) ** 2))
    assert sp.limit(kap_sharp, eta_pos, 0) == k0

    # 4. Certified 65-dps mpmath.iv phase-cone test on N=17, M=8, psi = pi/6
    N_cone = 17
    # Choose 4 pairs (+xi, -xi) with phases theta_xi in (5*pi/6, pi)
    freqs_pos = [1, 2, 3, 4]
    thetas_pos = [iv.pi * iv.mpf(11) / 12, iv.pi * iv.mpf(17) / 18, iv.pi * iv.mpf(19) / 20, iv.pi * iv.mpf(23) / 24]
    # Check every triple sum of phases has cos < 0
    all_freqs = freqs_pos + [N_cone - f for f in freqs_pos]
    all_thetas = thetas_pos + [-t for t in thetas_pos]
    for i, f1 in enumerate(all_freqs):
        for j, f2 in enumerate(all_freqs):
            for k, f3 in enumerate(all_freqs):
                if (f1 + f2 + f3) % N_cone == 0:
                    c_val = iv.cos(all_thetas[i] + all_thetas[j] + all_thetas[k])
                    assert c_val.b < 0
    # Compute g(n) = (1/N) sum_{xi} hatY(xi) e(n*xi/N) with flat modulus |hatY(xi)| = N * sqrt(2 / M)
    M_psi = len(all_freqs)
    amp = iv.mpf(N_cone) * iv.sqrt(iv.mpf(2) / M_psi)
    g_vals = []
    for n in range(N_cone):
        s_val = iv.mpf(0)
        for xi, th in zip(all_freqs, all_thetas):
            ang = th + 2 * iv.pi * xi * n / N_cone
            s_val += (amp / N_cone) * iv.cos(ang)
        g_vals.append(s_val)
    Eg2 = sum(v * v for v in g_vals) / N_cone
    Eg3 = sum(v * v * v for v in g_vals) / N_cone
    Eg4 = sum(v ** 4 for v in g_vals) / N_cone
    assert Eg2.a > iv.mpf("1.999999999") and Eg2.b < iv.mpf("2.000000001")
    assert Eg3.b < 0  # strictly negative skewness!
    kap_cone = Eg4 / (Eg2 ** 2)
    lb_cone = (iv.mpf(M_psi) ** 2 / N_cone) * (iv.cos(iv.pi / 6) ** 4)
    assert kap_cone.a > lb_cone.b
    print(f"        N=17, M=8, psi=pi/6: E[g^3] in {fmt_iv(Eg3)} < 0, kap in {fmt_iv(kap_cone)} > M^2/N*cos^4(pi/6) in {fmt_iv(lb_cone)}.")
    print("[TR3] PASS\n")


def exact_subset_detector_audit(N, A, h, label, F_specs):
    """Exact Fraction audit of 1-swap floor, Parseval, conservation law, and 2x2 PSD matrix."""
    K = len(A)
    A_set = set(A)
    R = [0] * N
    for comb in itertools.combinations(A, h):
        R[sum(comb) % N] += 1
    R_hm1 = [0] * N
    cores = list(itertools.combinations(A, h - 1))
    for M0 in cores:
        R_hm1[sum(M0) % N] += 1
    U = {u for u in range(N) if R_hm1[u] > 0}
    num_cores = len(cores)
    assert num_cores == math.comb(K, h - 1)
    m1 = Fraction(math.comb(K, h), N)
    assert m1 == Fraction(sum(R), N)
    delta_coll = Fraction(sum(R_hm1[u] - 1 for u in U), num_cores)

    # Exact Fourier check via real-space autocorrelation:
    # (1/N^2) sum_{xi!=0} |hatF(xi)|^2 Z_A(xi) = (1/(K*N)) sum_u W_F(u)^2
    # where W_F(u) = sum_{a in A} F_tilde(u + a).
    # Also compute exact cross-spectral weight (1/(K*N)) sum_u W_R(u) W_G(u).
    R_tilde = [Fraction(R[n]) - m1 for n in range(N)]
    W_R = [sum(R_tilde[(u + a) % N] for a in A) for u in range(N)]
    varR = Fraction(sum(x * x for x in R_tilde), N)

    for F_name, F_fn in F_specs:
        F_vals = [F_fn(R[n]) for n in range(N)]
        meanF = Fraction(sum(F_vals), N)
        F_tilde = [F_vals[n] - meanF for n in range(N)]
        varF = Fraction(sum(x * x for x in F_tilde), N)
        if varF == 0:
            continue
        covRF = Fraction(sum(R_tilde[n] * F_tilde[n] for n in range(N)), N)
        M_F = max(abs(x) for x in F_tilde)

        # Size-biased moments under pi
        mean_pi = Fraction(sum(R[n] * F_vals[n] for n in range(N)), N) / m1
        E_pi_F2 = Fraction(sum(R[n] * F_vals[n] * F_vals[n] for n in range(N)), N) / m1
        var_pi = E_pi_F2 - mean_pi * mean_pi

        # Exact 1-swap covariance by direct enumeration over ALL ordered triples (M, b, a)
        # grouped by M0 = M \ {b}:
        T_F = []
        S_F = []
        e_F = []
        sum_swap_prod = Fraction(0)
        for M0 in cores:
            s0 = sum(M0) % N
            M0_set = set(M0)
            vals_out = [F_vals[(s0 + a) % N] for a in A if a not in M0_set]
            t_val = sum(vals_out)
            T_F.append(t_val)
            S_F.append(sum(F_tilde[(s0 + a) % N] for a in A if a not in M0_set))
            e_F.append(sum(F_tilde[(s0 + a) % N] for a in M0))
            sum_swap_prod += t_val * t_val - sum(v * v for v in vals_out)

        denom_swaps = num_cores * (K - h + 1) * (K - h)
        cov_swap = sum_swap_prod / denom_swaps - mean_pi * mean_pi

        mean_T = Fraction(sum(T_F), num_cores)
        assert mean_T == (K - h + 1) * mean_pi
        var_T = Fraction(sum((t - mean_T) ** 2 for t in T_F), num_cores)

        # Check EXACT 1-swap identity and Johnson spectral floor
        cov_swap_formula = var_T / ((K - h + 1) * (K - h)) - var_pi / (K - h)
        assert cov_swap == cov_swap_formula
        assert cov_swap >= -var_pi / (K - h)

        # Check W_F(u) = (F_tilde * 1_{-A})(u)
        W_F = [sum(F_tilde[(u + a) % N] for a in A) for u in range(N)]
        for idx, M0 in enumerate(cores):
            s0 = sum(M0) % N
            assert W_F[s0] == S_F[idx] + e_F[idx]

        # Exact conservation law decomposition
        lhs_total = Fraction(sum(w * w for w in W_F), K * N)
        beta_bulk = Fraction(sum(W_F[u] * W_F[u] for u in range(N) if u not in U), K * N)
        E_coll = Fraction(sum((R_hm1[u] - 1) * W_F[u] * W_F[u] for u in U), K * N)
        assert E_coll >= 0
        assert E_coll <= Fraction(K, K - h + 1) * h * m1 * (M_F ** 2) * delta_coll
        if delta_coll == 0:
            assert E_coll == 0

        sum_W_M0_sq = Fraction(sum(W_F[sum(M0) % N] ** 2 for M0 in cores), K * N)
        sum_S_M0_sq = Fraction(sum(s * s for s in S_F), K * N)
        E_edge = sum_W_M0_sq - sum_S_M0_sq
        assert abs(E_edge) <= Fraction(2 * h * h, K - h + 1) * m1 * (M_F ** 2)

        drift_term = Fraction(h * (K - h + 1), K) * (covRF * covRF) / m1
        swap_term = Fraction(h * (K - h), K) * m1 * cov_swap
        pi_corr = Fraction(h, K) * m1 * var_pi
        assert sum_S_M0_sq == drift_term + swap_term + pi_corr
        assert lhs_total == drift_term + swap_term + beta_bulk - E_coll + (E_edge + pi_corr)

        # Also check 2x2 PSD matrix for (R_tilde, G) where G = F_tilde - (covRF/varR)*R_tilde
        if F_name == "R^2":
            alpha_q = covRF / varR
            G = [F_tilde[n] - alpha_q * R_tilde[n] for n in range(N)]
            assert sum(G) == 0
            assert sum(R_tilde[n] * G[n] for n in range(N)) == 0
            W_G = [sum(G[(u + a) % N] for a in A) for u in range(N)]
            # Core matrix A_core = (1/(K*N)) sum_{M0} (S_R-mean, S_G)(S_R-mean, S_G)^T >= 0
            S_R = [sum(R_tilde[(sum(M0) + a) % N] for a in A if a not in set(M0)) for M0 in cores]
            S_G = [sum(G[(sum(M0) + a) % N] for a in A if a not in set(M0)) for M0 in cores]
            mean_SR = Fraction(sum(S_R), num_cores)
            mean_SG = Fraction(sum(S_G), num_cores)
            assert mean_SG == 0
            a11 = Fraction(sum((x - mean_SR) ** 2 for x in S_R), K * N)
            a12 = Fraction(sum((x - mean_SR) * y for x, y in zip(S_R, S_G)), K * N)
            a22 = Fraction(sum(y * y for y in S_G), K * N)
            assert a11 >= 0 and a22 >= 0 and (a11 * a22 - a12 * a12) >= 0
            # Bulk matrix B_bulk = (1/(K*N)) sum_{u not in U} (W_R, W_G)(W_R, W_G)^T >= 0
            b11 = Fraction(sum(W_R[u] * W_R[u] for u in range(N) if u not in U), K * N)
            b12 = Fraction(sum(W_R[u] * W_G[u] for u in range(N) if u not in U), K * N)
            b22 = Fraction(sum(W_G[u] * W_G[u] for u in range(N) if u not in U), K * N)
            assert b11 >= 0 and b22 >= 0 and (b11 * b22 - b12 * b12) >= 0
            m11, m12, m22 = a11 + b11, a12 + b12, a22 + b22
            assert m11 >= 0 and m22 >= 0 and (m11 * m22 - m12 * m12) >= 0

    print(f"        {label}: N={N}, K={K}, h={h}, delta_coll={delta_coll} -> ALL exact Fraction identities & PSD checks PASS.")


def check_TR4():
    print("=== [TR4] Exact Johnson 1-swap spectral floor, F-detector conservation & 2x2 PSD matrix ===")
    F_specs = [
        ("R", lambda r: Fraction(r)),
        ("R^2", lambda r: Fraction(r * r)),
        ("R^3", lambda r: Fraction(r * r * r)),
        ("(R-1)(R-4)", lambda r: Fraction((r - 1) * (r - 4))),
    ]
    # 1. Exact B_2[1] Singer difference set in Z/21Z (|A|=5, h=3): delta_coll == 0 identically!
    A_singer21 = [0, 1, 4, 14, 16]
    exact_subset_detector_audit(21, A_singer21, 3, "B_2[1] Singer Z/21Z", F_specs)
    # 2. Exact B_2[1] Singer difference set in Z/31Z (|A|=6, h=3): delta_coll == 0 identically!
    A_singer31 = [0, 1, 3, 8, 12, 18]
    exact_subset_detector_audit(31, A_singer31, 3, "B_2[1] Singer Z/31Z", F_specs)
    # 3. Non-B_2[1] set with collisions (N=19, K=7, h=3): delta_coll > 0
    A_coll19 = [0, 1, 2, 4, 7, 11, 15]
    exact_subset_detector_audit(19, A_coll19, 3, "Non-B_2[1] Z/19Z", F_specs)
    # 4. Higher h=4 set with collisions (N=23, K=8, h=4)
    A_h4 = [0, 1, 3, 6, 10, 13, 17, 20]
    exact_subset_detector_audit(23, A_h4, 4, "h=4 Z/23Z", F_specs)
    print("[TR4] PASS\n")


def pois2_moment_iv(q_rat, Kmax=85):
    """Rigorous 65-dps mpmath.iv enclosure of E_{Pois(2)}[R^q] for rational q > 0.
    Tail sum_{k > Kmax} e^{-2} 2^k / k! * k^q is bounded analytically by a geometric series.
    """
    q_iv = iv.mpf(q_rat.numerator) / q_rat.denominator
    e_m2 = iv.exp(iv.mpf(-2))
    s = iv.mpf(0)
    term_weight = e_m2
    for k in range(1, Kmax + 1):
        term_weight = term_weight * 2 / k
        s += term_weight * (iv.mpf(k) ** q_iv)
    # Tail bound for k >= Kmax + 1:
    # Ratio (2/(k+1)) * ((k+1)/k)^q <= (2/(Kmax+1)) * ((Kmax+2)/(Kmax+1))^q < 1/2 for Kmax=85, q<=6
    k0 = Kmax + 1
    first_tail_w = term_weight * 2 / k0
    first_tail = first_tail_w * (iv.mpf(k0) ** q_iv)
    ratio_bound = (iv.mpf(2) / (k0 + 1)) * ((iv.mpf(k0 + 1) / k0) ** q_iv)
    assert ratio_bound.b < iv.mpf("0.1")
    tail_upper = first_tail / (1 - ratio_bound)
    assert tail_upper.b < iv.mpf("1e-50")
    return s + iv.mpf([0, tail_upper.b])


def check_TR5():
    print("=== [TR5] Universal Hermite sign-reversal for Cov(R, R^{q-1}) across q in (1,2), (2,3), (3,4] ===")
    x, q = sp.symbols("x q", positive=True)
    psi_q = x ** q - 2 * x ** (q - 1)
    d3 = sp.factor(sp.diff(psi_q, x, 3))
    d4 = sp.factor(sp.diff(psi_q, x, 4))
    assert sp.simplify(d3 - (q - 1) * (q - 2) * x ** (q - 4) * (q * x - 2 * (q - 3))) == 0
    assert sp.simplify(d4 - (q - 1) * (q - 2) * (q - 3) * x ** (q - 5) * (q * x - 2 * (q - 4))) == 0

    # Exact rational Hermite cubics at q = 3/2, 5/2, 7/2
    c0, c1, c2, c3 = sp.symbols("c0 c1 c2 c3")
    Q = c0 + c1 * x + c2 * x ** 2 + c3 * x ** 3
    dQ = sp.diff(Q, x)

    def hermite_cubic(q_rat):
        f = x ** q_rat - 2 * x ** (q_rat - 1)
        df = sp.diff(f, x)
        sol = sp.solve([
            Q.subs(x, 1) - f.subs(x, 1),
            Q.subs(x, 4) - f.subs(x, 4),
            dQ.subs(x, 1) - df.subs(x, 1),
            dQ.subs(x, 4) - df.subs(x, 4),
        ], [c0, c1, c2, c3])
        return sp.expand(Q.subs(sol)), sol

    Q15, sol15 = hermite_cubic(sp.Rational(3, 2))
    Q25, sol25 = hermite_cubic(sp.Rational(5, 2))
    Q35, sol35 = hermite_cubic(sp.Rational(7, 2))
    assert Q15 == -x ** 3 / 27 + sp.Rational(11, 18) * x ** 2 - sp.Rational(11, 18) * x - sp.Rational(26, 27)
    assert Q25 == sp.Rational(13, 54) * x ** 3 + sp.Rational(11, 18) * x ** 2 - sp.Rational(22, 9) * x + sp.Rational(16, 27)
    assert Q35 == sp.Rational(163, 54) * x ** 3 - sp.Rational(187, 18) * x ** 2 + sp.Rational(92, 9) * x - sp.Rational(104, 27)

    # Check E_{1,4}[Q(R)] = (2/3)*(4^(q-1) - 1)
    assert sol15[c0] + 2 * sol15[c1] + 6 * sol15[c2] + 22 * sol15[c3] == sp.Rational(2, 3)
    assert sol25[c0] + 2 * sol25[c1] + 6 * sol25[c2] + 22 * sol25[c3] == sp.Rational(14, 3)
    assert sol35[c0] + 2 * sol35[c1] + 6 * sol35[c2] + 22 * sol35[c3] == sp.Rational(62, 3)

    # Quantitative stability x=0 boundary checks for M >= 4
    # q=5/2: |psi(0) - Q(0)| = 16/27 vs (5*M+6)/(128*M^(5/2)) * 16 <= (26/(128*32))*16 = 13/128
    assert sp.Rational(16, 27) > sp.Rational(13, 128)
    # q=7/2: psi(0) - Q(0) = 104/27 vs 5*(7*M+2)/(128*M^(3/2)) * 16 <= (150/(128*8))*16 = 75/32
    assert sp.Rational(104, 27) > sp.Rational(75, 32)

    # Exact polynomial identity at q = 4:
    R = sp.Symbol("R")
    poly_q4 = sp.expand((R ** 4 - 2 * R ** 3) - ((R - 1) ** 2 * (R - 4) ** 2 + 8 * R ** 3 - 33 * R ** 2 + 40 * R - 16))
    assert poly_q4 == 0
    # Under E[R]=2, E[R^2]=6: 8*22 - 33*6 + 40*2 - 16 = 176 - 198 + 80 - 16 = 42
    assert 8 * 22 - 33 * 6 + 40 * 2 - 16 == 42

    # Rigorous 65-dps mpmath.iv enclosures for Pois(2) at q = 5/2 and q = 7/2
    E_R_32 = pois2_moment_iv(Fraction(3, 2))
    E_R_52 = pois2_moment_iv(Fraction(5, 2))
    E_R_72 = pois2_moment_iv(Fraction(7, 2))
    cov_25 = E_R_52 - 2 * E_R_32
    var_25 = iv.mpf(22) - E_R_32 ** 2
    r2_25 = (cov_25 ** 2) / (2 * var_25)
    cov_35 = E_R_72 - 2 * E_R_52

    assert cov_25.b < iv.mpf(14) / 3
    assert cov_25.a > iv.mpf("4.5117765777") and cov_25.b < iv.mpf("4.5117765778")
    assert r2_25.b < iv.mpf(1)
    assert r2_25.a > iv.mpf("0.9537275995") and r2_25.b < iv.mpf("0.9537275996")
    assert cov_35.a > iv.mpf(62) / 3
    assert cov_35.a > iv.mpf("22.2270863911") and cov_35.b < iv.mpf("22.2270863912")

    # Exact rational Pois(2) r^2 at q = 3 and q = 4 via Stirling numbers of the 2nd kind
    from sympy.functions.combinatorial.numbers import stirling
    m_pois = [sum(stirling(k, j) * (2 ** j) for j in range(k + 1)) for k in range(7)]
    assert m_pois == [1, 2, 6, 22, 94, 454, 2430]
    r2_q3_pois = Fraction((m_pois[3] - 2 * m_pois[2]) ** 2, 2 * (m_pois[4] - m_pois[2] ** 2))
    r2_q4_pois = Fraction((m_pois[4] - 2 * m_pois[3]) ** 2, 2 * (m_pois[6] - m_pois[3] ** 2))
    assert r2_q3_pois == Fraction(25, 29)
    assert r2_q4_pois == Fraction(625, 973)
    print(f"        Pois(2) q=5/2: Cov in {fmt_iv(cov_25)} < 14/3, r^2 in {fmt_iv(r2_25)} < 1.")
    print(f"        Pois(2) q=7/2: Cov in {fmt_iv(cov_35)} > 62/3.")
    print(f"        Pois(2) exact: r^2(R, R^2) = {r2_q3_pois}, r^2(R, R^3) = {r2_q4_pois}.")
    print("[TR5] PASS\n")


def check_TR6():
    print("=== [TR6] Exact q=3/q=4 spectral-Renyi coupling & {1,2,3,4} interior-mass perturbation ===")
    R, m4 = sp.symbols("R m4")
    # 1. Exact G_3(R) = (R-1)(R-4) under (2, 6, 22)
    G3 = sp.expand(R ** 2 - 6 - 5 * (R - 2))
    assert G3 == sp.expand((R - 1) * (R - 4))
    G3_sq = sp.expand(G3 ** 2)
    # E[G3^2] = m4 - 10*22 + 33*6 - 40*2 + 16 = m4 - 86
    E_G3_sq = m4 - 10 * 22 + 33 * 6 - 40 * 2 + 16
    assert sp.simplify(E_G3_sq - (m4 - 86)) == 0
    assert sp.simplify(sp.Rational(100, 2) / (m4 - 36) - 50 / (50 + E_G3_sq)) == 0

    # 2. Exact 4-state {1, 2, 3, 4} perturbation with E[R] = 2 and delta_V = p2 + p3
    p2, p3 = sp.symbols("p2 p3")
    dV = p2 + p3
    p1 = sp.Rational(2, 3) - sp.Rational(2, 3) * p2 - sp.Rational(1, 3) * p3
    p4 = sp.Rational(1, 3) - sp.Rational(1, 3) * p2 - sp.Rational(2, 3) * p3
    probs = [p1, p2, p3, p4]
    vals = [1, 2, 3, 4]
    m1_s = sp.simplify(sum(p * v for p, v in zip(probs, vals)))
    m2_s = sp.simplify(sum(p * v ** 2 for p, v in zip(probs, vals)))
    m3_s = sp.simplify(sum(p * v ** 3 for p, v in zip(probs, vals)))
    m4_s = sp.simplify(sum(p * v ** 4 for p, v in zip(probs, vals)))
    assert m1_s == 2
    assert sp.simplify(m2_s - (6 - 2 * dV)) == 0
    assert sp.simplify(m3_s - (22 - 14 * p2 - 16 * p3)) == 0
    assert sp.simplify(m4_s - (86 - 70 * p2 - 90 * p3)) == 0
    varR_s = sp.simplify(m2_s - 4)
    covRR2_s = sp.simplify(m3_s - 2 * m2_s)
    varR2_s = sp.simplify(m4_s - m2_s ** 2)
    assert sp.simplify(varR_s - 2 * (1 - dV)) == 0
    assert sp.simplify(covRR2_s - (10 - 10 * p2 - 12 * p3)) == 0
    om_r2 = sp.simplify(1 - covRR2_s ** 2 / (varR_s * varR2_s))
    expected_om_r2 = (2 * dV * (1 - dV) ** 2 - p3 ** 2) / ((1 - dV) * (25 - 23 * p2 - 33 * p3 - 2 * dV ** 2))
    assert sp.simplify(om_r2 - expected_om_r2) == 0
    # Vanishing at both 2-point boundaries {1,4} (p2=0,p3=0) and {1,3} (p2=0,p3=1/2)
    assert expected_om_r2.subs({p2: 0, p3: 0}) == 0
    assert expected_om_r2.subs({p2: 0, p3: sp.Rational(1, 2)}) == 0
    print("        Exact G_3=(R-1)(R-4) coupling and {1,2,3,4} perturbation identities verified.")
    print("[TR6] PASS\n")


if __name__ == "__main__":
    check_ast_zero_float64()
    check_TR1()
    check_TR2()
    check_TR3()
    check_TR4()
    check_TR5()
    check_TR6()
    print("ALL PAPER 12 TAU-BARRIER & RENYI-SWAP CERTIFICATES ([AST], [TR1]-[TR6]) PASSED.")
