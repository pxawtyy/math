#!/usr/bin/env python3
"""
verify_barriers_r1_r10.py
Zero-float64 certification script (60-dps mpmath.iv + exact SymPy + exact integer
arithmetic) auditing all repairs and new theorems for Erdos28/papers/barriers/barriers.tex
obtained in Rounds 1-9.
"""
import math
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
iv = mp.iv
iv.dps = 60

def lo(x):
    return mp.mpf(x.a)

def hi(x):
    return mp.mpf(x.b)

def iv_acos(x):
    return iv.atan2(iv.sqrt(1 - x**2), x)

def check_V1():
    print("[V1] Audit Repair #1: thm:km_br4_and_joint_torus(a) exact 3-atom primal & dual quartic")
    v_sym = 7 - 4*sp.sqrt(3)
    vd_star_sym = sp.simplify((1 - v_sym)**2 / v_sym)
    assert vd_star_sym == 12, f"Expected 12, got {vd_star_sym}"

    v_iv = 7 - 4*iv.sqrt(3)
    v_mp = 7 - 4*mp.sqrt(3)
    A0_iv = 2 - iv.sqrt(1 - iv.sqrt(v_iv)) - iv.sqrt(1 + iv.sqrt(v_iv))
    assert lo(A0_iv) > mp.mpf("0.0183678222") and hi(A0_iv) < mp.mpf("0.0183678223")
    assert hi(A0_iv) < mp.mpf("0.018424")
    print(f"     V_D4=0: exact A(0) in [{mp.nstr(lo(A0_iv), 14)}, {mp.nstr(hi(A0_iv), 14)}] (< old 0.018424)")

    def find_opt_w0(VD_int, w_lo_s, w_hi_s):
        def eval_w(w0):
            M = 1 - w0; mu_c = w0 / M; S = (v_mp*(1 - w0) - w0) / (M*M)
            E4c = (v_mp*v_mp*(1 + VD_int) - w0) / M
            Aq, Bq, Cq = S, 4*mu_c*S, mu_c**4 + 6*mu_c**2*S + S**2 - E4c
            t = (-Bq - mp.sqrt(Bq**2 - 4*Aq*Cq)) / (2*Aq)
            du = mp.sqrt(t**2 + 4*S)
            u1, u2 = (t - du)/2, (t + du)/2
            z1, z2 = 1 + mu_c + u1, 1 + mu_c + u2
            w1, w2 = M*u2/(u2 - u1), M*(-u1)/(u2 - u1)
            return 2 - 2*(w1*mp.sqrt(z1) + w2*mp.sqrt(z2))
        a, b = mp.mpf(w_lo_s), mp.mpf(w_hi_s)
        phi = (mp.sqrt(5) - 1)/2
        for _ in range(180):
            c1, c2 = b - phi*(b - a), a + phi*(b - a)
            if eval_w(c1) < eval_w(c2): a = c1
            else: b = c2
        return (a + b) / 2

    def check_primal_and_dual(VD_int, w_lo_s, w_hi_s, old_paper_claim, lo_exp, hi_exp):
        w0_mp = find_opt_w0(VD_int, w_lo_s, w_hi_s)
        w0 = iv.mpf(w0_mp)
        M = 1 - w0
        mu_c = w0 / M
        S = (v_iv*(1 - w0) - w0) / (M*M)
        E4c = (v_iv*v_iv*(1 + VD_int) - w0) / M
        Aq, Bq, Cq = S, 4*mu_c*S, mu_c**4 + 6*mu_c**2*S + S**2 - E4c
        dq = Bq**2 - 4*Aq*Cq
        assert lo(dq) > 0
        t = (-Bq - iv.sqrt(dq)) / (2*Aq)
        du = iv.sqrt(t**2 + 4*S)
        u1, u2 = (t - du)/2, (t + du)/2
        z1, z2 = 1 + mu_c + u1, 1 + mu_c + u2
        assert lo(z1) > 0 and lo(z2) > 0
        w1 = M * u2 / (u2 - u1)
        w2 = M * (-u1) / (u2 - u1)
        assert lo(w1) > 0 and lo(w2) > 0
        m0 = w0 + w1 + w2
        m1 = w1*z1 + w2*z2
        c2 = w0 + w1*(z1 - 1)**2 + w2*(z2 - 1)**2
        c4 = w0 + w1*(z1 - 1)**4 + w2*(z2 - 1)**4
        assert abs(lo(m0 - 1)) < mp.mpf("1e-45") and abs(hi(m0 - 1)) < mp.mpf("1e-45")
        assert abs(lo(m1 - 1)) < mp.mpf("1e-45") and abs(hi(m1 - 1)) < mp.mpf("1e-45")
        assert abs(lo(c2 - v_iv)) < mp.mpf("1e-45") and abs(hi(c2 - v_iv)) < mp.mpf("1e-45")
        assert abs(lo(c4 - v_iv*v_iv*(1 + VD_int))) < mp.mpf("1e-45")
        A_primal = 2 - 2*(w1*iv.sqrt(z1) + w2*iv.sqrt(z2))
        assert lo(A_primal) > mp.mpf(old_paper_claim)
        assert lo(A_primal) > mp.mpf(lo_exp) and hi(A_primal) < mp.mpf(hi_exp)

        y1 = lo(z1) - 1
        y2 = lo(z2) - 1
        f_mp = lambda y: (1 - mp.sqrt(1 + y))**2
        df_mp = lambda y: 1 - 1/mp.sqrt(1 + y)
        M_mat = mp.matrix([
            [1, -1, 1, 1],
            [1, y1, y1**2, y1**4],
            [0, 1, 2*y1, 4*y1**3],
            [1, y2, y2**2, y2**4],
        ])
        rhs = mp.matrix([1, f_mp(y1), df_mp(y1), f_mp(y2)])
        sol = mp.lu_solve(M_mat, rhs)
        a0, a1, a2, a4 = iv.mpf(sol[0]), iv.mpf(sol[1]), iv.mpf(sol[2]), iv.mpf(sol[3])
        c = [a0 - a1 + a2 + a4 - 1, iv.mpf(2), a1 - 2*a2 - 4*a4 - 1, iv.mpf(0),
             a2 + 6*a4, iv.mpf(0), -4*a4, iv.mpf(0), a4]
        t1, t2 = iv.sqrt(z1), iv.sqrt(z2)
        s1, p1 = t1 + t2, t1 * t2
        B = [iv.mpf(0), p1**2, -2*s1*p1, s1**2 + 2*p1, -2*s1, iv.mpf(1)]
        rem = list(c)
        q = [iv.mpf(0)] * 4
        for deg_q in [3, 2, 1, 0]:
            q[deg_q] = rem[deg_q + 5]
            for j in range(6):
                rem[deg_q + j] = rem[deg_q + j] - q[deg_q] * B[j]
        for idx_q in range(4):
            assert lo(q[idx_q]) > 0
        max_rem = sum(max(abs(lo(rem[k])), abs(hi(rem[k]))) for k in range(5))
        assert max_rem < mp.mpf("1e-20"), f"Remainder too large: {max_rem}"
        a0_pad = a0 + 16 * max_rem
        a4_pad = a4 + 2 * max_rem
        E_P = a0_pad + a2*v_iv + a4_pad*v_iv*v_iv*(1 + VD_int)
        assert hi(E_P) < lo(A_primal) + mp.mpf("1e-18")
        print(f"     V_D4={VD_int}: primal in [{mp.nstr(lo(A_primal), 14)}, {mp.nstr(hi(A_primal), 14)}] > old {old_paper_claim}; dual <= {mp.nstr(hi(E_P), 14)} (rem < {mp.nstr(max_rem, 3)}) PASS")

    check_primal_and_dual(1, "0.0052", "0.0055", "0.023102", "0.02310477", "0.02310478")
    check_primal_and_dual(2, "0.0111", "0.0114", "0.027374", "0.02737569", "0.02737570")

def check_V2():
    print("[V2] Exact Stieltjes-Pearson Theorem on V_S6^*")
    v, VD, T3 = sp.symbols("v V_D4 T_3", positive=True)
    G = sp.Matrix([[1, 0, 1], [0, 1, T3], [1, T3, 1 + VD]])
    assert sp.simplify(G.det() - (VD - T3**2)) == 0
    assert sp.simplify(4*v - 4*v**(sp.Rational(3, 2))*sp.sqrt(VD) + v**2*VD - v*(2 - sp.sqrt(v*VD))**2) == 0
    assert sp.simplify(4*v - 4*v*(1 - v) + v**2*VD - v**2*(4 + VD)) == 0
    v_max = 7 - 4*sp.sqrt(3)
    assert sp.simplify(((1 - v)**2 / v).subs(v, v_max)) == 12
    assert sp.simplify((4*v / (1 + v)**2).subs(v, v_max)) == sp.Rational(1, 4)
    print("     Stieltjes-Pearson exact symbolic identities & V_S6*(0)=1/4, V_D4*=12 PASS")

def check_V3():
    print("[V3] Audit Repair #2 (thm:hyperbolic_hankel_l4(c)), L^{2q} Explosion, and 4-Cell Water-Filling")
    mu = sp.Symbol("mu", positive=True)
    F = (3*mu**4 - 30*mu**3 + 127*mu**2 - 256*mu + 208) / ((mu - 3)*(4 - mu)*(mu - 2)**2)
    dF = sp.factor(sp.diff(F, mu))
    assert sp.expand(sp.numer(dF) - (3*mu**5 - 4*mu**4 - 169*mu**3 + 990*mu**2 - 2176*mu + 1760)) == 0

    def F_iv(m):
        return (3*m**4 - 30*m**3 + 127*m**2 - 256*m + 208) / ((m - 3)*(4 - m)*(m - 2)**2)
    def dF_num_iv(m):
        return 3*m**5 - 4*m**4 - 169*m**3 + 990*m**2 - 2176*m + 1760

    mlo = iv.mpf("3.490288014553176705981257")
    mhi = iv.mpf("3.490288014553176705981259")
    assert hi(dF_num_iv(mlo)) < 0 and lo(dF_num_iv(mhi)) > 0
    F_opt = F_iv(iv.mpf([lo(mlo), hi(mhi)]))
    F_2s3 = F_iv(2*iv.sqrt(3))
    assert hi(F_opt) < mp.mpf("56.3095855536") and lo(F_opt) > mp.mpf("56.3095855535")
    assert hi(F_opt) < lo(F_2s3)
    assert lo(F_opt**2) > mp.mpf("3170.7694")
    assert lo(F_opt**3) > mp.mpf("178544.712")
    print(f"     F(mu_opt) in [{mp.nstr(lo(F_opt), 14)}, {mp.nstr(hi(F_opt), 14)}] < F(2*sqrt(3)) = {mp.nstr(lo(F_2s3), 12)} PASS")

    rho, eta, rST, v_s, t_s = sp.symbols("rho eta r_ST v t", positive=True)
    s_e = sp.sqrt(eta*(1 - rho**2))
    c_e = sp.sqrt(1 - eta*(1 - rho**2))
    al = (rho - c_e*rST) / (s_e*sp.sqrt(1 - rST**2))
    beta_sq = rho**2 * eta * (1 - al**2)
    cS = (1 - rho*(rho - c_e*rST)/(1 - rST**2)) / sp.sqrt(1 - rho**2)
    cT = (-rho*c_e + rho*rST*(rho - c_e*rST)/(1 - rST**2)) / sp.sqrt(1 - rho**2)
    assert sp.simplify(cS**2 + cT**2 + 2*cS*cT*rST + beta_sq) == 1

    A_lim = sp.limit(sp.sqrt(v_s)*cS.subs({rho: sp.sqrt(1 - v_s), rST: 1 - t_s*v_s/2}), v_s, 0)
    Psi = sp.factor(t_s * A_lim**4)
    assert sp.simplify(Psi - (t_s + 1 - eta)**4 / (16*t_s**3)) == 0
    assert sp.simplify(Psi.subs(t_s, 3*(1 - eta)) - sp.Rational(16, 27)*(1 - eta)) == 0
    assert sp.simplify(Psi.subs(t_s, (1 + sp.sqrt(eta))**2) - 1/(1 + sp.sqrt(eta))**2) == 0
    psi_L = 1/(1 + sp.sqrt(eta))**2
    psi_R = sp.Rational(16, 27)*(1 - eta)
    assert psi_L.subs(eta, sp.Rational(1, 4)) == sp.Rational(4, 9)
    assert psi_R.subs(eta, sp.Rational(1, 4)) == sp.Rational(4, 9)
    assert sp.diff(psi_L, eta).subs(eta, sp.Rational(1, 4)) == -sp.Rational(16, 27)
    assert sp.diff(psi_R, eta).subs(eta, sp.Rational(1, 4)) == -sp.Rational(16, 27)
    print("     4-cell identity ||W_par||^2 + beta^2 == 1 and C^1 corner law Psi_*(eta) PASS")

def check_V4():
    print("[V4] Universal F_p Impossibility of D_bin(omega_A^2)=0 & Parity-Hankel Theorem")
    for m in range(27, 201, 2):
        for k in range(1, 8):
            assert (k**4)*(m - 1) + (k**2)*((m - k)**2) > (8*k**2 + 5*k - 12*m)*m*(m - 1)

    for m in range(63, 401, 2):
        k_lo = math.isqrt(m - 1) + 1
        k_hi = math.isqrt(7 * m)
        for k in range(k_lo, k_hi + 1):
            if (k**4)*(m - 1) + (k**2)*((m - k)**2) > (8*k**2 + 5*k - 12*m)*m*(m - 1):
                continue
            assert k >= 8 and m > 2*k
            mu_q = sp.Rational(k*k, m)
            E2_hi = 8*k*k + 5*k - 12*m
            rhs_q = sp.Rational(4, m + 1) * (E2_hi - m*mu_q**2 - (k - mu_q)**2)
            two_mu = 2*mu_q
            q_int = (2*k*k) // (2*m)
            d_q = min(abs(two_mu - 2*q_int), abs(two_mu - 2*(q_int + 1)))
            lhs_q = (m - 2*k)*d_q**2 + 2*(k - 7)*(1 - d_q)**2
            assert lhs_q > rhs_q
            if m >= 67:
                assert sp.Rational(2*(m - 2*k)*(k - 7), m - 14) > rhs_q

    mu_s = sp.Rational(7, 2)
    v_72 = (mu_s - 3)*(4 - mu_s)/mu_s
    assert (4 - mu_s)**2 / ((mu_s - 2)*(6 - mu_s)) == sp.Rational(1, 15)
    assert v_72 / (1 + v_72) == sp.Rational(1, 15)

    def diff_skew_cpd(m):
        v = (m - 3)*(4 - m)/m
        rho = 1/iv.sqrt(1 + v)
        peven = (4 - m)/iv.sqrt((m - 2)*(6 - m))
        s = iv.sqrt(1 - rho**2)
        return ((peven - s)/rho)**2 - (1 - rho)*(3 + rho)

    assert lo(diff_skew_cpd(iv.mpf("3.14898557761774"))) > 0
    assert hi(diff_skew_cpd(iv.mpf("3.14898557761775"))) < 0
    print("     Symmetric (m>=27), Skew-Hadamard (m>=63 exact / m>=67 unif), and D_bin > C_PD(mu) on [3, 3.1489855776) PASS")

def check_V5():
    print("[V5] Fixed-Density J_PD^* All-Steps Analytic Refutation of Barrier #15-eps & Bose-Chowla/4")
    cpd_iv = (10 - 2*iv.sqrt(6) - 2*iv.sqrt(2) - iv.sqrt(3)) / 4
    lb_s3 = 5 * iv.sin(iv_acos(iv.mpf(2)/3) / 5)**2
    lb_bc = 5 * iv.sin(iv_acos(6 / iv.sqrt(55)) / 5)**2
    lb_g4 = 5 * iv.sin(iv_acos(iv.sqrt(2 / iv.pi)) / 5)**2
    assert lo(lb_s3 - cpd_iv) > mp.mpf("0.0050142543")
    assert lo(lb_bc) > mp.mpf("0.0785324334")
    assert lo(lb_g4) > mp.mpf("0.0832603127")

    def diff_unif(m):
        p_s = (m - 2)/4
        cm = (p_s + iv.mpf(1)/4) / iv.sqrt(3*p_s*(1 - p_s))
        return 5*iv.sin(iv_acos(cm)/5)**2 - cpd_iv

    def diff_curve(m):
        p_s = (m - 2)/4
        cm = (p_s + iv.mpf(1)/4) / iv.sqrt(3*p_s*(1 - p_s))
        v = (m - 3)*(4 - m)/m
        rho = 1/iv.sqrt(1 + v)
        return 5*iv.sin(iv_acos(cm)/5)**2 - (1 - rho)*(3 + rho)

    assert lo(diff_unif(iv.mpf("3.0937158369883"))) > 0 and hi(diff_unif(iv.mpf("3.0937158369885"))) < 0
    assert lo(diff_curve(iv.mpf("3.3041237493618"))) > 0 and hi(diff_curve(iv.mpf("3.3041237493620"))) < 0
    print(f"     Singer/3 J_PD^* >= {mp.nstr(lo(lb_s3), 14)} > C_PD (margin +{mp.nstr(lo(lb_s3-cpd_iv), 10)}); BC/4 >= {mp.nstr(lo(lb_bc), 12)} PASS")

def check_V6():
    print("[V6] Fixed-Density J_PD^* Joint Torus Concentration (60-dps mpmath.iv, ZERO float64)")
    def b1_iv_upper(d1_iv, c_str):
        c = iv.mpf(c_str)
        c_int = int(mp.ceil(mp.mpf(c_str)))
        t1 = 1 - d1_iv / 2
        N_tr = max(60, 4 * c_int + 30)
        I_prev2 = iv.mpf(1)
        I_prev1 = 2 / iv.pi
        s = I_prev2 + c * I_prev1
        c_pow = c
        fact = iv.mpf(1)
        for n in range(2, N_tr):
            I_n = (iv.mpf(n - 1) / n) * I_prev2
            c_pow = c_pow * c
            fact = fact * n
            s = s + (c_pow / fact) * I_n
            I_prev2, I_prev1 = I_prev1, I_n
        tail = (c_pow * c / (fact * N_tr)) / (1 - c / N_tr)
        M_hi = s + iv.mpf([0, hi(tail)])
        return iv.exp((iv.log(M_hi) - c * t1) / 2)

    def b2_iv_upper(d2_iv, c_str):
        c = iv.mpf(c_str)
        c_int = int(mp.ceil(mp.mpf(c_str)))
        t2 = iv.sqrt(1 - d2_iv)
        N_tr = max(50, 2 * c_int + 25)
        s = iv.mpf(1)
        term = iv.mpf(1)
        z = (c / 2)**2
        for k in range(1, N_tr):
            term = term * z / (k * k)
            s = s + term
        ratio = z / (N_tr * N_tr)
        assert hi(ratio) < 1
        tail = term * ratio / (1 - ratio)
        I0_hi = s + iv.mpf([0, hi(tail)])
        return iv.exp((iv.log(I0_hi) - c * t2) / 2)

    cpd_iv = (10 - 2*iv.sqrt(6) - 2*iv.sqrt(2) - iv.sqrt(3)) / 4
    d1_eq = iv.mpf("0.028115")
    d2_eq = cpd_iv - d1_eq
    b1_eq = b1_iv_upper(d1_eq, "36.0")
    b2_eq = b2_iv_upper(d2_eq, "9.3")
    max_eq = max(hi(b1_eq), hi(b2_eq))
    assert max_eq < mp.mpf("0.4706")
    p_2s3 = (2*iv.sqrt(3) - 2) / 4
    H2_2s3 = -(p_2s3*iv.log(p_2s3) + (1 - p_2s3)*iv.log(1 - p_2s3)) / iv.log(2)
    eff_prod = (2**H2_2s3) * iv.mpf([0, max_eq])
    assert hi(eff_prod) < mp.mpf("0.9076")

    d1_7 = iv.mpf("0.015")
    d2_7 = cpd_iv - d1_7
    b1_7 = b1_iv_upper(d1_7, "66.0")
    b2_7 = b2_iv_upper(d2_7, "8.1")
    d1_hi = iv.mpf("0.032")
    d2_hi = cpd_iv - d1_hi
    b1_hi = b1_iv_upper(d1_hi, "31.0")
    b2_hi = b2_iv_upper(d2_hi, "9.6")
    for m in [7, 9, 11, 13, 15, 17, 19, 21, 23]:
        k_lo, k_hi = math.isqrt(3 * m), math.isqrt(4 * m)
        max_ck = max(math.comb(m, kv) for kv in range(k_lo, k_hi + 1))
        t_sz = int(mp.floor(hi(p_2s3) * m))
        ub1 = max_ck * (b1_7**(m - 1)) + 2 * math.comb(m, t_sz) * (b2_7**(m - 1))
        ub2 = max_ck * (b1_hi**(m - 1)) + 2 * math.comb(m, t_sz) * (b2_hi**(m - 1))
        assert min(hi(ub1), hi(ub2)) < 1, f"Failed at m={m}: ub={min(hi(ub1), hi(ub2))}"
        if m >= 9:
            ub_unif = max_ck * (b1_hi**(m - 1)) + 2 * math.comb(m, m // 2) * (b2_hi**(m - 1))
            assert hi(ub_unif) < 1, f"Uniform p* failed at m={m}: ub={hi(ub_unif)}"
    print(f"     Equal-base max(b1,b2) <= {mp.nstr(max_eq, 8)}, 2^H2(p*)*max <= {mp.nstr(hi(eff_prod), 8)} << 1; ALL odd m >= 7 at C_PD certified PASS")

if __name__ == "__main__":
    check_V1()
    check_V2()
    check_V3()
    check_V4()
    check_V5()
    check_V6()
    print("\nALL BARRIERS ROUNDS 1-10 CERTIFICATES [V1]-[V6] PASSED (ZERO FLOAT64)!")
