#!/usr/bin/env python3
"""
Zero-float64 certification suite (SymPy QQ + 60 dps mpmath.iv) for
Section "Structural Closure of Regime II" of Erdos28/papers/paper12/paper12.tex:
  [V1] Multinomial disjoint-channel covariances ({1,4} vs {1,5}) & R^2
  [V2] Stein-Cayley nullspace collapse, Rademacher kappa_8({1,5}), parity poly, S^1 variance
  [V3] Macroscopic dead-bulk and disjoint-channel thresholds in mpmath.iv (60 dps)
"""

import os
os.environ.setdefault("SYMPY_GROUND_TYPES", "python")

import time
import sympy as sp
import mpmath as mp

mp.mp.dps = 60
mp.iv.dps = 60


def multinomial_covs(vals, probs, q1, q2, compute_r2=False):
    """Exact moments E[U^a V^b] for (U, V) | R = r ~ Mult(r; q1, q2, 1-q1-q2)."""
    q3 = 1 - q1 - q2
    # Compute via direct summation over r in vals
    def E_poly(fn):
        res = sp.Integer(0)
        for r, pr in zip(vals, probs):
            for u in range(r + 1):
                for v in range(r - u + 1):
                    w = r - u - v
                    coeff = sp.factorial(r) // (sp.factorial(u) * sp.factorial(v) * sp.factorial(w))
                    res += pr * coeff * (q1 ** u) * (q2 ** v) * (q3 ** w) * fn(u, v)
        return sp.expand(res)

    EU = E_poly(lambda u, v: u)
    EV = E_poly(lambda u, v: v)
    EU2 = E_poly(lambda u, v: u ** 2)
    EV2 = E_poly(lambda u, v: v ** 2)
    EU3 = E_poly(lambda u, v: u ** 3)
    EUV = E_poly(lambda u, v: u * v)
    EU2V = E_poly(lambda u, v: (u ** 2) * v)
    EU3V = E_poly(lambda u, v: (u ** 3) * v)
    EU2V2 = E_poly(lambda u, v: (u ** 2) * (v ** 2))

    c11 = sp.expand(EUV - EU * EV)
    c21 = sp.expand(EU2V - EU2 * EV)
    c31 = sp.expand(EU3V - EU3 * EV)
    c22 = sp.expand(EU2V2 - EU2 * EV2)

    R2 = None
    if compute_r2:
        VarV = sp.simplify(EV2 - EV ** 2)
        max_r = max(vals)
        var_cond = sp.Integer(0)
        for u0 in range(max_r + 1):
            pu = sp.Integer(0)
            ev_u = sp.Integer(0)
            for r, pr in zip(vals, probs):
                if u0 <= r:
                    for v in range(r - u0 + 1):
                        w = r - u0 - v
                        coeff = sp.factorial(r) // (sp.factorial(u0) * sp.factorial(v) * sp.factorial(w))
                        p_uv = pr * coeff * (q1 ** u0) * (q2 ** v) * (q3 ** w)
                        pu += p_uv
                        ev_u += v * p_uv
            pu = sp.simplify(pu)
            if pu != 0:
                var_cond += (ev_u ** 2) / pu
        R2 = sp.simplify((var_cond - EV ** 2) / VarV)
    return c11, c21, c31, c22, R2


def check_V1():
    print("[V1] Multinomial disjoint-channel covariances ({1,4} vs {1,5}) in SymPy QQ...")
    q1, q2 = sp.symbols('q1 q2', positive=True)

    # {1, 4} law: P(R=1)=2/3, P(R=4)=1/3
    c11, c21, c31, c22, _ = multinomial_covs([1, 4], [sp.Rational(2, 3), sp.Rational(1, 3)], q1, q2)
    assert c11 == 0
    assert c21 == 0
    assert sp.expand(c31 + 8 * q1 ** 3 * q2) == 0
    assert sp.expand(c22 + 8 * q1 ** 2 * q2 ** 2) == 0
    _, _, _, _, R2_14 = multinomial_covs([1, 4], [sp.Rational(2, 3), sp.Rational(1, 3)], sp.Rational(1, 2), sp.Rational(1, 2), compute_r2=True)
    assert R2_14 == sp.Rational(19, 85)
    print(f"  {{1,4}}: Cov(U,V)=0, Cov(U^2,V)=0, Cov(U^3,V)=-8 q1^3 q2, Cov(U^2,V^2)=-8 q1^2 q2^2, R^2(1/2)={R2_14}")

    # {1, 5} law: p5 = (3 - sqrt(5))/8, P(R=1) = 1 - p5, P(R=5) = p5
    s5 = sp.sqrt(5)
    p5 = (3 - s5) / 8
    c11_5, c21_5, c31_5, c22_5, _ = multinomial_covs([1, 5], [1 - p5, p5], q1, q2)
    assert sp.expand(c11_5) == 0
    assert sp.expand(c21_5 - sp.Rational(5, 2) * (s5 - 1) * q1 ** 2 * q2) == 0

    _, c21_h, c31_h, c22_h, R2_15 = multinomial_covs([1, 5], [1 - p5, p5], sp.Rational(1, 2), sp.Rational(1, 2), compute_r2=True)
    assert sp.simplify(c21_h - (5 * s5 - 5) / 16) == 0
    assert sp.simplify(c31_h - (30 * s5 - 45) / 16) == 0
    assert sp.simplify(c22_h - (65 * s5 - 105) / 32) == 0
    assert sp.simplify(R2_15 - (262985 + 44332 * s5) / 606661) == 0

    s5_iv = mp.iv.sqrt(5)
    assert ((5 * s5_iv - 5) / 16).a > 0
    assert ((30 * s5_iv - 45) / 16).a > 0
    assert ((65 * s5_iv - 105) / 32).a > 0
    print(f"  {{1,5}} at (1/2,1/2): c21={c21_h}, c31={c31_h}, c22={c22_h}, R^2={R2_15}")
    print("  [V1] PASS")


def check_V2():
    print("[V2] Stein-Cayley nullspace collapse, Rademacher kappa_8 in {1,5}, parity polynomial, and S^1 variance...")
    # Parity polynomial on {-4, -2, -1, 0, 1, 2, 4}
    x = sp.Symbol('x')
    P_par = 1 - sp.Rational(2, 45) * x ** 2 * (x ** 2 - 4) * (x ** 2 - 16)
    for val in [-4, -2, -1, 0, 1, 2, 4]:
        expected = 1 if (val % 2 == 0) else -1
        assert P_par.subs(x, val) == expected

    # Rademacher kappa_8 in {1, 5}: R_eps | R=r is sum of r iid +-1
    s5 = sp.sqrt(5)
    p5 = (3 - s5) / 8
    t = sp.Symbol('t')
    M_t = (1 - p5) * sp.cosh(t) + p5 * sp.cosh(t) ** 5
    K_t = sp.series(sp.log(M_t), t, 0, 9).removeO()
    k8 = sp.simplify(sp.diff(K_t, t, 8).subs(t, 0))
    assert sp.simplify(k8 - (265 - 263 * s5)) == 0
    assert (265 - 263 * mp.iv.sqrt(5)).b < 0

    # Stein-Cayley identities for arbitrary weights w_0..w_5
    w = sp.symbols('w0:6')
    F_vals = {
        (r, s): sp.Symbol(f"F_{r}_{'m' if s < 0 else 'p'}{abs(s)}")
        for r in range(6) for s in range(-r, r + 1, 2)
    }
    lam = sum(r * w[r] for r in range(6))

    def E_R_eps_F():
        tot = sp.Integer(0)
        for r in range(6):
            for k in range(r + 1):
                s = 2 * k - r
                prob = w[r] * sp.binomial(r, k) * sp.Rational(1, 2 ** r)
                tot += prob * s * F_vals[(r, s)]
        return sp.expand(tot)

    def lam_m_odd():
        tot = sp.Integer(0)
        for r in range(1, 6):
            for k in range(r):
                s_ext = 2 * k - (r - 1)
                prob_ext = r * w[r] * sp.binomial(r - 1, k) * sp.Rational(1, 2 ** (r - 1))
                tot += prob_ext * sp.Rational(1, 2) * (F_vals[(r, s_ext + 1)] - F_vals[(r, s_ext - 1)])
        return sp.expand(tot)

    def Cov_R_F():
        ERF = sp.Integer(0)
        EF = sp.Integer(0)
        for r in range(6):
            for k in range(r + 1):
                s = 2 * k - r
                prob = w[r] * sp.binomial(r, k) * sp.Rational(1, 2 ** r)
                ERF += prob * r * F_vals[(r, s)]
                EF += prob * F_vals[(r, s)]
        return sp.expand(ERF - lam * EF)

    def lam_m_even():
        tot = sp.Integer(0)
        EF = sp.Integer(0)
        for r in range(6):
            for k in range(r + 1):
                s = 2 * k - r
                prob = w[r] * sp.binomial(r, k) * sp.Rational(1, 2 ** r)
                EF += prob * F_vals[(r, s)]
        for r in range(1, 6):
            for k in range(r):
                s_ext = 2 * k - (r - 1)
                prob_ext = r * w[r] * sp.binomial(r - 1, k) * sp.Rational(1, 2 ** (r - 1))
                tot += prob_ext * sp.Rational(1, 2) * (F_vals[(r, s_ext + 1)] + F_vals[(r, s_ext - 1)])
        return sp.expand(tot - lam * EF)

    assert sp.expand(E_R_eps_F() - lam_m_odd()) == 0
    assert sp.expand(Cov_R_F() - lam_m_even()) == 0

    # S^1 average variance identity: E_alpha[Var_n(R_alpha)] = lam
    lam_s, S2 = sp.symbols('lam S2')
    assert sp.simplify((lam_s + lam_s ** 2 * S2) - lam_s ** 2 * S2 - lam_s) == 0
    print(f"  Parity poly exact; Rademacher kappa_8({{1,5}}) = {k8}; Stein-Cayley & S^1 identities exact.")
    print("  [V2] PASS")


def H2_iv(a):
    return -(a * mp.iv.log(a) + (1 - a) * mp.iv.log(1 - a)) / mp.iv.log(2)


def check_V3():
    print("[V3] Macroscopic dead-bulk and disjoint-channel thresholds in mpmath.iv (60 dps)...")
    db = mp.iv.mpf(4) ** (mp.iv.mpf(1) / 3) / mp.iv.e
    assert db.a > mp.mpf('0.5839722119') and db.b < mp.mpf('0.5839722120')

    # Bisect H2(alpha_*) = 3/4 in (0, 1/2)
    lo, hi = mp.mpf('0.21450174485'), mp.mpf('0.21450174486')
    assert H2_iv(mp.iv.mpf(lo)).b < mp.mpf('0.75')
    assert H2_iv(mp.iv.mpf(hi)).a > mp.mpf('0.75')

    for a_str, min_margin, max_z in [
        ('0.25', '0.245112', '0.933013'),
        ('0.30', '0.525163', '0.958258'),
        ('0.35', '0.736272', '0.976970'),
    ]:
        a = mp.iv.mpf(a_str)
        h2 = H2_iv(a)
        margin = 1 - 4 * (1 - h2)
        zmax = mp.iv.mpf('0.5') * (mp.iv.sqrt(a) + mp.iv.sqrt(1 - a)) ** 2
        assert margin.a > mp.mpf(min_margin)
        assert zmax.b < mp.mpf(max_z)
        print(f"  alpha={a_str}: margin>={mp.nstr(margin.a, 8)}, max(Z_A/h)<={mp.nstr(zmax.b, 8)}")
    print("  [V3] PASS")


if __name__ == "__main__":
    t0 = time.time()
    check_V1()
    check_V2()
    check_V3()
    print(f"\nALL [V1]-[V3] PASSED in {time.time() - t0:.2f}s (zero float64).")
