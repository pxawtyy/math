#!/usr/bin/env python3
"""
Exact verifier for the cubic/quintic sign proposition at h >= 5
(Proposition prop:quintic_phase_h5 in Erdos28/papers/paper12/paper12.tex).

All checks are exact or interval-enclosed:
  [C1a] SymPy QQ identities for a {1,2,3,4}-supported R with
        mu = 5/2 - eps, s = P({2,3}), delta = P(3) - P(2):
        m2 = 9/4 - eps^2 - 2s, d m3 / d delta = -1, and the worst case
        delta = s = s_max = (9 eps - 10 eps^2)/20 giving
        20 m3_worst / eps = 20 eps^2 - 44 eps + 81.
  [C1b] SymPy QQ + Sturm (sp.count_roots) for kappa5 = m5 - 10 m2 m3:
        d kappa5 / d delta = 20(1 - eps^2 - s) >= 71/40 on the domain,
        concavity in s at delta = s with vertex beyond s_max, and
        Q(eps) = 120 eps^4 + 100 eps^3 - 686 eps^2 + 1519 eps - 1440
        certified <= Q(9/10) = -59616/125 < 0 via Q' > 0.
  [C2] mpmath.iv at 40 dps: (3/e^2)^(1/3) < (2/e)^(1/2), proved by
        raising to the 6th power (9/e^4 < 8/e^3 iff e > 9/8) and by
        direct interval comparison of the two roots.
  [C3] Exact integer substitute only: for R in {1,4},
        R(R-1)(R-2)(R-3)(R-4) = 0 in ZZ.  This script makes NO claim
        of certified existence of a signed convolution block B; any
        Fourier cubic-root witness is numerical/heuristic and is
        deliberately outside this verifier.

Only int, Fraction, SymPy QQ, Sturm root counting and mpmath.iv
(40 dps) are used.  No inexact real arithmetic and no array library
appears in any bound or assertion below.
"""

from fractions import Fraction

import sympy as sp
from mpmath import iv

iv.dps = 40


def verify_c1a_c1b():
    eps, s, delta = sp.symbols("eps s delta")
    mu = sp.Rational(5, 2) - eps

    # Probabilities on {1,2,3,4} from (sum = 1, mean = mu, s, delta):
    # p2+p3 = s, p3-p2 = delta, and p1+p4 = 1-s with p1+4 p4 fixed by mu.
    p2 = (s - delta) / 2
    p3 = (s + delta) / 2
    p4 = ((mu - 1) - sp.Rational(3, 2) * s - delta / 2) / 3
    p1 = 1 - s - p4
    probs = {1: p1, 2: p2, 3: p3, 4: p4}

    assert sp.expand(sum(probs.values()) - 1) == 0
    assert sp.expand(sum(k * v for k, v in probs.items()) - mu) == 0

    def central(n):
        return sp.expand(sum(v * (k - mu) ** n for k, v in probs.items()))

    m2, m3, m5 = central(2), central(3), central(5)
    kappa5 = sp.expand(m5 - 10 * m2 * m3)

    # ---- [C1a] exact QQ identities -------------------------------------
    # m2 = (4-mu)(mu-1) - 2s = 9/4 - eps^2 - 2s.
    assert sp.expand((4 - mu) * (mu - 1) - (sp.Rational(9, 4) - eps**2)) == 0
    assert sp.expand(m2 - (sp.Rational(9, 4) - eps**2 - 2 * s)) == 0

    # Key identity behind eps in (0, 9/10):
    #   (9/10) mu - m2 = eps^2 - (9/10) eps + 2s.
    # Under m2 >= c mu with c > 9/10 and mu > 0 the left side is < 0,
    # forcing eps(eps - 9/10) + 2s < 0, hence 0 < eps < 9/10 and
    # 2s < (9/10) eps - eps^2.
    assert sp.expand(
        sp.Rational(9, 10) * mu - m2
        - (eps**2 - sp.Rational(9, 10) * eps + 2 * s)
    ) == 0

    s_max = (9 * eps - 10 * eps**2) / 20
    assert sp.expand((sp.Rational(9, 10) * eps - eps**2) - 2 * s_max) == 0
    # Crude uniform bound s_max <= 81/800 (used only for the 71/40 bound):
    assert sp.expand(
        (sp.Rational(81, 800) - s_max) - (20 * eps - 9) ** 2 / 800
    ) == 0

    # m3 = -delta - 6 eps s - 2 eps^3 + (9/2) eps; hence d m3/d delta = -1.
    m3_claim = -delta - 6 * eps * s - 2 * eps**3 + sp.Rational(9, 2) * eps
    assert sp.expand(m3 - m3_claim) == 0
    assert sp.expand(sp.diff(m3, delta) + 1) == 0

    # At delta = s: m3 = -(1 + 6 eps) s - 2 eps^3 + (9/2) eps, strictly
    # decreasing in s for eps > 0, so the minimum on the closure
    # 0 <= s <= s_max is at delta = s = s_max.
    m3_at_delta_eq_s = sp.expand(m3.subs(delta, s))
    assert sp.expand(sp.diff(m3_at_delta_eq_s, s) + (1 + 6 * eps)) == 0
    m3_worst = sp.expand(m3_at_delta_eq_s.subs(s, s_max))
    m3_worst_claim = eps * (20 * eps**2 - 44 * eps + 81) / 20
    assert sp.expand(m3_worst - m3_worst_claim) == 0
    # 20 eps^2 - 44 eps + 81 = 20 (eps - 11/10)^2 + 284/5 > 0.
    assert sp.expand(
        (20 * eps**2 - 44 * eps + 81)
        - (20 * (eps - sp.Rational(11, 10)) ** 2 + sp.Rational(284, 5))
    ) == 0

    print("[C1a] PASS exact QQ: m2 = 9/4 - eps^2 - 2s = (4-mu)(mu-1) - 2s;")
    print("      (9/10)*mu - m2 = eps^2 - (9/10)*eps + 2s < 0 under m2 >= c*mu, c > 9/10,")
    print("      hence eps in (0, 9/10) and 2s < (9/10)*eps - eps^2, i.e. s <= s_max = (9*eps - 10*eps^2)/20 on the closure;")
    print("      d(m3)/d(delta) = -1, m3(delta=s) decreasing in s, minimum at delta = s = s_max;")
    print(f"      20*m3_worst/eps = {sp.expand(20 * m3_worst / eps)} = 20*(eps - 11/10)^2 + 284/5 > 0.")

    # ---- [C1b] Sturm certification in QQ -------------------------------
    # d kappa5 / d delta = 20 (1 - eps^2 - s).
    assert sp.expand(sp.diff(kappa5, delta) - 20 * (1 - eps**2 - s)) == 0
    # 1 - eps^2 - s = 71/800 + (81/100 - eps^2) + (81/800 - s), and
    # 81/800 - s >= 81/800 - s_max = (20 eps - 9)^2 / 800 >= 0 on the domain,
    # so d kappa5/d delta >= 20 * 71/800 = 71/40 > 0 (crude separate maxima).
    assert sp.expand(
        (1 - eps**2 - s) - sp.Rational(71, 800)
        - ((sp.Rational(81, 100) - eps**2) + (sp.Rational(81, 800) - s))
    ) == 0
    assert sp.Rational(20) * sp.Rational(71, 800) == sp.Rational(71, 40)
    assert sp.expand(
        (sp.Rational(81, 800) - s_max) - (20 * eps - 9) ** 2 / 800
    ) == 0

    # At delta = s, kappa5 is quadratic concave in s:
    #   coeff of s^2 is -20(6 eps + 1) < 0 for eps > 0.
    kappa5_at_delta_eq_s = sp.expand(kappa5.subs(delta, s))
    assert sp.expand(
        kappa5_at_delta_eq_s.coeff(s, 2) + 20 * (6 * eps + 1)
    ) == 0
    assert sp.expand(
        kappa5_at_delta_eq_s.coeff(s, 1)
        - (-120 * eps**3 - 20 * eps**2 + 200 * eps + 20)
    ) == 0
    assert sp.expand(
        kappa5_at_delta_eq_s.coeff(s, 0)
        - (-24 * eps**5 + 90 * eps**3 - 81 * eps)
    ) == 0

    # Vertex of that quadratic lies beyond s_max:
    #   s_vertex - s_max = D(eps) / (20 (6 eps + 1)),
    #   D(eps) = -54 eps^2 + 91 eps + 10.
    # Equivalently d/ds kappa5(s,s) at s = s_max equals 2 D(eps).
    d_kappa5_ds = sp.diff(kappa5_at_delta_eq_s, s)
    d_expr = -54 * eps**2 + 91 * eps + 10
    assert sp.expand(d_kappa5_ds.subs(s, s_max) - 2 * d_expr) == 0
    s_vertex = (-6 * eps**3 - eps**2 + 10 * eps + 1) / (2 * (6 * eps + 1))
    assert sp.simplify(sp.together(d_kappa5_ds.subs(s, s_vertex))) == 0
    assert sp.simplify(
        sp.together((s_vertex - s_max) - d_expr / (20 * (6 * eps + 1)))
    ) == 0

    # Sturm: D has no root in [0,1] and D(0) = 10 > 0, hence D > 0 there;
    # in particular the vertex is beyond s_max for eps in (0, 9/10).
    d_poly = sp.Poly(d_expr, eps, domain="QQ")
    assert d_poly.count_roots(sp.Rational(0), sp.Rational(1)) == 0
    assert d_poly.eval(0) == 10 and d_poly.eval(0) > 0

    # Worst case delta = s = s_max gives kappa5 = eps * Q(eps) / 20.
    q_expr = 120 * eps**4 + 100 * eps**3 - 686 * eps**2 + 1519 * eps - 1440
    kappa5_worst = sp.expand(kappa5_at_delta_eq_s.subs(s, s_max))
    assert sp.expand(kappa5_worst - eps * q_expr / 20) == 0

    # Sturm for Q': Q'(0) = 1519 > 0 and Q' has no root in [0, 9/10],
    # hence Q' > 0 on [0, 9/10], Q is increasing, and
    # Q(eps) <= Q(9/10) = -59616/125 < 0 for eps <= 9/10.
    q_prime = sp.Poly(sp.diff(q_expr, eps), eps, domain="QQ")
    assert q_prime.eval(0) == 1519 and q_prime.eval(0) > 0
    assert q_prime.count_roots(sp.Rational(0), sp.Rational(9, 10)) == 0
    q_at_9_10 = q_expr.subs(eps, sp.Rational(9, 10))
    assert q_at_9_10 == sp.Rational(-59616, 125)
    assert q_at_9_10 < 0
    # (eps/20) * Q(9/10) = -(59616/2500) eps, also = -(14904/625) eps reduced.
    assert Fraction(59616, 2500) == Fraction(14904, 625)
    assert sp.Rational(59616, 2500) == sp.Rational(14904, 625)

    print("[C1b] PASS exact QQ + Sturm: d(kappa5)/d(delta) = 20(1 - eps^2 - s) >= 71/40 > 0 on the domain,")
    print("      so kappa5 is maximised at delta = s; kappa5(delta=s) is concave quadratic in s (s^2-coeff -20(6*eps+1))")
    print(f"      with vertex beyond s_max: count_roots(D, [0,1]) = {d_poly.count_roots(sp.Rational(0), sp.Rational(1))}, D(0) = {d_poly.eval(0)}, D = -54*eps^2 + 91*eps + 10;")
    print(f"      count_roots(Q', [0,9/10]) = {q_prime.count_roots(sp.Rational(0), sp.Rational(9, 10))}, Q'(0) = {q_prime.eval(0)}, so Q' > 0 and Q(eps) <= Q(9/10) = {q_at_9_10} < 0;")
    print("      hence kappa5 <= (eps/20)*Q(eps) <= -(59616/2500)*eps < 0.")


def verify_c2():
    # mpmath.iv at 40 dps only; all quantities are interval enclosures.
    e_iv = iv.exp(iv.mpf(1))
    nine_eighths = iv.mpf(9) / iv.mpf(8)
    assert (e_iv - nine_eighths).a > 0  # e > 9/8 strictly, interval-enclosed

    # Raising to the 6th power (both sides positive):
    #   ((3/e^2)^(1/3))^6 = 9/e^4,  ((2/e)^(1/2))^6 = 8/e^3,
    # and 9/e^4 < 8/e^3 iff 9 < 8e iff e > 9/8.
    lhs6 = iv.mpf(9) / e_iv**4
    rhs6 = iv.mpf(8) / e_iv**3
    assert lhs6.b < rhs6.a

    base3 = iv.exp(iv.log(iv.mpf(3) / e_iv**2) / iv.mpf(3))   # (3/e^2)^(1/3)
    base2 = iv.exp(iv.log(iv.mpf(2) / e_iv) / iv.mpf(2))     # (2/e)^(1/2)
    assert base3.b < base2.a
    assert base3.a > iv.mpf("0.7404") and base3.b < iv.mpf("0.7406")
    assert base2.a > iv.mpf("0.8577") and base2.b < iv.mpf("0.8579")

    print("[C2] PASS mpmath.iv 40 dps: e > 9/8, 9/e^4 < 8/e^3, hence (3/e^2)^(1/3) < (2/e)^(1/2) directly;")
    print(f"     (3/e^2)^(1/3) in {base3}  (approx. 0.7405);")
    print(f"     (2/e)^(1/2)   in {base2}  (approx. 0.8578).")


def verify_c3():
    # Elementary exact integer fact only.  For every integer R in {1,4}
    # the falling factorial R(R-1)(R-2)(R-3)(R-4) vanishes in ZZ, so
    # R^underline5 = 0 alone does not exclude {1,4}-valued (bimodal)
    # sequences.  No signed block B and no Fourier witness is certified
    # here; such a witness, if exhibited elsewhere, is numerical only.
    for r_val in (1, 4):
        falling = r_val * (r_val - 1) * (r_val - 2) * (r_val - 3) * (r_val - 4)
        assert isinstance(falling, int)
        assert falling == 0
    print("[C3] PASS exact int: R=1 -> R(R-1)(R-2)(R-3)(R-4) = 0 and R=4 -> 0 in ZZ;")
    print("     i.e. the falling factorial alone does not exclude {1,4}-valued sequences (no signed-B claim is made).")


if __name__ == "__main__":
    print("verify_regime2_c5_qblock: exact QQ + Sturm + mpmath.iv (40 dps), exact intervals only")
    verify_c1a_c1b()
    verify_c2()
    verify_c3()
    print("ALL CHECKS PASSED [C1a][C1b][C2][C3]")
