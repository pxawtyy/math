"""
Exact rational verifier for the spherical ceiling obstruction (paper6,
Proposition "Spherical Ceiling Obstruction").

Border reduction.  Put v = 1 and u = 1 + 2t (t >= 0) on a spherical kernel
K (Delta_u K = Delta_v K).  On the border h(t) := K(1 + 2t, 1) the operator
Delta_u becomes Delta_t = d/dt ( t (t+1) d/dt ), and the hyperbolic
involution J of Theorem (Hyperbolic Involution) becomes
J_t h(t) = t^{-1} h(1/t).  Starting from h_0(t) = K_0(1 + 2t, 1) = 2/(1+t),
every h_m := Delta_t^m h_0 has the form N_m(t) / (1+t)^(m+1) with N_m a
polynomial; Delta_t is iterated below directly on such numerators
(Delta_t in N/(1+t)^m, J_t).

Basis.  For odd d = 2k+1 (k = 0..7, d = 1..15) let Pi_d(lambda) be the monic
degree-d polynomial whose only lower powers are even (lambda^d plus even
powers < d, constant term included) such that Pi_d(Delta_t) h_0 is
J_t-anti-invariant: h(t) + t^{-1} h(1/t) = 0.  This is Pi_d = L_d - (c_d/2)
for the even-only combination L_d of the involution theorem, i.e. the
constant term is fixed by anti-invariance itself.  The symbol polynomial in
x = 4 tau^2 is P_d(x) := Pi_d(-(x+1)/4), since Delta_u has Mehler-Fock
eigenvalue lambda(tau) = -(4 tau^2 + 1)/4 = -(x+1)/4.  Pi_d monic gives
P_d leading coefficient -4^{-d} in x.

Symbols are f_M(x) = 1 + sum_{odd d <= M} a_d P_d(x) >= 0 for all x >= 0,
i.e. the kernel (1 + sum a_d Pi_d(Delta_u)) K_0 is purely PSD / spherical.
c_sph^(M) := sup f_M(0).

Dual certificates.  For odd degrees d <= M and nodes r_i > 0 with weights
mu_i > 0 solving, in QQ,
    sum_i mu_i P_d(r_i) = -P_d(0)        (all odd d <= M),
every f_{M+2} >= 0 (pad a_{M+2} = 0 to get f_M) satisfies
    f_{M+2}(0) + sum_i mu_i f_{M+2}(r_i)
        = (1 + sum_i mu_i) + a_{M+2} rho_{M+2},
    rho_{M+2} := P_{M+2}(0) + sum_i mu_i P_{M+2}(r_i).
The leading x-coefficient -4^{-(M+2)} forces a_{M+2} <= 0 for f >= 0 on
[0, infinity); hence rho_{M+2} >= 0 bounds
    c_sph^(M) <= c_sph^(M+2) <= 1 + sum_i mu_i =: c_ub
(cone inclusion by padding).  The script solves for mu in QQ, asserts
mu_i > 0, rho_{M+2} > 0 and (8 - c_ub)^2 > 48 in QQ for
M = 5 (nodes 14, 15, 31), M = 9 (nodes 14, 15, 32, 33, 260) and
M = 13 (nodes 14, 15, 327/10, 245, 247, 505, 509), covering
M = 5, 7, 9, 11, 13, 15.  Since also c_ub < 8, (8 - c_ub)^2 > 48 gives
c_ub < 8 - 4*sqrt(3).

All checks use only int / Fraction / SymPy QQ, except decimal displays of
exact rationals, which use mpmath.iv at 40 dps (mp.iv.mpf of integers).
No binary64 arithmetic is used anywhere.
"""

import time
from fractions import Fraction

import mpmath as mp
import sympy as sp

t, lam, x = sp.symbols("t lam x")


# ---------------------------------------------------------------------------
# Border reduction: Delta_t on N(t)/(1+t)^m, then the operator polynomials
# ---------------------------------------------------------------------------

def delta_border(num_poly, mm):
    """Delta_t ( N/(1+t)^mm ) = N_new/(1+t)^(mm+1), as polynomials.

    With A = t*((1+t)*N' - mm*N) one has t(t+1) h' = A/(1+t)^mm, hence
    Delta_t h = ((1+t)*A' - mm*A) / (1+t)^(mm+1).
    """
    n_expr = num_poly.as_expr()
    a_expr = t * ((1 + t) * sp.diff(n_expr, t) - mm * n_expr)
    new_expr = sp.expand((1 + t) * sp.diff(a_expr, t) - mm * a_expr)
    return sp.Poly(new_expr, t, domain="QQ")


def jt_numerator(num_poly, mm):
    """Numerator of J_t ( N/(1+t)^mm ) = t^{-1} h(1/t).

    J_t h = (t^(mm-1) N(1/t)) / (1+t)^mm; the numerator is the reciprocal
    polynomial, valid (as used here) when deg N <= mm - 1.
    """
    assert num_poly.degree() <= mm - 1, f"deg N = {num_poly.degree()} > {mm - 1}"
    expr = sp.Integer(0)
    for i in range(mm):
        coeff = num_poly.nth(i)
        if coeff:
            expr += coeff * t ** (mm - 1 - i)
    return sp.Poly(sp.expand(expr), t, domain="QQ")


def build_border_basis():
    """Iterate h_m = Delta_t^m h_0, m = 0..15, on the border."""
    border = [(sp.Poly(sp.Integer(2), t, domain="QQ"), 1)]
    for _ in range(15):
        num_poly, mm = border[-1]
        border.append((delta_border(num_poly, mm), mm + 1))

    # Independent cross-checks of the two border formulas (first few m):
    # Delta_t against the differential definition, J_t against t^{-1}h(1/t).
    for idx in range(4):
        num_poly, mm = border[idx]
        nxt_poly, _ = border[idx + 1]
        h_expr = num_poly.as_expr() / (1 + t) ** mm
        direct = sp.diff(t * (t + 1) * sp.diff(h_expr, t), t)
        assert sp.simplify(direct - nxt_poly.as_expr() / (1 + t) ** (mm + 1)) == 0
        jt_expr = jt_numerator(num_poly, mm).as_expr() / (1 + t) ** mm
        assert sp.simplify(jt_expr - h_expr.subs(t, 1 / t) / t) == 0
    print("  [PASS] border iteration: Delta_t on N/(1+t)^m and J_t reciprocal")
    print("         agree with d/dt(t(t+1)d/dt) and t^{-1}h(1/t) (m = 0..3)")
    return border


def anti_numerator(border, d, coeff_by_even):
    """Numerator (over common denominator (1+t)^(d+1)) of h + J_t h for
    h = h_d + sum_{even e<d} coeff_e h_e, as a polynomial in t."""
    dexp = d + 1
    total = sp.Integer(0)
    terms = [(d, sp.Integer(1))] + sorted(coeff_by_even.items())
    for idx, coeff in terms:
        num_poly, mm = border[idx]
        lift = (1 + t) ** (dexp - mm)
        total += coeff * (num_poly.as_expr() + jt_numerator(num_poly, mm).as_expr()) * lift
    return sp.Poly(sp.expand(total), t)


def build_pi_basis(border):
    """Pi_d (monic in lambda, even lower powers only, J-anti-invariant) and
    P_d(x) = Pi_d(-(x+1)/4), for d = 1, 3, ..., 15 (k = 0..7)."""
    pi_by_d, p_by_d = {}, {}
    for k in range(8):
        d = 2 * k + 1
        evens = list(range(0, d, 2))
        unknowns = {e: sp.Symbol(f"c_{d}_{e}") for e in evens}
        equations = anti_numerator(border, d, unknowns).all_coeffs()
        solutions = sp.solve(equations, list(unknowns.values()), dict=True)
        assert len(solutions) == 1, f"d = {d}: anti-invariance system not unique"
        sol = solutions[0]
        assert all(u in sol for u in unknowns.values()), f"d = {d}: free coefficient"
        coeff_by_even = {e: sol[unknowns[e]] for e in evens}
        assert anti_numerator(border, d, coeff_by_even).is_zero, f"d = {d}: anti-invariance fails"

        pi_poly = sp.expand(lam**d + sum(coeff_by_even[e] * lam**e for e in evens))
        p_poly = sp.expand(pi_poly.subs(lam, -(x + 1) / 4))
        poly_lam, poly_x = sp.Poly(pi_poly, lam), sp.Poly(p_poly, x)
        assert poly_lam.degree() == d and poly_lam.LC() == 1, f"d = {d}: Pi_d not monic"
        assert poly_x.degree() == d and poly_x.LC() == sp.Rational(-1, 4**d), f"d = {d}: leading coeff"
        assert all(poly_lam.coeff_monomial(lam**e) == 0 for e in range(1, d, 2)), f"d = {d}: odd lower coeff"
        pi_by_d[d], p_by_d[d] = pi_poly, p_poly
        print(f"  [PASS] d = {d:2d}: Pi_d monic J-anti-invariant (even lower terms only),")
        print(f"         P_d(x) leading coefficient {poly_x.LC()} = -4^(-{d}), P_d(0) = {p_poly.subs(x, 0)}")
    return pi_by_d, p_by_d


# ---------------------------------------------------------------------------
# Low degrees: M = 1 value, and the exact M = 3 symbol of Theorem 2A
# ---------------------------------------------------------------------------

def verify_low_degrees(p_by_d):
    # P_1(x) = (1-x)/4: for f = 1 + a_1 P_1 >= 0 on [0, infinity) the leading
    # coefficient -a_1/4 forces a_1 <= 0, so f(0) = 1 + a_1/4 <= 1, with
    # equality at a_1 = 0.  Hence c_sph^(1) = 1.
    assert p_by_d[1] == (1 - x) / 4
    print("  [PASS] M = 1: P_1(x) = (1-x)/4, a_1 <= 0 from x -> infinity,")
    print("         f(0) = 1 + a_1/4 <= 1, so c_sph^(1) = 1 in QQ")

    # f_3 = 1 + (3/17) P_1(x) - (4/255) P_3(x) is the symbol of Theorem 2A.
    f3 = sp.expand(1 + sp.Rational(3, 17) * p_by_d[1] - sp.Rational(4, 255) * p_by_d[3])
    factored = (x - 17) ** 2 * (x + 15) / 4080
    assert sp.expand(f3 - factored) == 0, "f_3 does not match (x-17)^2 (x+15)/4080"
    assert f3.subs(x, 0) == sp.Rational(17, 16)
    print("  [PASS] M = 3: 1 + (3/17)P_1(x) - (4/255)P_3(x) = (x-17)^2 (x+15)/4080")
    print("         exactly in QQ, with f_3(0) = 17/16, so c_sph^(3) >= 17/16")

    # Tightness at M = 3, as a polynomial identity in the coefficients a_1, a_3:
    # 17/16 - f(0) = f(17)/16 for every f = 1 + a_1 P_1 + a_3 P_3, because
    # P_1(17) = -4 and P_3(17) = 75/4 while P_1(0) = 1/4, P_3(0) = -75/64.
    # Hence f >= 0 on [0, infinity) gives f(0) <= 17/16 and c_sph^(3) = 17/16.
    a1, a3 = sp.symbols("a1 a3")
    generic = 1 + a1 * p_by_d[1] + a3 * p_by_d[3]
    identity = sp.expand(sp.Rational(17, 16) - generic.subs(x, 0) - generic.subs(x, 17) / 16)
    assert identity == 0, "M = 3 tightness identity fails"
    print("  [PASS] M = 3 tightness: 17/16 - f(0) = f(17)/16 identically in (a_1, a_3),")
    print("         so f >= 0 forces f(0) <= 17/16, i.e. c_sph^(3) = 17/16 in QQ")


# ---------------------------------------------------------------------------
# Dual rational certificates at M = 5, 9, 13 (bounding M+2 as well)
# ---------------------------------------------------------------------------

def _fraction_of(rational):
    q = sp.Rational(rational)
    return Fraction(int(q.p), int(q.q))


def _iv_of_rational(rational):
    """mpmath.iv enclosure (40 dps) of an exact rational, from its integers."""
    fr = _fraction_of(rational)
    return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)


# (M, nodes, expected mu or None, decimal threshold for c_ub or None,
#  lower threshold asserted for rho_{M+2})
CERTIFICATES = [
    (
        5,
        [sp.Rational(14), sp.Rational(15), sp.Rational(31)],
        [sp.Rational(39463, 1670539), sp.Rational(139965, 3144544),
         sp.Rational(124299, 53457248)],
        None,
        Fraction(0),
    ),
    (
        9,
        [sp.Rational(14), sp.Rational(15), sp.Rational(32), sp.Rational(33),
         sp.Rational(260)],
        None,
        Fraction(1070788, 1000000),
        Fraction(777000000),
    ),
    (
        13,
        [sp.Rational(14), sp.Rational(15), sp.Rational(327, 10), sp.Rational(245),
         sp.Rational(247), sp.Rational(505), sp.Rational(509)],
        None,
        Fraction(10708237, 10000000),
        Fraction(4360000000000000),
    ),
]


def verify_dual_certificate(p_by_d, m_deg, nodes, expected_mu, cub_threshold, rho_threshold):
    degs = list(range(1, m_deg + 1, 2))
    matrix = sp.Matrix([[p_by_d[d].subs(x, r) for r in nodes] for d in degs])
    rhs = sp.Matrix([-p_by_d[d].subs(x, 0) for d in degs])
    assert matrix.det() != 0, f"M = {m_deg}: dual node matrix singular"
    mu = list(matrix.LUsolve(rhs))
    assert all(v.is_rational for v in mu), f"M = {m_deg}: mu not rational"
    assert all(v > 0 for v in mu), f"M = {m_deg}: some mu <= 0"
    if expected_mu is not None:
        assert mu == expected_mu, f"M = {m_deg}: solved mu differs from the stated weights"
    # Dual equations, recomputed (residual exactly zero in QQ).
    assert matrix * sp.Matrix(mu) == rhs, f"M = {m_deg}: dual equations fail"

    c_ub = sp.Integer(1) + sum(mu)
    assert c_ub < 8, f"M = {m_deg}: c_ub >= 8"
    gap_sq = (8 - c_ub) ** 2 - 48
    assert gap_sq > 0, f"M = {m_deg}: (8 - c_ub)^2 <= 48 in QQ"
    if cub_threshold is not None:
        assert _fraction_of(c_ub) < cub_threshold, f"M = {m_deg}: c_ub not below decimal threshold"

    d_next = m_deg + 2
    rho = sp.Rational(p_by_d[d_next].subs(x, 0)) + sum(
        mu[i] * p_by_d[d_next].subs(x, nodes[i]) for i in range(len(nodes))
    )
    assert rho > 0, f"M = {m_deg}: rho_{d_next} <= 0"
    assert _fraction_of(rho) > rho_threshold, f"M = {m_deg}: rho_{d_next} below stated threshold"

    print(f"  CERTIFICATE M = {m_deg} (also bounds M+2 = {d_next}): nodes r_i = {nodes}")
    if expected_mu is not None:
        print(f"    mu_i = {mu}")
    else:
        print(f"    mu_i > 0 for all {len(mu)} nodes (exact QQ, solved from the dual system)")
        for i, v in enumerate(mu):
            print(f"      mu_{i}: {v}")
    print(f"    [PASS] dual equations sum_i mu_i P_d(r_i) = -P_d(0) for d = {degs}, mu_i > 0 in QQ")
    print(f"    [PASS] c_ub = 1 + sum mu_i = {c_ub} in QQ")
    print(f"         mp.iv (40 dps) enclosure of c_ub: {_iv_of_rational(c_ub)}")
    if cub_threshold is not None:
        print(f"         in particular c_ub < {cub_threshold} in QQ")
    print(f"    [PASS] rho_{d_next} = P_{d_next}(0) + sum_i mu_i P_{d_next}(r_i) = {rho} > 0 in QQ")
    print(f"    [PASS] (8 - c_ub)^2 > 48 in QQ (difference {_fraction_of(gap_sq)} > 0),")
    print(f"         hence c_ub < 8 - 4*sqrt(3) applies, and")
    print(f"         c_sph^({m_deg}) <= c_sph^({d_next}) <= c_ub")


if __name__ == "__main__":
    start_ns = time.perf_counter_ns()
    mp.iv.dps = 40
    print("=" * 78)
    print("AUDIT: Spherical ceiling obstruction (exact QQ; mp.iv 40 dps displays only)")
    print("=" * 78)
    border = build_border_basis()
    _, p_by_deg = build_pi_basis(border)
    verify_low_degrees(p_by_deg)
    for spec in CERTIFICATES:
        verify_dual_certificate(p_by_deg, *spec)
    print("  [PASS] basis P_d, low-degree values c_sph^(1) = 1, c_sph^(3) = 17/16,")
    print("         and the dual certificates for M = 5, 7 / 9, 11 / 13, 15 all verified in QQ")
    elapsed_ms = (time.perf_counter_ns() - start_ns) // 1000000
    print(f"Elapsed (integer millisecond timing): {elapsed_ms} ms")
    print("\nALL SPHERICAL CEILING CHECKS VERIFIED WITH ZERO ERROR!")
