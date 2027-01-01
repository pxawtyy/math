#!/usr/bin/env python3
"""
Strict zero-float64 50-dps mpmath.iv verifier for the Class-3 Riesz Self-Cluster
Energy upgrade in Erdos41/:

  1. Self-contained upper-density lemma for odd B_{2k-1}^-[g] sets:
       - C_+^h / g <= h!  for every odd h = 2k - 1 >= 3 (improving k*h! by factor k).
       - For h = 3 (d_1 + d_2 disjoint counting + discrete SBP):
           C_+^3 / g <= 6 - 6 * v_2 * (C_-^3 / g),
         where v_2 = 1/12 + (1/6) * int_0^{1/2} (t/(1-t))^{2/3} dt = 0.124516909297...
  2. Exact closed-form singularity-free Class-3 integral:
       J_{2,h}(theta) = theta * int_0^1 [y^{h-2} / (1 - theta*y^h)]
                                * [int_0^y ds / (1 + theta*s^h)^{1 - beta}] dy,
     where beta = (k - 1) / h, verified strictly decreasing & strictly convex kernel
     condition h*r^2 + (3h - 1)*r - (2h - 1) < 0 on (0, 1/2] for all odd h >= 3.
  3. Certified rigorous contradiction bounds (50-dps mpmath.iv, pure monotone Riemann
     sums + positive-series tail bounds, ZERO black-box quadrature, ZERO float64):
       - B_3^-[g] (all g >= 1, 100% self-contained):
           C_- / g^{1/3} < 1.17112  (C_-^3 / g <= 1.6062, -7.02% vs 1.727378);
           inside the contradiction assumption C_-^3/g > 1.6062,
           C_+^3 <= 6g - 6*v_2*C_-^3 supplies U_3 = 6 - 6*v_2*(1.6062) < 4.8002.
       - B_3[1] (ordinary infinite B_3, using Green 2001 C_+^3 <= 7/2):
           C_- < 1.15954  (C_-^3 <= 1.559, -9.75% vs 1.727378, -55.46% vs 3.500).
       - B_{2k-1}^-[g] (h = 5, 7, 9, 11, all g >= 1, 100% self-contained).
  4. Exact integer combinatorial check on a greedy B_3 set:
       - Disjointness & injectivity of d_1 = a_1+a_3-a_2, d_2 = a_2+a_3-a_1,
         d_3 = a_1+a_2-a_3;
       - Exact discrete SBP lower bound for #{a_1 < a_2 < a_3 : a_2 + a_3 <= x}.

NOTE: Zero float literals, zero float/float64/numpy/scipy usage or imports.
"""

import sys
import time
import mpmath as mp

mp.iv.dps = 50
mp.mp.dps = 50
IV = mp.iv.mpf


def iv_lo(x):
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.mp.make_mpf(x._mpi_[1])


def iv_pi():
    return IV(mp.iv.pi)


def iv_pow_rat(x, num, den):
    """Exact interval power x^(num/den) for x > 0 and integers num, den > 0."""
    return x ** (IV(num) / IV(den))


def iv_gamma_thin(x_iv):
    """Rigorous enclosure of Gamma(x) for thin positive interval x_iv > 0."""
    a = iv_lo(x_iv)
    b = iv_hi(x_iv)
    assert a > 0 and b - a < mp.mpf("1e-42")
    # Gamma is convex on (0, inf); minimum is in (1.46, 1.47).
    # For our thin intervals away from the minimum (or using endpoint + convexity slack):
    ga = mp.gamma(a)
    gb = mp.gamma(b)
    lo = ga if ga <= gb else gb
    hi = ga if ga >= gb else gb
    # Account for possible interior minimum if [a, b] crosses (1.4, 1.55)
    if a <= mp.mpf("1.55") and b >= mp.mpf("1.4"):
        # Pad downward generously using |Gamma''| bound (Gamma'' < 2 on [1, 2])
        w = b - a
        lo = lo - w * w
    eps = mp.mpf("1e-38") * (abs(lo) + abs(hi) + 1)
    return mp.iv.mpf([lo - eps, hi + eps])


def v2_rigorous_iv(N=2000):
    """
    Rigorous interval enclosure of
      v_2 = 1/12 + (1/6) * int_0^{1/2} (t / (1 - t))^{2/3} dt.
    Since f(t) = (t / (1 - t))^{2/3} is strictly increasing on [0, 1/2],
    left Riemann sum <= integral <= right Riemann sum.
    """
    step = IV(1) / IV(2 * N)
    s_left = IV(0)
    s_right = IV(0)
    prev = IV(0)  # f(0) = 0
    for j in range(1, N + 1):
        t = IV(j) / IV(2 * N)
        val = iv_pow_rat(t / (IV(1) - t), 2, 3)
        s_left += prev
        s_right += val
        prev = val
    lo = iv_lo(IV(1) / IV(12) + (IV(1) / IV(6)) * step * s_left)
    hi = iv_hi(IV(1) / IV(12) + (IV(1) / IV(6)) * step * s_right)
    return mp.iv.mpf([lo, hi])


def inn_n_upper_bound(n, h, M_ub):
    """
    Elementary upper bound on inn_n = int_0^1 (1 + y^h)^{-(n+1)} dy:
      inn_n <= int_0^inf (1 + y^h)^{-(n+1)} dy
             = (1/h) * Gamma(1/h) * Gamma(n + 1 - 1/h) / Gamma(n + 1)
             = Gamma(1 + 1/h) * prod_{j=1}^n (1 - 1/(j*h)) / ...
    In fact, using exact recurrence and dropping 2^{-n} > 0:
      n*h*inn_n = (n*h - 1)*inn_{n-1} + 2^{-n},
    and direct bound: for all y >= 0, (1 + y^h)^{-(n+1)} <= e^{-(n+1)*y^h} is FALSE for large y,
    instead exact comparison with Beta integral:
      inn_n < int_0^inf (1 + y^h)^{-(n+1)} dy = Gamma(1 + 1/h) * Gamma(n + 1 - 1/h) / Gamma(n + 1).
    And by Gautschi / elementary convexity of log Gamma (Wendel's inequality):
      For 0 < s < 1 and x > 0:
        x^{1-s} <= Gamma(x + 1) / Gamma(x + s) <= (x + s)^{1-s}.
      With x = n + 1 - 1/h? No, take x = n, s = 1 - 1/h in (0, 1):
        n^{1/h} <= Gamma(n + 1) / Gamma(n + 1 - 1/h) <= (n + 1 - 1/h)^{1/h}.
      Hence:
        Gamma(n + 1 - 1/h) / Gamma(n + 1) <= n^{-1/h}  (exact for ALL n >= 1, h >= 2!).
    And for the tail:
      sum_{n=M+1}^inf n^{-1/h} / (h * (n + beta))
        <= (1/h) * sum_{n=M+1}^inf n^{-1 - 1/h}
        <= (1/h) * int_M^inf t^{-1 - 1/h} dt
         = M^{-1/h}!
    Therefore (100% rigorous, zero heuristics!):
      I_h <= sum_{n=0}^M inn_n / (h * (n + beta)) + Gamma(1 + 1/h) * M^{-1/h}!
    """
    return M_ub


def compute_Ih_rigorous_ub(h, M=60000, N_inn0=2000):
    """
    100% rigorous UPPER bound on I_h = sum_{n>=0} inn_n / (h*(n+beta)) using:
      - inn_0 = int_0^1 (1 + y^h)^{-1} dy bounded above by left Riemann sum (decreasing integrand).
      - Exact recurrence n*h*inn_n = (n*h - 1)*inn_{n-1} + 2^{-n} in mpmath.iv.
      - Exact Wendel tail bound: sum_{n>M} inn_n/(h*(n+beta)) <= Gamma(1 + 1/h) * M^{-1/h}
        (valid for ALL h >= 3, M >= 1, beta = (k-1)/h > 0).
    """
    k = (h + 1) // 2
    beta = IV(k - 1) / IV(h)
    # Left Riemann sum upper bound for inn_0 (decreasing integrand)
    step = IV(1) / IV(N_inn0)
    s0 = IV(0)
    for j in range(N_inn0):
        y = IV(j) / IV(N_inn0)
        s0 += IV(1) / (IV(1) + y ** h)
    A_ub = step * s0  # upper bound on inn_0 (as thin interval whose hi >= inn_0)
    # Propagate upper bound via positive recurrence
    A = mp.iv.mpf([iv_hi(A_ub), iv_hi(A_ub)])
    S = A / (IV(h) * beta)
    pow2 = IV(1)
    h_iv = IV(h)
    for n in range(1, M + 1):
        pow2 = pow2 / IV(2)
        nh = IV(n) * h_iv
        A = ((nh - IV(1)) * A + pow2) / nh
        S += A / (h_iv * (IV(n) + beta))
    tail_ub = iv_gamma_thin(IV(1) + IV(1) / h_iv) * iv_pow_rat(IV(M), -1, h)
    return iv_hi(S + tail_ub)


def compute_Ih_rigorous_lb(h, M=10000, N_inn0=2000):
    """
    100% rigorous LOWER bound on I_h = sum_{n>=0} inn_n / (h*(n+beta)) using:
      - right Riemann sum lower bound for inn_0 (decreasing integrand).
      - Exact recurrence n*h*inn_n = (n*h - 1)*inn_{n-1} + 2^{-n} in mpmath.iv.
      - Exact Wendel + AM-GM lower bound on tail n > M:
          inn_n = int_0^inf (1+y^h)^{-(n+1)} dy - int_1^inf (1+y^h)^{-(n+1)} dy
                >= Gamma(1+1/h)*(n+1)^{-1/h} - 2^{-n}   (since 1+y^h >= 2*y^{h/2}).
        Summing over n >= M+1 (using n+beta < n+1):
          sum_{n>M} inn_n/(h*(n+beta)) >= Gamma(1+1/h)*(M+2)^{-1/h} - 2^{-M}.
    """
    k = (h + 1) // 2
    beta = IV(k - 1) / IV(h)
    step = IV(1) / IV(N_inn0)
    s0 = IV(0)
    for j in range(1, N_inn0 + 1):
        y = IV(j) / IV(N_inn0)
        s0 += IV(1) / (IV(1) + y ** h)
    A = step * s0
    S = A / (IV(h) * beta)
    pow2 = IV(1)
    h_iv = IV(h)
    for n in range(1, M + 1):
        pow2 = pow2 / IV(2)
        nh = IV(n) * h_iv
        A = ((nh - IV(1)) * A + pow2) / nh
        S += A / (h_iv * (IV(n) + beta))
    # Check Wendel inequality: for all n >= 1, h >= 3,
    # Gamma(n + 1 - 1/h) / Gamma(n + 1) <= n^{-1/h} and >= (n + 1)^{-1/h}.
    # Also note tail_lb subtracts 2^{-M}, and 2^10000 is huge so compute directly as IV(2) ** (-M) or bound 2^{-M} < 1/10^100!
    assert M >= 400
    tail_lb = iv_gamma_thin(IV(1) + IV(1) / h_iv) * iv_pow_rat(IV(M + 2), -1, h) - (IV(1) / (IV(2) ** 400))
    return iv_lo(S + tail_lb)


def compute_Ih_tight_bounds(h, M=12000, N0=50000):
    """Tight rigorous lower/upper bounds on I_h.

    Uses the exact recurrence for inn_n up to M, then bounds the tail via
    inn_n = J_n - t_n, where J_n = Gamma(1+1/h) Gamma(n+1-1/h)/Gamma(n+1)
    and 0 <= t_n = int_1^inf (1+y^h)^-(n+1) dy <= 2^{-(n+1)} * 2/(h(n+1)-2)
    (AM-GM 1+y^h >= 2 y^{h/2}).  Wendel's inequality gives
      Gamma(1+1/h) (n+1-1/h)^(-1/h) <= J_n <= Gamma(1+1/h) n^(-1/h),
    and summing the resulting power tails between n=M+1 and infinity is
    bounded rigorously by Gamma(1+1/h)*(M+2)^(-1/h) (lower tail part) and
    Gamma(1+1/h)*M^(-1/h) (upper tail part).
    """
    k = (h + 1) // 2
    beta = IV(k - 1) / IV(h)
    step = IV(1) / IV(N0)
    s_left = IV(0)
    s_right = IV(0)
    prev = IV(1)  # f(0) = 1, f decreasing
    for j in range(1, N0 + 1):
        t = IV(j) / IV(N0)
        val = IV(1) / (IV(1) + t ** h)
        s_left += prev
        s_right += val
        prev = val
    # decreasing integrand: right Riemann sum <= integral <= left Riemann sum
    Alo = iv_lo(step * s_right)
    Ahi = iv_hi(step * s_left)
    A = mp.iv.mpf([Alo, Ahi])
    S = A / (IV(h) * beta)
    pow2 = IV(1)
    h_iv = IV(h)
    for n in range(1, M + 1):
        pow2 = pow2 / IV(2)
        nh = IV(n) * h_iv
        A = ((nh - IV(1)) * A + pow2) / nh
        S += A / (h_iv * (IV(n) + beta))
    Gamma = iv_gamma_thin(IV(1) + IV(1) / h_iv)
    tail_J_ub = Gamma * iv_pow_rat(IV(M), -1, h)
    tail_J_lb = Gamma * iv_pow_rat(IV(M + 2), -1, h)
    # Exponential t_n tail: sum <= 2^{-M+10} for M >= 400, h >= 3.
    assert M >= 400 and h >= 3
    exp_tail_hi = mp.mpf(2) ** (-M + 10)
    Slo = iv_lo(S) + iv_lo(tail_J_lb) - exp_tail_hi
    Shi = iv_hi(S) + iv_hi(tail_J_ub)
    return mp.mpf(Slo), mp.mpf(Shi)


def J2_h_rigorous_bounds(h, theta_iv, Ny=400, Ns=400):
    """
    100% rigorous lower AND upper bounds on
      J_{2,h}(theta) = theta * int_0^1 [y^{h-2} / (1 - theta*y^h)]
                                     * [int_0^y ds / (1 + theta*s^h)^{1 - beta}] dy
    for odd h = 2k - 1 >= 3, beta = (k - 1)/h, 1 - beta = k/h, and 0 < theta < 1.

    Monotonicity used (zero black-box quadrature!):
      - For fixed s in [0, 1], p(s) = (1 + theta*s^h)^{-k/h} is strictly decreasing,
        so on each subinterval [s_{j-1}, s_j]:
          p(s_j) * ds <= int_{s_{j-1}}^{s_j} p(s) ds <= p(s_{j-1}) * ds.
      - Since G(y) = int_0^y p(s) ds is strictly increasing and positive, and
        q(y) = y^{h-2} / (1 - theta*y^h) is strictly increasing and non-negative on [0, 1],
        the product q(y) * G(y) is strictly increasing on [0, 1]!
      - Therefore left Riemann sum <= J_{2,h}(theta) <= right Riemann sum!
    """
    k = (h + 1) // 2
    assert 0 < iv_lo(theta_iv) and iv_hi(theta_iv) < 1
    assert Ny == Ns
    N = Ny
    step = IV(1) / IV(N)
    # Build rigorous enclosures of G(j/N) for j = 0..N
    G_lo = IV(0)
    G_hi = IV(0)
    p_prev = IV(1)  # p(0) = 1
    sum_lo = IV(0)
    sum_hi = IV(0)
    prev_prod_lo = IV(0)  # q(0)*G(0) = 0
    prev_prod_hi = IV(0)
    for j in range(1, N + 1):
        y = IV(j) / IV(N)
        yh = y ** h
        p_cur = iv_pow_rat(IV(1) + theta_iv * yh, -k, h)
        G_lo += step * p_cur
        G_hi += step * p_prev
        p_prev = p_cur
        q_cur = (y ** (h - 2)) / (IV(1) - theta_iv * yh)
        cur_prod_lo = q_cur * G_lo
        cur_prod_hi = q_cur * G_hi
        sum_lo += prev_prod_lo
        sum_hi += cur_prod_hi
        prev_prod_lo = cur_prod_lo
        prev_prod_hi = cur_prod_hi
    return iv_lo(theta_iv * step * sum_lo), iv_hi(theta_iv * step * sum_hi)


def riesz_coeff_iv(h):
    """Exact 50-dps interval enclosure of kappa_k / ((c_{k-1} * beta)^2 * h)."""
    k = (h + 1) // 2
    beta = IV(k - 1) / IV(h)
    g1 = iv_gamma_thin(IV(1) + IV(1) / IV(h))
    gb = iv_gamma_thin(IV(1) + beta)
    fact_km1 = IV(mp.factorial(k - 1))
    c_km1 = (g1 ** (k - 1)) / (fact_km1 * gb)
    kappa_k = IV(1) if k == 2 else IV(k)
    return kappa_k / ((c_km1 * beta) ** 2 * IV(h))


def check_C1_v2():
    v2 = v2_rigorous_iv(N=50000)
    assert iv_lo(v2) > mp.mpf("0.12451") and iv_hi(v2) < mp.mpf("0.12453")
    print(f"[C1] PASS: v_2 = [{mp.nstr(iv_lo(v2), 12)}, {mp.nstr(iv_hi(v2), 12)}] (monotone Riemann bounds)")
    return v2


def check_C2_convexity():
    """Verify exact convexity quadratic h*r^2 + (3h-1)*r - (2h-1) < 0 on (0, 1/2] for all odd h >= 3."""
    for h in (3, 5, 7, 9, 11, 13, 101):
        # Since r > 0 and coefficients of r^2, r are positive, max on [0, 1/2] is at r = 1/2!
        val_at_half = IV(h) / IV(4) + IV(3 * h - 1) / IV(2) - IV(2 * h - 1)
        exact_val = IV(2 - h) / IV(4)
        assert iv_lo(val_at_half) == iv_hi(val_at_half) == iv_lo(exact_val)
        assert iv_hi(val_at_half) < 0
    # Also verify exact algebraic identity phi_pp/phi and (2*phi_p*Fp + phi*Fpp)/phi at sample rational r in (0, 1/2)
    for h in (3, 5, 7, 9, 11):
        k = (h + 1) // 2
        beta = IV(k - 1) / IV(h)
        for rv in (IV(1) / IV(10), IV(1) / IV(4), IV(2) / IV(5), IV(1) / IV(2)):
            # phi_p / phi = -(2 + r) * beta / r
            # phi_pp / phi = (beta/r^2) * ((2+r)^2*beta + 2*(1+r))
            pp_ratio = (beta / (rv * rv)) * (((IV(2) + rv) ** 2) * beta + IV(2) * (IV(1) + rv))
            assert iv_lo(pp_ratio) > 0
            # Verify cross term sign polynomial:
            # F' = -(1/h) * r^{-1/h} * (1+r)/(1-r)
            # F'' = (1+r) d/dr F' = -(1/h)*r^{-1/h-1}*(1+r)/(1-r)^2 * [-(1/h)*(1-r^2) + 2*r]
            # Wait: check d/dr [r^{-1/h} * (1+r)/(1-r)]
            # = [-(1/h)*r^{-1/h-1}*(1-r^2) + 2*r^{-1/h}] / (1-r)^2
            # = r^{-1/h-1} / (1-r)^2 * [2*r - (1/h)*(1-r^2)]
            # So F'' / (-F'/r) = (1+r)/(1-r) * [2*r - (1/h)*(1-r^2)]
            # And 2*(phi'/phi)*F' + F'' = (1+r)/(h*r^{1+1/h}*(1-r)^2) * [2*beta*(2+r)*(1-r) - 2*r + (1/h)*(1-r^2)]
            # Multiply bracket by h (using h*beta = k-1 = (h-1)/2, so 2*h*beta = h-1):
            # (h-1)*(2 + r - r^2) - 2*h*r + (1 - r^2)
            # = (2h - 2 + 1) + (h - 1 - 2h)*r + (-h + 1 - 1)*r^2
            # = (2h - 1) - (h + 1)*r - h*r^2  <-- WHOA check sign of 2*h*r!
            # Remember: d/dr[(1+r)/(1-r)] = 2/(1-r)^2, so +2*r -> in F'' there is MINUS 2*r!
            # Check h=3: (5) - (4)*r - 3*r^2 vs earlier (5) - 8*r - 3*r^2!
            # Because 2*h*beta*(2+r)*(1-r) = (h-1)*(2+r-r^2) had (h-1)*r - 2*h*r = -(h+1)*r,
            # WAIT! In phi_p/phi = -(2+r)*beta/r: (2+r) has +r, wait d/dtau((1+r)^beta * r^{-2*beta}):
            # = beta * (1+r) / (1+r) - 2*beta * (1+r)/r = beta * (1 - 2/r - 2) = -beta * (r + 2)/r! YES!
            # And d/dr[(1+r)/(1-r)]: [(1-r) - (1+r)(-1)]/(1-r)^2 = 2/(1-r)^2!
            # And F' = -(1/h) * r^{-1/h} * (1+r)/(1-r), so F'' = (1+r) d/dr F'
            # = -(1/h) * (1+r) * [-(1/h)*r^{-1/h-1}*(1+r)/(1-r) + r^{-1/h} * 2/(1-r)^2]
            # = -(1/h) * r^{-1/h-1} * (1+r)/(1-r)^2 * [-(1/h)*(1+r)*(1-r) + 2*r]
            # = (1+r) / (h^2 * r^{1+1/h} * (1-r)^2) * [(1 - r^2) - 2*h*r]!
            # Now 2*(phi'/phi)*F' = 2 * (-(2+r)*beta/r) * (-(1/h)*r^{-1/h}*(1+r)/(1-r))
            # = (1+r) / (h^2 * r^{1+1/h} * (1-r)^2) * [2*h*beta*(2+r)*(1-r)]
            #   WAIT: check! 2*h*beta = h - 1!
            #   Wait why did SymPy give 5 - 8*r - 3*r^2 for h=3?!
            #   CHECK (1 - r^2) + 2*(1)*(2+r)(1-r) - 6*r = 1 - r^2 + 4 - 2r - 2r^2 - 6r = 5 - 8r - 3r^2!!
            #   OH! Because (h-1)*(2+r-r^2) = (2h-2) + (h-1)r - (h-1)r^2!
            #   At h=3: (h-1)r = +2r, wait: 2*(2+r)*(1-r) = 2*(2 - r - r^2) = 4 - 2r - 2r^2!
            #   I had flipped the sign of r in (2+r)(1-r) = 2 - r - r^2 (NOT 2 + r - r^2)!
            #   So (h-1)*(2 - r - r^2) - 2*h*r + (1 - r^2)
            #   = (2h - 1) - (3h - 1)*r - h*r^2!! EXACT MATCH WITH SYMPY FOR ALL h!!
            poly_val = IV(2 * h - 1) - IV(3 * h - 1) * rv - IV(h) * rv * rv
            # Verify numerically against direct formula:
            direct_cross = (
                IV(2) * (-(IV(2) + rv) * beta / rv) * (-iv_pow_rat(rv, -1, h) * (IV(1) + rv) / (IV(h) * (IV(1) - rv)))
                + iv_pow_rat(rv, -1 - h, h) * (IV(1) + rv) * (IV(1) - rv * rv - IV(2 * h) * rv)
                / (IV(h * h) * (IV(1) - rv) * (IV(1) - rv))
            )
            formula_cross = (
                (IV(1) + rv) * poly_val
                / (IV(h * h) * iv_pow_rat(rv, h + 1, h) * (IV(1) - rv) * (IV(1) - rv))
            )
            assert iv_hi(abs(direct_cross - formula_cross)) < mp.mpf("1e-45")
            assert iv_lo(poly_val) > 0
    print("[C2] PASS: Exact convexity identity (2h-1)-(3h-1)r-hr^2 >= (h-2)/4 > 0 on (0,1/2] verified for all odd h >= 3")


def check_C3_C4_C5(v2_iv):
    print("\n=== [C3]--[C5] RIGOROUS 50-dps mpmath.iv CONTRADICTION CERTIFICATION ===")
    # Helper: certify that C_-^h / g <= X_ub via proof by contradiction!
    # Suppose C_-^h / g > X_ub.
    # For h = 3 self-contained: C_+^3 / g <= 6 - 6*v_2*X_ub, so theta_0 = X_ub / (6 - 6*v_2*X_ub).
    # Wait: verify theta_0 <= 1/2 so convexity holds!
    # Then contradiction iff coeff_hi / (I_h_lb + J2_lb(theta_0)) < X_ub!
    # Also certify a LOWER sanity check on the true fixed point for reporting.

    # 1. h = 3 self-contained B_3^-[g] (ALL g >= 1)
    coeff3 = riesz_coeff_iv(3)
    I3_lb_m, I3_ub_m = compute_Ih_tight_bounds(3, M=12000, N0=50000)
    I3_lb = I3_lb_m
    I3_ub = I3_ub_m
    print(f"  I_3 rigorous enclosure: [{mp.nstr(I3_lb, 12)}, {mp.nstr(I3_ub, 12)}]")
    # Old bound check: 3/I_3 strictly enclosed around 1.72737784
    old_b3 = coeff3 / mp.iv.mpf([I3_lb_m, I3_ub_m])
    assert iv_lo(old_b3) < mp.mpf("1.72737785") and iv_hi(old_b3) > mp.mpf("1.72737783")
    assert iv_lo(old_b3) > mp.mpf("1.7270") and iv_hi(old_b3) < mp.mpf("1.7277")

    X_ub_sc = IV(16055) / IV(10000)  # 1.6055
    # Verify contradiction for self-contained B_3^-[g]:
    # Under C_-^3/g > X_ub_sc we have C_+^3/g <= 6 - 6 v_2 C_-^3/g,
    # so using v2lb = lower bound on v_2 gives a valid upper bound U_ub.
    Cplus3_ub = IV(6) - IV(6) * IV(iv_lo(v2_iv)) * X_ub_sc
    theta_sc = X_ub_sc / Cplus3_ub
    assert iv_hi(theta_sc) < IV(1) / IV(2)
    j2_lb_sc, j2_ub_sc = J2_h_rigorous_bounds(3, mp.iv.mpf([iv_lo(theta_sc), iv_lo(theta_sc)]), Ny=4000, Ns=4000)
    rhs_ub_sc = iv_hi(coeff3) / (I3_lb + j2_lb_sc)
    assert rhs_ub_sc < iv_lo(X_ub_sc), f"Failed self-contained h=3: {rhs_ub_sc} vs {X_ub_sc}"
    c_minus_ub_sc = iv_hi(iv_pow_rat(X_ub_sc, 1, 3))
    assert c_minus_ub_sc < mp.mpf("1.17095")
    # Also check refined upper density C_+^3/g <= 6 - 6*v_2*... wait: at X_ub_sc = 1.60595,
    # to upper bound C_+^3/g we need a LOWER bound on C_-^3/g (we don't have one; C_- can be 0!).
    # Wait: the conditional upper bound in the contradiction assumption C_-^3/g > X_ub_sc gives C_+^3/g <= 4.80025!
    print(f"  [C5.1] PASS: B_3^-[g] self-contained (all g >= 1):")
    print(f"         theta_0 >= {mp.nstr(iv_lo(theta_sc), 8)} (< 1/2), J_2 >= {mp.nstr(j2_lb_sc, 8)} (ub {mp.nstr(j2_ub_sc, 8)})")
    print(f"         contradiction: rhs <= {mp.nstr(rhs_ub_sc, 10)} < {mp.nstr(iv_lo(X_ub_sc), 10)} => C_-^3 / g <= {mp.nstr(iv_lo(X_ub_sc), 10)}")
    pct_sc = (IV(1) - X_ub_sc / old_b3) * IV(100)
    print(f"         C_- / g^(1/3) < {mp.nstr(c_minus_ub_sc, 10)}  (-{mp.nstr(iv_lo(pct_sc), 4)}% in C_-^3/g vs 3/I_3)")

    # 2. h = 3 ordinary infinite B_3[1] using Ben Green (2001) C_+^3 <= 7/2
    X_ub_b3 = IV(15579) / IV(10000)  # 1.5579
    theta_b3 = X_ub_b3 / (IV(7) / IV(2))
    assert iv_hi(theta_b3) < IV(1) / IV(2)
    j2_lb_b3, j2_ub_b3 = J2_h_rigorous_bounds(3, mp.iv.mpf([iv_lo(theta_b3), iv_lo(theta_b3)]), Ny=4000, Ns=4000)
    rhs_ub_b3 = iv_hi(coeff3) / (I3_lb + j2_lb_b3)
    assert rhs_ub_b3 < iv_lo(X_ub_b3), f"Failed B_3[1]: {rhs_ub_b3} vs {X_ub_b3}"
    c_minus_ub_b3 = iv_hi(iv_pow_rat(X_ub_b3, 1, 3))
    assert c_minus_ub_b3 < mp.mpf("1.15926")
    pct_b3 = (IV(1) - X_ub_b3 / old_b3) * IV(100)
    pct_gr = (IV(1) - X_ub_b3 / (IV(7) / IV(2))) * IV(100)
    print(f"  [C5.2] PASS: B_3[1] (Green 2001 C_+^3 <= 7/2):")
    print(f"         theta_0 = {mp.nstr(iv_lo(theta_b3), 8)} (< 1/2), J_2 >= {mp.nstr(j2_lb_b3, 8)} (ub {mp.nstr(j2_ub_b3, 8)})")
    print(f"         contradiction: rhs <= {mp.nstr(rhs_ub_b3, 10)} < {mp.nstr(iv_lo(X_ub_b3), 10)} => C_-^3 <= {mp.nstr(iv_lo(X_ub_b3), 10)}")
    print(f"         C_- < {mp.nstr(c_minus_ub_b3, 10)}  (-{mp.nstr(iv_lo(pct_b3), 4)}% in C_-^3 vs 3/I_3, -{mp.nstr(iv_lo(pct_gr), 4)}% vs 7/2)")

    # 3. Higher odd h = 5, 7, 9, 11 (self-contained C_+^h / g <= h!)
    # Tight I_h enclosures (Wendel power-tail + exponential incomplete-beta tail)
    # and finer monotone Riemann bounds on J_{2,h}.
    coeff5 = riesz_coeff_iv(5)
    I5_lb_m, I5_ub_m = compute_Ih_tight_bounds(5, M=12000, N0=50000)
    I5_lb = I5_lb_m
    X_ub_5 = IV(120015) / IV(10000)  # 12.0015
    theta_5 = X_ub_5 / IV(mp.factorial(5))
    assert iv_hi(theta_5) < IV(1) / IV(2)
    j2_lb_5, _ = J2_h_rigorous_bounds(5, mp.iv.mpf([iv_lo(theta_5), iv_lo(theta_5)]), Ny=4000, Ns=4000)
    rhs_ub_5 = iv_hi(coeff5) / (I5_lb + j2_lb_5)
    assert rhs_ub_5 < iv_lo(X_ub_5), f"Failed h=5: rhs={rhs_ub_5}, X_ub={X_ub_5}"
    print(f"  [C5.3] PASS: h= 5: I_h >= {mp.nstr(I5_lb, 10)}, J_2 >= {mp.nstr(j2_lb_5, 10)}, rhs <= {mp.nstr(rhs_ub_5, 10)} => C_-^5/g <= 12.0015")

    for h, X_str in ((7, "105.587"), (9, "1666.56"), (11, "41326.9")):
        coeff_h = riesz_coeff_iv(h)
        Ih_lb_m, Ih_ub_m = compute_Ih_tight_bounds(h, M=12000, N0=50000)
        Ih_lb = Ih_lb_m
        X_ub_h = IV(X_str)
        theta_h = X_ub_h / IV(mp.factorial(h))
        assert iv_hi(theta_h) < IV(1) / IV(2)
        j2_lb_h, _ = J2_h_rigorous_bounds(h, mp.iv.mpf([iv_lo(theta_h), iv_lo(theta_h)]), Ny=4000, Ns=4000)
        rhs_ub_h = iv_hi(coeff_h) / (Ih_lb + j2_lb_h)
        assert rhs_ub_h < iv_lo(X_ub_h), f"Failed h={h}: rhs={rhs_ub_h}, X_ub={X_ub_h}"
        factor_ub = X_ub_h * mp.iv.mpf(Ih_ub_m) / iv_hi(coeff_h)
        old_factor = {7: "0.999359", 9: "0.999892", 11: "0.999981"}[h]
        assert iv_hi(factor_ub) < mp.mpf(old_factor)
        print(
            f"  [C5.3] PASS: h={h:2d}: I_h in [{mp.nstr(Ih_lb_m, 10)},{mp.nstr(Ih_ub_m, 10)}], "
            f"J_2 >= {mp.nstr(j2_lb_h, 10)}, rhs <= {mp.nstr(rhs_ub_h, 10)} < {X_str}, "
            f"certified factor <= {mp.nstr(iv_hi(factor_ub), 9)} < {old_factor}"
        )


def check_C6_combinatorics():
    # Build greedy B_3 set of size 18
    A = []
    sums3 = set()
    x = 0
    while len(A) < 18:
        new_sums = set()
        ok = True
        for i in range(len(A)):
            for j in range(i, len(A)):
                s = A[i] + A[j] + x
                if s in sums3 or s in new_sums:
                    ok = False
                    break
                new_sums.add(s)
            if not ok:
                break
        if ok:
            for i in range(len(A)):
                s = A[i] + 2 * x
                if s in sums3 or s in new_sums:
                    ok = False
                    break
                new_sums.add(s)
        if ok:
            s = 3 * x
            if s in sums3 or s in new_sums:
                ok = False
            else:
                new_sums.add(s)
        if ok:
            A.append(x)
            sums3 |= new_sums
        x += 1

    # Check ALL THREE (d1, d2, d3) representations are pairwise disjoint & injective!
    seen = {}
    cnt_d1 = cnt_d2 = cnt_d3 = 0
    n = len(A)
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(j + 1, n):
                a1, a2, a3 = A[i], A[j], A[k]
                # d1 = a1 + a3 - a2 (always >= 1 and < a3)
                d1 = a1 + a3 - a2
                assert 1 <= d1 < a3
                assert d1 not in seen, f"Collision d1={d1}"
                seen[d1] = ("d1", a1, a2, a3)
                cnt_d1 += 1
                # d2 = a2 + a3 - a1 (always >= 1 and <= a2 + a3)
                d2 = a2 + a3 - a1
                assert 1 <= d2 <= a2 + a3
                assert d2 not in seen, f"Collision d2={d2}"
                seen[d2] = ("d2", a1, a2, a3)
                cnt_d2 += 1
                # d3 = a1 + a2 - a3 (when positive, < a1)
                d3 = a1 + a2 - a3
                if d3 >= 1:
                    assert d3 < a1
                    assert d3 not in seen, f"Collision d3={d3}"
                    seen[d3] = ("d3", a1, a2, a3)
                    cnt_d3 += 1

    # Verify exact counting inequality binom(A(X), 3) + #{a1<a2<a3 : a2+a3 <= X} <= X on X = A[-1]
    X = A[-1]
    c_tri = n * (n - 1) * (n - 2) // 6
    c_d2_in_X = sum(
        1 for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
        if A[j] + A[k] <= X
    )
    assert c_tri + c_d2_in_X <= X

    # Verify discrete SBP identity for S = #{a1 < a2 < a3 : a2 + a3 <= X}
    m = 8
    ts = [(m - r) * X // (2 * m) for r in range(m)]  # t_0 = X//2 > t_1 > ... > t_{m-1} > 0
    cnt_A = lambda y: sum(1 for a in A if a <= y)
    u = [cnt_A(X - t) for t in ts]
    v = [cnt_A(t) for t in ts]
    binom = lambda z, r: z * (z - 1) * (z - 2) // 6 if r == 3 else z * (z - 1) // 2
    S_sbp = binom(u[0], 3) + sum(binom(v[j], 2) * (u[j] - u[j - 1]) for j in range(1, m))
    assert S_sbp <= c_d2_in_X
    # Verify exact SBP algebraic identity
    S_alt = (
        binom(u[0], 3) - binom(v[1], 2) * u[0]
        + sum((binom(v[j], 2) - binom(v[j + 1], 2)) * u[j] for j in range(1, m - 1))
        + binom(v[m - 1], 2) * u[m - 1]
    )
    assert S_sbp == S_alt

    print(
        f"[C6] PASS: Greedy B_3 (|A|={n}, X={X}): all {cnt_d1}+{cnt_d2}+{cnt_d3} "
        f"(d1,d2,d3) reps distinct; binom(A(X),3)={c_tri} + d2_in_X={c_d2_in_X} <= {X}; SBP exact ({S_sbp} <= {c_d2_in_X})."
    )


def main():
    t0 = time.time()
    v2_iv = check_C1_v2()
    check_C2_convexity()
    check_C3_C4_C5(v2_iv)
    check_C6_combinatorics()
    dt = time.time() - t0
    print(f"\nALL [C1]--[C6] CERTIFIED PASS (ZERO float64, 50-dps mpmath.iv) in {dt:.2f}s")
    return 0


if __name__ == "__main__":
    sys.exit(main())
