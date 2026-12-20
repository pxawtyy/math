#!/usr/bin/env python3
"""
Zero-float64 interval verifier for the Markov--Krein / Hermite--Laguerre
profile lock in Erdos28/papers/paper12/paper12.tex (Theorem on the unconditional
same-set amplitude profile lock, subsection on the mk profile lock).

All certifications are performed with sixty-digit mpmath.iv arithmetic.
Exact Laguerre coefficients are built with Fraction recurrence arithmetic.
Plain mpmath mp at eighty digits is used only for the initial polyroots
approximations of the Laguerre nodes and for the non-certified spot-check
part (c); every final assertion below is an interval assertion.
No Python float literal and no float conversion appears in this file:
all numeric constants are integers, strings, Fractions, mp.mpf values
built from integers or strings, or mp.iv.mpf values.

Checks, for every h from 3 to 20 (with m = h//2):
  * nodes: even h = 2m uses the simple roots of L_m^(0) with multiplicity
    two; odd h = 2m+1 uses the simple node 0 together with the double
    roots of L_m^(1).  Each positive root is enclosed by iv bisection
    (target width 10^-45) starting from the disjoint brackets between
    consecutive ordered mp approximations, with opposite definite iv
    signs at the endpoints.
  * weights: the moment system sum_i w_i x_i^k = k! is solved with
    mp.iv.lu_solve, and the moments are rechecked in iv up to degree
    h-1 (the exactness degree of the Gauss rule for even h and of the
    Radau rule for odd h).
  * interpolant: the Hermite system for the coefficients a_0..a_{h-1}
    interpolating x^(h-1/2) at the nodes is solved with mp.iv.lu_solve.
  * (a) every disjoint-core cumulant coefficient
        kappa_k(h) = binom(h-1,k)
                     - (2/sqrt(h!(h-1)!)) * sum_{j>=k} a_j j! binom(j,k)
    for 2 <= k <= h-1 is certified strictly negative (iv upper end < 0).
  * (b) C_MK(h) = 2 - (2/sqrt(h!(h-1)!)) * sum_i w_i x_i^(h-1/2) is
    enclosed in iv for every h, and its iv upper end is asserted to be
    at most the stated bound for h = 4, 6, 10, 15, 20.
  * (c) non-certified mp spot-check that P_{h-1}(x) <= x^(h-1/2) on the
    grid {0} union logspace from 10^-6 to 10^2 in quarter steps;
    failures (beyond a generous mp rounding tolerance) are reported.
Direct iv linear solves already certify every sign; no Krawczyk
refinement was needed.
"""

import math
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 80
mp.iv.dps = 60

CMK_BOUNDS = {
    4: "0.183193",
    6: "0.072014",
    10: "0.026776",
    15: "0.016658",
    20: "0.012462",
}


def to_mp(iv_endpoint):
    """Convert an iv endpoint (an ivmpf) to a plain mp.mpf."""
    return mp.mpf(iv_endpoint)


def pow_int(x, n, one):
    """Integer power by repeated multiplication (works in mp and iv)."""
    result = one
    for _ in range(n):
        result = result * x
    return result


def iv_factorial(n):
    result = mp.iv.mpf(1)
    for k in range(2, n + 1):
        result = result * mp.iv.mpf(k)
    return result


def iv_binom(n, k):
    if k < 0 or k > n:
        return mp.iv.mpf(0)
    result = mp.iv.mpf(1)
    for i in range(1, k + 1):
        result = result * mp.iv.mpf(n - k + i) / mp.iv.mpf(i)
    return result


def iv_sign(v):
    """+1 if v is definitely positive, -1 if definitely negative, else 0."""
    if v.a > 0:
        return 1
    if v.b < 0:
        return -1
    return 0


def iv_is_exact_zero(v):
    return to_mp(v.a) == mp.mpf(0) and to_mp(v.b) == mp.mpf(0)


def laguerre_coeffs_fraction(n, alpha):
    """Coefficients (low to high) of L_n^(alpha), exact, via recurrence.

    (k+1) L_{k+1} = (2k+1+alpha - x) L_k - (k+alpha) L_{k-1},
    with L_0 = 1 and L_1^(alpha) = (1+alpha) - x.
    """
    if n == 0:
        return [Fraction(1)]
    prev = [Fraction(1)]
    cur = [Fraction(1 + alpha), Fraction(-1)]
    if n == 1:
        return cur
    for k in range(1, n):
        new = [Fraction(0)] * (len(cur) + 1)
        c = 2 * k + 1 + alpha
        for i, cf in enumerate(cur):
            new[i] += c * cf
            new[i + 1] += -cf
        for i, cf in enumerate(prev):
            new[i] += -(k + alpha) * cf
        new = [v / (k + 1) for v in new]
        prev, cur = cur, new
    return cur


def iv_coeffs(coeffs_fraction):
    return [
        mp.iv.mpf(cf.numerator) / mp.iv.mpf(cf.denominator)
        for cf in coeffs_fraction
    ]


def mp_coeffs(coeffs_fraction):
    return [
        mp.mpf(cf.numerator) / mp.mpf(cf.denominator)
        for cf in coeffs_fraction
    ]


def iv_eval_poly(coeffs_low_iv, x_iv):
    result = mp.iv.mpf(0)
    for cf in reversed(coeffs_low_iv):
        result = result * x_iv + cf
    return result


def iv_point_from_mp(x_mp):
    return mp.iv.mpf(mp.nstr(x_mp, 70))


def mp_roots_approx(coeffs_fraction):
    """Initial root approximations in mp (80 digits); not certified."""
    coeffs_high = list(reversed(mp_coeffs(coeffs_fraction)))
    roots = mp.polyroots(coeffs_high, maxsteps=200, extraprec=50)
    values = []
    for r in roots:
        assert abs(mp.im(r)) <= mp.mpf(10) ** -40, "non-real Laguerre root approx"
        values.append(mp.re(r))
    values.sort()
    return values


def bracket_root(coeffs_low_iv, lo, hi):
    """Enclose one simple Laguerre root in [lo, hi] by iv bisection.

    lo, hi are mp.mpf endpoints (initial approximations only).  Every
    sign decision is an iv evaluation with the exact iv coefficients;
    the returned interval has opposite definite iv signs (or is an
    exact rational root) at its endpoints and width at most 10^-35,
    in practice at most about 10^-45.
    """
    flo = iv_eval_poly(coeffs_low_iv, iv_point_from_mp(lo))
    fhi = iv_eval_poly(coeffs_low_iv, iv_point_from_mp(hi))
    slo = iv_sign(flo)
    shi = iv_sign(fhi)
    assert slo * shi == -1, ("initial bracket signs not opposite definite", flo, fhi)
    target = mp.mpf(10) ** -45
    accept = mp.mpf(10) ** -35
    eta = mp.mpf(10) ** -40
    steps = 0
    while hi - lo > target:
        steps += 1
        assert steps <= 400, "bisection did not converge"
        mid = (lo + hi) / mp.mpf(2)
        fm = iv_eval_poly(coeffs_low_iv, iv_point_from_mp(mid))
        if iv_is_exact_zero(fm):
            lo = mid
            hi = mid
            break
        s = iv_sign(fm)
        if s == 0:
            # Mid is within iv rounding distance of the root.
            if hi - lo <= accept:
                break
            nlo = mid - eta
            nhi = mid + eta
            assert nlo > mp.mpf(0)
            fnlo = iv_eval_poly(coeffs_low_iv, iv_point_from_mp(nlo))
            fnhi = iv_eval_poly(coeffs_low_iv, iv_point_from_mp(nhi))
            snlo = iv_sign(fnlo)
            snhi = iv_sign(fnhi)
            assert snlo * snhi == -1, ("tiny re-bracket signs", fnlo, fnhi)
            lo = nlo
            hi = nhi
            slo = snlo
            continue
        if s == slo:
            lo = mid
        else:
            hi = mid
    # Final iv re-verification of the bracket endpoints.
    flo = iv_eval_poly(coeffs_low_iv, iv_point_from_mp(lo))
    fhi = iv_eval_poly(coeffs_low_iv, iv_point_from_mp(hi))
    if lo == hi:
        assert iv_is_exact_zero(flo), ("exact root recheck", flo)
    else:
        assert iv_sign(flo) * iv_sign(fhi) == -1, ("final bracket signs", flo, fhi)
    assert hi - lo <= accept, ("final bracket too wide", mp.nstr(hi - lo, 5))
    interval = mp.iv.mpf([mp.nstr(lo, 70), mp.nstr(hi, 70)])
    assert to_mp(interval.b) - to_mp(interval.a) <= accept
    return interval


def main():
    print("MK profile lock certification for h = 3..20")
    print("(mpmath iv at 60 digits; mp at 80 digits only for initial")
    print(" polyroots approximations and for spot-check (c))")
    grid_xs = [mp.mpf(0)]
    for idx in range(33):
        grid_xs.append(mp.mpf(10) ** (mp.mpf(idx) / mp.mpf(4) - mp.mpf(6)))
    spot_failures = []
    worst_kappa_hi = None
    worst_kappa_hk = None
    cmk_enclosures = {}
    for h in range(3, 21):
        m = h // 2
        if h % 2 == 0:
            alpha = 0
            mults = [2] * m
        else:
            alpha = 1
            mults = [1] + [2] * m
        coeffs_fraction = laguerre_coeffs_fraction(m, alpha)
        coeffs_iv = iv_coeffs(coeffs_fraction)
        pos_approx = mp_roots_approx(coeffs_fraction)
        assert len(pos_approx) == m
        separators = [pos_approx[0] / mp.mpf(2)]
        for i in range(len(pos_approx) - 1):
            separators.append((pos_approx[i] + pos_approx[i + 1]) / mp.mpf(2))
        separators.append(
            pos_approx[-1] + max(mp.mpf(1), pos_approx[-1] / mp.mpf(4))
        )
        for i in range(len(separators) - 1):
            assert separators[i] < separators[i + 1]
        pos_nodes_iv = []
        for i in range(m):
            pos_nodes_iv.append(
                bracket_root(coeffs_iv, separators[i], separators[i + 1])
            )
        for i in range(len(pos_nodes_iv) - 1):
            assert to_mp(pos_nodes_iv[i].b) < to_mp(pos_nodes_iv[i + 1].a)
        assert to_mp(pos_nodes_iv[0].a) > mp.mpf(0)
        root_width_max = mp.mpf(0)
        for node in pos_nodes_iv:
            width = to_mp(node.b) - to_mp(node.a)
            if width > root_width_max:
                root_width_max = width
        if h % 2 == 1:
            nodes_iv = [mp.iv.mpf(0)] + pos_nodes_iv
        else:
            nodes_iv = pos_nodes_iv
        nn = len(nodes_iv)
        assert nn == len(mults)
        # Weights from the moment system, solved in iv.
        amat = mp.iv.matrix(nn, nn)
        bvec = mp.iv.matrix(nn, 1)
        for k in range(nn):
            bvec[k] = iv_factorial(k)
            for i in range(nn):
                amat[k, i] = pow_int(nodes_iv[i], k, mp.iv.mpf(1))
        weights = mp.iv.lu_solve(amat, bvec)
        # Moment exactness in iv up to degree h-1.
        for k in range(h):
            total = mp.iv.mpf(0)
            for i in range(nn):
                total = total + weights[i] * pow_int(
                    nodes_iv[i], k, mp.iv.mpf(1)
                )
            fact_mp = mp.mpf(str(math.factorial(k)))
            assert to_mp(total.a) <= fact_mp and fact_mp <= to_mp(total.b), (
                "moment exactness failed",
                h,
                k,
                total,
            )
        # Hermite interpolant coefficients, solved in iv.
        rows = []
        rhs = []
        half_exp_coef = mp.iv.mpf(h) - mp.iv.mpf(1) / mp.iv.mpf(2)
        for node, mult in zip(nodes_iv, mults):
            if mult == 1:
                rows.append(
                    [pow_int(node, j, mp.iv.mpf(1)) for j in range(h)]
                )
                rhs.append(mp.iv.mpf(0))
            else:
                sqrt_node = mp.iv.sqrt(node)
                rows.append(
                    [pow_int(node, j, mp.iv.mpf(1)) for j in range(h)]
                )
                rhs.append(pow_int(node, h - 1, mp.iv.mpf(1)) * sqrt_node)
                deriv_row = [mp.iv.mpf(0)]
                for j in range(1, h):
                    deriv_row.append(
                        mp.iv.mpf(j) * pow_int(node, j - 1, mp.iv.mpf(1))
                    )
                rows.append(deriv_row)
                rhs.append(
                    half_exp_coef
                    * pow_int(node, h - 2, mp.iv.mpf(1))
                    * sqrt_node
                )
        assert len(rows) == h
        amat2 = mp.iv.matrix(h, h)
        bvec2 = mp.iv.matrix(h, 1)
        for i in range(h):
            bvec2[i] = rhs[i]
            for j in range(h):
                amat2[i, j] = rows[i][j]
        a_iv = mp.iv.lu_solve(amat2, bvec2)
        factor = mp.iv.mpf(2) / mp.iv.sqrt(iv_factorial(h) * iv_factorial(h - 1))
        # (a) disjoint-core cumulant coefficients strictly negative.
        local_worst_kappa_hi = None
        for k in range(2, h):
            s_sum = mp.iv.mpf(0)
            for j in range(k, h):
                s_sum = s_sum + a_iv[j] * iv_factorial(j) * iv_binom(j, k)
            kappa = iv_binom(h - 1, k) - factor * s_sum
            kappa_hi = to_mp(kappa.b)
            assert kappa_hi < mp.mpf(0), ("kappa not certified negative", h, k, kappa)
            if local_worst_kappa_hi is None or kappa_hi > local_worst_kappa_hi:
                local_worst_kappa_hi = kappa_hi
            if worst_kappa_hi is None or kappa_hi > worst_kappa_hi:
                worst_kappa_hi = kappa_hi
                worst_kappa_hk = (h, k)
        # (b) C_MK(h) enclosure and stated bounds.
        cmk_total = mp.iv.mpf(0)
        for i in range(nn):
            cmk_total = cmk_total + weights[i] * pow_int(
                nodes_iv[i], h - 1, mp.iv.mpf(1)
            ) * mp.iv.sqrt(nodes_iv[i])
        cmk = mp.iv.mpf(2) - factor * cmk_total
        cmk_lo = to_mp(cmk.a)
        cmk_hi = to_mp(cmk.b)
        assert cmk_lo > mp.mpf(0), ("C_MK not certified positive", h, cmk)
        cmk_enclosures[h] = (cmk_lo, cmk_hi)
        if h in CMK_BOUNDS:
            bound_mp = mp.mpf(CMK_BOUNDS[h])
            assert cmk_hi <= bound_mp, (
                "C_MK bound failed",
                h,
                mp.nstr(cmk_hi, 15),
                CMK_BOUNDS[h],
            )
        print(
            f"h={h:2d}  kappa_max_hi={mp.nstr(local_worst_kappa_hi, 12)}"
            f"  C_MK=[{mp.nstr(cmk_lo, 15)}, {mp.nstr(cmk_hi, 15)}]"
            f"  root_width_max={mp.nstr(root_width_max, 3)}"
        )
        # (c) non-certified mp spot-check of P_{h-1}(x) <= x^(h-1/2).
        if h % 2 == 1:
            nodes_mp = [mp.mpf(0)] + pos_approx
        else:
            nodes_mp = pos_approx
        rows_mp = []
        rhs_mp = []
        coef_mp = mp.mpf(h) - mp.mpf(1) / mp.mpf(2)
        for node, mult in zip(nodes_mp, mults):
            if mult == 1:
                rows_mp.append(
                    [pow_int(node, j, mp.mpf(1)) for j in range(h)]
                )
                rhs_mp.append(mp.mpf(0))
            else:
                sqrt_node = mp.sqrt(node)
                rows_mp.append(
                    [pow_int(node, j, mp.mpf(1)) for j in range(h)]
                )
                rhs_mp.append(pow_int(node, h - 1, mp.mpf(1)) * sqrt_node)
                deriv_row = [mp.mpf(0)]
                for j in range(1, h):
                    deriv_row.append(
                        mp.mpf(j) * pow_int(node, j - 1, mp.mpf(1))
                    )
                rows_mp.append(deriv_row)
                rhs_mp.append(
                    coef_mp * pow_int(node, h - 2, mp.mpf(1)) * sqrt_node
                )
        amat_mp = mp.matrix(h, h)
        bvec_mp = mp.matrix(h, 1)
        for i in range(h):
            bvec_mp[i] = rhs_mp[i]
            for j in range(h):
                amat_mp[i, j] = rows_mp[i][j]
        a_mp = mp.lu_solve(amat_mp, bvec_mp)
        for x in grid_xs:
            if x == mp.mpf(0):
                fx = mp.mpf(0)
            else:
                fx = pow_int(x, h - 1, mp.mpf(1)) * mp.sqrt(x)
            pval = mp.mpf(0)
            term_abs = mp.mpf(0)
            for j in range(h):
                term = a_mp[j] * pow_int(x, j, mp.mpf(1))
                pval = pval + term
                term_abs = term_abs + abs(term)
            diff = pval - fx
            tol = mp.mpf(10) ** -18 * term_abs + mp.mpf(10) ** -30 * (
                mp.mpf(1) + fx
            )
            if diff > tol:
                spot_failures.append(
                    (h, mp.nstr(x, 8), mp.nstr(diff, 8))
                )
    print(f"C_MK enclosures: {len(cmk_enclosures)} values for h = 3..20")
    for h in range(3, 21):
        lo, hi = cmk_enclosures[h]
        extra = ""
        if h in CMK_BOUNDS:
            extra = f"  <= {CMK_BOUNDS[h]}"
        print(
            f"  h={h:2d}  C_MK in [{mp.nstr(lo, 15)}, {mp.nstr(hi, 15)}]{extra}"
        )
    print(
        "minimum kappa margin (largest certified upper end): "
        f"{mp.nstr(worst_kappa_hi, 15)} at (h, k) = {worst_kappa_hk}"
    )
    if spot_failures:
        print(f"spot-check (c) failures: {spot_failures}")
    else:
        print("spot-check (c): no failures on the grid")
    print("ALL MK PROFILE LOCK CHECKS PASSED")


if __name__ == "__main__":
    main()
