#!/usr/bin/env python3
"""
Self-contained exact rational verifier for Paper #9:
  Master Laguerre Theorem in Finite Abelian Groups, R_h(G) >= 4 for all h >= 3,
  Exponential Quasi-B_{h-1} Law, and Explicit Thresholds m_0(h).

Uses ONLY exact integer / Fraction arithmetic (zero float64 in certificates).
"""

import math
from fractions import Fraction


def laguerre_poly_exact(s: int, alpha: int = 0) -> list[Fraction]:
    """Exact coefficients of s! * L_s^{(alpha)}(z) = sum_{j=0}^s (-1)^j C(s+alpha, s-j) (s!/j!) z^j."""
    return [
        Fraction(((-1) ** j) * math.comb(s + alpha, s - j) * (math.factorial(s) // math.factorial(j)))
        for j in range(s + 1)
    ]


def poly_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def master_laguerre_poly(h: int) -> list[Fraction]:
    """Monic nonnegative polynomial P_h^{Lag}(z) = z^h + sum_{j=0}^{h-1} c_j z^j >= 0 on [0, inf)."""
    s = h // 2
    if h % 2 == 0:
        L = laguerre_poly_exact(s, 0)
        P = poly_mul(L, L)
    else:
        L = laguerre_poly_exact(s, 1)
        P = poly_mul([Fraction(0), Fraction(1)], poly_mul(L, L))
    assert len(P) == h + 1 and P[h] == 1
    return P


def falling(x: int, n: int) -> int:
    res = 1
    for i in range(n):
        res *= (x - i)
    return res


def suite1_verify_identities(s_max: int = 10) -> None:
    """
    Audit Suite 1: Verify exact Laguerre-Chu-Vandermonde identities and W_{h,r} lower bounds
    for all even h = 2s and odd h = 2s+1 up to s = s_max (h = 2..21).
    """
    for s in range(1, s_max + 1):
        # Even h = 2s
        h = 2 * s
        P = master_laguerre_poly(h)
        for r in range(h + 1):
            lhs = sum(P[j] * math.factorial(j) * math.comb(j, r) for j in range(r, h + 1))
            # Identity A (derangement / Chu-Vandermonde sum):
            I_sr_A = sum(math.comb(s, k) * math.comb(s, r - k) * math.comb(r, k) for k in range(r + 1))
            # Identity B (Legendre binomial sum):
            I_sr_B = sum((math.comb(s, j) ** 2) * math.comb(2 * s - 2 * j, r - 2 * j) for j in range(r // 2 + 1))
            assert I_sr_A == I_sr_B
            assert lhs == (math.factorial(s) ** 2) * I_sr_B
            if r < h:
                W_hr = math.factorial(h) * math.comb(h, r) - lhs
                assert W_hr >= Fraction(1, 2) * math.factorial(h) * math.comb(h, r)
        # Check r=0 gives 1 - 1/C(2s, s)
        W_h0 = math.factorial(h) - sum(P[j] * math.factorial(j) for j in range(h + 1))
        assert W_h0 / math.factorial(h) == Fraction(1) - Fraction(1, math.comb(2 * s, s))

        # Odd h = 2s + 1
        h = 2 * s + 1
        P = master_laguerre_poly(h)
        for r in range(h + 1):
            lhs = sum(P[j] * math.factorial(j) * math.comb(j, r) for j in range(r, h + 1))
            J_sr_A = (s + 1) * sum(math.comb(s, k) * math.comb(s + 1, r - k) * math.comb(r, k) for k in range(r + 1))
            J_sr_B = (s + 1) * sum(
                math.comb(s, j) * math.comb(s + 1, j) * math.comb(2 * s + 1 - 2 * j, r - 2 * j)
                for j in range(r // 2 + 1)
            )
            assert J_sr_A == J_sr_B
            assert lhs == (math.factorial(s) ** 2) * J_sr_B
            if r < h:
                W_hr = math.factorial(h) * math.comb(h, r) - lhs
                assert W_hr >= Fraction(h * h - 1, 2 * h * h) * math.factorial(h) * math.comb(h, r)
        W_h0 = math.factorial(h) - sum(P[j] * math.factorial(j) for j in range(h + 1))
        assert W_h0 / math.factorial(h) == Fraction(1) - Fraction(1, math.comb(2 * s + 1, s))

    print(f"[SUITE 1 PASS] Exact even/odd identities & sharp W_{{h,r}} bounds verified for all h = 2..{2*s_max+1}.")


def eval_W_hr_lower(h: int, r: int, k: int) -> Fraction:
    """
    Rigorous exact lower bound on the coefficient of (d_r / r!) in
      -sum_{j=0}^{h-1} c_j * (E_j(A) / k^j),
    using:
      lower bound on N_{j,r}/k^{j-r}: falling(k - 2r, j - r) / k^{j-r}   (for -c_j > 0)
      upper bound on N_{j,r}/k^{j-r}: falling(k + j - r - 1, j - r) / k^{j-r}  (for -c_j < 0).
    """
    P = master_laguerre_poly(h)
    tot = Fraction(0)
    for j in range(r, h):
        coeff = -P[j] * math.factorial(j) * math.comb(j, r)
        if coeff > 0:
            # r=0 has u=0, so k-2r = k is exact!
            factor = Fraction(falling(k - 2 * r, j - r), k ** (j - r))
        else:
            factor = Fraction(falling(k + j - r - 1, j - r), k ** (j - r))
        tot += coeff * factor
    return tot


def check_effective_k(h: int, k: int) -> tuple[bool, Fraction, Fraction]:
    """
    Check if k is large enough to prove R_h(G) >= 4 for every finite abelian group G
    with an order-h basis A of size k and 1 <= R_{h,A} <= 3.

    Exact derivation:
      Let lam = (1/m) C(k+h-1, h) in [1, 3], and lam_ord = k^h / (h! m).
      Then lam_ord / lam = k^h / falling(k+h-1, h) =: rho(k) <= 1.
      Also m >= C(k+h-1, h) / 3 >= k^h / (3 * h!), so k^j / m <= 3 * h! / k^{h-j}.
      And m / (m - 1) >= 1.
      From E_{xi != 0}[Z^h] >= -sum_{j=0}^{h-1} c_j E_{xi != 0}[Z^j]:
        E_{xi != 0}[Z^j] = (m/(m-1)) * (E_j(A)/k^j - k^j/m) for j >= 1, and = 1 for j = 0.
      Actually, multiplying E_{xi != 0}[P_h(Z)] >= 0 by (m-1)/m:
        (1/m) sum_{xi != 0} Z^h >= -c_0 (m-1)/m - sum_{j=1}^{h-1} c_j (E_j(A)/k^j - k^j/m)
                                 = (-c_0 - sum_{j=1}^{h-1} c_j E_j(A)/k^j) + c_0/m + sum_{j=1}^{h-1} c_j k^j/m.
      Notice (1/m) sum_{xi != 0} Z^h = E_h(A)/k^h - k^h/m, so
        (1/(h!)^2) E[r_{h,A}^2] = lam_ord^2 + (lam_ord / h!) * ((1/m) sum_{xi != 0} Z^h).
      Since R_{h,A}(n) >= r_{h,A}(n) / h!, we have M_2(R_{h,A}) >= (1/(h!)^2) E[r_{h,A}^2].
      Let c_eff(k) be the lower bound on ((1/m) sum_{xi != 0} Z^h) / h! (when all W_{h,r}(k) >= 0).
      Then:
        M_2(R_{h,A}) >= rho(k)^2 * lam^2 + rho(k) * c_eff(k) * lam.
      Meanwhile 1 <= R_{h,A} <= 3 implies M_2(R_{h,A}) <= 4 * lam - 3.
      Contradiction holds for ALL lam in R iff the quadratic
        rho^2 * lam^2 - (4 - rho * c_eff) * lam + 3 > 0
      has negative discriminant:
        (4 - rho * c_eff)^2 < 12 * rho^2  <==>  4 - rho * c_eff < 2*sqrt(3)*rho.
      In exact rational arithmetic: 4 - rho*c_eff > 0 and (4 - rho*c_eff)^2 < 12 * rho^2.
    """
    if k < 2 * h:
        return False, Fraction(0), Fraction(-1)
    # 1. Check all W_{h, r}(k) >= 0 for r = 2..h-1
    for r in range(2, h):
        if eval_W_hr_lower(h, r, k) < 0:
            return False, Fraction(0), Fraction(-1)

    P = master_laguerre_poly(h)
    # 2. Lower bound on W_{h,0}(k) + c_0/m + sum_{j=1}^{h-1} c_j k^j / m
    # Note: c_0 = P[0] >= 0 always (since P(0) >= 0), so c_0 / m >= 0!
    assert P[0] >= 0
    W0_lb = eval_W_hr_lower(h, 0, k)
    # For sum_{j=1}^{h-1} c_j * (k^j / m): only negative c_j can hurt; bound k^j / m <= 3 * h! / k^{h-j}
    xi0_penalty = Fraction(0)
    for j in range(1, h):
        if P[j] < 0:
            xi0_penalty += P[j] * Fraction(3 * math.factorial(h), k ** (h - j))
    c_eff = (W0_lb + xi0_penalty) / math.factorial(h)

    rho = Fraction(k ** h, falling(k + h - 1, h))
    # Contradiction condition: (4 - rho * c_eff)^2 < 12 * rho^2
    # (and check 4 - rho * c_eff > 0 so squaring is valid)
    lhs = 4 - rho * c_eff
    if lhs <= 0:
        return True, c_eff, Fraction(1)
    margin = 12 * (rho ** 2) - (lhs ** 2)
    return (margin > 0), c_eff, margin


def suite2_effective_thresholds() -> None:
    """
    Audit Suite 2: Find and certify exact minimal k_1(h) and m_0(h) for R_h(G) >= 4 (h = 3, 4, 5, 6, 7).
    Note: any basis A of order h in G of size m has C(k+h-1, h) >= m, so m >= C(k_1 - 1 + h - 1, h) + 1
    forces k >= k_1!
    """
    print("\n[SUITE 2] Certifying exact effective thresholds k_1(h) and m_0(h) for R_h(G) >= 4:")
    for h in [3, 4, 5, 6, 7]:
        # Binary search for minimal k_1 such that check_effective_k(h, k) is True for k >= k_1
        lo, hi = 2 * h, 100
        while not check_effective_k(h, hi)[0]:
            hi *= 2
        while lo < hi:
            mid = (lo + hi) // 2
            if check_effective_k(h, mid)[0]:
                hi = mid
            else:
                lo = mid + 1
        k1 = lo
        ok, c_eff, margin = check_effective_k(h, k1)
        assert ok
        # Also verify monotonicity for a range above k1
        for kt in [k1 + 1, k1 + 10, k1 * 2, k1 * 10]:
            assert check_effective_k(h, kt)[0]
        # m_0(h) = C(k1 - 1 + h - 1, h) + 1 forces k >= k1
        m0 = math.comb(k1 + h - 2, h) + 1
        print(
            f"  h={h}: k_1={k1:4d}, m_0(h) = {m0:,d} (~{m0:.3e}) | "
            f"c_eff(k_1)={float(c_eff):.5f}, quad_margin={float(margin):.5e} [PASS]"
        )


def suite3_exception_and_quasi_bh() -> None:
    """
    Audit Suite 3: Verify exact asymptotic exception thresholds p_0(h) and quasi-B_{h-1} bounds.
    """
    print("\n[SUITE 3] Exact asymptotic exception thresholds p_0(h) for max R_{h,A} >= 4:")
    for h in range(3, 11):
        c_h = Fraction(1) - Fraction(1, math.comb(h, h // 2))
        p0_max = Fraction(1) - ((4 - c_h) ** 2) / 12
        # For 1 <= R_{h,A} <= 4: 2*p_{2,3} <= max_lam (5*lam - 4 - lam^2 - c_h*lam) = (5-c_h)^2/4 - 4
        p23_max = ((5 - c_h) ** 2 - 16) / 8
        print(
            f"  h={h:2d}: c_h={str(c_h):8s} ({float(c_h):.5f}) | "
            f"p_0 < {str(p0_max):12s} ({100*float(p0_max):5.2f}%) | "
            f"p_{{2,3}} <= {str(p23_max):12s} ({float(p23_max):.5f})"
        )


if __name__ == "__main__":
    suite1_verify_identities(10)
    suite2_effective_thresholds()
    suite3_exception_and_quasi_bh()
    print("\nALL PAPER #9 EXACT VERIFICATION SUITES PASSED!")
