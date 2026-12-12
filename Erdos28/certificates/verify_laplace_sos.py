"""
Independent exact rational (Q) verifier for the Laplace-SOS PSD certificates:
  1. Certificate 1 (beta = 1/2, e = 0): Theorems 2B & 4, 1 + c = 17401/16000 = 1.0875625
  2. Certificate 2 (beta = 0,   e = 1): Theorem 3 (Hardy H^4 / Abel Merit Factor), kappa_4 = 116731/105000

Checks with ZERO floating-point arithmetic (pure SymPy exact Rationals):
  - Matrix symmetry M = M^T, N = N^T
  - Exact Sylvester criterion over Q (all 10 leading principal minors of M > 0, all 6 of N > 0)
  - Exact symbolic kernel identity:
        K_0^(e)(u,v) + sum_k a_k A_k^(e)(u,v)
          == int_0^inf (s^e Phi(s,u)^T M Phi(s,v) + s^(1+e) Psi(s,u)^T N Psi(s,v)) e^{-s(u+v)} ds
  - Exact spectral symbols f_3, f_ns, f^(0) (SymPy over QQ), their positivity
    (factorization for f_3; interval-arithmetic critical point for f_ns, f^(0))
  - Exact spectral-absorption thresholds mu_min(f) = 3*a1/pi^2 and the final
    rational floors, certified with mpmath interval arithmetic (40 dps);
    no float64 is used in any check below (int / Fraction / SymPy QQ / mp.iv only).
"""

import math
import time
from fractions import Fraction

import mpmath as mp
import sympy as sp

PHI_IDX = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2), (3, 3)]
PSI_IDX = [(0, 0), (1, 0), (1, 1), (2, 0), (2, 1), (2, 2)]

# ---------------------------------------------------------------------------
# Certificate 1: beta = 1/2 (e = 0)
# ---------------------------------------------------------------------------
A_HALF = [sp.Rational(3, 25), sp.Rational(-383, 500), sp.Rational(447, 1000), sp.Rational(-261, 200)]
M_HALF_DEN = 6_000_000
M_HALF_INT = [
    [14559192, -1019187,  4528170,  2101248,   331920, -4416699,   455181, -3110670,  -361917,  3087006],
    [-1019187,  7512864,  -426636,  -308322, -1796946,   -10818, -2549912,   -15996,  2691045,  -143778],
    [ 4528170,  -426636,  5747988,  2815704,   411072, -5104728,   -67098, -1886232,   -56832,  2092321],
    [ 2101248,  -308322,  2815704,  1400886,   210636, -2494524,   -34857,  -866604,   -68853,  1009782],
    [  331920, -1796946,   411072,   210636,   468546,  -269526,   631776,  -117006,  -631566,   126702],
    [-4416699,   -10818, -5104728, -2494524,  -269526,  4588452,   177162,  1761276,   -90336, -1920762],
    [  455181, -2549912,   -67098,   -34857,   631776,   177162,   953600,   -50268,  -905823,     8100],
    [-3110670,   -15996, -1886232,  -866604,  -117006,  1761276,   -50268,   972354,   -45396,  -906471],
    [ -361917,  2691045,   -56832,   -68853,  -631566,   -90336,  -905823,   -45396,   971058,   -24756],
    [ 3087006,  -143778,  2092321,  1009782,   126702, -1920762,     8100,  -906471,   -24756,   953600],
]
N_HALF_DEN = 1_000_000
N_HALF_INT = [
    [ 511144,   65860, -257276,  -96595, -111371,  220426],
    [  65860,   15699,  -35615,  -29341,    3520,   25981],
    [-257276,  -35615,  133179,   55870,   49956, -111480],
    [ -96595,  -29341,   55870,   61887,  -24538,  -35854],
    [-111371,    3520,   49956,  -24538,   73093,  -55281],
    [ 220426,   25981, -111480,  -35854,  -55281,   97102],
]

# ---------------------------------------------------------------------------
# Certificate 2: beta = 0 (e = 1)
# ---------------------------------------------------------------------------
A_ZERO = [sp.Rational(-17, 1000), sp.Rational(-553, 500), sp.Rational(403, 500), sp.Rational(-93, 40)]
M_ZERO_DEN = 126_000_000
M_ZERO_INT = [
    [259501536, -20786157,  54307764,  10885245,   5805954, -50993124,   5564286, -27351450,  -3015810,  25067070],
    [-20786157, 126949662,  -4642848,  -3962070, -39307842,   -124362, -24452610,   -295596,  25341309,  -1207458],
    [ 54307764,  -4642848, 140966784,  37258200,   5678820, -89810028,  -1330434, -20997018,   -866754,  24029796],
    [ 10885245,  -3962070,  37258200,   9981846,   2378376, -23408910,    114282,  -5182254,   -801423,   6104448],
    [  5805954, -39307842,   5678820,   2378376,  12347622,  -2498832,   7555590,   -439614,  -7837452,    940968],
    [-50993124,   -124362, -89810028, -23408910,  -2498832,  58570848,   1252944,  14843430,   -158382, -16446276],
    [  5564286, -24452610,  -1330434,    114282,   7555590,   1252944,   5158400,   -314118,  -4733457,     10458],
    [-27351450,   -295596, -20997018,  -5182254,   -439614,  14843430,   -314118,   5413086,   -348894,  -4880184],
    [ -3015810,  25341309,   -866754,   -801423,  -7837452,   -158382,  -4733457,   -348894,   5119632,   -154224],
    [ 25067070,  -1207458,  24029796,   6104448,    940968, -16446276,     10458,  -4880184,   -154224,   5158400],
]
N_ZERO_DEN = 1_000_000
N_ZERO_INT = [
    [ 486359,   12323, -217487,  -40255,  -61914,  111866],
    [  12323,    4823,   -7686,   -8319,    5448,    2049],
    [-217487,   -7686,   99353,   21945,   24243,  -49967],
    [ -40255,   -8319,   21945,   15637,   -6585,   -8050],
    [ -61914,    5448,   24243,   -6585,   19171,  -15542],
    [ 111866,    2049,  -49967,   -8050,  -15542,   26018],
]


# ---------------------------------------------------------------------------
# Certificate 3: alpha = 4 (e = 3, Theorem 11: C(4) = 3389/3000)
# ---------------------------------------------------------------------------
A_A4 = [sp.Rational(-289, 1000), sp.Rational(-967, 500), sp.Rational(493, 250), sp.Rational(-5709, 1000)]
M_A4_DEN = 113_400_000_000
M_A4_INT = [
    [35247308544, -2856484764, -1289725416, -249722298,   382588920, -1851968664,   287093646, -1068047694,  -115256925,  846054720],
    [-2856484764, 16712785404,  -528082254, -217713258, -5525430876,   155735622, -1544557446,   -11245878,  1588997088,  -81159246],
    [-1289725416,  -528082254, 28681164288, 3838089906,   644066640,-12079937268,   -70669746, -1767426318,   -75936042, 1950466356],
    [ -249722298,  -217713258,  3838089906,  519004584,   135526608, -1609605270,    11353041,  -243020736,   -21234150,  258609834],
    [  382588920, -5525430876,   644066640,  135526608,  1843924824,  -210538440,   507069234,    -4697028,  -529114194,   44021880],
    [-1851968664,   155735622,-12079937268,-1609605270,  -210538440,  5259015720,    34110720,   827036406,    14177268, -886520376],
    [  287093646, -1544557446,   -70669746,   11353041,   507069234,    34110720,   157760000,   -12508020,  -140027637,    -458136],
    [-1068047694,   -11245878, -1767426318, -243020736,    -4697028,   827036406,   -12508020,   176664726,   -14195412, -150884553],
    [ -115256925,  1588997088,   -75936042,  -21234150,  -529114194,    14177268,  -140027637,   -14195412,   154950894,   -5346810],
    [  846054720,   -81159246,  1950466356,  258609834,    44021880,  -886520376,     -458136,  -150884553,    -5346810,  157760000],
]
N_A4_DEN = 100_000_000
N_A4_INT = [
    [ 9077832,  -65057, -3441826, -353149, -452196,  925644],
    [  -65057,   47489,    -1723,  -52543,   50435,  -10959],
    [-3441826,   -1723,  1326900,  166652,  144609, -349807],
    [ -353149,  -52543,   166652,   79247,  -38254,  -31185],
    [ -452196,   50435,   144609,  -38254,   70378,  -50495],
    [  925644,  -10959,  -349807,  -31185,  -50495,   95071],
]


def check_sylvester_exact(mat_int, name):
    """Exact integer Sylvester criterion: all leading principal minors strictly positive."""
    n = len(mat_int)
    for i in range(n):
        for j in range(n):
            assert mat_int[i][j] == mat_int[j][i], f"{name} not symmetric at ({i},{j})"
    M = sp.Matrix(mat_int)
    for k in range(1, n + 1):
        minor = M[:k, :k].det()
        assert minor > 0, f"{name} leading minor {k} is {minor} <= 0!"
    print(f"  [PASS] {name}: symmetric, all {n}/{n} leading principal minors > 0 (exact Z/Q)")


def verify_certificate(name, e, a_vec, M_int, M_den, N_int, N_den):
    t0 = time.time()
    print("=" * 78)
    print(f"AUDIT: {name} (e = {e})")
    print("=" * 78)
    check_sylvester_exact(M_int, "M_q")
    check_sylvester_exact(N_int, "N_q")

    u, v = sp.symbols("u v")
    S = u + v
    T = (u - v) ** 2 / 4

    # Target kernel multiplied by (u + v)^(7 + e) to compare polynomials directly
    K_targ_num = (
        4 * S**6
        + a_vec[0] * 16 * (1 - T) * S**4
        + a_vec[1] * 64 * (1 - T**2) * S**2
        + a_vec[2] * 256 * (1 - T**3)
        + a_vec[3] * 256 * T * (1 - T)
    )

    # Laplace-SOS integral multiplied by (u + v)^(7 + e):
    # int_0^inf s^m u^q1 v^q2 e^{-s S} ds * S^(7+e) = m! * u^q1 * v^q2 * S^(6 + e - m)
    K_sos_num = sp.Integer(0)
    for i, (p1, q1) in enumerate(PHI_IDX):
        for j, (p2, q2) in enumerate(PHI_IDX):
            c = sp.Rational(M_int[i][j], M_den)
            if c:
                m = e + p1 + p2
                K_sos_num += c * math.factorial(m) * u**q1 * v**q2 * S ** (6 + e - m)
    for i, (p1, q1) in enumerate(PSI_IDX):
        for j, (p2, q2) in enumerate(PSI_IDX):
            c = sp.Rational(N_int[i][j], N_den)
            if c:
                m = 1 + e + p1 + p2
                K_sos_num += c * math.factorial(m) * u**q1 * v**q2 * S ** (6 + e - m)

    diff = sp.expand(K_sos_num - K_targ_num)
    assert diff == 0, f"Kernel mismatch! diff = {diff}"
    print(f"  [PASS] Exact symbolic identity K_sos(u,v) == K_target(u,v) in Q(u,v): ZERO RESIDUAL ({time.time()-t0:.2f}s)")


# ---------------------------------------------------------------------------
# Certificate 4: spectral absorption at d = 0 (paper6, Lemma "Spectral
# Absorption").  For each even symbol
#     f(w) = f0 - a1*w^2 - a2*w^4 + b*w^6        (a1, a2, b > 0, w = omega)
# the required pointwise inequality at a floor mu >= 0 is
#     g_mu(w) := f(w) - f0 + 2*mu*(sinh(pi*w)/(pi*w) - 1) >= 0   for all w.
# With x = w^2 the power series of sinh gives, term by term,
#     g_mu = c1*x + c2*x^2 + (b + mu*pi^6/2520)*x^3
#            + sum_{k>=4} 2*mu*pi^{2k}/(2k+1)! * x^k,
#     c1 = -a1 + mu*pi^2/3,   c2 = -a2 + mu*pi^4/60.
# Every coefficient from x^3 on is > 0 for mu >= 0, b > 0, so the finitely
# many interval checks c1 > 0, c2 > 0 at the floor certify g_mu >= 0 on the
# whole real line (tail included; no truncation is used).  The exact
# threshold is mu_min(f) = 3*a1/pi^2: if mu < mu_min then c1 < 0 and
# g_mu(w)/w^2 -> c1 < 0 as w -> 0, while at mu = mu_min one has c1 = 0 and
# c2 >= 0 because mu_min >= 60*a2/pi^4 (checked below), hence
# mu_min(f) = sup_w [f0 - f(w)]_+ / (2*(sinh(pi*w)/(pi*w) - 1))
# with the continuous extension 3*a1/pi^2 at w = 0.
# Polynomials are checked exactly over QQ; pi-dependent quantities are
# checked with mpmath.iv at 40 dps.  No float64 anywhere in this section.
# ---------------------------------------------------------------------------

# (name, f0, a1, a2, b, certified floor, superseded floor or None)
SPECTRAL_SYMBOLS = [
    ("f_3  (Theorem 2A, spherical M=3)", Fraction(17, 16), Fraction(13, 60),
     Fraction(19, 255), Fraction(4, 255), Fraction(1, 15), Fraction(61, 1000)),
    ("f_ns (Theorem 2B, degree 6)", Fraction(17401, 16000), Fraction(9143, 20000),
     Fraction(107, 3000), Fraction(149, 3750), Fraction(7, 50), Fraction(31, 250)),
    ("f^(0) (Theorem H4, beta = 0)", Fraction(116731, 105000), Fraction(5561, 22500),
     Fraction(178, 5625), Fraction(403, 39375), Fraction(2, 25), None),
]


def _sp_rational(fr):
    return sp.Rational(fr.numerator, fr.denominator)


def _iv_rational(fr):
    """Interval enclosure of an exact Fraction (int/int in mp.iv)."""
    return mp.iv.mpf(fr.numerator) / mp.iv.mpf(fr.denominator)


def verify_spectral_absorption():
    mp.iv.dps = 40
    iv = mp.iv
    pi = iv.pi
    w = sp.symbols("w")
    x = w**2
    print("=" * 78)
    print("AUDIT: Spectral absorption at d = 0 (f_3, f_ns, f^(0); exact QQ + mp.iv 40 dps)")
    print("=" * 78)
    for name, f0, a1, a2, b, floor, old_floor in SPECTRAL_SYMBOLS:
        # Exact polynomial f(w) = f0 - a1 w^2 - a2 w^4 + b w^6 over QQ.
        poly = _sp_rational(f0) - _sp_rational(a1) * x - _sp_rational(a2) * x**2 + _sp_rational(b) * x**3
        coeffs = sp.Poly(poly, w).all_coeffs()
        expected = [_sp_rational(b), 0, -_sp_rational(a2), 0, -_sp_rational(a1), 0, _sp_rational(f0)]
        assert coeffs == expected, f"{name}: coefficient transcription mismatch {coeffs}"
        assert poly.subs(w, 0) == _sp_rational(f0), f"{name}: f(0) mismatch"
        assert a1 > 0 and a2 > 0 and b > 0 and f0 > 0, f"{name}: sign pattern mismatch"
        print(f"  [PASS] {name}: f(w) = {f0} - ({a1})w^2 - ({a2})w^4 + ({b})w^6 exact in QQ")

        # Positivity of the symbol.
        if name.startswith("f_3"):
            factored = (4 * x - 17) ** 2 * (4 * x + 15) / 4080
            assert sp.expand(factored - poly) == 0, "f_3: factored/expanded forms differ"
            print("  [PASS] f_3 == (4w^2-17)^2 (4w^2+15)/4080 >= 0 on R (min 0 at w^2 = 17/4), exact in QQ")
        else:
            # f as a function of x = w^2 >= 0: phi(x) = b x^3 - a2 x^2 - a1 x + f0.
            # phi'(x) = 3b x^2 - 2 a2 x - a1 has roots
            # x_pm = (a2 +- sqrt(a2^2 + 3 b a1)) / (3b), with x_- < 0 < x_+.
            disc = _iv_rational(a2) ** 2 + 3 * _iv_rational(b) * _iv_rational(a1)
            root_disc = iv.sqrt(disc)
            x_minus = (_iv_rational(a2) - root_disc) / (3 * _iv_rational(b))
            x_star = (_iv_rational(a2) + root_disc) / (3 * _iv_rational(b))
            assert x_minus.b < 0, f"{name}: negative critical point is not < 0: {x_minus}"
            assert x_star.a > 0, f"{name}: positive critical point is not > 0: {x_star}"
            phi_min = (_iv_rational(b) * x_star**3 - _iv_rational(a2) * x_star**2
                       - _iv_rational(a1) * x_star + _iv_rational(f0))
            quarter = _iv_rational(Fraction(1, 4))
            assert phi_min.a > quarter.a, f"{name}: certified min {phi_min} is not > 1/4"
            print(f"  [PASS] {name}: unique critical point x* = w^2 in {x_star},")
            print(f"         certified min on R lies in {phi_min} (in particular > 1/4)")

        # Exact threshold mu_min = 3 a1 / pi^2 and the second series threshold.
        mu_min = 3 * _iv_rational(a1) / pi**2
        mu_second = 60 * _iv_rational(a2) / pi**4
        assert mu_second.b < mu_min.a, f"{name}: second threshold {mu_second} not below mu_min {mu_min}"
        assert mu_min.b < _iv_rational(floor).a, f"{name}: mu_min {mu_min} not below floor {floor}"
        c1_floor = -_iv_rational(a1) + _iv_rational(floor) * pi**2 / 3
        c2_floor = -_iv_rational(a2) + _iv_rational(floor) * pi**4 / 60
        assert c1_floor.a > 0, f"{name}: c1(floor) = {c1_floor} not > 0"
        assert c2_floor.a > 0, f"{name}: c2(floor) = {c2_floor} not > 0"
        print(f"  [PASS] {name}: mu_min = 3*a1/pi^2 in {mu_min},")
        print(f"         second threshold 60*a2/pi^4 in {mu_second} (below mu_min),")
        print(f"         floor mu >= {floor} certifies absorption: c1 = {c1_floor} > 0, c2 = {c2_floor} > 0")

        if old_floor is not None:
            c1_old = -_iv_rational(a1) + _iv_rational(old_floor) * pi**2 / 3
            assert c1_old.b < 0, f"{name}: c1(old floor) = {c1_old} not < 0"
            # Finite witness at w = 1/10: ratio [f0-f]/[2(sinh(pi w)/(pi w)-1)] > old floor.
            z = pi * _iv_rational(Fraction(1, 10))
            sinh_z = (iv.exp(z) - iv.exp(-z)) / 2
            xx = _iv_rational(Fraction(1, 100))
            numer = _iv_rational(a1) * xx + _iv_rational(a2) * xx**2 - _iv_rational(b) * xx**3
            ratio = numer / (2 * (sinh_z / z - 1))
            assert ratio.a > _iv_rational(old_floor).a, f"{name}: witness ratio {ratio} not above old floor {old_floor}"
            print(f"         superseded floor {old_floor} FAILS absorption: c1 = {c1_old} < 0,")
            print(f"         and ratio at w = 1/10 lies in {ratio} (above {old_floor})")

        if name.startswith("f^(0)"):
            # H4 is scale-invariant: after rescaling G the Abel mean is 1.
            c1_norm = -_iv_rational(a1) + pi**2 / 3
            assert c1_norm.a > 0, f"f^(0): c1(normalized mu=1) = {c1_norm} not > 0"
            print(f"         H4 normalization mu = 1 also certified: c1(1) = {c1_norm} > 0")


def verify_cross_symbol_positivity():
    """Exact Q verification of R_K(w) = H_hat_K(w) / H_hat_{K_0}(w) >= 1 on R
    for both K_sph^(3) (Theorem 2A) and K_ns (Theorem 2B). Zero float64."""
    print("=" * 78)
    print("AUDIT: Cross-symbol positivity R_K(w) >= 1 on R (exact SymPy QQ)")
    print("=" * 78)
    s, c, l, x = sp.symbols("s c l x")

    def reduce_c2(expr):
        expr = sp.expand(expr)
        p = sp.Poly(expr, c)
        res = sp.Integer(0)
        for (deg_c,), coeff in p.terms():
            q, rem = divmod(deg_c, 2)
            res += coeff * (1 + s**2) ** q * (c if rem else 1)
        return sp.expand(res)

    def d_delta(expr):
        raw = (
            sp.diff(expr, s) * c / 2
            + sp.diff(expr, c) * s / 2
            + sp.diff(expr, l) * (-1 / (2 * s))
        )
        return reduce_c2(sp.cancel(raw))

    B0 = l
    B1 = s**2 * l - c
    B2 = 9 * (s**4 * l - s**2 * c) + 6 * s**2 * l
    B3 = 225 * (s**6 * l - s**4 * c) + 234 * s**4 * l - 84 * s**2 * c + 36 * s**2 * l
    B4 = (11025 * (s**8 * l - s**6 * c) + 15300 * s**6 * l - 7950 * s**4 * c
          + 5004 * s**4 * l - 684 * s**2 * c + 216 * s**2 * l)
    B5 = (893025 * (s**10 * l - s**8 * c) + 1543500 * s**8 * l - 948150 * s**6 * c
          + 767700 * s**6 * l - 214980 * s**4 * c + 102024 * s**4 * l
          - 5184 * s**2 * c + 1296 * s**2 * l)

    # Triangular normalization: Bj := 2s(2s B_{j-1})'' ('' = d_delta^2) reproduces
    # B1..B3 exactly from B0 and defines B4,B5; all mixed s*c*l monomials cancel
    # (the result is the pure s^{2i}l / s^{2i}c combination Bj above).  The ODE
    # plus Bj(0+) = Bj'(0+) = 0 alone would still allow adding B2..B_{j-1}; the
    # recurrence is the normalization fixing those lower coefficients and Nj:
    # N1=1, N2=9, N3=225, N4=11025=((2*4-1)!!)^2, N5=893025=((2*5-1)!!)^2.
    for Bj, Bprev in [(B1, B0), (B2, B1), (B3, B2), (B4, B3), (B5, B4)]:
        assert sp.simplify(2 * s * d_delta(d_delta(2 * s * Bprev)) - Bj) == 0
    print("  [PASS] Recurrence Bj = 2s(2s B_{j-1})'' verified for j=1..5 in QQ (mixed terms cancel)")

    assert sp.simplify(B1 - d_delta(d_delta(B1)) + sp.Rational(1, 2) * B0) == 0
    assert sp.simplify(4 * B2 - d_delta(d_delta(B2)) + 9 * B1 + 3 * B0) == 0
    assert sp.simplify(9 * B3 - d_delta(d_delta(B3)) + sp.Rational(115, 2) * B2 + 69 * B1 + 18 * B0) == 0
    assert sp.simplify(16 * B4 - d_delta(d_delta(B4)) + 210 * B3 + 618 * B2 + 504 * B1 + 108 * B0) == 0
    assert sp.simplify(25 * B5 - d_delta(d_delta(B5)) + sp.Rational(1125, 2) * B4 + 3198 * B3 + 5796 * B2 + 3564 * B1 + 648 * B0) == 0
    # Boundary coefficients at Delta=0+: coeff of l is a0 (its absence gives a
    # finite derivative tending to 0) and coeff of c is Bj(0+) (s->0, c->1).
    for Bj in [B1, B2, B3, B4, B5]:
        assert sp.Poly(Bj, s, c, l).coeff_monomial(l) == 0
    for Bj in [B2, B3, B4, B5]:
        assert sp.Poly(Bj, s, c, l).coeff_monomial(c) == 0
    print("  [PASS] Decaying profile basis B0..B5 ODEs verified with zero residual in QQ")

    RB0 = sp.Integer(1)
    RB1 = -sp.Rational(1, 2) / (1 + x)
    RB2 = (-9 * RB1 - 3) / (4 + x)
    RB3 = (-sp.Rational(115, 2) * RB2 - 69 * RB1 - 18) / (9 + x)
    RB4 = (-210 * RB3 - 618 * RB2 - 504 * RB1 - 108) / (16 + x)
    RB5 = (-sp.Rational(1125, 2) * RB4 - 3198 * RB3 - 5796 * RB2 - 3564 * RB1 - 648) / (25 + x)
    R_basis = [RB0, RB1, RB2, RB3, RB4, RB5]
    RB4_expected = (-216 * x**3 + 8748 * x**2 - 21654 * x + 2187) / (2 * (1 + x) * (4 + x) * (9 + x) * (16 + x))
    RB5_expected = (-2592 * x**4 + 472176 * x**3 - 6450948 * x**2 + 9433044 * x - 710775) / (4 * (1 + x) * (4 + x) * (9 + x) * (16 + x) * (25 + x))
    assert sp.simplify(RB4 - RB4_expected) == 0
    assert sp.simplify(RB5 - RB5_expected) == 0
    print("  [PASS] R(B4), R(B5) from (j^2+x)R(Bj) = sum a_ji R(Bi) match the explicit rational formulas")

    R_sph3 = sp.cancel(1 + sp.Rational(3, 17) * (RB1 + sp.Rational(1, 2))
                       - sp.Rational(4, 255) * (RB3 + sp.Rational(11, 2) * RB2 - sp.Rational(3, 2)))
    R_sph3_expected = sp.cancel(
        1 + 3 * x / (34 * (1 + x)) + (387 * x + 222 * x**2 + 6 * x**3) / (255 * (1 + x) * (4 + x) * (9 + x))
    )
    assert sp.simplify(R_sph3 - R_sph3_expected) == 0
    print("  [PASS] R_{K_sph^(3)}(w) - 1 == 3x/(34(1+x)) + (387x+222x^2+6x^3)/(255(1+x)(4+x)(9+x)) >= 0")

    I = {1: s * l}
    for m in range(1, 7):
        I[m + 1] = reduce_c2(sp.cancel(2 * s**2 * d_delta(I[m]) / m))

    u_sym, S_sym = sp.symbols("u_sym S_sym")
    T_sym = u_sym**2 - u_sym * S_sym + S_sym**2 / 4

    def cross_profile(poly_in_u_S, deg_S):
        poly_exp = sp.Poly(sp.expand(poly_in_u_S), S_sym)
        psi = sp.Integer(0)
        for (pow_S,), coeff_u in poly_exp.terms():
            m = deg_S - pow_S
            psi += coeff_u.subs(u_sym, c / s) * I[m]
        return reduce_c2(sp.cancel(psi / (4 * s)))

    H_K0 = cross_profile(4, 1)
    assert sp.simplify(H_K0 - B0) == 0

    H_A1 = cross_profile(16 * (1 - T_sym), 3)
    H_A2 = cross_profile(64 * (1 - T_sym**2), 5)
    H_A3a = cross_profile(256 * (1 - T_sym**3), 7)
    H_A3b = cross_profile(256 * T_sym * (1 - T_sym), 7)

    H_ns = reduce_c2(
        H_K0 + A_HALF[0] * H_A1 + A_HALF[1] * H_A2 + A_HALF[2] * H_A3a + A_HALF[3] * H_A3b
    )

    a0, a1, a2, a3, a4, a5 = sp.symbols("a0 a1 a2 a3 a4 a5")
    diff_ns = sp.expand(H_ns - (a0 * B0 + a1 * B1 + a2 * B2 + a3 * B3 + a4 * B4 + a5 * B5))
    monoms = [l, s**2 * l, s**4 * l, s**6 * l, s**8 * l, s**10 * l,
              c, s**2 * c, s**4 * c, s**6 * c, s**8 * c]
    poly_diff = sp.Poly(diff_ns, s, c, l)
    eqs = [poly_diff.coeff_monomial(mon) for mon in monoms]
    sol = sp.solve(eqs, [a0, a1, a2, a3, a4, a5], dict=True)
    assert len(sol) == 1, f"Basis decomposition failed: {sol}"
    alphas = [sol[0][v] for v in (a0, a1, a2, a3, a4, a5)]
    assert sp.expand(H_ns - sum(al * Bj for al, Bj in zip(alphas, [B0, B1, B2, B3, B4, B5]))) == 0
    print(f"  [PASS] H_{{K_ns}} decomposition in span_Q{{B0..B5}} with alphas = {alphas} (zero residual)")

    R_ns_minus_1 = sp.cancel(sum(al * RBj for al, RBj in zip(alphas, R_basis)) - 1)
    assert R_ns_minus_1.subs(x, 0) == 0, "R_{K_ns}(0) != 1"
    Q_ns = sp.Poly(sp.cancel(R_ns_minus_1 * (1 + x) * (4 + x) * (9 + x) * (16 + x) * (25 + x) / x), x)
    Q_ns_expected = (199 * x**4 + 10182 * x**3 + 165456 * x**2 + 1087393 * x + 2990940) / 1000
    assert sp.simplify(Q_ns.as_expr() - Q_ns_expected) == 0
    assert sp.limit(R_ns_minus_1, x, sp.oo) == sp.Rational(199, 1000)
    print(f"  [PASS] R_{{K_ns}}(0) = 1 and R_{{K_ns}}(oo) - 1 = 199/1000 (so R_{{K_ns}}(oo) = 1199/1000)")
    print(f"  [PASS] Q_ns(x) = {Q_ns.as_expr()}")

    q_coeffs = Q_ns.all_coeffs()
    if all(co >= 0 for co in q_coeffs):
        print(f"  [PASS] R_{{K_ns}}(w) - 1 = x*({Q_ns.as_expr()})/((1+x)(4+x)(9+x)(16+x)(25+x)) >= 0 (all coeffs >= 0)")
    else:
        n_pos_roots = sp.count_roots(Q_ns, 0, None)
        assert n_pos_roots == 0 and Q_ns.eval(0) > 0 and Q_ns.LC() > 0, (
            f"Q_ns(x) not positive on [0, oo): {Q_ns.as_expr()}, roots={n_pos_roots}"
        )
        print(f"  [PASS] R_{{K_ns}}(w) - 1 = x*({Q_ns.as_expr()})/((1+x)(4+x)(9+x)(16+x)(25+x)) > 0 on (0, oo) (Sturm: 0 roots)")


if __name__ == "__main__":
    verify_certificate("Certificate 1: beta = 1/2 (Theorems 2B & 4, 17401/16000)", 0, A_HALF, M_HALF_INT, M_HALF_DEN, N_HALF_INT, N_HALF_DEN)
    verify_certificate("Certificate 2: beta = 0   (Theorem 3, 116731/105000)", 1, A_ZERO, M_ZERO_INT, M_ZERO_DEN, N_ZERO_INT, N_ZERO_DEN)
    verify_certificate("Certificate 3: alpha = 4  (Theorem 11, 3389/3000)", 3, A_A4, M_A4_INT, M_A4_DEN, N_A4_INT, N_A4_DEN)
    verify_spectral_absorption()
    verify_cross_symbol_positivity()
    print("\nALL EXACT RATIONAL LAPLACE-SOS CERTIFICATES AND SPECTRAL ABSORPTION CHECKS VERIFIED WITH ZERO ERROR!")
