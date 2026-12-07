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
"""

import math
import time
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


if __name__ == "__main__":
    verify_certificate("Certificate 1: beta = 1/2 (Theorems 2B & 4, 17401/16000)", 0, A_HALF, M_HALF_INT, M_HALF_DEN, N_HALF_INT, N_HALF_DEN)
    verify_certificate("Certificate 2: beta = 0   (Theorem 3, 116731/105000)", 1, A_ZERO, M_ZERO_INT, M_ZERO_DEN, N_ZERO_INT, N_ZERO_DEN)
    print("\nALL EXACT RATIONAL LAPLACE-SOS CERTIFICATES VERIFIED WITH ZERO ERROR!")
