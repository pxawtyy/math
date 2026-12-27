#!/usr/bin/env python3
"""
Standalone Zero-float64 Verifier for Paper #7 (Even h=2m Closure & Multi-Radius Ceiling).
Target path: Erdos28/certificates/paper7/verify_paper7_even_multiradius.py

Checks:
  [AST] Static AST audit: zero float literals/casts, zero numpy/scipy/math.sqrt.
  [M1]  Exact Laguerre-Jacobi commutator identity [J_m, [J_m, D_m]] = -2 J_m + 2 m^2 e_{m-1} e_{m-1}^T
        (m = 2..12 over ZZ) + 50-dps mpmath.iv negativity p_{m-3, m-1}(rho^2) < 0 (m = 3..12)
        and 3-radius h=4 permanent negativity K_{1,0,1} < 0.
  [M2]  Exact bivariate Laguerre-disjoint-collision formula M_{p,q}^{(a,b;r)} vs brute force (a+b <= 5)
        + Even-Gillis 2-line proof a_{m,r} <= (1/2) binom(2m,m) binom(2m,r) (m = 1..9).
  [M3]  50-dps mpmath.iv verification of Zero-Regularity Radius-Pair Lemma (R = 3/2, h = 5..10).
  [M4]  Exact Fraction SOS certificates (zero float64) for h = 5, 6, 7, 8 (unconditional, zero regularity):
          h=5 >= 902939/1000000, h=6 >= 952176/1000000,
          h=7 >= 972053/1000000, h=8 >= 986701/1000000.
  [M5]  50-dps mpmath.iv verification of Gumbel-Gamma shot-noise L=inf ceiling for h=3 (< 0.87119364 < 1).
"""

import ast
import math
import time
from fractions import Fraction
import sympy as sp
import mpmath as mp

# ---------------------------------------------------------------------------
# [AST] Zero-float64 static audit
# ---------------------------------------------------------------------------
FORBIDDEN_IMPORTS = {"numpy", "scipy", "random"}
FORBIDDEN_CALLS = {"float", "sqrt"}


def check_ast(source_text):
    tree = ast.parse(source_text)
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                assert root not in FORBIDDEN_IMPORTS, f"Forbidden import: {alias.name}"
        elif isinstance(node, ast.ImportFrom):
            if node.module:
                root = node.module.split(".")[0]
                assert root not in FORBIDDEN_IMPORTS, f"Forbidden from-import: {node.module}"
        elif isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Forbidden float literal {node.value!r} at line {node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in FORBIDDEN_CALLS:
                raise AssertionError(f"Forbidden call {node.func.id}() at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr in FORBIDDEN_CALLS:
                if not (isinstance(node.func.value, ast.Attribute) and node.func.value.attr == "iv"):
                    raise AssertionError(f"Forbidden attribute call .{node.func.attr}() at line {node.lineno}")


# ---------------------------------------------------------------------------
# [M1] Commutator identity + negative coupling kernel p_{m-3, m-1}(rho^2) < 0
# ---------------------------------------------------------------------------
def check_m1_commutator_and_kernel():
    mp.mp.dps = 55
    mp.iv.dps = 50
    for m in range(2, 13):
        J = sp.zeros(m, m)
        D = sp.zeros(m, m)
        for a in range(m):
            J[a, a] = 2 * a + 1
            D[a, a] = a
            if a + 1 < m:
                J[a, a + 1] = -(a + 1)
                J[a + 1, a] = -(a + 1)
        C1 = J * D - D * J
        C2 = J * C1 - C1 * J
        rhs = -2 * J
        rhs[m - 1, m - 1] += 2 * m * m
        assert C2 == rhs, f"Commutator identity failed at m={m}"

    def eval_Lm_iv(k, x_iv):
        acc = mp.iv.mpf(0)
        p = mp.iv.mpf(1)
        for j in range(k + 1):
            c = mp.iv.mpf((-1) ** j * math.comb(k, j)) / mp.iv.mpf(math.factorial(j))
            acc += c * p
            p *= x_iv
        return acc

    for m in range(3, 13):
        coeffs_desc = [mp.mpf((-1) ** k * math.comb(m, k)) / mp.factorial(k) for k in range(m, -1, -1)]
        roots_approx = sorted(mp.polyroots(coeffs_desc, maxsteps=200, extraprec=30), key=lambda r: mp.re(r))
        eps = mp.mpf(10) ** (-35)
        lams_iv = []
        for r in roots_approx:
            r_re = mp.re(r)
            lo = r_re - eps
            hi = r_re + eps
            v_lo = eval_Lm_iv(m, mp.iv.mpf(lo))
            v_hi = eval_Lm_iv(m, mp.iv.mpf(hi))
            assert bool(v_lo * v_hi < 0), f"Root enclosure failed at m={m}"
            lams_iv.append(mp.iv.mpf([lo, hi]))

        li = lams_iv[m - 3]
        lj = lams_iv[m - 1]
        r2 = mp.iv.mpf(9) / 10
        K_val = mp.iv.mpf(0)
        D_val = mp.iv.mpf(0)
        for a in range(m):
            La_i = eval_Lm_iv(a, li)
            La_j = eval_Lm_iv(a, lj)
            K_val += (r2 ** a) * La_i * La_j
            D_val += a * La_i * La_j
        D_formula = (2 * m * m) * eval_Lm_iv(m - 1, li) * eval_Lm_iv(m - 1, lj) / ((li - lj) ** 2)
        assert bool(D_val > 0), f"D_val not > 0 at m={m}"
        assert bool(mp.iv.mpf(0) in (D_val - D_formula)), f"D_formula mismatch at m={m}"
        assert bool(K_val < 0), f"K_val not < 0 at m={m}, rho^2=9/10"

    # h=4 (m=2) 3-radius permanent negativity under rho_{12}=rho_{23}=rho_{13}^{1/3} at rho_{13}=99/100
    s2 = mp.iv.sqrt(mp.iv.mpf(2))
    r13 = mp.iv.mpf(99) / 100
    r12 = r13 ** (mp.iv.mpf(1) / 3)
    K101 = 1 - 2 * (r12 ** 2) + (3 + 2 * s2) * (r13 ** 2) - 2 * (s2 + 1) * (r12 ** 2) * r13
    assert bool(K101 < 0), "K101 not < 0 for h=4"


# ---------------------------------------------------------------------------
# [M2] Exact bivariate collision formula + Even-Gillis 2-line bound
# ---------------------------------------------------------------------------
def M_formula_frac(a, b, r, p, q, rho_frac):
    if a + b < r or p + q != a - b + r:
        return Fraction(0)
    t1 = a - p
    t2 = a - q
    k = a + b - r
    if t1 < 0 or t2 < 0 or t1 + t2 != k:
        return Fraction(0)
    return Fraction(math.factorial(a) * math.factorial(b), math.factorial(t1) * math.factorial(t2)) * (rho_frac ** k)


def check_m2_collisions_and_even_gillis():
    rho_test = Fraction(7, 10)

    def brute_mom(i, j, r, p, q):
        a1 = i - p
        b1 = j - (r - p)
        a2 = i - q
        b2 = j - (r - q)
        if a1 < 0 or b1 < 0 or a2 < 0 or b2 < 0:
            return Fraction(0)
        k = i + j - r
        tot = Fraction(0)
        for s in range(max(0, a1 + a2 - k), min(a1, a2) + 1):
            den = math.factorial(s) * math.factorial(a1 - s) * math.factorial(a2 - s) * math.factorial(k - a1 - a2 + s)
            tot += (rho_test ** (a1 + a2 - 2 * s)) / Fraction(den)
        return Fraction((math.factorial(i) ** 2) * (math.factorial(j) ** 2)) * tot

    for r in range(2, 5):
        for a in range(6):
            for b in range(6 - a):
                for p in range(r + 1):
                    for q in range(r + 1):
                        val = Fraction(0)
                        for i in range(a + 1):
                            for j in range(b + 1):
                                ca = Fraction((-1) ** (a - i) * math.comb(a, i), math.factorial(i))
                                cb = Fraction((-1) ** (b - j) * math.comb(b, j), math.factorial(j))
                                val += ca * cb * brute_mom(i, j, r, p, q)
                        assert val == M_formula_frac(a, b, r, p, q, rho_test)

    z = sp.Symbol("z")
    for m in range(1, 10):
        Lm = sum(sp.Rational((-1) ** k * math.comb(m, k), math.factorial(k)) * z ** k for k in range(m + 1))
        rem = sp.expand(Lm ** 2)
        for r in range(2 * m, -1, -1):
            lc = sp.Poly(rem, z).coeff_monomial(z ** r)
            a_mr = int(lc * math.factorial(r))
            Lr = sum(sp.Rational((-1) ** k * math.comb(r, k), math.factorial(k)) * z ** k for k in range(r + 1))
            rem = sp.expand(rem - a_mr * ((-1) ** r) * Lr)
            eg = sum(math.comb(m, j) * math.comb(m, r - j) * math.comb(r, j)
                     for j in range(max(0, r - m), min(m, r) + 1))
            assert a_mr == eg, f"Even-Gillis mismatch at m={m}, r={r}"
            if r <= 2 * m - 1:
                assert 2 * a_mr <= math.comb(2 * m, m) * math.comb(2 * m, r)
        assert rem == 0


# ---------------------------------------------------------------------------
# [M3] 50-dps mpmath.iv Zero-Regularity Radius-Pair Feasibility Lemma
# ---------------------------------------------------------------------------
def check_m3_zero_reg_radii():
    mp.iv.dps = 50
    R = mp.iv.mpf(3) / 2
    cases = [
        (5, Fraction(7, 8)),
        (6, Fraction(12, 13)),
        (7, Fraction(14, 15)),
        (8, Fraction(14, 15)),
        (9, Fraction(15, 16)),
        (10, Fraction(16, 17)),
    ]
    for h, rhof in cases:
        Lam = R ** h
        rho_min_sq = R ** (-(Lam - 2) / (Lam - 1))
        rho_sq = (mp.iv.mpf(rhof.numerator) / rhof.denominator) ** 2
        assert bool(rho_sq > rho_min_sq), f"Zero-reg radius check failed at h={h}"


# ---------------------------------------------------------------------------
# [M4] Exact Fraction SOS Certificates for h = 5, 6, 7, 8 (Zero Regularity)
# ---------------------------------------------------------------------------
CERTIFICATES = {
    5: {
        "rho": Fraction(7, 8),
        "sqrtR": Fraction(3, 2),
        "extra_deg": 1,
        "den_v": 10 ** 8,
        "eps_1d": Fraction(1, 10 ** 6),
        "target_lb": Fraction(902939, 1000000),
        "bscales": [[1, 1, 5, 27, 1, 2, 7, 5, 7, 27], [1, 1, 5, 2, 3, 11], [1, 2, 11, 1, 3, 5], [1, 2, 11, 2, 6, 11]],
        "squares": [
            (0, 9237741065, 7889987739, [104233, -1889511, -12208, 17917157, 13562974, 6260656, -15270161, -73698015, 7849107, 61041465]),
            (0, 1939541271, 7977582683, [-27144, 14052540, -62918167, 46849961, 5338923, -2110714, 13103792, -30239916, -14932111, 48029385]),
            (1, 5866435527, 7322387708, [-29217046, -2066939, -6422924, 63140179, 8851340, -70963439]),
            (0, 2293314277, 667657675, [62393, 9612585, -54847203, 64578227, 7282907, 3759217, -12459461, -39041727, 7130224, 30520878]),
            (2, 14638010278, 6863550439, [33230313, -66736009, 66434796, -61792, -3800598, 3744453]),
            (0, 2691426743, 9049106620, [152301, -18429868, 74997330, -37906901, 4954472, 7204462, -31522157, -23886873, 28348187, -12429169]),
            (3, 5716171541, 5909829039, [-39532437, 45275026, -55025072, 34316177, 15007748, -44235364]),
            (0, 1402957465, 3904366581, [68935, -15472214, 68899360, -47412731, 8009384, 4313109, -14433041, -41602171, 11225911, 24853358]),
            (0, 75702187295, 9918120836, [-36385, 15898208, -74229344, 60858692, 650046, -1684880, 8277900, -5253534, -9490736, 18547533]),
            (0, 9470745339, 7444390772, [-130438, 7118578, -18417399, -16256272, -14587177, -7966163, 29765028, 74849694, -21624165, -45973452]),
            (0, 3041789252, 9839770219, [63689, -1566774, 175029, 14610578, -9820133, 1345622, -18595974, 54576909, 21443210, -76821451]),
            (3, 6376311523, 7614905431, [-35428964, 64406137, -65320284, 6851161, 8313242, -14623616]),
            (0, 449022433, 4093564737, [-206087, 15751939, -52036850, -6307375, -6769948, -10459876, 54016889, 31048124, -47840306, 26047474]),
        ],
    },
    6: {
        "rho": Fraction(12, 13),
        "sqrtR": Fraction(3, 2),
        "extra_deg": 0,
        "den_v": 10 ** 8,
        "eps_1d": Fraction(1, 10 ** 6),
        "target_lb": Fraction(952176, 1000000),
        "bscales": [[1, 1, 5, 27, 1, 2, 7, 5, 7, 27], [1, 1, 5, 2, 3, 11], [1, 2, 11, 1, 3, 5], [1, 2, 11, 2, 6, 11]],
        "squares": [
            (0, 5287981882, 7916311271, [8389874, -30670172, 83422719, -38450078, 5070489, -6465909, -9541794, -3726511, 13419042, -14095063]),
            (0, 2139363505, 5444430509, [-5443628, -14352772, 29923536, 1605964, 30930286, 3716641, -16079752, -80387178, 13860400, 31354492]),
            (0, 4263728125, 2155092236, [-11610818, 10865938, -37631078, 30518556, 24516713, 8300374, -6550685, -70966643, 1603687, 40594665]),
            (0, 4818584684, 8397781497, [10555494, -28282965, 79124431, -40129237, -3887386, -7598794, -6012984, 19741009, 10544660, -24651929]),
            (0, 1710279614, 3100946545, [11505873, -9112553, 32797757, -29602464, -25921529, -7787582, 8174935, 73685499, -3529524, -39889417]),
            (0, 1283691117, 2718254228, [9410061, -30340680, 82706486, -39423506, 1681446, -6473079, -8358531, 4648598, 12216099, -17631865]),
        ],
    },
    7: {
        "rho": Fraction(14, 15),
        "sqrtR": Fraction(3, 2),
        "extra_deg": 0,
        "den_v": 10 ** 8,
        "eps_1d": Fraction(1, 10 ** 6),
        "target_lb": Fraction(972053, 1000000),
        "bscales": [[1, 1, 5, 27, 1, 2, 7, 5, 7, 27], [1, 1, 5, 27, 2, 3, 12, 11, 15, 71], [1, 2, 11, 71, 1, 3, 15, 5, 12, 27], [1, 2, 11, 2, 6, 11]],
        "squares": [
            (2, 5431060085, 9710115766, [-14076600, 47725271, -79478771, 17256738, -3185733, -3820154, 20244989, 7905426, -17108197, 10940274]),
            (2, 3686227088, 3696716743, [-13944591, 34699699, -78518539, 44775407, 4331154, 8629757, -1386860, -15051862, -3617857, 9832540]),
            (1, 24416445799, 9107620658, [-14438426, 3354998, -11443059, 11453545, 37776633, 6355909, -7471215, -80250101, 3935585, 39233792]),
            (2, 3149523931, 8727609965, [-10299467, 14607232, -61067601, 61704998, 9850409, 19013957, -21815173, -32734138, 9941930, 6241990]),
            (1, 482386494, 2735984285, [-382167, 12636251, -46954518, -1960871, -19275553, 30536402, 25193256, -19102738, -41893510, 59773804]),
            (2, 1384559375, 1962085061, [-14217855, 43912826, -81158610, 30448839, -659767, 863321, 11155642, -177464, -11437076, 9959788]),
            (1, 136075065, 3609247568, [-6686405, 10599499, -39114406, 3100796, 2898652, 25082416, 15879436, -49963247, -30031777, 63367745]),
            (2, 322562551, 1119139217, [-12603010, 28034065, -73708877, 53169820, 5963669, 12594616, -9645705, -20982641, 1787405, 8033157]),
            (1, 344176309, 7027581840, [7562692, 11377199, -42173915, -8776424, -41060817, 27765233, 30923257, 25340492, -46501673, 41713398]),
        ],
    },
    8: {
        "rho": Fraction(14, 15),
        "sqrtR": Fraction(3, 2),
        "extra_deg": 0,
        "den_v": 10 ** 8,
        "eps_1d": Fraction(1, 10 ** 6),
        "target_lb": Fraction(986701, 1000000),
        "bscales": [[1, 1, 5, 27, 201, 1, 2, 7, 38, 5, 7, 24, 27, 38, 201], [1, 1, 5, 27, 2, 3, 12, 11, 15, 71], [1, 2, 11, 71, 1, 3, 15, 5, 12, 27], [1, 2, 11, 71, 2, 6, 27, 11, 27, 71]],
        "squares": [
            (0, 3063447555, 6153924818, [-3910783, 8802484, -42316377, 65698944, -28721596, 7244696, 6833884, -12142676, -854534, -34700084, 4182054, 5249289, 36195699, -6002547, -11515335]),
            (0, 3008607680, 3836513727, [2364446, 5265955, -9286047, -30584369, 31679333, -15084705, -6405968, 33662750, -13711069, 61782064, -26411784, -1894812, -40349458, 14325855, 448057]),
            (0, 9979597039, 5302461708, [-3711201, 4722303, -28490141, 49912456, -25811406, 10605945, 8321491, -13172914, 696721, -49421422, 3802715, 6329228, 53838462, -9293028, -12532970]),
            (0, 6468574950, 2554126633, [-3439814, 13116795, -56992171, 50058698, -9116247, 1072198, 7370361, 14442395, -11071153, -14341108, -22874642, 4200538, 45045088, 6014467, -27939411]),
            (0, 18923371789, 7791929371, [-4121985, 7979554, -38699978, 52522853, -18680850, 8915121, 7026379, -5395785, -3955078, -41921181, -2633013, 5444762, 53324174, -3423739, -22164473]),
            (0, 183250152, 1081180211, [3255819, 1012148, 4690552, -42510060, 33210991, -14331736, -5246341, 29599122, -9237047, 58162078, -23285528, -4611758, -41084159, 14729068, 3283305]),
            (0, 6793700891, 5726156545, [-3595623, 6569518, -35443226, 56176843, -27150862, 8292472, 8357479, -10676219, 1012786, -40923437, 356556, 3299536, 49160619, -2809568, -20752391]),
            (0, 3445084406, 3114725439, [-4005764, 11722823, -50580219, 56046306, -18408043, 4636976, 5899453, 4524685, -6829362, -25452201, -12438106, 4732971, 47309917, 1232543, -24900577]),
            (0, 1170189931, 5459481885, [2002865, 6245639, -17704299, -31756227, 34715129, -14367634, -1910104, 42515242, -16792160, 52878240, -40145360, -1486518, -13696003, 18373850, -13971169]),
            (0, 218428225, 5233929454, [-2321644, -5734380, 13278089, 32330406, -27429254, 15268019, 4300633, -39669617, 11027774, -59509011, 35276564, 5587893, 26813555, -20193531, 9857663]),
            (0, 26280809, 2795786604, [2971323, -14105897, 60163790, -49118145, 8638699, 1794554, -7399246, -18424896, 11626406, 4230415, 27209378, -3377717, -38906486, -8584513, 28206568]),
            (3, 33350882, 6756534473, [-1764418, -3023112, -8792319, 50159052, 7134341, 11707905, -55109333, -18157867, 50506567, -35900952]),
        ],
    },
}


def check_m4_exact_sos():
    for h, cfg in CERTIFICATES.items():
        rho_f = cfg["rho"]
        sqrtR_f = cfg["sqrtR"]
        ed = cfg["extra_deg"]
        den_v = cfg["den_v"]
        eps_1d = cfg["eps_1d"]
        deg = h + ed
        fach_i = math.factorial(h)
        blocks = [((px, py), [(a, b) for a in range(deg // 2 + 1) for b in range(deg // 2 + 1) if 2 * a + 2 * b + px + py <= deg])
                  for (px, py) in [(0, 0), (1, 0), (0, 1), (1, 1)]]

        S_Q = {}

        def add_sq(S, lam_f, px, py, poly_d):
            items = list(poly_d.items())
            for (a1, b1), c1 in items:
                for (a2, b2), c2 in items:
                    mi = a1 + a2 + px
                    mj = b1 + b2 + py
                    S[(mi, mj)] = S.get((mi, mj), Fraction(0)) + lam_f * c1 * c2

        for (b_idx, ln, ld, v_ints) in cfg["squares"]:
            assert ln > 0 and ld > 0
            (px, py), basis = blocks[b_idx]
            ds = cfg["bscales"][b_idx]
            lam_f = Fraction(ln, ld) / (den_v * den_v)
            poly_d = {basis[r]: Fraction(v_ints[r], ds[r]) for r in range(len(basis)) if v_ints[r] != 0}
            add_sq(S_Q, lam_f, px, py, poly_d)

        if ed == 1:
            rem = dict(S_Q)
            P_Q = {}
            for i in range(deg, 0, -1):
                for j in range(deg - i, -1, -1):
                    c = rem.get((i, j), Fraction(0))
                    if c != 0:
                        P_Q[(i - 1, j)] = P_Q.get((i - 1, j), Fraction(0)) + c
                        rem[(i, j)] = Fraction(0)
                        rem[(i - 1, j)] = rem.get((i - 1, j), Fraction(0)) - c
                        rem[(i - 1, j + 1)] = rem.get((i - 1, j + 1), Fraction(0)) - c
            R_z2 = [rem.get((0, j), Fraction(0)) for j in range(deg + 1)]
            for i in range(deg + 1):
                for j in range(deg + 1 - i):
                    rhs = P_Q.get((i, j), Fraction(0)) + P_Q.get((i - 1, j), Fraction(0)) + P_Q.get((i, j - 1), Fraction(0))
                    if i == 0:
                        rhs += R_z2[j]
                    assert rhs == S_Q.get((i, j), Fraction(0))
            P_Q[(0, 0)] = P_Q.get((0, 0), Fraction(0)) + max(Fraction(0), R_z2[0]) + sum(max(Fraction(0), R_z2[j]) for j in range(1, h + 1))
            P_Q[(0, h)] = P_Q.get((0, h), Fraction(0)) + sum(max(Fraction(0), R_z2[j]) for j in range(1, deg + 1))
        else:
            P_Q = S_Q

        m = h // 2
        if h % 2 == 0:
            p1d = {(0, k): Fraction((-1) ** k * math.comb(m, k), math.factorial(k)) for k in range(m + 1)}
            add_sq(P_Q, eps_1d * Fraction(math.factorial(m) ** 2, fach_i), 0, 0, p1d)
        else:
            p1d = {(0, k): Fraction((-1) ** k * math.comb(m + 1, m - k), math.factorial(k)) for k in range(m + 1)}
            add_sq(P_Q, eps_1d * Fraction(math.factorial(m) ** 2, fach_i), 0, 1, p1d)

        for i in range(1, h):
            cur = P_Q.get((i, h - i), Fraction(0))
            if cur < 0:
                px = i % 2
                py = (h - i) % 2
                add_sq(P_Q, -cur, px, py, {((i - px) // 2, (h - i - py) // 2): Fraction(1)})

        W_top = [P_Q.get((i, h - i), Fraction(0)) * fach_i for i in range(h + 1)]
        assert all(w >= 0 for w in W_top)
        W_tot = sum(W_top)
        assert W_tot > 0

        remL = {(i, j): -P_Q.get((i, j), Fraction(0)) for i in range(h) for j in range(h - i)}
        Lcs = [[Fraction((-1) ** (k - i) * math.comb(k, i), math.factorial(i)) for i in range(k + 1)] for k in range(h)]
        c_frac = {}
        for tot in range(h - 1, -1, -1):
            for a in range(tot + 1):
                b = tot - a
                ca = remL.get((a, b), Fraction(0)) * math.factorial(a) * math.factorial(b)
                c_frac[(a, b)] = ca
                if ca != 0:
                    for i in range(a + 1):
                        for j in range(b + 1):
                            remL[(i, j)] = remL.get((i, j), Fraction(0)) - ca * Lcs[a][i] * Lcs[b][j]
        assert all(v == 0 for v in remL.values())

        for r in range(2, h):
            u00 = sum(c_frac[(a, b)] * M_formula_frac(a, b, r, 0, 0, rho_f) for a in range(h) for b in range(h - a))
            pen = Fraction(0)
            for p in range(r + 1):
                for q in range(p, r + 1):
                    if (p, q) == (0, 0):
                        continue
                    upq = sum(c_frac[(a, b)] * (M_formula_frac(a, b, r, p, p, rho_f) if p == q else
                                                (M_formula_frac(a, b, r, p, q, rho_f) + M_formula_frac(a, b, r, q, p, rho_f)))
                              for a in range(h) for b in range(h - a))
                    if upq < 0:
                        pen += Fraction(math.comb(r, p) * math.comb(r, q)) * (sqrtR_f ** (p + q)) * (-upq)
            assert u00 - pen >= 0, f"Collision check failed at h={h}, r={r}"

        exact_lb = sum(c_frac[(a, a)] * (rho_f ** (2 * a)) for a in range((h + 1) // 2)) / W_tot
        assert exact_lb >= cfg["target_lb"], f"Bound too small at h={h}"
        c_h = Fraction(1) - Fraction(math.factorial(h // 2) * math.factorial(h - h // 2), fach_i)
        assert exact_lb > c_h
        mp.iv.dps = 20
        iv_b = mp.iv.mpf(exact_lb.numerator) / exact_lb.denominator
        print(f"  [M4] h={h} PASS: c_{h}^{{cert}} >= {mp.nstr(mp.mpf(iv_b.a), 10)} > {cfg['target_lb']} (base {c_h})")


# ---------------------------------------------------------------------------
# [M5] 50-dps mpmath.iv Gumbel-Gamma shot-noise L=inf ceiling for h=3
# ---------------------------------------------------------------------------
def check_m5_shot_noise_ceiling():
    mp.iv.dps = 50
    a = mp.iv.mpf(1) / 3
    g13 = mp.iv.gamma(a)
    g23 = mp.iv.gamma(2 * a)
    two_13 = mp.iv.mpf(2) ** a
    ceil_h3 = mp.iv.mpf(2) / 3 + two_13 * g13 / (9 * (g23 ** 2))
    assert bool(ceil_h3 > mp.iv.mpf("0.87119363851509833281"))
    assert bool(ceil_h3 < mp.iv.mpf("0.87119363851509833282"))
    assert bool(ceil_h3 < 1)
    print(f"  [M5] h=3 L=inf shot-noise ceiling PASS: {mp.nstr(mp.mpf(ceil_h3.a), 20)} < 1")


def main():
    t0 = time.time()
    with open(__file__, "r", encoding="utf-8") as fh:
        check_ast(fh.read())
    print("[AST] PASS (zero float64 / numpy / scipy)")
    check_m1_commutator_and_kernel()
    print("[M1]  PASS (commutator m=2..12 + negative kernel m=3..12 + h=4 K_{1,0,1}<0)")
    check_m2_collisions_and_even_gillis()
    print("[M2]  PASS (bivariate collision formula + Even-Gillis 2-line bound)")
    check_m3_zero_reg_radii()
    print("[M3]  PASS (50-dps zero-regularity radius-pair feasibility h=5..10)")
    check_m4_exact_sos()
    check_m5_shot_noise_ceiling()
    print(f"ALL CHECKS [AST],[M1]-[M5] PASSED in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
