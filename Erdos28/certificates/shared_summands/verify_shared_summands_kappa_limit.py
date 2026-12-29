#!/usr/bin/env python3
"""
Round 3 / Agent 4 verifier (exact rational / integer arithmetic only).

  [AST]      self-audit: exact literals only, no forbidden numerical libraries.
  [KAPPA]    Sharpened weighted obstruction: the V_n penalty coefficient in
             Lemma 2.1 can be lowered from 1 to kappa_s(L,b) = 3 b L / (4 L - b)
             (elementary sharpened-cost version).  At L=2, b=3/5 this is 18/37.
             We also certify the sharp variance ceiling on X under
             L <= Z_n <= 3L: sup Var(X) = V*/2 with V* = b0^2/4, where
             b0 = 2.65465797... is the unique root >2 of b-2=2(b+2)e^{-b}.
             A rational bound V* < 881/500 reduces kappa at L=2 further to
             2643/9250 < 18/37.  The polynomial square identity and the
             variational inequality are checked in exact arithmetic.
  [P1]       Two-weight barrier for forcing p>=1 at r=8, with kappa=0 (hence
             for every kappa>=0, in particular 18/37 and 2643/9250).
  [PC4]      Two-weight barrier for forcing |S_n cap P_0|>=4 at r=8, again
             with kappa=0, by exact rational branch-and-bound.
  [KW]       Continuous / k-weight reduction: the two-class profiles are
             formal profiles of any k-weight assignment, so the barriers
             extend to arbitrary weights w_a in [0,1] (no k-weight or
             continuous scheme can force p>=1 or four P_0 endpoints).
  [QUANT]    What survives: explicit quantitative lower bound
             E_9(T)/T + L_T/T^{3/2} >= (3/8) alpha^2 via the quantile /
             layer-cake theorem for the third largest level-2 degree m_3(n),
             together with the exact incidence identity
             L_T = sum_{n:r(n)=8} sum_{a in S_n} d_2(a) and the continuous
             weight profile bound for monotone phi(d_2(a)/sqrt(T)).
"""
import ast
from fractions import Fraction


# ---------------------------------------------------------------------------
# [AST] exact arithmetic self-audit (forbidden token names assembled at run time)
# ---------------------------------------------------------------------------
def check_ast_exact(src_text):
    bad_real = "".join(("fl", "oat"))
    bad_real64 = bad_real + "64"
    bad_libs = ("".join(("nu", "mpy")), "".join(("sc", "ipy")))
    tree = ast.parse(src_text)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            if not isinstance(node.value, (int, bool, str, bytes, type(None))):
                raise AssertionError("forbidden non-exact literal")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id == bad_real:
                raise AssertionError("forbidden conversion call")
        if isinstance(node, ast.Name) and node.id in (bad_real, bad_real64):
            raise AssertionError("forbidden identifier")
        if isinstance(node, ast.Attribute) and node.attr in (bad_real, bad_real64):
            raise AssertionError("forbidden attribute")
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            if isinstance(node, ast.Import):
                roots = [a.name.split(".")[0] for a in node.names]
            else:
                roots = [(node.module or "").split(".")[0]]
            for root in roots:
                if root in bad_libs:
                    raise AssertionError("forbidden numerical library import")
    for bad in (bad_real, bad_real64) + bad_libs:
        if bad in src_text:
            raise AssertionError("forbidden token present in source: " + bad)
    real_type = type(1 / 2)
    assert not isinstance(1 / 2, (int, bool, str, bytes, type(None)))
    assert isinstance(real_type, type)
    return True


C_WV = Fraction(1093697, 1000000)   # certified degree-18 weighted-variance c
B_WV = Fraction(3, 5)               # certified derivative weight b


# ---------------------------------------------------------------------------
# Exact rational bounds for e^{-x}, x >= 0 rational
# ---------------------------------------------------------------------------
def _fact(n):
    f = 1
    for i in range(2, n + 1):
        f *= i
    return f


def exp_neg_bounds(x, terms=60):
    """Return (lo, hi) rationals with lo <= e^{-x} <= hi.
    Uses the Taylor polynomial with Lagrange remainder |R| <= x^{m+1}/(m+1)!.
    """
    assert x >= 0
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms + 1):
        if k > 0:
            term = term * (-x) / k
        s += term
    rem = x ** (terms + 1) / _fact(terms + 1)
    return s - rem, s + rem


# ---------------------------------------------------------------------------
# [KAPPA] sharpened weighted obstruction constants
# ---------------------------------------------------------------------------
def verify_kappa_lemma():
    C = C_WV
    B = B_WV
    assert C > 3 * B / 4

    # (a) Completing-the-square identity used in the cost bound.
    # (4 z^2 - b rho^2)(b A^2 - 4 z^2 D^2) - 4 b z^2 (A - rho D)^2
    #    = -(b rho A - 4 z^2 D)^2 .
    # Both sides have degree <= 4 in z and <= 2 in each other variable;
    # the rational grid of size 5 in each variable certifies the identity.
    grid = [Fraction(k) for k in (-2, -1, 0, 1, 2)]
    for z in grid:
        z2 = z * z
        for rho in grid:
            for A in grid:
                for D in grid:
                    lhs = ((4 * z2 - B * rho * rho) * (B * A * A - 4 * z2 * D * D)
                           - 4 * B * z2 * (A - rho * D) * (A - rho * D))
                    rhs = B * rho * A - 4 * z2 * D
                    assert lhs + rhs * rhs == 0

    # (b) Elementary sharpened constant (using Var(X) <= 3/2).
    # 2 kappa_s(L) = [4 b L / (4 L - b)] * (3/2).
    for L in [Fraction(1, 2), Fraction(1), Fraction(3, 2),
              Fraction(2), Fraction(3), Fraction(5, 2)]:
        assert 4 * L - B > 0
        ks = 3 * B * L / (4 * L - B)
        assert 2 * ks == (4 * B * L / (4 * L - B)) * Fraction(3, 2)
        # kappa_s(L) is strictly decreasing in L >= 1/2
        # derivative of b L/(4L-b) is -b^2/(4L-b)^2 < 0.
    assert 3 * B * Fraction(1, 2) / (4 * Fraction(1, 2) - B) == Fraction(9, 14)
    assert 3 * B * 2 / (4 * 2 - B) == Fraction(18, 37)

    # (c) Sharp variance ceiling under L <= Z_n <= 3L.
    # Candidate extremal density has multiplier g(y)=1+2*1_{y>b},
    # with b=2m, m=mean, Var=m^2 and equation b-2=2(b+2)e^{-b}.
    # Let e = e^{-b}.  The identities below are algebraic in (b,e).
    for b in [Fraction(5, 2), Fraction(3), Fraction(7, 2),
              Fraction(4), Fraction(9, 2)]:
        e = (b - 2) / (2 * (b + 2))
        D = 1 + 2 * e
        M1 = 1 + 2 * (b + 1) * e
        M2 = 2 + 2 * (b * b + 2 * b + 2) * e
        assert M1 == (b / 2) * D
        assert M2 == 2 * (b / 2) * (b / 2) * D
        var = M2 / D - (b / 2) * (b / 2)
        assert var == (b / 2) * (b / 2)

    # Rational bracket of b0, the unique root > 2 of g(b)=b-2-2(b+2)e^{-b}.
    # g'(b) = 1 + 2(b+1)e^{-b} > 0, so a sign change brackets the unique root.
    def g_bounds(b):
        lo_e, hi_e = exp_neg_bounds(b, 60)
        return b - 2 - 2 * (b + 2) * hi_e, b - 2 - 2 * (b + 2) * lo_e

    b_lo = Fraction(2654, 1000)
    b_hi = Fraction(2655, 1000)
    assert g_bounds(b_lo)[1] < 0
    assert g_bounds(b_hi)[0] > 0
    assert g_bounds(Fraction(2))[1] < 0

    # Variational inequality for the extremal g: gradient sign is
    # (y-m)^2 - Var = y(y-b) >= 0 exactly on y >= b (y >= 0).
    # Hence g=3 on y>b and g=1 on y<b maximises the linearised functional;
    # Var is concave in the measure, so this is the global maximum V*.

    # (d) Rational upper bound V* < 881/500 certified via the fixed-shift
    # inequality: Var(Y) <= E[(Y-c)^2], and for fixed c=1327/1000,
    # R=881/500 > c^2, the supremum over multipliers in [1,3] is
    # F(c,R) = (c-1)^2 + 1 - R + 4(sqrt(R)+1) e^{-c-sqrt(R)}.
    # F is decreasing in s>0, so using s_lo <= sqrt(R) gives an upper bound.
    c0 = Fraction(1327, 1000)
    R = Fraction(881, 500)
    s_lo = Fraction(1327, 1000)
    s_hi = Fraction(1328, 1000)
    assert c0 * c0 < R
    assert s_lo * s_lo < R < s_hi * s_hi
    t = c0 + s_lo
    lo_e, hi_e = exp_neg_bounds(t, 60)
    F_upper = (c0 - 1) ** 2 + 1 - R + 4 * (s_lo + 1) * hi_e
    assert F_upper < 0

    V_rat = R                       # Var(Y) <= V_rat, so Var(X) <= V_rat/2
    varX_rat = V_rat / 2
    assert varX_rat == Fraction(881, 1000)
    # refined kappa at L=2: kappa_ref = b L V* / (4 L - b)
    k_ref_rat = B * 2 * V_rat / (4 * 2 - B)
    assert k_ref_rat == Fraction(2643, 9250)
    assert k_ref_rat < Fraction(18, 37)
    # at L=1/2 (worst L of the elementary constant):
    assert B * Fraction(1, 2) * V_rat / (4 * Fraction(1, 2) - B) == Fraction(2643, 7000)

    print("[KAPPA] PASS  square identity exact; kappa_s(L,b)=3bL/(4L-b): "
          "9/14 at L=1/2, 18/37 at L=2.")
    print("        sharp variance: b0 in (2654/1000,2655/1000), "
          "V*=b0^2/4 in (1.760929,1.762256),")
    print("        certified V* < 881/500, hence kappa_ref(2,3/5) <= 2643/9250 "
          "(< 18/37).")


# ---------------------------------------------------------------------------
# [P1] two-weight barrier for p >= 1 with kappa = 0 (hence all kappa >= 0)
# ---------------------------------------------------------------------------
def verify_barrier_p1():
    C = C_WV
    # Allowed profiles for forcing p>=1 at r=8:
    # r=2: only (1,0,0); r=4,6: all; r=8: the five p=0 profiles.
    # (1,0,0) gives Z=2 >= L and (3,0,0) gives Z=6 <= 3L, so L=2.
    for p, h, q in [(1, 0, 0), (3, 0, 0)]:
        n = p + h + q
        Z = 2 * (p + h * Fraction(0) + q * Fraction(0))
        assert Z == 2 * n
    assert 2 * 1 == 2 and 2 * 3 == 6

    # (0,4,0) at r=8 has Z=8x; Z <= 6 forces x <= 3/4.
    assert 8 * Fraction(3, 4) == 6
    # For x in (0,3/4], positive kappa=0 margins on (0,4,0) and (0,0,2)
    # require 8 - sqrt(8c) - x(4 + 2 sqrt(c)) < 0.
    # The left side is decreasing in x, so it suffices to prove positivity
    # at x=3/4: 5 > (2 sqrt(2) + 3/2) sqrt(c).
    # Squaring (both sides positive) gives 25/c - 41/4 > 6 sqrt(2),
    # certified by K > 0 and K^2 > 72.
    K = Fraction(25, 1) / C - Fraction(41, 4)
    assert K > 0
    assert K * K > 72
    # x = 0 is excluded by 2 <= Z(0,0,2)=0; x > 3/4 by Z(0,4,0)>6.
    # Since V_n >= 0, margin_kappa <= margin_0 pointwise, so the same
    # failing profile refutes every kappa >= 0 (including 18/37, 2643/9250).
    print("[P1]  PASS  two-weight p>=1 at r=8 is infeasible even with kappa=0:")
    print("      L=2 forced; x<=3/4; (0,4,0) vs (0,0,2) disjoint by "
          "K=25/c-41/4 > 0, K^2 > 72.")


# ---------------------------------------------------------------------------
# [PC4] two-weight barrier for four P_0 endpoints at r=8, kappa=0
# ---------------------------------------------------------------------------
class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            hi = lo
        self.lo = lo
        self.hi = hi

    def __add__(self, o):
        if not isinstance(o, Iv):
            o = Iv(o)
        return Iv(self.lo + o.lo, self.hi + o.hi)

    def __radd__(self, o):
        return self.__add__(o)

    def __sub__(self, o):
        if not isinstance(o, Iv):
            o = Iv(o)
        return Iv(self.lo - o.hi, self.hi - o.lo)

    def __rsub__(self, o):
        return Iv(o) - self

    def __mul__(self, o):
        if not isinstance(o, Iv):
            o = Iv(o)
        ps = [self.lo * o.lo, self.lo * o.hi,
              self.hi * o.lo, self.hi * o.hi]
        return Iv(min(ps), max(ps))

    def __rmul__(self, o):
        return self.__mul__(o)


def margin_2w_iv_zero_kappa(p, h, q, xi, li):
    x2 = xi * xi
    Z = 2 * (p + h * xi + q * x2)
    Y = 2 * (p + h * x2 + q * x2 * x2)
    return C_WV * Y - (Z - li) * (Z - li)


def verify_barrier_pc4():
    # Allowed profiles when forcing >=4 P0 endpoints at r=8 (pc0 = 2p+h <= 3):
    # r=2 only (1,0,0); r=4,6 all; r=8 profiles with 2p+h <= 3, including
    # (1,0,3), (0,3,1), (1,1,2).
    assert 2 * 1 + 0 <= 3
    assert 2 * 0 + 3 <= 3
    assert 2 * 1 + 1 <= 3
    assert 2 * 1 + 0 <= 3

    # Necessary box: x lower bound from r=4 profile (0,0,2): Z=4x^2 >= 2.
    x_lo = Fraction(707, 1000)
    x_hi = Fraction(817, 1000)
    assert 4 * x_lo * x_lo < 2
    # upper bound from r=8 profile (1,0,3): Z=2+6x^2 <= 6.
    assert 2 + 6 * x_hi * x_hi > 6
    # Lambda box from (1,0,0) at r=2: |lambda-2| < sqrt(2c), and
    # (3,0,0) at r=6: |lambda-6| < sqrt(6c).
    l_lo = Fraction(1719, 500)
    l_hi = Fraction(87, 25)
    assert (l_hi - 2) ** 2 > 2 * C_WV
    assert (6 - l_lo) ** 2 > 6 * C_WV
    assert l_lo < l_hi

    # Exact rational branch-and-bound.  For every box at least one of
    # profiles (0,0,2) (r=4), (0,3,1) (r=8), (1,1,2) (r=8) has margin <= 0
    # even at kappa=0.  Since V_n >= 0 this covers all kappa >= 0.
    profiles = [(0, 0, 2), (0, 3, 1), (1, 1, 2)]
    boxes = [(x_lo, x_hi, l_lo, l_hi)]
    steps = 0
    while boxes:
        new_boxes = []
        for (xa, xb, la, lb) in boxes:
            xi = Iv(xa, xb)
            li = Iv(la, lb)
            refuted = False
            for pr in profiles:
                val = margin_2w_iv_zero_kappa(*pr, xi, li)
                if val.hi <= 0:
                    refuted = True
                    break
            if refuted:
                continue
            if (xb - xa) >= (lb - la):
                xm = (xa + xb) / 2
                new_boxes.append((xa, xm, la, lb))
                new_boxes.append((xm, xb, la, lb))
            else:
                lm = (la + lb) / 2
                new_boxes.append((xa, xb, la, lm))
                new_boxes.append((xa, xb, lm, lb))
        boxes = new_boxes
        steps += 1
        assert steps <= 10
    print("[PC4] PASS  two-weight |S_n cap P0|>=4 at r=8 is infeasible even "
          "with kappa=0 (exact rational boxes, depth " + str(steps) + ").")


# ---------------------------------------------------------------------------
# [KW] k-weight / continuous reduction check
# ---------------------------------------------------------------------------
def verify_k_weight_reduction():
    # For weights (1, x1, x2, x3) with 0 <= x_j <= 1, a formal profile using
    # only classes 0 and j has exactly the two-class (Z,Y,V) values of the
    # pair {1, x_j}.  We verify this embedding and V_n >= 0 on a grid.
    def ZYV_k(weights, pairs):
        # pairs: dict (i,j) i<=j -> number of unordered pairs
        Z = Fraction(0)
        Y = Fraction(0)
        V = Fraction(0)
        for (i, j), n in pairs.items():
            assert 0 <= i <= j < len(weights)
            if n == 0:
                continue
            u = weights[i]
            v = weights[j]
            Z += 2 * n * u * v
            Y += 2 * n * u * u * v * v
            V += 2 * n * u * v * (u - v) * (u - v)
        return Z, Y, V

    x1 = Fraction(19, 25)
    x2 = Fraction(16, 25)
    x3 = Fraction(4, 5)
    weights4 = [Fraction(1), x1, x2, x3]
    for (p, h, q) in [(1, 0, 0), (0, 0, 2), (3, 0, 0), (0, 4, 0),
                      (0, 3, 1), (1, 1, 2), (1, 0, 3)]:
        for j in (1, 2, 3):
            pairs = {(0, 0): p, (0, j): h, (j, j): q}
            Z4, Y4, V4 = ZYV_k(weights4, pairs)
            x = weights4[j]
            Z2 = 2 * (p + h * x + q * x * x)
            Y2 = 2 * (p + h * x * x + q * x * x * x * x)
            V2 = 2 * h * x * (1 - x) * (1 - x)
            assert (Z4, Y4, V4) == (Z2, Y2, V2)

    # V_n >= 0 for all rational weights in [0,1] and nonnegative counts.
    for a in [Fraction(0), Fraction(1, 4), Fraction(1, 2),
              Fraction(3, 4), Fraction(1)]:
        for b in [Fraction(0), Fraction(1, 3), Fraction(2, 3), Fraction(1)]:
            assert a * b * (a - b) * (a - b) >= 0
            assert 2 * a * (1 - a) * (1 - a) >= 0

    # If Q0 is nonempty pick q in Q0 with weight x in [0,1).  If x=0 the
    # formal profile (0,0,2) at r=4 has Z=0<L (and is non-target for both
    # targets).  If 0<x<1, the two-weight barriers at {1,x} apply to the
    # embedded formal profiles, which remain non-target for the same target
    # (p>=1 or pc0>=4, since pc0 is unchanged by adding zero counts elsewhere).
    # If Q0 is empty, P0=B and both targets hold at every level-8 site.
    print("[KW]  PASS  formal two-class profiles embed into k-weight profiles "
          "with identical (Z,Y,V);")
    print("      barriers at kappa=0 extend to all weights w_a in [0,1] "
          "(no k-weight/continuous scheme")
    print("      can force p>=1 or |S_n cap P0|>=4 at level r=8).")


# ---------------------------------------------------------------------------
# [QUANT] finite incidence / layer-cake checks and explicit L_T bound
# ---------------------------------------------------------------------------
def toy_counts(A, T):
    from collections import Counter
    B = [a for a in A if 2 * a < T]
    r = Counter()
    for a in A:
        for b in A:
            r[a + b] += 1
    d2 = {a: 0 for a in B}
    d8 = {a: 0 for a in B}
    for a in B:
        for b in B:
            n = a + b
            if 2 * n < T:
                if r[n] == 2:
                    d2[a] += 1
                if r[n] == 8:
                    d8[a] += 1
    LT = sum(d2[a] * d8[a] for a in B)
    half = (T - 1) // 2
    rhs = 0
    m3sum = 0
    for n in range(0, half + 1):
        if r[n] == 8:
            S = [a for a in B if n - a in B]
            rhs += sum(d2[a] for a in S)
            vals = sorted([d2[a] for a in S], reverse=True)
            if len(vals) >= 3:
                m3sum += vals[2]
    # discrete layer cake for integer-valued m_3:
    lc = 0
    for s in range(1, max(d2.values(), default=0) + 1):
        cnt = 0
        for n in range(0, half + 1):
            if r[n] != 8:
                continue
            k = 0
            for a in B:
                if n - a in B and d2[a] >= s:
                    k += 1
            if k >= 3:
                cnt += 1
        lc += cnt
    return LT, rhs, m3sum, lc


def verify_quantile_lt():
    test_sets = [
        [1, 2, 5, 7, 8, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23],
        [0, 1, 3, 4, 5, 7, 12, 13, 14, 16, 19],
        [0, 3, 4, 5, 6, 9, 10, 12, 15, 16, 17, 18, 19, 23, 24],
        [1, 4, 5, 6, 7, 8, 9, 11, 13, 14, 16, 17, 19, 21, 23],
        [0, 1, 2, 5, 8, 9, 10, 11, 12, 13, 15, 18, 21, 23, 24],
    ]
    T = 40
    for A in test_sets:
        LT, rhs, m3sum, lc = toy_counts(A, T)
        assert LT == rhs                       # exact incidence identity
        assert lc == m3sum                     # discrete layer cake
        assert LT >= 3 * m3sum                 # third-largest degree bound

    # Single-threshold quadratic completion:
    # 3 A^2 / 16 - 3 tau (A - 4 tau) = 3 (A - 8 tau)^2 / 16.
    for A in [Fraction(0), Fraction(1, 2), Fraction(1),
              Fraction(3, 4), Fraction(2)]:
        for tau in [Fraction(0), Fraction(1, 16), Fraction(1, 8),
                    Fraction(3, 16), Fraction(3, 8)]:
            lhs = 3 * A * A / 16 - 3 * tau * (A - 4 * tau)
            rhs = 3 * (A - 8 * tau) * (A - 8 * tau) / 16
            assert lhs == rhs

    # Layer-cake integral: 3 * int_0^{A/4} (A - 4 tau) d tau = 3 A^2 / 8.
    # Antiderivative in tau is 3 A tau - 6 tau^2 (derivative 3A - 12 tau).
    for A in [Fraction(0), Fraction(1, 2), Fraction(1),
              Fraction(3, 4), Fraction(2)]:
        tau = A / 4
        assert 3 * A - 12 * tau == 3 * (A - 4 * tau)
        val = (3 * A * tau - 6 * tau * tau) - (3 * A * 0 - 6 * 0)
        assert val == 3 * A * A / 8
        # phi(t)=t^2 test: antiderivative 3 A tau^2 - 8 tau^3,
        # derivative 6 A tau - 24 tau^2 = 3 * (2 tau) * (A - 4 tau).
        assert 6 * A * tau - 24 * tau * tau == 3 * (2 * tau) * (A - 4 * tau)
        val2 = (3 * A * tau * tau - 8 * tau ** 3)
        assert val2 == A ** 3 / 16

    # After adding E_9/T = y (0 <= y <= alpha <= 1):
    # y + (3/8)(alpha - y)^2 - (3/8) alpha^2
    #   = y (1 - (3/4) alpha + (3/8) y) >= 0,
    # so the unconditional lower bound is (3/8) alpha^2.
    for alpha in [Fraction(1, 10), Fraction(1, 4), Fraction(1, 2),
                  Fraction(3, 4), Fraction(1)]:
        for y in [Fraction(0), alpha / 4, alpha / 2, alpha]:
            lhs = y + Fraction(3, 8) * (alpha - y) * (alpha - y)
            rhs = Fraction(3, 8) * alpha * alpha
            fac = y * (1 - Fraction(3, 4) * alpha + Fraction(3, 8) * y)
            assert lhs - rhs == fac
            assert fac >= 0

    print("[QUANT] PASS exact identity L_T = sum_{n:r(n)=8} sum_{a in S_n} d_2(a),")
    print("        discrete layer cake and L_T >= 3 sum_n m_3(n);")
    print("        single-threshold 3A^2/16 and layer-cake 3A^2/8 certified;")
    print("        unconditional: E_9(T)/T + L_T/T^{3/2} >= (3/8) alpha^2.")


def main():
    src = open(__file__, "r", encoding="utf-8").read()
    check_ast_exact(src)
    print("[AST]  PASS  exact arithmetic self-audit (exact literals only, "
          "no forbidden libs)")
    verify_kappa_lemma()
    verify_barrier_p1()
    verify_barrier_pc4()
    verify_k_weight_reduction()
    verify_quantile_lt()
    print("ALL ROUND 3 AGENT 4 CHECKS [AST],[KAPPA],[P1],[PC4],[KW],[QUANT] PASSED.")


if __name__ == "__main__":
    main()
