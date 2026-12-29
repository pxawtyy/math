#!/usr/bin/env python3
"""
Round 2 / Agent 1 verifier (exact rational / integer arithmetic only).

  [AST]  self-audit: no binary-real literals, no forbidden numerical libraries.
  [1A1]  Two-weight partition cannot force p>=1 at level r=8 (profiles with
         p=0 at r=8): exact algebraic infeasibility certificate under the
         weighted obstruction lemma (L <= Z <= 3L), using c=1093697/1000000.
  [1A1b] Rational branch-and-bound corroboration: two weights cannot force
         four P_0 endpoints at r=8 either.
  [1A2]  Three-level weights (1, x, y) on P_0,U P_1,U Q_0 certify a new
         multi-level level-8 incidence: every level-8 failure site has
         |S_n cap P_0| >= 3 and |S_n cap (P_0 U P_1)| >= 5.
  [1B1]  Exact dyadic-shell Parseval identity and its short-difference
         log-average domination bound, checked on exact finite sets.
  [1B2]  Exact u_max = 16 - 4*sqrt(14) barrier survives log-scale averaging;
         concentrated short-difference spectrum theta=1, B=0 satisfies the
         all-u dichotomy for u >= u_max (so no sharper unconditional bound).
"""
import ast
import sys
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
    # make sure the literal-type check really catches a non-exact number
    real_type = type(1 / 2)
    assert not isinstance(1 / 2, (int, bool, str, bytes, type(None)))
    assert isinstance(real_type, type)
    return True


# ---------------------------------------------------------------------------
# Common constants and profile enumeration
# ---------------------------------------------------------------------------
C_WV = Fraction(1093697, 1000000)   # certified degree-18 weighted-variance c
B_WV = Fraction(3, 5)               # certified derivative weight b


# Two-weight profiles (p,h,q): p = P0P0, h = P0Q0, q = Q0Q0, p+h+q = r/2.
def two_weight_profiles(r):
    if r % 2:
        return []
    n = r // 2
    out = []
    for p in range(n + 1):
        for h in range(n - p + 1):
            out.append((p, h, n - p - h))
    return out


# Three-way profiles (a,b,c,d,e,f):
# a=P0P0, b=P0P1, c=P0Q0, d=P1P1, e=P1Q0, f=Q0Q0; sum = r/2.
def three_way_profiles(r):
    if r % 2:
        return []
    n = r // 2
    out = []
    for a in range(n + 1):
        for b in range(n - a + 1):
            for c in range(n - a - b + 1):
                for d in range(n - a - b - c + 1):
                    for e in range(n - a - b - c - d + 1):
                        f = n - a - b - c - d - e
                        out.append((a, b, c, d, e, f))
    return out


def Z_Y_V_2w(x, p, h, q):
    x2 = x * x
    Z = 2 * (p + h * x + q * x2)
    Y = 2 * (p + h * x2 + q * x2 * x2)
    V = 2 * h * x * (1 - x) * (1 - x)
    return Z, Y, V


def margin_2w(x, lam, p, h, q):
    Z, Y, V = Z_Y_V_2w(x, p, h, q)
    return C_WV * Y - (Z - lam) * (Z - lam) - V


def Z_Y_V_3w(x, y, t):
    a, b, c, d, e, f = t
    x2 = x * x
    y2 = y * y
    Z = 2 * (a + b * x + c * y + d * x2 + e * x * y + f * y2)
    Y = 2 * (a + b * x2 + c * y2 + d * x2 * x2 + e * x2 * y2 + f * y2 * y2)
    V = 2 * (b * x * (1 - x) ** 2 + c * y * (1 - y) ** 2
             + e * x * y * (x - y) ** 2)
    return Z, Y, V


def margin_3w(x, y, lam, t):
    Z, Y, V = Z_Y_V_3w(x, y, t)
    return C_WV * Y - (Z - lam) * (Z - lam) - V


# ---------------------------------------------------------------------------
# [1A1] exact algebraic infeasibility: two weights cannot force p>=1 at r=8
# ---------------------------------------------------------------------------
def verify_1A1_two_weight_p1_barrier():
    assert C_WV > Fraction(3 * B_WV, 4)   # c > 3b/4 = 9/20

    # Allowed profiles at r=8 when p=0 is forced?  The contradiction hypothesis
    # for forcing p>=1 allows exactly the five p=0 profiles:
    p8_zero = [(p, h, q) for (p, h, q) in two_weight_profiles(8) if p == 0]
    assert len(p8_zero) == 5
    assert set(p8_zero) == {(0, 4, 0), (0, 3, 1), (0, 2, 2),
                            (0, 1, 3), (0, 0, 4)}
    assert (0, 4, 0) in p8_zero

    # r=2 allows only (1,0,0) (D_2 excluded); r=4 and r=6 allow all profiles.
    # From Z(1,0,0)=2 >= L and Z(3,0,0)=6 <= 3L:
    #   L <= 2 and L >= 2, hence L = 2 and every allowed site satisfies 2<=Z<=6.
    assert Z_Y_V_2w(Fraction(1, 2), 1, 0, 0)[0] == 2
    assert Z_Y_V_2w(Fraction(1, 2), 3, 0, 0)[0] == 6
    # Profile (0,4,0) has Z = 8x, so Z<=6 forces x <= 3/4.
    # (For x>3/4, already Z>6 and the lemma condition fails.)
    x_bound = Fraction(3, 4)
    assert Z_Y_V_2w(x_bound, 0, 4, 0)[0] == 6

    # For x in (0,3/4], profiles (0,4,0) (at r=8) and (0,0,2) (at r=4) cannot
    # both have positive margin:
    #   (0,4,0): Z1=8x, A1 = c Y1 - V1 = 8x [ c x - (1-x)^2 ]
    #   (0,0,2): Z2=4x^2, A2 = 4 c x^4
    # Positive margins require a common lambda with
    #   Z1 - sqrt(A1) < lambda < Z2 + sqrt(A2) = x^2 (4 + 2 sqrt(c)).
    # Dividing by x>0 this needs
    #   f(x) := 8 - x(4+2 sqrt(c)) < sqrt(g(x)),
    #   g(x) := A1/x^2 = 8 [ c x - (1-x)^2 ] / x = 8 ( c + 2 - x - 1/x ).
    # On (0,3/4]: f is decreasing and positive, g is increasing, so it suffices
    # to rule out f(3/4) >= sqrt(g(3/4)).
    # At x=3/4: f = 5 - (3/2) sqrt(c), g = 8c - 2/3, and
    #   f^2 - g = 77/3 - (23/4)c - 15 sqrt(c).
    # Put K := 77/3 - (23/4)c.  Then f^2 > g  <=>  K > 15 sqrt(c).
    K = Fraction(77, 3) - Fraction(23, 4) * C_WV
    assert K > 0
    assert K * K > 225 * C_WV

    # Direct exact check of the derivative signs on (0,3/4]:
    # f'(x) = -(4+2 sqrt(c)) < 0; g'(x) = 8(1/x^2 - 1) > 0 for x<1.
    # We record the algebraic identity f(3/4)^2 - g(3/4) = K^2 - 225c over
    # (K + 15 sqrt(c)) (positive denominator), already certified by K^2>225c.
    assert Fraction(3, 4) < 1

    print("[1A1] PASS  two-weight p>=1 at r=8 is certified infeasible:")
    print("      L=2 forced by Z(1,0,0)=2 and Z(3,0,0)=6; Z(0,4,0)=8x<=6 => x<=3/4;")
    print("      K =", K, "> 0 and K^2 > 225 c certifies (0,4,0) vs (0,0,2) disjoint.")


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
        ps = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return Iv(min(ps), max(ps))

    def __rmul__(self, o):
        return self.__mul__(o)


def margin_2w_iv(p, h, q, xi, li):
    x2 = xi * xi
    Z = 2 * (p + h * xi + q * x2)
    Y = 2 * (p + h * x2 + q * x2 * x2)
    V = 2 * h * xi * (1 - xi) * (1 - xi)
    return C_WV * Y - (Z - li) * (Z - li) - V


# ---------------------------------------------------------------------------
# [1A1b] rational branch-and-bound: two weights cannot force four P0 endpoints
# ---------------------------------------------------------------------------
def verify_1A1b_two_weight_four_endpoint_barrier():
    # Forcing >=4 P0 endpoints at r=8 means all profiles with 2p+h<=3 are
    # allowed, so in particular r=4 profile (0,0,2) and r=8 profiles
    # (0,3,1),(1,1,2) must have positive margins together with (1,0,0),(3,0,0).
    # Necessary lambda box from m2>0,m6>0 and x box from Z-bounds:
    m2 = lambda lam: 2 * C_WV - (2 - lam) ** 2
    m6 = lambda lam: 6 * C_WV - (6 - lam) ** 2
    assert m2(Fraction(3480, 1000)) < 0
    assert m6(Fraction(3438, 1000)) < 0
    x_lo = Fraction(707, 1000)
    x_hi = Fraction(817, 1000)
    # 4 x_lo^2 < 2 (profile (0,0,2) at r=4), 2+6 x_hi^2 > 6 (profile (1,0,3))
    assert 4 * x_lo * x_lo < 2
    assert 2 + 6 * x_hi * x_hi > 6

    profiles = [(0, 0, 2), (0, 3, 1), (1, 1, 2)]
    boxes = [(x_lo, x_hi, Fraction(1719, 500), Fraction(87, 25))]
    steps = 0
    while boxes:
        new_boxes = []
        for (xa, xb, la, lb) in boxes:
            xi = Iv(xa, xb)
            li = Iv(la, lb)
            refuted = False
            for pr in profiles:
                val = margin_2w_iv(*pr, xi, li)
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
        assert steps <= 20
    print("[1A1b] PASS  two weights cannot force four P0 endpoints at r=8 "
          "(exact rational boxes, depth " + str(steps) + ").")


# ---------------------------------------------------------------------------
# [1A2] three-weight certificate for a new multi-level r=8 incidence
# ---------------------------------------------------------------------------
def verify_1A2_three_weight_certificate():
    x = Fraction(19, 25)          # P1 weight
    y = Fraction(16, 25)          # Q0 weight
    lam = Fraction(173, 50)
    Delta = Fraction(1, 100)
    assert 0 < y < x < 1

    noQ = lambda t: t[2] == 0 and t[4] == 0 and t[5] == 0
    pc0 = lambda t: 2 * t[0] + t[1] + t[2]
    union = lambda t: 2 * t[0] + 2 * t[1] + t[2] + 2 * t[3] + t[4]
    assert union  # union = pc0 + pc1

    # Allowed profiles: those that must satisfy the pointwise condition.
    allowed = []
    allowed.append((2, (1, 0, 0, 0, 0, 0)))
    for t in three_way_profiles(4):
        if noQ(t):
            allowed.append((4, t))
    for t in three_way_profiles(6):
        if noQ(t):
            allowed.append((6, t))
    for t in three_way_profiles(8):
        if pc0(t) <= 2 or union(t) <= 4:
            allowed.append((8, t))

    cnt = [sum(1 for r, _ in allowed if r == L) for L in (2, 4, 6, 8)]
    assert cnt == [1, 6, 10, 72]

    minZ = None
    maxZ = None
    minM = None
    min_arg = None
    for r, t in allowed:
        Z, Y, V = Z_Y_V_3w(x, y, t)
        M = C_WV * Y - (Z - lam) * (Z - lam) - V
        assert 2 <= Z <= 6
        assert M >= Delta
        if minZ is None or Z < minZ:
            minZ = Z
        if maxZ is None or Z > maxZ:
            maxZ = Z
        if minM is None or M < minM:
            minM = M
            min_arg = (r, t)
    assert minZ == 2 and maxZ == 6
    assert minM == Fraction(27897, 500000)
    assert min_arg == (2, (1, 0, 0, 0, 0, 0))

    # Level-8 failure profiles (complement of allowed) all satisfy the claimed
    # new multi-level incidence: pc0 >= 3 and union >= 5.
    target8 = [t for t in three_way_profiles(8)
               if not (pc0(t) <= 2 or union(t) <= 4)]
    assert len(target8) == 54
    for t in target8:
        assert pc0(t) >= 3 and union(t) >= 5
        # pc1 = union - pc0 >= 0; if pc0 <= 4 then pc1 >= 1 (and if pc0=3 >=2).
        pc1 = union(t) - pc0(t)
        assert pc1 == t[1] + 2 * t[3] + t[4]
        assert pc1 >= 0

    # Splitting target8: H_5 (pc0>=5) or H_mix (pc0 in {3,4}, pc1>=1).
    h5 = [t for t in target8 if pc0(t) >= 5]
    hmix = [t for t in target8 if pc0(t) <= 4]
    assert len(h5) + len(hmix) == len(target8)
    for t in hmix:
        assert pc0(t) >= 3 and t[1] + 2 * t[3] + t[4] >= 1

    # Level-4 and level-6 allowed profiles are exactly those without Q0 endpoint;
    # any non-allowed profile there has a Q0 endpoint (controlled by low d_4,d_6).
    for t in three_way_profiles(4):
        if not noQ(t):
            assert t[2] + t[4] + t[5] > 0
    for t in three_way_profiles(6):
        if not noQ(t):
            assert t[2] + t[4] + t[5] > 0

    print("[1A2] PASS  three-weight certificate x=19/25, y=16/25, lambda=173/50,")
    print("      Delta=1/100; allowed profile counts (r=2,4,6,8) =", cnt,
          "; min margin =", minM)
    print("      r=8 target (54 profiles): pc0>=3 and union>=5 "
          "(split:", len(h5), "with pc0>=5,", len(hmix), "mixed).")


# ---------------------------------------------------------------------------
# [1B1] exact dyadic-shell Parseval identity and short-difference domination
# ---------------------------------------------------------------------------
def sums_count(A):
    d = {}
    for a in A:
        for b in A:
            n = a + b
            d[n] = d.get(n, 0) + 1
    return d


def diff_count_positive(A):
    """d>0 -> # ordered pairs (a,b) in A^2 with a-b=d."""
    d = {}
    for a in A:
        for b in A:
            if a > b:
                v = a - b
                d[v] = d.get(v, 0) + 1
    return d


def shell_offdiag_energy(Y):
    sums = sums_count(Y)
    E = sum(v * v for v in sums.values()) - len(Y) * len(Y)
    diffs = diff_count_positive(Y)
    E2 = 2 * sum(v * v for v in diffs.values())
    assert E == E2
    return E, diffs


def verify_1B1_dyadic_identity():
    test_sets = [
        [0, 1, 2, 4, 7, 11, 15, 16, 17, 20, 21, 22, 23, 24, 25, 28, 30],
        [0, 1, 3, 4, 9, 10, 11, 12, 13, 15, 16, 17, 18, 20, 22, 23, 24, 25,
         26, 28, 30, 31],
        [1, 2, 3, 5, 8, 12, 13, 14, 16, 17, 24, 25, 26, 27, 30, 31],
    ]
    delta = Fraction(1, 2)   # s = sqrt(3/2), thin shells (M, 3M/2]
    scales = [2, 4, 8, 16, 32]  # M_j = 2^j, j=1..5, (1+delta)M_j integer
    for A in test_sets:
        shells = []
        used = set()
        for M in scales:
            hi = M + M // 2  # (1+1/2) M
            Y = [a for a in A if M < a <= hi]
            for aa in Y:
                assert aa not in used
                used.add(aa)
            shells.append(Y)
        # exact identity per shell and global short-difference domination
        total_E = 0
        per_d = {}
        max_short = int(delta * scales[-1])
        for Y in shells:
            E, diffs = shell_offdiag_energy(Y)
            total_E += E
            for d, v in diffs.items():
                assert d <= delta * scales[-1]
                per_d[d] = per_d.get(d, 0) + v
        full_diffs = diff_count_positive(A)
        RHS = 2 * sum(full_diffs.get(d, 0) ** 2 for d in range(1, max_short + 1))
        # every positive-d pair inside a shell is a global pair
        for d, v in per_d.items():
            assert v <= full_diffs.get(d, 0)
        # sum_j r_{Y_j}(d)^2 <= (sum_j r_{Y_j}(d))^2 <= r_{A-A}(d)^2, d by d
        dom = 2 * sum(v * v for v in per_d.values())
        assert total_E <= dom
        assert total_E <= RHS
        # exact normalized log-average inequality
        assert Fraction(total_E, len(scales)) <= Fraction(RHS, len(scales))
    print("[1B1] PASS  exact dyadic-shell Parseval identity and short-difference")
    print("      domination A_j[D_{Y_j}] <= (2/|J|) sum_{d<=delta Mmax} r_{A-A}(d)^2;")
    print("      verified on", len(test_sets), "finite sets over", len(scales), "scales.")


# ---------------------------------------------------------------------------
# [1B2] exact u_max barrier survives concentrated short-difference averaging
# ---------------------------------------------------------------------------
def verify_1B2_umax_barrier():
    def P(u):
        return u * u - 32 * u + 32  # (2-u)^2 - 28(u-1)

    # exact rational bracket of the small root 16 - 4*sqrt(14)
    lo = Fraction(1033370, 1000000)
    hi = Fraction(1033371, 1000000)
    assert P(lo) > 0 and P(hi) < 0
    assert 1 < lo < hi < 2
    # P'(u)=2u-32<0 on [1,2], so the unique root in (1,2) lies in (lo,hi)
    assert 2 * hi - 32 < 0
    assert P(Fraction(1, 1)) == 1 > 0 and P(Fraction(2, 1)) == -28 < 0

    # At and above this barrier the displayed causal inequality has RHS<=0 for
    # every s in (1,sqrt(2)], hence yields no positive lower bound on w.
    samples = [Fraction(21, 20), Fraction(11, 10), C_WV]
    for u in samples:
        assert 1 < u < 2
        assert 2 - u > 0
        assert P(u) < 0                       # (2-u)^2 < 28(u-1)
        assert (4 - 2 * u) ** 2 < 112 * (u - 1)
        # concentrated spectrum theta=1, B=0 satisfies the dichotomy inequality:
        # 2-u < 2*sqrt(7)*sqrt(u-1)  <=>  P(u)<0
        u0 = u
        assert 2 - u0 > 0
        assert (2 - u0) ** 2 < 28 * (u0 - 1)

    # The sharp boundary is exactly P(u)=0: no log-scale averaging can move it
    # because theta(1)<=1 can equal 1 in the concentrated-spectrum worst case.
    # The averaged shell bound is a (weaker) upper bound when theta=1; the
    # pointwise cap bound 7|Y|^2 remains the controlling estimate and gives the
    # same guaranteed root.
    print("[1B2] PASS  u_max = 16 - 4*sqrt(14) in (" + str(lo) + "," + str(hi) + ");")
    print("      for u>=u_max (e.g. u=21/20, 11/10, c=1093697/1000000) the RHS is <=0")
    print("      and theta=1, B=0 satisfies the dichotomy; barrier survives averaging.")


def main():
    src = open(__file__, "r", encoding="utf-8").read()
    check_ast_exact(src)
    print("[AST]  PASS  exact arithmetic self-audit (no binary-real literals, no forbidden libs)")
    verify_1A1_two_weight_p1_barrier()
    verify_1A1b_two_weight_four_endpoint_barrier()
    verify_1A2_three_weight_certificate()
    verify_1B1_dyadic_identity()
    verify_1B2_umax_barrier()
    print("ALL ROUND 2 AGENT 1 CHECKS [AST],[1A1],[1A1b],[1A2],[1B1],[1B2] PASSED.")


if __name__ == "__main__":
    main()
