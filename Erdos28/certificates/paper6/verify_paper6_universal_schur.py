"""
Zero-binary64 verifier for the Schur-test sharpening of the universal
non-spherical PSD ceiling (paper6, Theorem "Schur-Test Sharpening of the
Universal Non-Spherical PSD Ceiling").

The theorem proves, for every continuous symmetric positive semidefinite
kernel K with K + J K = 2 K_0 and finite trace,
    f_K(0) <= 2 - 200/(27*pi^2) < 5/4,
improving the Hilbert--Schmidt ceiling 2 - 3/(pi*sqrt(2)) < 1.3248.

Certificate.  Let Q be the degree-12 polynomial in Bernstein form
    Q(t) = sum_{k=0}^{12} b_k * C(12,k) t^k (1-t)^(12-k),
with b = 10^(-6) * (1000000, 999544, 945519, 878536, 723402, 956902,
                    307948, 1362418, 106127, 1358340, 399807, 933388,
                    20067).
All b_k are positive, so Q(t) > 0 on [0,1], and exact de Casteljau
splitting at t = 1/2 shows 0 < Q(t) <= 1 on [0,1], with Q(0) = 1.
Put C = 27/200 and, for 0 <= t0 < 1,
    I(t0) = (1/pi) int_0^inf W_0(cosh alpha, cosh beta)
                              Q(tanh(beta/2)) d beta
          = (2(1-t0^2)/pi) int_0^1 |t0^2-t^2| Q(t)/(1-t0^2 t^2)^2 dt.
We certify 0 <= I(t0) <= C Q(t0) for all t0 in [0,1).  Schur's test then
gives ||T_{W_0}|| <= C, so C^{-1} T_{W_0} <= I, and the dual principle
yields f_K(0) <= 2 - 1/(C pi^2) = 2 - 200/(27 pi^2).

All checks use only exact int / Fraction / SymPy QQ and mpmath.iv at
60 decimal digits.  No binary64 literal, import, or reference occurs in
this file; the [AST] audit below enforces this invariant on the source.
"""

import ast
from fractions import Fraction
from math import comb

import mpmath as mp
import sympy as sp

mp.mp.dps = 70
mp.iv.dps = 60

ONE = mp.iv.mpf(1)
ZERO = mp.iv.mpf(0)
TWO = mp.iv.mpf(2)


# ---------------------------------------------------------------------------
# [AST] zero-binary64 self-audit
# ---------------------------------------------------------------------------

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def ast_audit():
    path = __file__
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    problems = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            problems.append(f"line {getattr(node, 'lineno', '?')}: binary64 literal")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                root = alias.name.split(".")[0]
                if root in FORBIDDEN:
                    problems.append(f"line {node.lineno}: forbidden import {alias.name}")
        elif isinstance(node, ast.ImportFrom):
            root = (node.module or "").split(".")[0]
            if root in FORBIDDEN:
                problems.append(f"line {node.lineno}: forbidden import from {node.module}")
        elif isinstance(node, ast.Name) and node.id in FORBIDDEN:
            problems.append(f"line {node.lineno}: forbidden name {node.id}")
        elif isinstance(node, ast.Attribute) and node.attr in FORBIDDEN:
            problems.append(f"line {node.lineno}: forbidden attribute {node.attr}")
    assert not problems, "AST audit failed:\n" + "\n".join(problems)
    print("  [PASS] [AST] zero binary64 literals/imports/references in source")


# ---------------------------------------------------------------------------
# Exact rational data
# ---------------------------------------------------------------------------

DEG = 12
C_RAT = Fraction(27, 200)
T_STOP = Fraction(9999, 10000)

# Bernstein control points b_k of Q (degree 12)
B_BERN = [
    Fraction(1),
    Fraction(999544, 1000000),
    Fraction(945519, 1000000),
    Fraction(878536, 1000000),
    Fraction(723402, 1000000),
    Fraction(956902, 1000000),
    Fraction(307948, 1000000),
    Fraction(1362418, 1000000),
    Fraction(106127, 1000000),
    Fraction(1358340, 1000000),
    Fraction(399807, 1000000),
    Fraction(933388, 1000000),
    Fraction(20067, 1000000),
]


def build_power_coeffs():
    q = [Fraction(0)] * (DEG + 1)
    for k, bk in enumerate(B_BERN):
        ck = comb(DEG, k)
        for j in range(DEG - k + 1):
            q[k + j] += bk * ck * ((-1) ** j) * comb(DEG - k, j)
    return q


Q_COEF = build_power_coeffs()
QP_COEF = [Q_COEF[j] * j for j in range(1, DEG + 1)]


def iv_frac(x):
    return mp.iv.mpf(x.numerator) / mp.iv.mpf(x.denominator)


def frac_to_mpf(x):
    return mp.mpf(x.numerator) / mp.mpf(x.denominator)


def lo(x):
    return mp.mpf(x._mpi_[0])


def hi(x):
    return mp.mpf(x._mpi_[1])


Q_IV = [iv_frac(v) for v in Q_COEF]
QP_IV = [iv_frac(v) for v in QP_COEF]
QP_CTRL = [
    iv_frac(Fraction(DEG) * (B_BERN[k + 1] - B_BERN[k]))
    for k in range(DEG)
]
J0_RAT = sum((Q_COEF[j] / Fraction(j + 3) for j in range(DEG + 1)), Fraction(0))


# ---------------------------------------------------------------------------
# Exact symbolic checks in SymPy QQ
# ---------------------------------------------------------------------------

def split_bernstein_fraction(ctrl, u):
    n = len(ctrl) - 1
    temp = list(ctrl)
    left = [temp[0]]
    right = [None] * (n + 1)
    right[n] = temp[-1]
    for r in range(1, n + 1):
        temp = [
            (Fraction(1) - u) * temp[i] + u * temp[i + 1]
            for i in range(len(temp) - 1)
        ]
        left.append(temp[0])
        right[n - r] = temp[-1]
    return left, right


def verify_exact_symbolics():
    t = sp.symbols("t")
    Q_bern = sp.Integer(0)
    for k, bk in enumerate(B_BERN):
        r = sp.Rational(bk.numerator, bk.denominator)
        Q_bern += (
            r
            * sp.binomial(DEG, k)
            * t ** k
            * (1 - t) ** (DEG - k)
        )
    Q_bern = sp.expand(Q_bern)
    Q_pow = sp.expand(
        sum(
            sp.Rational(q.numerator, q.denominator) * t ** j
            for j, q in enumerate(Q_COEF)
        )
    )
    assert sp.expand(Q_bern - Q_pow) == 0, "power-coefficient conversion failed"

    Qp_bern = sp.expand(
        sum(
            sp.Rational(c.numerator, c.denominator)
            * sp.binomial(DEG - 1, k)
            * t ** k
            * (1 - t) ** (DEG - 1 - k)
            for k, c in enumerate(
                [Fraction(DEG) * (B_BERN[k + 1] - B_BERN[k]) for k in range(DEG)]
            )
        )
    )
    assert sp.expand(sp.diff(Q_bern, t) - Qp_bern) == 0, "derivative control identity failed"

    # Positivity: all Bernstein coefficients are strictly positive.
    assert all(b > 0 for b in B_BERN)
    q_min = min(B_BERN)
    assert q_min == B_BERN[-1] > 0

    # Upper bound Q <= 1: exact de Casteljau split at 1/2, then convex hull.
    left, right = split_bernstein_fraction(B_BERN, Fraction(1, 2))
    assert all(v <= 1 for v in left + right), "Q <= 1 control bound failed"
    assert all(v >= 0 for v in left + right)
    assert Q_COEF[0] == 1

    # Exact zero-order moment J0 = int_0^1 t^2 Q(t) dt.
    assert J0_RAT > 0
    J0_sym = sp.integrate(t ** 2 * Q_pow, (t, 0, 1))
    assert sp.simplify(J0_sym - sp.Rational(J0_RAT.numerator, J0_RAT.denominator)) == 0

    print("  [PASS] Q has the stated power coefficients and derivative Bernstein controls in QQ")
    print("  [PASS] all b_k>0, so 0<Q(t) on [0,1]; exact split at 1/2 gives Q(t)<=1 and Q(0)=1")
    print("  [PASS] J0=int_0^1 t^2 Q(t) dt matches its exact rational value")
    return q_min


# ---------------------------------------------------------------------------
# mpmath interval evaluation of Q and I(t)
# ---------------------------------------------------------------------------

def poly_low_horner(a, x):
    s = ZERO
    for c in reversed(a):
        s = s * x + c
    return s


def Q_interval(t_frac):
    return poly_low_horner(Q_IV, iv_frac(t_frac))


def Qp_point(t_frac):
    return poly_low_horner(QP_IV, iv_frac(t_frac))


def F_coeffs(x, c):
    """Partial-fraction coefficients for (c-t^2)Q(t)/(1-c t^2)^2 in t."""
    num = [ZERO] * (DEG + 3)
    for j, cj in enumerate(Q_IV):
        num[j] = num[j] + c * cj
        num[j + 2] = num[j + 2] - cj
    Den = [ONE, ZERO, -TWO * c, ZERO, c * c]
    P = [ZERO] * (len(num) - len(Den) + 1)
    rem = list(num)
    for k in range(len(P) - 1, -1, -1):
        coef = rem[k + 4] / Den[4]
        P[k] = coef
        for j in range(5):
            rem[k + j] = rem[k + j] - coef * Den[j]
    invx = ONE / x
    u = [rem[j] * (invx ** j) for j in range(4)]

    def rval(s):
        return ((u[3] * s + u[2]) * s + u[1]) * s + u[0]

    def rder(s):
        return (u[3] * 3 * s + u[2] * 2) * s + u[1]

    s1 = ONE
    sm1 = -ONE
    B = rval(s1) / 4
    E = rval(sm1) / 4
    A = -(rder(s1) / 4 - TWO * rval(s1) / 8)
    C = rder(sm1) / 4 + TWO * rval(sm1) / 8
    return P, A, B, C, E


def F_eval(t, x, P, A, B, C, E):
    Pint = ZERO
    tpow = t
    for k, pk in enumerate(P):
        Pint = Pint + pk * tpow / (k + 1)
        tpow = tpow * t
    s = x * t
    return (
        Pint
        + (C * mp.iv.log(ONE + s) - A * mp.iv.log(ONE - s)) / x
        + B / (x * (ONE - s))
        - E / (x * (ONE + s))
    )


def I_point(t_frac):
    if t_frac == 0:
        return TWO / mp.iv.pi * iv_frac(J0_RAT)
    x = iv_frac(t_frac)
    c = x * x
    P, A, B, C, E = F_coeffs(x, c)
    Fx = F_eval(x, x, P, A, B, C, E)
    F0 = F_eval(ZERO, x, P, A, B, C, E)
    F1 = F_eval(ONE, x, P, A, B, C, E)
    Dv = TWO * Fx - F0 - F1
    return TWO * (ONE - c) / mp.iv.pi * Dv


def H_at(t_frac):
    Qt = Q_interval(t_frac)
    It = I_point(t_frac)
    Ht = iv_frac(C_RAT) * Qt - It
    return Ht, Qt, It


# ---------------------------------------------------------------------------
# Rigorous Bernstein bound for |Q'(t)| and kernel bound for |I'(t)|
# ---------------------------------------------------------------------------

def split_iv(ctrl, x):
    n = len(ctrl) - 1
    temp = list(ctrl)
    left = [temp[0]]
    right = [None] * (n + 1)
    right[n] = temp[-1]
    for r in range(1, n + 1):
        temp = [
            (ONE - x) * temp[i] + x * temp[i + 1]
            for i in range(len(temp) - 1)
        ]
        left.append(temp[0])
        right[n - r] = temp[-1]
    return left, right


def controls_restrict(ctrl, a_frac, b_frac):
    if a_frac == 0:
        right = list(ctrl)
    else:
        _, right = split_iv(ctrl, iv_frac(a_frac))
    if b_frac == 1:
        return right
    vmax = (b_frac - a_frac) / (Fraction(1) - a_frac)
    left, _ = split_iv(right, iv_frac(vmax))
    return left


BIN_COUNT = 500
BIN_BOUNDS = None


def ensure_bins():
    global BIN_BOUNDS
    if BIN_BOUNDS is not None:
        return
    bounds = []
    for k in range(BIN_COUNT):
        a = Fraction(k, BIN_COUNT)
        b = Fraction(k + 1, BIN_COUNT)
        ctrls = controls_restrict(QP_CTRL, a, b)
        bounds.append(max(max(abs(lo(c)), abs(hi(c))) for c in ctrls))
    BIN_BOUNDS = bounds


def Qp_upper(a_frac, b_frac):
    if a_frac == b_frac:
        val = Qp_point(a_frac)
        return max(abs(lo(val)), abs(hi(val)))
    ensure_bins()
    i0 = int(a_frac * BIN_COUNT)
    i1 = int(b_frac * BIN_COUNT)
    if i0 < 0:
        i0 = 0
    if i0 >= BIN_COUNT:
        i0 = BIN_COUNT - 1
    if i1 < 0:
        i1 = 0
    if i1 >= BIN_COUNT:
        i1 = BIN_COUNT - 1
    if i1 < i0:
        i0, i1 = i1, i0
    return max(BIN_BOUNDS[k] for k in range(i0, i1 + 1))


def atanh_iv(x):
    return mp.iv.log((ONE + x) / (ONE - x)) / 2


def kernel_bounds_point(c_frac):
    """
    Evaluate the exact integrals at c in (0,1):
      G(c)  = int_0^1 |c-s^2|/(1-c s^2)^2 ds
      A1(c) = int_0^1 1/(1-c s^2)^2 ds
      A2(c) = int_0^1 s^2/(1-c s^2)^2 ds
    using the elementary antiderivatives
      A0(s)=s/(2(1-c s^2))+atanh(sqrt(c) s)/(2 sqrt(c)),
      A2(s)=(A0(s)-atanh(sqrt(c) s)/sqrt(c))/c.
    """
    c = iv_frac(c_frac)
    r = mp.iv.sqrt(c)
    atr = atanh_iv(r)
    atc = atanh_iv(c)
    G = (
        -ONE / r
        + ONE / (TWO * c)
        + ONE / 2
        + (ONE + c * c) / (r * r * r) * (atc - atr / 2)
    )
    A1 = ONE / (TWO * (ONE - c)) + atr / (TWO * r)
    A2 = ONE / (TWO * c * (ONE - c)) - atr / (TWO * r * r * r)
    return G, A1, A2


def MI_cell(a_frac, b_frac):
    """Rigorous upper bound on |I'(t)| for t in [a,b]."""
    c_l = a_frac * a_frac
    c_u = b_frac * b_frac
    if b_frac <= Fraction(1, 10):
        one_minus_c = Fraction(1) - c_u
        G_ub = (c_u + Fraction(1, 3)) / (one_minus_c ** 2)
        A1_ub = Fraction(1) / (one_minus_c ** 2)
        B_ub = (c_u + Fraction(1, 3)) / (one_minus_c ** 3)
        S = G_ub + (Fraction(1) - c_l) * (A1_ub + Fraction(2) * B_ub)
        M_I = iv_frac(Fraction(4) * b_frac * S) / mp.iv.pi
        return hi(M_I)
    G_u, A1_u, A2_u = kernel_bounds_point(c_u)
    delta_c = iv_frac(c_u - c_l)
    # For c <= c_u: |c-s^2| <= |c_u-s^2| + (c_u-c), and
    # 1-c s^2 >= 1-c_u s^2, hence G(c) <= G(c_u)+(c_u-c_l) A1(c_u).
    G_ub = G_u + delta_c * A1_u
    # |c-s^2| <= 1-c s^2 gives B(c) <= A2(c).  A1,A2 increase in c.
    S = G_ub + iv_frac(Fraction(1) - c_l) * (A1_u + TWO * A2_u)
    M_I = iv_frac(Fraction(4) * b_frac) * S / mp.iv.pi
    return hi(M_I)


def M_cell(a_frac, b_frac):
    return (
        frac_to_mpf(C_RAT) * Qp_upper(a_frac, b_frac)
        + MI_cell(a_frac, b_frac)
    )


# ---------------------------------------------------------------------------
# Certified Schur inequality on [0,T_STOP], and analytic tail [T_STOP,1]
# ---------------------------------------------------------------------------

def certify_schur():
    SCALE = 1000000
    t = Fraction(0)
    steps = 0

    H0, Q0, I0 = H_at(t)
    assert lo(H0) > 0 and lo(Q0) > 0
    print("  [PASS] H(0)=C Q(0)-I(0)>0")

    while t < T_STOP:
        H, _, _ = H_at(t)
        hlo = lo(H)
        assert hlo > 0
        if t == 0:
            h = Fraction(1, 1000)
            b = h
        else:
            Mpt = M_cell(t, t)
            h_est = mp.mpf(3) / 4 * hlo / Mpt
            num = int(h_est * SCALE)
            if num < 1:
                num = 1
            h = Fraction(num, SCALE)
            b = t + h
            if b > T_STOP:
                b = T_STOP
        accepted = False
        for _ in range(80):
            M = M_cell(t, b)
            width = b - t
            if M * frac_to_mpf(width) <= mp.mpf(4) / 5 * hlo:
                accepted = True
                break
            h = (b - t) / 2
            b = t + h
            if b > T_STOP:
                b = T_STOP
        if not accepted:
            raise AssertionError(f"Lipschitz step failed at t={t}")
        t = b
        steps += 1
        if steps > 20000:
            raise AssertionError("too many subdivision steps")

    assert t == T_STOP
    H, _, _ = H_at(T_STOP)
    assert lo(H) > 0
    print(
        f"  [PASS] H(t)=C Q(t)-I(t)>0 certified on [0,{T_STOP}] "
        f"in {steps} Lipschitz interval steps"
    )
    return H


def certify_tail():
    """
    For t in [T_STOP,1], let c=t^2 and delta=1-c <= delta0 < 1/5000.
    Since 0<Q<=1,
      I(t) <= 2 delta/pi * G(c),
      G(c) = -1/sqrt(c)+1/(2c)+1/2+(1+c^2)/c^(3/2)(atanh(c)-atanh(sqrt(c))/2).
    For c>=T_STOP^2 > (999/1000)^2:
      1/(2c)+1/2 < 1.01,   (1+c^2)/c^(3/2) < 2.01,
      |...| <= 1.01 + 2.01*atanh(c) <= 1.01 + (2.01/2) log(2/delta).
    On (0,delta0] with delta0<1/5000, delta*log(2/delta) is increasing, so
      delta*G(c) <= 1.01 delta0 + 1.005 delta0 log(2/delta0).
    """
    delta0 = Fraction(1) - T_STOP * T_STOP
    assert Fraction(0) < delta0 < Fraction(1, 5000)
    assert T_STOP > Fraction(999, 1000)
    delta0_iv = iv_frac(delta0)
    logterm = mp.iv.log(TWO / delta0_iv)
    tail_I_ub = (TWO / mp.iv.pi) * (
        iv_frac(Fraction(101, 100)) * delta0_iv
        + iv_frac(Fraction(201, 200)) * delta0_iv * logterm
    )
    q_min = min(B_BERN)
    cq_min = C_RAT * q_min
    assert hi(tail_I_ub) < frac_to_mpf(cq_min)
    print(
        "  [PASS] on [9999/10000,1], I(t)<C*Q(t) by the analytic tail bound "
        f"(upper {mp.nstr(hi(tail_I_ub), 12)} < {mp.nstr(frac_to_mpf(cq_min), 12)})"
    )


def certify_final_bound():
    Ct = iv_frac(C_RAT)
    bound_iv = TWO - ONE / (Ct * mp.iv.pi * mp.iv.pi)
    assert hi(bound_iv) < mp.mpf(5) / mp.mpf(4)

    # Exact rational proof of <5/4:
    # 2 - 200/(27*pi^2) < 5/4  <=>  81*pi^2 < 800, and pi < 31416/10000.
    pi_up = Fraction(31416, 10000)
    assert hi(mp.iv.pi) < frac_to_mpf(pi_up)
    assert Fraction(81) * pi_up * pi_up < Fraction(800)
    print(
        "  [PASS] f_K(0) <= 2 - 200/(27*pi^2) < 5/4 "
        "(exact rational bound pi<31416/10000 and 81*pi^2<800)"
    )
    print(
        "         mpmath enclosure of the ceiling: "
        f"[{mp.nstr(lo(bound_iv), 18)}, {mp.nstr(hi(bound_iv), 18)}]"
    )


def main():
    print("=" * 78)
    print("VERIFIER: Schur-test sharpening of the universal PSD ceiling (paper6)")
    print("=" * 78)
    ast_audit()
    verify_exact_symbolics()
    certify_schur()
    certify_tail()
    certify_final_bound()
    print("=" * 78)
    print("ALL CHECKS PASSED")
    print("=" * 78)


if __name__ == "__main__":
    main()
