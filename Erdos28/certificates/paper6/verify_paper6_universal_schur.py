"""
Zero-binary64 verifier for the Schur-test sharpening of the universal
non-spherical PSD ceiling (paper6, Theorem "Schur-Test Sharpening of the
Universal Non-Spherical PSD Ceiling").

The theorem proves, for every continuous symmetric positive semidefinite
kernel K with K + J K = 2 K_0 and finite trace,
    f_K(0) <= 2 - 200/(27*pi^2) < 1.25,
improving the Hilbert--Schmidt ceiling 2 - 3/(pi*sqrt(2)) < 1.3248.

Certificate.  Define
    Q(t) = (1 - t) N(t) / (1 - (23/25) t)^4,
    N(t) = (1/1000000)*(1000000 - 2672471 t - 1378094 t^2
                 + 17175814 t^3 - 34046468 t^4 + 31827470 t^5
                 - 13802102 t^6 + 1422645 t^7 + 473817 t^8),
and C = 27/200.  For t0 = tanh(alpha/2) in [0,1),
    I(t0) = (1/pi) int_0^inf W_0(alpha,beta) Q(tanh(beta/2)) d beta
          = (2(1-t0^2)/pi) int_0^1 |t0^2-t^2| Q(t)/(1-t0^2 t^2)^2 dt.
We certify 0 <= I(t0) <= C Q(t0) for all t0 in [0,1): since Q(t)>0 on
[0,1), Schur's test gives ||T_{W_0}|| <= C.  Hence W_0/C gives
I - T_{W}/... and the dual principle gives f_K(0) <= 2 - 1/(C*pi^2).

All checks use only exact int / Fraction / SymPy QQ and mpmath.iv at 60 dps.
No binary64 literal, import, or reference occurs in this file; the [AST]
audit below enforces this invariant on the source itself.
"""

import ast
import sys
from fractions import Fraction

import mpmath as mp
import sympy as sp

mp.mp.dps = 70
mp.iv.dps = 60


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

A_RAT = Fraction(23, 25)
C_RAT = Fraction(27, 200)

# N(t), high power to low power
N_HIGH = [
    Fraction(473817, 1000000),
    Fraction(1422645, 1000000),
    Fraction(-13802102, 1000000),
    Fraction(31827470, 1000000),
    Fraction(-34046468, 1000000),
    Fraction(17175814, 1000000),
    Fraction(-1378094, 1000000),
    Fraction(-2672471, 1000000),
    Fraction(1000000, 1000000),
]
N_LOW = list(reversed(N_HIGH))

# Bernstein coefficients of P(t) = (1 - (23/25)t)^5 Q'(t) (degree 9)
B_CERT = [
    Fraction(7529, 1000000),
    Fraction(-7791151, 9375000),
    Fraction(-343951, 6000000),
    Fraction(32471251, 350000000),
    Fraction(-4185179, 1575000000),
    Fraction(-1192391, 225000000),
    Fraction(-1534751, 700000000),
    Fraction(-528653, 450000000),
    Fraction(-22039, 225000000),
    Fraction(-611, 12500000),
]


def iv_frac(q):
    return mp.iv.mpf(q.numerator) / mp.iv.mpf(q.denominator)


def frac_to_mpf(q):
    return mp.mpf(q.numerator) / mp.mpf(q.denominator)


def lo(x):
    return mp.mpf(x._mpi_[0])


def hi(x):
    return mp.mpf(x._mpi_[1])


# ---------------------------------------------------------------------------
# Exact symbolic checks in SymPy QQ
# ---------------------------------------------------------------------------

def power_to_bernstein(expr, var, deg):
    poly = sp.Poly(expr, var)
    assert poly.degree() <= deg
    p = [poly.coeff_monomial(var ** i) for i in range(deg + 1)]
    out = []
    for k in range(deg + 1):
        s = sp.Integer(0)
        for i in range(k + 1):
            s += p[i] * sp.binomial(k, i) / sp.binomial(deg, i)
        out.append(sp.expand(s))
    return out


def verify_exact_symbolics():
    t = sp.symbols("t")
    N_expr = sp.Integer(0)
    for q in N_HIGH:
        N_expr = N_expr * t + sp.Rational(q.numerator, q.denominator)
    N_poly = sp.Poly(sp.expand(N_expr), t)
    assert N_poly.degree() == 8

    # Positivity of N on [0,1] via exact Bernstein coefficients
    n_bern = power_to_bernstein(sp.expand(N_expr), t, 8)
    assert all(v > 0 for v in n_bern), f"N Bernstein coeffs not positive: {n_bern}"
    print("  [PASS] N(t) has all 9 Bernstein coefficients strictly positive in QQ")

    a_sp = sp.Rational(A_RAT.numerator, A_RAT.denominator)
    Q_expr = sp.cancel((1 - t) * N_expr / (1 - a_sp * t) ** 4)
    P_expr = sp.cancel(sp.expand((1 - a_sp * t) ** 5 * sp.diff(Q_expr, t)))

    # Check Bernstein data of P(t)
    B_sp = [sp.Rational(q.numerator, q.denominator) for q in B_CERT]
    degP = 9
    bern_poly = sp.Integer(0)
    for k in range(degP + 1):
        bern_poly += (
            B_sp[k]
            * sp.binomial(degP, k)
            * t ** k
            * (1 - t) ** (degP - k)
        )
    assert sp.expand(P_expr - bern_poly) == 0, "P Bernstein identity failed"
    print("  [PASS] P(t)=(1-(23/25)t)^5 Q'(t) equals the stated degree-9 Bernstein polynomial")

    # Exact integrals J = int_0^1 Q(t) dt and J0 = int_0^1 t^2 Q(t) dt
    J_expr = sp.integrate(Q_expr, (t, 0, 1))
    J0_expr = sp.integrate(t ** 2 * Q_expr, (t, 0, 1))

    J_emb = (
        -sp.Integer(4057455166651291) / sp.Integer(23054754066726400)
        + sp.Rational(991662689444075, 2651296717673536)
          * (2 * sp.log(5) - sp.log(2))
    )
    J0_emb = (
        -sp.Integer(926272988073370765) / sp.Integer(731757894077895936)
        + sp.Rational(409951776026179075, 701267981824650272)
          * (2 * sp.log(5) - sp.log(2))
    )
    assert sp.simplify(J_expr - J_emb) == 0, "J integral identity failed"
    assert sp.simplify(J0_expr - J0_emb) == 0, "J0 integral identity failed"
    print("  [PASS] J=int Q and J0=int t^2 Q match their exact log(2),log(5) formulas in QQ")
    return J_emb, J0_emb


# ---------------------------------------------------------------------------
# mpmath interval evaluations
# ---------------------------------------------------------------------------

ONE_IV = mp.iv.mpf(1)
TWO_IV = mp.iv.mpf(2)
A_IV = iv_frac(A_RAT)


def Q_interval(t):
    N = mp.iv.mpf(0)
    for cf in reversed(N_LOW):
        N = N * t + iv_frac(cf)
    return (ONE_IV - t) * N / (ONE_IV - A_IV * t) ** 4


def atan_interval(x):
    """Rigorous enclosure of atan(x) for nonnegative x <= 1."""
    y = x / (ONE_IV + mp.iv.sqrt(ONE_IV + x * x))
    Nterm = 30
    s = mp.iv.mpf(0)
    term = y
    y2 = y * y
    for k in range(Nterm):
        if k % 2 == 0:
            s = s + term / (2 * k + 1)
        else:
            s = s - term / (2 * k + 1)
        term = term * y2
    rb = hi(term) / (2 * Nterm + 1)
    if rb < 0:
        rb = -rb
    s = s + mp.iv.mpf([-rb, rb])
    return TWO_IV * s


def F_value(t, c):
    """Enclosure of an antiderivative F of (c-t^2)Q(t)/(1+c t^2)^2 at endpoint t."""
    N1_low = [Fraction(0)] * (len(N_LOW) + 1)
    for i, v in enumerate(N_LOW):
        N1_low[i] += v
        N1_low[i + 1] -= v
    N1_iv = [iv_frac(v) for v in N1_low]

    def polyval_iv(A, x):
        s = mp.iv.mpf(0)
        for v in reversed(A):
            s = s * x + v
        return s

    N1t = polyval_iv(N1_iv, t)
    H_t = (c - t * t) * N1t

    # Taylor/partial fraction coefficients in w = 1 - (23/25)t at w=0
    inva = ONE_IV / A_IV
    tpoly = [inva, -inva]
    # compose N1(t(w))
    maxdeg = 11
    N1w = [mp.iv.mpf(0)] * (maxdeg + 1)
    for cf in reversed(N1_iv):
        new = [mp.iv.mpf(0)] * (maxdeg + 1)
        for i in range(maxdeg + 1):
            if i < maxdeg:
                new[i + 1] = new[i + 1] + N1w[i] * tpoly[1]
            new[i] = new[i] + N1w[i] * tpoly[0]
        new[0] = new[0] + cf
        N1w = new
    t2w = [inva * inva, -mp.iv.mpf(2) * inva * inva, inva * inva]
    Hw = [mp.iv.mpf(0)] * 12
    for i in range(12):
        Hw[i] = Hw[i] + c * N1w[i]
    for i in range(3):
        for j in range(12 - i):
            Hw[i + j] = Hw[i + j] - t2w[i] * N1w[j]

    def poly_mul_iv(A, B):
        C = [mp.iv.mpf(0)] * (len(A) + len(B) - 1)
        for i, x in enumerate(A):
            for j, y in enumerate(B):
                C[i + j] = C[i + j] + x * y
        return C

    D_w = [ONE_IV - c * t2w[0], -c * t2w[1], -c * t2w[2]]
    Gw = poly_mul_iv(D_w, D_w)
    invG = [mp.iv.mpf(0)] * 4
    invG[0] = ONE_IV / Gw[0]
    for n in range(1, 4):
        s = mp.iv.mpf(0)
        for k in range(1, min(n, 4) + 1):
            if k < len(Gw):
                s = s + Gw[k] * invG[n - k]
        invG[n] = -s / Gw[0]
    E = [mp.iv.mpf(0)] * 4
    for n in range(4):
        s = mp.iv.mpf(0)
        for k in range(n + 1):
            s = s + Hw[k] * invG[n - k]
        E[n] = s
    A4, A3, A2, A1 = E[0], E[1], E[2], E[3]

    # H_t polynomial in t
    Ht = [mp.iv.mpf(0)] * (len(N1_iv) + 2)
    for i, v in enumerate(N1_iv):
        Ht[i] = Ht[i] + c * v
        Ht[i + 2] = Ht[i + 2] - v

    Gt = [ONE_IV, mp.iv.mpf(0), -mp.iv.mpf(2) * c, mp.iv.mpf(0), c * c]
    wlin = [ONE_IV, -A_IV]

    def linear_pow(w, k):
        res = [ONE_IV]
        for _ in range(k):
            res = poly_mul_iv(res, w)
        return res

    S_t = [mp.iv.mpf(0)] * len(Ht)
    for j, Aj in [(1, A1), (2, A2), (3, A3), (4, A4)]:
        term = poly_mul_iv(Gt, linear_pow(wlin, 4 - j))
        for i, v in enumerate(term):
            S_t[i] = S_t[i] + Aj * v
    Kt = [Ht[i] - S_t[i] for i in range(len(Ht))]

    def div_linear(P, c0, c1):
        P = list(P)
        deg = len(P) - 1
        q = [mp.iv.mpf(0)] * deg
        for k in range(deg - 1, -1, -1):
            idx = k + 1
            coef = P[idx] / c1
            q[k] = coef
            P[idx] = P[idx] - coef * c1
            P[k] = P[k] - coef * c0
        return q, P[0]

    L = Kt
    for _ in range(4):
        L, _ = div_linear(L, ONE_IV, -A_IV)

    def div_poly(P, Q):
        P = list(P)
        dq = len(Q) - 1
        dp = len(P) - 1
        if dp < dq:
            return [mp.iv.mpf(0)], P
        quot = [mp.iv.mpf(0)] * (dp - dq + 1)
        for k in range(dp - dq, -1, -1):
            coef = P[k + dq] / Q[dq]
            quot[k] = coef
            for j in range(dq + 1):
                P[k + j] = P[k + j] - coef * Q[j]
        return quot, P[:dq]

    Pquot, R = div_poly(L, Gt)
    while len(Pquot) < 4:
        Pquot.append(mp.iv.mpf(0))
    while len(R) < 4:
        R.append(mp.iv.mpf(0))
    p0, p1, p2, p3 = Pquot[0], Pquot[1], Pquot[2], Pquot[3]
    r0, r1, r2, r3 = R[0], R[1], R[2], R[3]
    A_e = -r2 / c
    B_e = r0 + r2 / c
    A_o = -r3 / c
    B_o = r1 + r3 / c

    def F_end(tt):
        res = (
            p0 * tt
            + p1 * tt * tt / 2
            + p2 * tt ** 3 / 3
            + p3 * tt ** 4 / 4
        )
        wv = ONE_IV - A_IV * tt
        res = res - (A1 / A_IV) * mp.iv.log(wv)
        for j, Aj in [(2, A2), (3, A3), (4, A4)]:
            res = res + Aj / (A_IV * (j - 1)) * wv ** (1 - j)
        sqc = mp.iv.sqrt(c)
        rtt = sqc * tt
        logratio = mp.iv.log((ONE_IV + rtt) / (ONE_IV - rtt))
        omc = ONE_IV - c * tt * tt
        res = res + A_e * logratio / (mp.iv.mpf(2) * sqc)
        res = res + B_e * (
            tt / (mp.iv.mpf(2) * omc)
            + logratio / (mp.iv.mpf(4) * sqc)
        )
        res = res - A_o * mp.iv.log(omc) / (mp.iv.mpf(2) * c)
        res = res + B_o / (mp.iv.mpf(2) * c * omc)
        return res

    return F_end(t), F_end(mp.iv.mpf(0)), F_end(ONE_IV)


def I_point(t_frac):
    t = iv_frac(t_frac)
    c = t * t
    Ft, F0, F1 = F_value(t, c)
    D = mp.iv.mpf(2) * Ft - F0 - F1
    return (
        mp.iv.mpf(2)
        * (ONE_IV - c)
        / mp.iv.pi
        * D
    )


def I_zero(J0_iv):
    return mp.iv.mpf(2) * J0_iv / mp.iv.pi


# ---------------------------------------------------------------------------
# Bernstein bounds for Q'(t)
# ---------------------------------------------------------------------------

_B_IV = [iv_frac(v) for v in B_CERT]


def de_casteljau(ctrl, x):
    n = len(ctrl) - 1
    temp = list(ctrl)
    left = [temp[0]]
    right = [None] * (n + 1)
    right[n] = temp[-1]
    for r in range(1, n + 1):
        temp = [
            (ONE_IV - x) * temp[i] + x * temp[i + 1]
            for i in range(len(temp) - 1)
        ]
        left.append(temp[0])
        right[n - r] = temp[-1]
    return left, right


def P_interval(l, u):
    if l == u:
        x = iv_frac(l)
        temp = list(_B_IV)
        for _ in range(len(temp) - 1):
            temp = [
                (ONE_IV - x) * temp[i] + x * temp[i + 1]
                for i in range(len(temp) - 1)
            ]
        return temp[0]
    leftu, _ = de_casteljau(_B_IV, iv_frac(u))
    if l == 0:
        ctrls = leftu
    else:
        _, ctrls = de_casteljau(leftu, iv_frac(l / u))
    plo = min(lo(c) for c in ctrls)
    phi = max(hi(c) for c in ctrls)
    return mp.iv.mpf([plo, phi])


def Qp_interval(l, u):
    piv = P_interval(l, u)
    w_lo_iv = ONE_IV - A_IV * iv_frac(u)
    w_hi_iv = ONE_IV - A_IV * iv_frac(l)
    dlo = w_lo_iv ** 5
    dhi = w_hi_iv ** 5
    den = mp.iv.mpf([lo(dlo), hi(dhi)])
    return piv / den


# ---------------------------------------------------------------------------
# Certified Schur inequality 0 <= I(t0) <= C Q(t0)
# ---------------------------------------------------------------------------

J_EMB_EXPR = None


def J_upper_bound():
    log2 = mp.iv.log(mp.iv.mpf(2))
    log5 = mp.iv.log(mp.iv.mpf(5))
    J = (
        -mp.iv.mpf(4057455166651291) / mp.iv.mpf(23054754066726400)
        + mp.iv.mpf(991662689444075) / mp.iv.mpf(2651296717673536)
          * (mp.iv.mpf(2) * log5 - log2)
    )
    assert lo(J) > 0
    return hi(J) + mp.mpf(1) / mp.mpf(10) ** 50


def J0_interval():
    log2 = mp.iv.log(mp.iv.mpf(2))
    log5 = mp.iv.log(mp.iv.mpf(5))
    J0 = (
        -mp.iv.mpf(926272988073370765) / mp.iv.mpf(731757894077895936)
        + mp.iv.mpf(409951776026179075) / mp.iv.mpf(701267981824650272)
          * (mp.iv.mpf(2) * log5 - log2)
    )
    assert lo(J0) > 0
    return J0


def H_at(t_frac, J0_iv, JUP):
    t = iv_frac(t_frac)
    Qt = Q_interval(t)
    if t_frac == 0:
        Ival = I_zero(J0_iv)
    else:
        Ival = I_point(t_frac)
    Ct = iv_frac(C_RAT)
    return Ct * Qt - Ival, Qt, Ival


def MI_upper(l, u, JUP):
    """Upper bound on |I'(t)| for t in [l,u]."""
    u3 = u * u * u
    gmax = min(u, Fraction(325, 1000))
    tA1 = max(u3, gmax)
    if u <= Fraction(1, 2):
        fmax = u * (1 - l * l)
    elif l >= Fraction(3, 5):
        fmax = l * (1 - l * l)
    else:
        fmax = Fraction(77, 200)
    pilos = lo(mp.iv.pi)
    coeff = (
        mp.mpf(2) * frac_to_mpf(tA1)
        + mp.mpf(6) * frac_to_mpf(fmax)
    )
    return (mp.mpf(2) / pilos) * coeff * JUP


def certify_schur(JUP, J0_iv):
    Ct_iv = iv_frac(C_RAT)
    Cnum = C_RAT.numerator
    Cden = C_RAT.denominator
    Cmpf = mp.mpf(Cnum) / mp.mpf(Cden)

    STOP = Fraction(99, 100)
    SCALE = 10 ** 10
    t = Fraction(0)
    steps = 0

    while t < STOP:
        H, Qt, Ival = H_at(t, J0_iv, JUP)
        hlow = lo(H)
        if hlow <= 0:
            raise AssertionError(f"H({t}) <= 0: lower {hlow}")

        qp_pt = Qp_interval(t, t)
        qabs_pt = max(abs(lo(qp_pt)), abs(hi(qp_pt)))
        Mpt = Cmpf * qabs_pt + MI_upper(t, t, JUP)
        if Mpt > 0:
            d_est = (mp.mpf(3) / 4) * hlow / Mpt
        else:
            d_est = mp.mpf(1)
        if t == 0 and d_est > mp.mpf(1) / 10:
            d_est = mp.mpf(1) / 10
        rem = STOP - t
        if d_est > frac_to_mpf(rem):
            d_est = frac_to_mpf(rem)
        if d_est <= 0:
            dq = Fraction(1, SCALE)
        else:
            num = int(d_est * SCALE)
            if num <= 0:
                num = 1
            dq = Fraction(num, SCALE)
        tn = t + dq
        if tn > STOP:
            tn = STOP

        accepted = False
        for _ in range(80):
            qp = Qp_interval(t, tn)
            qabs = max(abs(lo(qp)), abs(hi(qp)))
            M = Cmpf * qabs + MI_upper(t, tn, JUP)
            delta = frac_to_mpf(tn - t)
            if M * delta <= (mp.mpf(4) / 5) * hlow:
                accepted = True
                break
            dq = dq / 2
            tn = t + dq
            if tn > STOP:
                tn = STOP
        if not accepted:
            raise AssertionError(f"Lipschitz step failed at t={t}")

        t = tn
        steps += 1
        if steps > 8000:
            raise AssertionError("too many subdivision steps")

    assert t == STOP
    print(f"  [PASS] H(t)=C Q(t)-I(t) > 0 certified on [0,{STOP}] in {steps} interval steps")

    # Final interval [99/100, 1]: H'(t) < 0 and H(1)=0, hence H > 0 on it.
    qp_end = Qp_interval(t, Fraction(1))
    qp_upper = hi(qp_end) + mp.mpf(1) / mp.mpf(10) ** 50
    MI_end = MI_upper(t, Fraction(1), JUP) + mp.mpf(1) / mp.mpf(10) ** 50
    Hp_upper = Cmpf * qp_upper + MI_end
    assert Hp_upper < 0, f"H' upper bound on [99/100,1] is {Hp_upper} >= 0"
    print("  [PASS] H'(t) < 0 on [99/100,1) and H(1)=0, so H(t) > 0 on [99/100,1)")

    # Verify H(0) directly too and Q positivity on [0,1)
    H0, Q0, I0 = H_at(Fraction(0), J0_iv, JUP)
    assert lo(H0) > 0 and lo(Q0) > 0
    print("  [PASS] H(0)>0, Q(t)>0 on [0,1) (via positive Bernstein N above)")
    print("         => I(t0) <= C Q(t0) for all t0 in [0,1); Schur gives ||T_{W0}|| <= C")


def certify_final_bound():
    Ct = iv_frac(C_RAT)
    bound_iv = mp.iv.mpf(2) - mp.iv.mpf(1) / (Ct * mp.iv.pi * mp.iv.pi)
    threshold = mp.mpf(5) / mp.mpf(4)  # 1.25
    assert hi(bound_iv) < threshold

    # Exact rational proof of < 5/4 using pi < 3.1416 and 81*pi^2 < 800.
    pi_up = Fraction(31416, 10000)
    assert hi(mp.iv.pi) < frac_to_mpf(pi_up)
    assert Fraction(81, 1) * pi_up * pi_up < Fraction(800, 1)
    print("  [PASS] f_K(0) <= 2 - 200/(27*pi^2) < 1.25 (exact rational pi upper bound)")
    print("         mpmath enclosure of the ceiling: "
          f"[{mp.nstr(lo(bound_iv), 18)}, {mp.nstr(hi(bound_iv), 18)}]")


def main():
    print("=" * 78)
    print("VERIFIER: Schur-test sharpening of the universal PSD ceiling (paper6)")
    print("=" * 78)
    ast_audit()
    verify_exact_symbolics()
    JUP = J_upper_bound()
    J0_iv = J0_interval()
    certify_schur(JUP, J0_iv)
    certify_final_bound()
    print("=" * 78)
    print("ALL CHECKS PASSED")
    print("=" * 78)


if __name__ == "__main__":
    main()
