"""
Audit script for Paper #4:
  "Differential Hypertranscendence of Mahler Functions in Positive Characteristic"

Checks (exact arithmetic over F_p unless noted):
  (1) the Hasse-Schmidt recurrence
        2 Y0 Ym + eps (2x)^m sigma(Ym) = RHS_m ,  m = 1..7 ;
  (2) triangularity sigma(Ym) = c_m Y0 Ym + B_m, the coefficient
        c_m = -2/(eps (2x)^m), and the Jacobian
        det J_sigma = (-1)^m 2^m Y0^m / (eps^m (2x)^{m(m-1)/2}) ,  m = 1,2,3 ;
  (3) the associated graded map sigma_red on t_j = Y_j/Y_0 : its weight-j
        part is (2x)^{-j} (2 t_j + sum_{a=1}^{j-1} t_a t_{j-a}) ;
  (4) the independence ranks of the paper's examples (f, f'), (D0..D3),
        and the non-D-finiteness test;
  (5) the Q -> Z -> F_p reduction used in the C(z) corollary.
"""
import math
from itertools import product

P = 3
EPS = 1
N = 260

print("=" * 78)
print("AUDIT SCRIPT FOR PAPER #4 (HASSE-SCHMIDT HYPERTRANSCENDENCE)")
print("=" * 78)


def binom_mod(n, k, p=P):
    if k < 0 or k > n:
        return 0
    return math.comb(n, k) % p


def build(eps, R, N, p):
    roots = [t for t in range(p) if (t * t + eps * t - R[0]) % p == 0]
    assert roots
    f = [0] * N
    f[0] = roots[0]
    inv = pow((2 * f[0]) % p, -1, p)
    for n in range(1, N):
        s = sum(f[j] * f[n - j] for j in range(1, n)) % p
        if n % 2 == 0:
            s = (s + eps * f[n // 2]) % p
        f[n] = ((R[n] - s) * inv) % p
    return f


def mul(a, b, N, p):
    c = [0] * N
    for i, ai in enumerate(a):
        if ai % p:
            for j in range(min(len(b), N - i)):
                c[i + j] = (c[i + j] + ai * b[j]) % p
    return c


def shift(a, s, N, p):
    c = [0] * N
    for i in range(N - s):
        c[i + s] = a[i] % p
    return c


def Dm(a, m, N, p):
    return [binom_mod(n + m, m, p) * a[n + m] % p for n in range(N - m)] + [0] * m


def sigma(a, p=P):
    c = [0] * len(a)
    for i, ai in enumerate(a):
        if 2 * i < len(c):
            c[2 * i] = ai % p
    return c


def rank_mod(A, p):
    if not A:
        return 0
    A = [row[:] for row in A]
    m, n = len(A), len(A[0])
    r = 0
    for c in range(n):
        pr = None
        for i in range(r, m):
            if A[i][c] % p:
                pr = i
                break
        if pr is None:
            continue
        A[r], A[pr] = A[pr], A[r]
        inv = pow(A[r][c] % p, -1, p)
        A[r] = [(x * inv) % p for x in A[r]]
        for i in range(r + 1, m):
            if A[i][c] % p:
                fac = A[i][c] % p
                A[i] = [(A[i][j] - fac * A[r][j]) % p for j in range(n)]
        r += 1
        if r == m:
            break
    return r


# ---------------------------------------------------------------- series
MAXM = 8
N_EXT = N + MAXM
R_ext = [2 % P] * N_EXT
f_ext = build(EPS, R_ext, N_EXT, P)
Y = [Dm(f_ext, m, N_EXT, P)[:N] for m in range(MAXM)]

# (1) recurrence
print("[1] Hasse-Schmidt recurrence")
ok = True
for m in range(1, MAXM):
    two = mul(Y[0], Y[m], N, P)
    two = [(2 * v) % P for v in two]
    term = shift(sigma(Y[m]), m, N, P)
    term = [(EPS * pow(2, m, P) * v) % P for v in term]
    lhs = [(two[n] + term[n]) % P for n in range(N)]
    rhs = Dm(R_ext, m, N_EXT, P)[:N]
    for j in range(1, m):
        prod = mul(Y[j], Y[m - j], N, P)
        rhs = [(rhs[n] - prod[n]) % P for n in range(N)]
    for k in range((m + 1) // 2, m):
        c = binom_mod(k, m - k, P)
        sh = 2 * k - m
        t2 = shift(sigma(Y[k]), sh, N, P)
        t2 = [(EPS * c * pow(2, sh, P) * v) % P for v in t2]
        rhs = [(rhs[n] - t2[n]) % P for n in range(N)]
    good = lhs == rhs
    ok = ok and good
    print("    m=%d: %s" % (m, "OK" if good else "FAIL"))
print("    all:", "PASS" if ok else "FAIL")

# (2) symbolic triangularity / Jacobian
print("[2] triangularity and Jacobian (sympy)")
try:
    import sympy as sp

    x, eps = sp.symbols("x eps")
    NY = 5
    Ys = sp.symbols("Y0:%d" % NY)
    Rs = sp.symbols("R0:%d" % NY)
    sig = []
    # sigma(Y_0) = (R_0 - Y_0^2)/eps  (the m=0 case is exceptional)
    sig.append((Rs[0] - Ys[0] ** 2) / eps)
    for j in range(1, NY):
        rhs = Rs[j]
        for a in range(1, j):
            rhs -= Ys[a] * Ys[j - a]
        for k in range((j + 1) // 2, j):
            rhs -= eps * sp.binomial(k, j - k) * (2 * x) ** (2 * k - j) * sig[k]
        rhs -= 2 * Ys[0] * Ys[j]
        sig.append(sp.expand(rhs / (eps * (2 * x) ** j)))
    for j in range(NY):
        d = sp.diff(sig[j], Ys[j])
        target = -2 * Ys[0] / (eps * (2 * x) ** j)
        print("    j=%d: d/dYj coefficient matches: %s" % (j, sp.simplify(d - target) == 0))
    for m in range(1, 4):
        J = sp.Matrix([[sp.diff(sig[i], Ys[j]) for j in range(m)] for i in range(m)])
        det = sp.simplify(J.det())
        formula = sp.simplify((-1) ** m * 2 ** m / (eps ** m * (2 * x) ** (m * (m - 1) // 2)) * Ys[0] ** m)
        print("    m=%d: det matches formula: %s" % (m, sp.simplify(det - formula) == 0))

    # (3) associated graded map sigma_red(t_j), weight wt(t_j) = j
    print("[3] weight-j part of sigma_red(t_j)")
    ts = {i: sp.Symbol("t%d" % i) for i in range(1, NY)}
    # degree-2 homogeneous part of sig[j]
    q = []
    for j in range(NY):
        poly = sp.Poly(sp.expand(sig[j]), *Ys)
        qj = 0
        for mono, coeff in poly.terms():
            if sum(mono) == 2:
                qj += coeff * sp.prod([Ys[i] ** mono[i] for i in range(NY)])
        q.append(sp.expand(qj))
    # sigma_red(t_j) = -eps * q_j evaluated at Y0=1, Yi=ti
    subs = {Ys[0]: 1}
    for i in range(1, NY):
        subs[Ys[i]] = ts[i]
    # q_j = -Y_0^2/eps * tau_j, so tau_j = -eps * q_j evaluated at Y_0=1, Y_i=t_i
    tau = []
    for j in range(NY):
        tj = sp.expand(-eps * q[j].subs(subs))
        tau.append(sp.expand(tj))
    def weight_part(expr, j):
        out = 0
        for term in sp.Add.make_args(sp.expand(expr)):
            wt = 0
            okw = True
            for i in range(1, NY):
                if ts[i] not in term.free_symbols:
                    continue
                p = sp.Poly(term, ts[i])
                wt += i * p.degree()
            if wt == j:
                out += term
        return sp.expand(out)
    for j in range(1, NY):
        top = sp.expand(weight_part(tau[j], j))
        target = sp.expand((1 / (2 * x) ** j) * (2 * ts[j] + sum(ts[a] * ts[j - a] for a in range(1, j))))
        print("    j=%d: weight-%d part matches: %s" % (j, j, sp.simplify(sp.expand(top - target)) == 0))
    # also record the first few tau_j for the paper
    for j in range(1, 4):
        print("    tau_%d = %s" % (j, sp.factor(tau[j])))
except Exception as e:
    print("    sympy part failed:", repr(e))

# (4) ranks
print("[4] independence ranks over F_3")


def rank_of_monomials(series_list, exps_list, B, N, p):
    cols = []
    for exps in exps_list:
        h = [0] * N
        h[0] = 1
        for s, e in zip(series_list, exps):
            for _ in range(e):
                h = mul(h, s, N, p)
        for d in range(B + 1):
            cols.append(shift(h, d, N, p))
    rows = [[cols[c][n] for c in range(len(cols))] for n in range(N)]
    return rank_mod(rows, p), len(cols)


cols = [shift(Y[j], d, N, P) for j in range(MAXM) for d in range(16)]
rows = [[cols[c][n] for c in range(len(cols))] for n in range(N)]
r = rank_mod(rows, P)
print("    non-D-finite (j<=%d, deg<=15): rank %d/%d" % (MAXM - 1, r, len(cols)))

exps = [e for e in product(range(5), repeat=2) if sum(e) <= 4]
r, c = rank_of_monomials([Y[0], Y[1]], exps, 8, N, P)
print("    (f,f') total degree <=4, coef deg <=8: rank %d/%d" % (r, c))

exps = [e for e in product(range(3), repeat=4) if sum(e) <= 2]
r, c = rank_of_monomials([Y[0], Y[1], Y[2], Y[3]], exps, 10, N, P)
print("    (D0..D3) total degree <=2, coef deg <=10: rank %d/%d" % (r, c))

# (5) C(z) reduction toy example, p = 3
print("[5] Q -> Z -> F_p reduction (C(z) corollary)")
q = 3
coeffs = [36, -24]  # P = Y3^2 - z Y4  ->  Ptilde = 36 Z3^2 - 24 z Z4
def _vp_int(c, p=q):
    c = abs(c); t = 0
    while c % p == 0:
        c //= p; t += 1
    return t
v = min(_vp_int(c) for c in coeffs)
qcoeffs = [c // q ** v for c in coeffs]
red = [c % q for c in qcoeffs]
assert v == 1 and qcoeffs == [12, -8] and red == [0, 1] and any(red)
print("    P = Y3^2 - z Y4 ; tildeP = 36 Z3^2 - 24 z Z4 ; v_3 = %d" % v)
print("    Q = 12 Z3^2 - 8 z Z4 ; tildeQ mod 3 coefficients (Z3^2, z Z4):", red, "-> z Z4 != 0:", any(red))

# (6) symbolic recursion of the rationality obstruction (m = 1 case)
print("[6] rationality obstruction: negative coefficients c_{-k} (sympy)")
try:
    import sympy as sp
    from functools import lru_cache

    xs, epss = sp.symbols("x eps", nonzero=True)
    MAXSHIFT = 9
    Ri = {i: sp.Symbol("R%d" % i) for i in range(MAXSHIFT)}
    Cj = {j: sp.Symbol("c1_%d" % j) for j in range(MAXSHIFT)}

    @lru_cache(None)
    def coeff(k):
        """c_{-k}, from matching coefficients in Y; 0 for even k."""
        if k % 2 == 0:
            return sp.Integer(0)
        if k == 1:
            return Cj[0]
        j = (k - 1) // 2
        total = 0
        for r in range(1, j + 1):
            total += shift_x(coeff(r)) * (-epss) ** r * sp.binomial(j - 1, j - r) * Ri[0] ** (j - r)
        return sp.expand(-epss * xs * total)

    def shift_x(e):
        """substitute x -> x^2, R_i -> R_{i+1}, c1_j -> c1_{j+1}."""
        e = sp.expand(e)
        out = 0
        for term in sp.Add.make_args(e):
            new = term
            for i in reversed(range(MAXSHIFT)):
                new = new.subs(Ri[i], sp.Symbol("TMPR%d" % (i + 1)))
            for i in reversed(range(MAXSHIFT)):
                new = new.subs(Cj[i], sp.Symbol("TMPC%d" % (i + 1)))
            new = new.subs(xs, sp.Symbol("TMPX")).subs(sp.Symbol("TMPX"), xs ** 2)
            for i in range(MAXSHIFT):
                new = new.subs(sp.Symbol("TMPR%d" % i), Ri[i])
                new = new.subs(sp.Symbol("TMPC%d" % i), Cj[i])
            out += new
        return sp.expand(out)

    c3 = coeff(3)
    c5 = coeff(5)
    c11 = coeff(11)
    c23 = coeff(23)
    ok3 = sp.simplify(c3 - Cj[1] * epss ** 2 * xs) == 0
    ok5 = sp.simplify(c5 - Cj[1] * Ri[0] * epss ** 2 * xs) == 0
    has_R1 = sp.expand(c11).coeff(Cj[2]).has(Ri[1])
    has_R2 = sp.expand(c23).has(Ri[2])
    print("    c_-3  = eps^2 x c1(x^2): %s" % ok3)
    print("    c_-5  = eps^2 x R c1(x^2): %s" % ok5)
    print("    c_-11 contains R(x^2)c1(x^4): %s" % has_R1)
    print("    c_-23 contains R(x^4): %s" % has_R2)
    if not (ok3 and ok5 and has_R1 and has_R2):
        raise SystemExit("rationality-obstruction recursion FAILED")
except SystemExit:
    raise
except Exception as e:
    print("    sympy part failed:", repr(e))

# (7) the four lemmas of the algebraic-independence section (Lemmas A-D)
print("[7] four lemmas (A-D): symbolic checks")
try:
    import sympy as sp

    tt, xx, ee = sp.symbols("t x eps")
    MM = 6
    Yv = sp.symbols("Y0:%d" % (MM + 1))
    SYv = sp.symbols("SY0:%d" % (MM + 1))
    DRv = sp.symbols("DR0:%d" % (MM + 1))
    fs = sum(Yv[m] * tt**m for m in range(MM + 1))
    f2s = sum(SYv[k] * (2 * xx * tt + tt**2)**k for k in range(MM + 1))
    Pt = sp.Poly(sp.expand(fs**2 + ee * f2s), tt)
    al, be = {}, {}
    for m in range(1, MM + 1):
        sol = sp.solve(sp.Eq(Pt.nth(m), DRv[m]), SYv[m])[0]
        al[m] = sp.simplify(sp.diff(sol, Yv[m]))
        be[m] = sp.simplify(sol - al[m] * Yv[m])
        assert sp.simplify(al[m] - (-2 * Yv[0] / (ee * (2 * xx)**m))) == 0
    c_Y1sq = sp.simplify(sp.diff(be[2], Yv[1], 2) / 2)
    assert sp.simplify(c_Y1sq - (-1 / (4 * ee * xx**2))) == 0
    for m in range(3, MM + 1):
        bsub = sp.expand(be[m].subs(SYv[m - 1], al[m - 1] * Yv[m - 1]))
        gm = sp.simplify(sp.diff(bsub, Yv[m - 1]))
        ratio = sp.simplify(gm / al[m - 1])
        assert sp.simplify(ratio - (Yv[1] / (2 * xx * Yv[0])
                                    - sp.Rational(m - 1, 4) / xx**2)) == 0
    print("    Lemma A: alpha_m, beta_2 and gamma_m/alpha_{m-1}, m<=6: OK")

    Rr, Yr = sp.symbols("R Y")
    for p, e in [(3, 1), (3, 2), (5, 1)]:
        q = p**e
        poly = sp.expand((Rr - Yr**2)**q)
        pd = sp.Poly(poly, Rr, Yr).as_dict()
        mt = {k: v % p for k, v in pd.items() if v % p != 0}
        assert mt == {(q, 0): 1, (0, 2 * q): (-1) % p}
    print("    Lemma C: Frobenius identity (R-Y^2)^q = R^q - Y^{2q}: OK")

    UU = sp.Symbol("U")
    W = ((Rr - UU) / ee)**2
    assert sp.simplify(sp.factor(W - Rr**2 / ee**2)
                       - UU * (UU - 2 * Rr) / ee**2) == 0
    assert sp.simplify(sp.diff(W, UU).subs(UU, 0) - (-2 * Rr / ee**2)) == 0
    print("    Lemma D: W - R^2/eps^2 = U(U-2R)/eps^2 and W'(0) = -2R/eps^2: OK")

    q0, q1, q0_2, q1_2 = sp.symbols("q0 q1 q0_2 q1_2")
    def QN2(xv, Yv2, a0, a1):
        return Yv2**2 + a1 * Yv2 + a0
    lhsB = sp.Poly(sp.expand(QN2(xx**2, (Rr - Yr**2) / ee, q0_2, q1_2)), Yr)
    rhsB = sp.Poly(sp.expand((-Yr / ee)**2 * QN2(xx, Yr, q0, q1)), Yr)
    eqsB = [sp.simplify(lhsB.nth(k) - rhsB.nth(k)) for k in range(5)]
    assert sp.simplify(eqsB[3]) == -q1 / ee**2
    a0, a0s = sp.symbols("a0 a0s")
    lhs1 = sp.Poly(sp.expand((Rr - Yr**2) / ee + a0s), Yr)
    rhs1 = sp.Poly(sp.expand((-Yr / ee) * (Yr + a0)), Yr)
    assert sp.simplify(lhs1.nth(1) - rhs1.nth(1)) == a0 / ee
    assert sp.simplify(lhs1.nth(2) - rhs1.nth(2)) == 0
    print("    Lemma B: N=1,2 ansatz coefficient checks: OK")

    cc, uu0 = sp.symbols("C U0")
    for qv in (3, 5):
        alpha1 = -Yv[0] / (ee * xx)
        alpha2 = alpha1 / (2 * xx)
        SCexpr = (alpha2**qv * cc + (-1 / (4 * ee * xx**2))**qv) / alpha1**(2 * qv)
        assert sp.simplify((2 / ee)**qv * Yv[0]**(2 * qv) * (-2**qv * SCexpr)
                           + Yv[0]**qv * (-2**qv * cc) - 1) == 0
        SUexpr = ((2 * xx)**(-qv) * uu0 + (2 * xx * Yv[0])**(-qv)) / alpha1**qv
        assert sp.simplify((2 / ee)**qv * Yv[0]**(2 * qv) * (-SUexpr)
                           + Yv[0]**qv * (-uu0) - 1) == 0
    print("    Reduction to eq:D1 (m=1 and m>=2, q=3,5): OK")
except Exception as e:
    print("    sympy part failed:", repr(e))

print()
print("ALL AUDITS COMPLETED.")
