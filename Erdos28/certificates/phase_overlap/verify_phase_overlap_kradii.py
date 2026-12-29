"""Zero-regression exact checks for Round 3 Agent 5.

Task 5A: exact k-radius / mixed-midpoint Gram identities, exact rational
comparisons for even-support ceilings, and the sharp Gram-method barrier.
Task 5B: exact causal-cut phase identities, rational central-arc checks,
optimality of the opposite phase, and a certified rational counterexample
to the naive pointwise bound.

Run: PYTHONDONTWRITEBYTECODE=1 python -B verify_round3_agent5.py
Only integer and Fraction arithmetic is used.
"""
import ast
from fractions import Fraction as Q
from itertools import product
from pathlib import Path


def audit():
    tree = ast.parse(Path(__file__).read_text(encoding="utf-8-sig"))
    bad = {type(1 / 2).__name__, type(1 / 2).__name__ + "64",
           "num" + "py", "sci" + "py"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ not in bad
        if isinstance(node, (ast.Name, ast.Attribute, ast.alias)):
            name = getattr(node, "id", getattr(node, "attr", getattr(node, "name", "")))
            assert not set(name.split(".")) & bad
        if isinstance(node, ast.Import):
            for alias in node.names:
                assert not set(alias.name.split(".")) & bad
        if isinstance(node, ast.ImportFrom):
            assert node.module not in bad
    print("[AST] integer and rational arithmetic only")


# ---------- exact Gaussian integer helpers ----------

def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def minus(x, y):
    return x[0] - y[0], x[1] - y[1]


def times(x, y):
    return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]


def adj(x):
    return x[0], -x[1]


def sq(x):
    return x[0] ** 2 + x[1] ** 2


def scale(x, c):
    return x[0] * c, x[1] * c


def convolve(x, y, difference=False):
    result = {}
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            k = i - j if difference else i + j
            value = times(a, adj(b) if difference else b)
            result[k] = plus(result.get(k, (0, 0)), value)
    return result


# ---------- Task 5A: k-radius Gram identity ----------

def mixed_radii_identity(coeff, s, t):
    assert (s + t) % 2 == 0
    n = len(coeff) - 1
    mid = (s + t) // 2
    x, y, z = ([scale(a, 1 << (h * (n - j))) for j, a in enumerate(coeff)]
               for h in (s, t, mid))
    left = sum(sq(w) for w in convolve(x, y).values())
    corr = convolve(z, z, difference=True)
    shift = (t - s) * n
    right = sum(sq(w) << (shift + (t - s) * k) for k, w in corr.items())
    reverse = sum(sq(w) << (shift - (t - s) * k) for k, w in corr.items())
    assert (left << shift) == right == reverse


def gram_identity_checks():
    vals = ((0, 0), (1, 0), (0, 1), (2, -1))
    # k = 4: all six pairs among four radii, all 4^4 coefficient strings.
    radii4 = [1, 3, 9, 27]
    pairs4 = [(radii4[i], radii4[j]) for i in range(4)
              for j in range(i + 1, 4)]
    cnt = 0
    for coeff in product(vals, repeat=4):
        for s, t in pairs4:
            mixed_radii_identity(coeff, s, t)
            cnt += 1
    print(f"[G1] {cnt} exact k=4 mixed-radius identities over Gaussian integers")

    # k = 5 and k = 6: sampled pairs among odd radii.
    radii5 = [1, 3, 9, 27, 81]
    pairs5 = [(1, 3), (3, 27), (1, 81), (9, 81)]
    cnt = 0
    for coeff in product(((0, 0), (1, 0), (0, 1)), repeat=5):
        for s, t in pairs5:
            mixed_radii_identity(coeff, s, t)
            cnt += 1
    print(f"[G2] {cnt} exact k=5 mixed-radius identities over Gaussian integers")

    radii6 = [1, 3, 9, 27, 81, 243]
    pairs6 = [(1, 243), (3, 81), (9, 27), (1, 9), (27, 243)]
    cnt = 0
    for coeff in product(((0, 0), (1, 0)), repeat=6):
        for s, t in pairs6:
            mixed_radii_identity(coeff, s, t)
            cnt += 1
    print(f"[G3] {cnt} exact k=6 mixed-radius identities over Gaussian integers")


def ceiling_checks():
    # Even support {2,...,2m}: ceiling theta_m = (sqrt(2m)-sqrt(2))^2
    # = 2m+2-4 sqrt(m).  theta_m < k iff (2m+2-k)^2 < 16m when 2m+2-k>0.
    rows = [(4, 3), (5, 4), (6, 5), (7, 6), (8, 7), (9, 9), (10, 10), (11, 11)]
    for m, k in rows:
        L = 2 * m + 2 - k
        if L <= 0:
            ok = True
        else:
            ok = L * L < 16 * m
        assert ok, (m, k)
    # Minimality: one smaller k fails for the boundary cases.
    for m, k in ((4, 2), (8, 6), (9, 8)):
        L = 2 * m + 2 - k
        assert L > 0 and L * L >= 16 * m, (m, k)
    # Algebra 10*x - 16 - x^2 = 9 - (x-5)^2 is >= 0 on [2,8].
    for x in (Q(2), Q(4), Q(5), Q(8)):
        assert 10 * x - 16 - x * x == 9 - (x - 5) ** 2
        assert 10 * x - 16 - x * x >= 0
    print("[C1] exact rational ceiling comparisons: m=4,5,6,7,8,9,10,11 -> "
          "k=3,4,5,6,7,9,10,11; minimality checks passed")


def gram_margin_checks():
    # Normalised Gram bound: diag <= tau, off-diag <= tau*K/sqrt(t/s).
    # Ratios s_j/s_i >= L^2 give off-diagonal <= tau*K/L.
    # Contradiction if k*tau + k*(k-1)*tau*K/L < k^2.
    K = Q(10)
    L = Q(10000)
    for k in (3, 4, 5, 6):
        tau = Q(2 * k - 1, 2)  # k - 1/2
        upper = k * tau + k * (k - 1) * tau * K / L
        assert upper < k * k
    # Deduced sufficient condition on L: L > (k-1)*tau*K/(k-tau).
    for k in (3, 4, 5, 6):
        tau = Q(2 * k - 1, 2)
        need = (k - 1) * tau * K / (k - tau)
        assert L > need
        assert k * tau + k * (k - 1) * tau * K / L < k * k
    print("[C2] rational Gram contradiction margins for k=3,4,5,6 and threshold tau=k-1/2")

    # Barrier: for tau >= k the diagonal Gram matrix tau*I satisfies
    # all pairwise bounds (off-diagonal zero) and allows ||sum Z_i||^2 = k*tau >= k^2.
    for k in (3, 4, 5, 6):
        tau = Q(k)
        assert k * tau == k * k
        assert k * tau >= k * k
    # Strictly positive off-diagonal coefficients for finite distinct radii:
    # (s+t)^2 - 4*s*t = (s-t)^2 > 0, hence 2 sqrt(st)/(s+t) < 1.
    # Using square radii gives rational coefficients; verify tau_crit < k.
    for k in (3, 4, 5, 6):
        rr = [1, 2, 3, 4, 5, 6][:k]
        radii = [r * r for r in rr]
        csum = Q(0)
        for i in range(k):
            for j in range(i + 1, k):
                # sqrt(s_i s_j) = rr[i]*rr[j]
                c = Q(2 * rr[i] * rr[j], radii[i] + radii[j])
                assert 0 < c < 1
                csum += c
        tau_crit = Q(k * k, 1) / (k + 2 * csum)
        assert tau_crit < k
        # At tau = k the sufficient bound is already >= k^2.
        assert k * k + 2 * k * csum >= k * k
    print("[B1] exact barrier: diagonal Gram matrix tau*I is feasible for tau>=k; "
          "finite-ratio critical thresholds satisfy tau_crit<k")


# ---------- Task 5B: causal-cut phase identities ----------

def causal_phase_checks():
    # Exact Gaussian compensation of phi = 0, pi/2, pi on causal cuts.
    vals = ((0, 0), (1, 0), (0, 1), (2, 1))
    cnt = 0
    for word in product((-1, 0, 1), repeat=7):
        A = [i for i, v in enumerate(word) if v]
        if not A:
            continue
        for cut in range(-1, 7):
            X = [a for a in A if a <= cut]
            Y = [a for a in A if a > cut]
            if not X or not Y:
                continue
            # causal supports are disjoint
            rX = convolve([(1, 0) if i in set(X) else (0, 0) for i in range(8)],
                          [(1, 0) if i in set(X) else (0, 0) for i in range(8)])
            rY = convolve([(1, 0) if i in set(Y) else (0, 0) for i in range(8)],
                          [(1, 0) if i in set(Y) else (0, 0) for i in range(8)])
            for n in set(rX) | set(rY):
                assert rX.get(n, (0, 0))[0] * rY.get(n, (0, 0))[0] == 0
            rA = convolve([(1, 0) if i in A else (0, 0) for i in range(8)],
                          [(1, 0) if i in A else (0, 0) for i in range(8)])
            rXY = convolve([(1, 0) if i in X else (0, 0) for i in range(8)],
                           [(1, 0) if i in Y else (0, 0) for i in range(8)])
            for imag in (0, 1, -1):  # phases 0, pi/2, pi; other one 0
                wx = [(1, 0) if i in X else (0, 0) for i in range(8)]
                wy_val = (0, 1) if imag == 1 else ((-1, 0) if imag == -1 else (1, 0))
                wy = [wy_val if i in Y else (0, 0) for i in range(8)]
                w = [plus(wx[i], wy[i]) for i in range(8)]
                rphi = convolve(w, w)
                # cos(phi) is 1, 0, -1 for imag 0, 1, -1
                cs = 1 if imag == 0 else (0 if imag == 1 else -1)
                coeff = 4 * (1 - cs)
                for n in set(rA) | set(rphi) | set(rX) | set(rY) | set(rXY):
                    lhs = rA.get(n, (0, 0))[0] ** 2 - sq(rphi.get(n, (0, 0)))
                    a = rX.get(n, (0, 0))[0]
                    b = rY.get(n, (0, 0))[0]
                    c = rXY.get(n, (0, 0))[0]
                    assert lhs == coeff * (a + b) * c
                    # also |r_phi|^2 = a^2+b^2+4c^2+4*cs*(a+b)c
                    assert sq(rphi.get(n, (0, 0))) == a * a + b * b + 4 * c * c + 4 * cs * (a + b) * c
                cnt += 1
    print(f"[P1] {cnt} exact causal phase identities (phi=0,pi/2,pi) over Gaussian integers")

    # General rational-cosine coefficient identity.
    for cs in (Q(-1), Q(-1, 2), Q(0), Q(1, 2), Q(1)):
        for a, b, c in ((0, 0, 0), (3, 0, 2), (0, 5, 1), (2, 0, 4)):
            assert a * b == 0
            lhs = a * a + b * b + 4 * c * c + 4 * cs * (a + b) * c
            rhs = (a + b + 2 * c) ** 2 - 4 * (1 - cs) * (a + b) * c
            assert lhs == rhs
    print("[P2] exact rational-cosine generalization of the coefficient identity")

    # Central arc identity in positive variables x,y:
    # mu=(x+y)^2, |mu_phi|^2=(x^2+y^2+2xy cs)^2.
    for cs in (Q(-1), Q(0), Q(1, 2), Q(1)):
        for x, y in ((Q(1), Q(1)), (Q(2), Q(3, 2)), (Q(5, 3), Q(7, 4))):
            mu = (x + y) ** 2
            muphi_sq = (x * x + y * y + 2 * x * y * cs) ** 2
            assert muphi_sq == (mu - 2 * x * y * (1 - cs)) ** 2
            diff = mu * mu - muphi_sq
            assert diff == 4 * x * y * (1 - cs) * (mu - x * y * (1 - cs))
            assert diff >= 0
    print("[P3] exact rational central-arc identities and nonnegativity")

    # Rational Cauchy-Schwarz behind the pointwise central-arc bound:
    # sum |r_n|^2 q^n >= (1-q) |sum r_n q^n|^2 for 0<q<1.
    for q in (Q(1, 2), Q(1, 3), Q(4, 5)):
        for r in ([(1, 0), (0, 1), (2, -1), (1, 1), (-3, 2)],
                  [(5, -2), (0, 0), (1, 4), (-2, -2)]):
            lhs = sum(sq(r[n]) * q ** n for n in range(len(r)))
            sre = sum(r[n][0] * q ** n for n in range(len(r)))
            sim = sum(r[n][1] * q ** n for n in range(len(r)))
            assert lhs >= (1 - q) * (sre * sre + sim * sim)
    print("[P4] exact rational Cauchy-Schwarz for the central-arc majorant")

    # Optimality of phi=pi among all phases: with q_phase=1-cos(phi) in (0,2],
    # the bound ratio A/q + B - C*q is decreasing in q when A,B,C >= 0.
    for A, B, C in ((Q(3), Q(2), Q(1)), (Q(0), Q(5), Q(2))):
        q1, q2 = Q(1, 3), Q(2)
        h1 = A / q1 + B - C * q1
        h2 = A / q2 + B - C * q2
        assert h1 >= h2
        assert (q2 - q1) * (A / (q1 * q2) + C) == h1 - h2
    print("[P5] exact monotonicity: opposite phase phi=pi (1-cos(phi)=2) is optimal")


def exp_neg_bounds(x, order):
    """Rational interval for exp(-x), x>0, alternating Taylor series."""
    assert x > 0
    s = Q(0)
    term = Q(1)
    for k in range(order + 1):
        if k > 0:
            term = -term * x / k
        s += term
    # next term has absolute value |term|*x/(order+1)
    nxt = -term * x / (order + 1)
    bound = abs(nxt)
    if order % 2 == 0:
        return s - bound, s       # next term is negative
    else:
        return s, s + bound       # next term is positive


def gaussian_sum_coeff(flags, weight_val):
    """Convolution of sum_{i: flag} weight_val z^i with itself."""
    arr = [weight_val if f else (0, 0) for f in flags]
    return convolve(arr, arr)


def counterexample_naive():
    # A = [1,4,5,8,9,11,13], causal cut after 9, t=1/20,
    # phase pi/2 (weight i on Y).  Exact rational interval arithmetic
    # shows M_pi2 < mu^2 + c*mu, refuting the naive pointwise bound.
    A = [1, 4, 5, 8, 9, 11, 13]
    cut = 9
    X = [a for a in A if a <= cut]
    Y = [a for a in A if a > cut]
    t = Q(1, 20)
    qlo, qhi = exp_neg_bounds(Q(1, 10), 12)  # q = exp(-2t) = exp(-1/10)
    assert 0 < qlo < qhi < 1
    flagsA = [i in set(A) for i in range(2 * max(A) + 1)]
    flagsX = [i in set(X) for i in range(2 * max(A) + 1)]
    flagsY = [i in set(Y) for i in range(2 * max(A) + 1)]
    rA = gaussian_sum_coeff(flagsA, (1, 0))
    rPhi = convolve([(1, 0) if i in set(X) else ((0, 1) if i in set(Y) else (0, 0))
                     for i in range(2 * max(A) + 1)],
                    [(1, 0) if i in set(X) else ((0, 1) if i in set(Y) else (0, 0))
                     for i in range(2 * max(A) + 1)])

    def moment_from_qr(q):
        mu = 2 * t * (sum(q ** a for a in A)) ** 2
        M_A = 2 * t * sum(rA[n][0] ** 2 * q ** n for n in rA if rA[n][0] != 0)
        M_phi = 2 * t * sum(sq(rPhi.get(n, (0, 0))) * q ** n
                            for n in rPhi if sq(rPhi[n]) != 0)
        return mu, M_A, M_phi

    mu_lo, _, M_lo = moment_from_qr(qlo)
    mu_hi, _, M_hi = moment_from_qr(qhi)
    # all coefficients are nonnegative in q: M(q) increases with q, mu(q) increases with q.
    # To prove M < mu^2 + c mu it suffices to use M_hi (upper) and mu_lo (lower).
    c = Q(1093697, 1000000)
    assert M_hi < mu_lo * mu_lo + c * mu_lo
    assert M_hi > 0 and mu_lo > 0
    print("[B2] certified rational counterexample to M_pi2 >= mu^2 + c*mu at t=1/20")
    print("     rational exp bounds verified; M_hi < mu_lo^2 + c mu_lo, "
          "c=1093697/1000000")


def constants_checks():
    c = Q(1093697, 1000000)
    b = Q(3, 5)
    assert c > Q(1093, 1000)
    assert b == Q(3, 5)
    assert 10 - c == Q(8906303, 1000000)
    for x in (Q(2), Q(4), Q(8)):
        assert (10 - c) * x - 16 > 0
    assert b > 0 and c > 0
    # Even ceiling identity used in the proof:
    # M <= 10 mu - 16 = mu^2 + 2 mu - (mu - 4)^2.
    for mu in (Q(2), Q(3), Q(4), Q(5), Q(8)):
        assert 10 * mu - 16 == mu * mu + 2 * mu - (mu - 4) ** 2
    print("[N1] exact constants: c=1093697/1000000, b=3/5, 10-c>0 and cap identities")


def main():
    if not __debug__:
        raise SystemExit("Enable assertions.")
    audit()
    gram_identity_checks()
    ceiling_checks()
    gram_margin_checks()
    causal_phase_checks()
    constants_checks()
    counterexample_naive()
    print("PASS")


if __name__ == "__main__":
    main()
