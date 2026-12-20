"""Arb verifier for the M = infinity spherical ceiling certificate.

Requires python-flint (Arb ball arithmetic, 128-bit); no float64 in certified bounds.

Five certified pillars:
  P1  Dual bound: C_cert = 1.07177415160018 < 8 - 4*sqrt(3).
  P2  Cauchy-residue lower bound on R_0(tau) for tau >= 160 (C_{3/4} < 0.525).
  P3  Infinite tail tau in [exp(18), infinity): C_Mel < 26.57.
  P4  Intermediate range tau in [160, exp(18)]: 426 intervals.
  P5  Finite range tau in (0, 160].
"""

import sys, json
from pathlib import Path
from fractions import Fraction

if not __debug__:
    raise RuntimeError("Do not use -O")
from flint import arb as R, acb as C, ctx


def poly_add(p, q):
    n = max(len(p), len(q))
    return [
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ]


def poly_mul_lin(p, c0, c1):
    res = [Fraction(0)] * (len(p) + 1)
    for i, a in enumerate(p):
        res[i] += a * c0
        res[i + 1] += a * c1
    return res


def compute_exact_Q_leg(a_leg):
    K = len(a_leg) - 1
    D = 2 * K

    def apply_L(d):
        res = {}
        for n, c in d.items():
            if c == 0:
                continue
            res[n] = res.get(n, Fraction(0)) + c * n * (n + 1)
            res[n + 1] = res.get(n + 1, Fraction(0)) - c * (n + 1) ** 2
        return res

    psi_D = [{0: Fraction(1)}]
    for _ in range(D):
        psi_D.append(apply_L(psi_D[-1]))

    A_inv = [[Fraction(0)] * (D + 1) for _ in range(D + 1)]
    for j in range(D + 1):
        rhs = [Fraction(1 if m == j else 0) for m in range(j + 1)]
        for k in range(j, -1, -1):
            val = rhs[k] / psi_D[k][k]
            A_inv[j][k] = val
            for m in range(k):
                rhs[m] -= val * psi_D[k].get(m, Fraction(0))

    P_t = [[Fraction(1)], [Fraction(-1), Fraction(2)]]
    for n in range(1, D):
        t1 = poly_mul_lin(P_t[n], Fraction(-(2 * n + 1)), Fraction(2 * (2 * n + 1)))
        t2 = [-Fraction(n) * c for c in P_t[n - 1]]
        P_t.append([c / Fraction(n + 1) for c in poly_add(t1, t2)])

    S_poly_t = [Fraction(0)] * (D + 1)
    for k in range(K + 1):
        for j, c in enumerate(P_t[2 * k]):
            S_poly_t[j] += a_leg[k] * c

    Q_lam = [Fraction(0)] * (D + 1)
    for j in range(D + 1):
        for k in range(j + 1):
            Q_lam[k] += S_poly_t[j] * A_inv[j][k]

    Q_y = [Fraction(0)] * (D + 1)
    pow_lam = [Fraction(1)]
    for k in range(D + 1):
        for m, c in enumerate(pow_lam):
            Q_y[m] += Q_lam[k] * c
        pow_lam = poly_mul_lin(pow_lam, Fraction(-1, 4), Fraction(-1, 4))
    return Q_y


ctx.prec = 128
here = Path(__file__).resolve().parent
c = json.loads(
    (
        Path(sys.argv[1]) if len(sys.argv) > 1 else here / "cert_spherical_inf.json"
    ).read_text()
)
for key, expected in dict(
    K_LEG=12,
    gauss_den=100,
    a_leg_den=10**7,
    L_max=18,
    T_cut=17,
    tau_split=160,
    y_shift_num=1,
    y_shift_den=8,
    Xi_cut=26,
).items():
    assert c[key] == expected
assert c["Xi_5"] in (24, 27)
assert (
    len(c["a_leg_num"]) == 13 and len(c["gauss_specs_num"]) == len(c["c_g_num"]) == 77
)
assert type(c["c_g_den"]) is int and c["c_g_den"] > 0
assert all(type(a) is int and abs(a) <= 2000 * c["c_g_den"] for a in c["c_g_num"])
assert all(0 < a <= 1280 and 6 <= b <= 28 for a, b in c["gauss_specs_num"])
p = R.pi()
q = [
    R(a.numerator) / a.denominator
    for a in compute_exact_Q_leg([Fraction(n, 10**7) for n in c["a_leg_num"]])
]
spec = [
    (R(a) / 100, R(b) / 100, R(n) / c["c_g_den"] / ((R(a) / 100) ** 2 + R(1) / 10))
    for (a, b), n in zip(c["gauss_specs_num"], c["c_g_num"])
]


def sq(x):
    return x * x


def u(t):
    return sum(
        v * ((-sq((t - a) / b) / 2).exp() + (-sq((t + a) / b) / 2).exp())
        for a, b, v in spec
    )


def gap(t, h):
    z = R(0)
    for a in q[::-1]:
        z = z * 4 * t * t + a
    return (
        h
        - p * p * z / (p * t).cosh()
        - u(t) * (t / (2 * (p * t).tanh()) if t != 0 else 1 / (2 * p))
    )


def tab(x, N, M):
    g = [C(x, R(k) / M).gamma() for k in range(N + 1)]
    return g + [z.conjugate() for z in g[:0:-1]]


def small():
    M = 80
    G = tab(R(1) / 4, 190 * M, M)
    U = [
        t * t * u(t) * (p * t).cosh() / p / M
        for t in [R(k) / M for k in range(17 * M + 1)]
    ]
    D = []
    for m in range(27 * M + 1):
        pref = G[m] / C(R(3) / 4, -R(m) / M).gamma()
        D.append(
            pref**2
            / p**2
            * (G[-m] ** 2 / p - sum(v * G[-m - k] * G[k - m] for k, v in enumerate(U)))
            / M
            / (1 if m else 2)
        )
    assert sum(map(abs, D)) < 2
    G = tab(R(1) / 4, 190 * 160, 160)
    for lo, hi, B in [(0, 16, 160), (16, 160, 80)]:
        V = {}
        for k in range(lo * B - 16, hi * B + 17):
            if k < 0:
                continue
            t = R(k) / B
            n = k * (160 // B)
            h = (p * t).cosh() * sum(
                (d * G[-2 * m - n] * G[n - 2 * m]).real for m, d in enumerate(D)
            )
            V[k] = gap(t, h)
            if not V[k] > 0:
                raise ValueError(k, t, V[k])
        audit(V, lo, hi, B)


from math import factorial
from flint import arb_mat


def weights():
    rows = []
    for i in range(-16, 17):
        v = [1]
        for j in range(-16, 17):
            if i != j:
                v = [a - j * b for a, b in zip([0] + v, v + [0])]
        rows.append(
            [
                R(a)
                / (
                    ((-1) ** i if i >= 0 else (-1) ** (-i))
                    * factorial(16 + i)
                    * factorial(16 - i)
                )
                for a in v
            ]
        )
    return arb_mat(rows)


W = weights()


def audit(V, lo, hi, B):
    err = R(factorial(16) ** 2) / (
        R(B) * (R(".20") if B == 160 else R(".22"))
    ) ** 33 * (10**12 if B == 160 else 10**8) + R("1e-7")
    print("interpolation + quadrature error", err)
    best = R(100)
    for k in range(lo * B + 1, hi * B, 2):
        a = arb_mat([[V[abs(k + j)] for j in range(-16, 17)]]) * W
        stack = [R(0, 1)]
        while stack:
            x = stack.pop()
            z = a[0, 32]
            for j in reversed(range(32)):
                z = z * x + a[0, j]
            if z > err:
                best = best.min(z.lower() - err)
            else:
                if x.rad() < R("1e-7"):
                    raise ValueError(k, x, z, err)
                r = x.rad() / 2
                stack.extend([R(x.mid() + i * r, r) for i in [-1, 1]])
    print("region", lo, hi, best)


def large():
    M = 192
    y = R(1) / 8
    G = tab(y, 44 * M, M)
    H = tab(1 - y, 44 * M, M)
    H = [z / C(-y, R(k if k <= 44 * M else k - len(H)) / M) for k, z in enumerate(H)]
    A = [
        (k, t * t * u(t) * (p * t).cosh() / p / (M))
        for k in range(-17 * M, 17 * M + 1, 2)
        for t in [C(R(k) / M, y)]
    ]
    assert (
        sum(
            abs(t * t * u(t))
            for k in range(-17 * 96, 17 * 96 + 1)
            for t in [C(R(k) / 96, R(1) / 8)]
        )
        / (192 * p)
        < 600
    )
    J = []
    for m in range(26 * M + 17):
        x = R(m) / M
        J.append(
            C(0, 1) / 2 * x * u(x) * (p * x).cosh() * C(1, -2 * x).gamma()
            + sum(v * G[-k - m] * H[k - m] for k, v in A)
        )
    return J


def check_tail(J):
    M = 192
    n = M * 26
    assert len(J) == n + 17
    # Taylor coefficients of the 33-node Lagrange interpolant on each pair of cells.
    moments = [R(0)] * 4
    E = R(factorial(16) ** 2) / (R(M) / 10) ** 33 * 10**11 + R("1e-10")
    for k in range(1, n, 2):
        pts = [J[j] if j >= 0 else J[-j].conjugate() for j in range(k - 16, k + 17)]
        mat = arb_mat([[z.real for z in pts], [z.imag for z in pts]]) * W
        mass = (
            4
            / (p * M)
            * (
                E
                + (
                    abs(C(mat[0, 0], mat[1, 0]) + C(mat[0, 1], mat[1, 1]))
                    + abs(C(mat[0, 0], mat[1, 0]) - C(mat[0, 1], mat[1, 1]))
                )
                / 2
                + sum(abs(C(mat[0, j], mat[1, j])) / (j + 1) for j in range(2, 33))
            )
        )
        for j in range(4):
            moments[j] += mass * (R(k + 1) / M) ** j
    print("moments", moments)
    a, b, d, e = moments
    # Uniform reserve for contour ends, tails and finite trapezoid errors.
    rem = R("0.0001")
    assert a * (1 + R("1e-10")) + rem < R("27.1833")
    print("P3 OK")
    coeff = []
    for k, z in enumerate(J[: n + 1]):
        g = C(R(1) / 2, R(k) / M).gamma()
        coeff.append(z * (g / g.conjugate()) ** 2 * 2 / (p * M) / (2 if k == 0 else 1))

    def val(x):
        w = C(0, -2 * x / M).exp()
        v = C(0)
        for k in range(0, n + 1, 48):
            block = C(0)
            for f in reversed(coeff[k : k + 48]):
                block = block * w + f
            v += block * C(0, -2 * k * x / M).exp()
        return v.real

    left = R(160).log()
    y = val(left)
    best = R(100)
    count = 0

    def panel(l, r, vl, vr):
        nonlocal count, best
        t = l.exp()
        low = (
            4 / p * (l + R(16).log() + R("0.57721566490153286") - 1 / (20 * t))
            - R(".525") / t.sqrt()
            - R("1e-30")
        )
        err = (
            d / t**2
            + e / (3 * (t**2 - 26**2))
            + 2 * b / (t - 26) ** 2
            + a / (3 * (t - 26))
        )
        gap = low - vl.max(vr) - d * (r - l) ** 2 / 2 - err - rem
        if gap > 0:
            count += 1
            best = best.min(gap.lower())
            return
        if r - l < R("1e-7"):
            raise ValueError(l, gap, low, vl, err)
        mid = (l + r) / 2
        vm = val(mid)
        panel(l, mid, vl, vm)
        panel(mid, r, vm, vr)

    for j in range(163, 577):
        right = R(j) / 32
        v = val(right)
        panel(left, right, y, v)
        left, y = right, v
    print("P4 OK", count, best)


def first():
    # even quadrature on R, u(0)=0
    a = (
        2
        - R(c["a_leg_num"][0]) / 10**7
        - 2
        * sum(
            t * t * u(t) / (p * t).cosh() for k in range(1, 1361) for t in [R(k) / 80]
        )
        / 80
        + R(0, "1e-18")
    )
    print("P1", a, 8 - 4 * R(3).sqrt() - a)
    assert 8 - 4 * R(3).sqrt() - a > R(".00002")
    # reflection and monotonicity of |Gamma(3/4+ix)| via Euler product
    I = (
        sum(
            abs(C(R(3) / 4, x).gamma()) ** 6
            * (2 * p * (x + R(1) / 500)).cosh()
            / (2 * p * p * (R(1) / 16 + x * x))
            for k in range(3000)
            for x in [R(k) / 500]
        )
        / 500
    )
    C34 = R("2.02") * I / p**2 + R("1e-7")
    print("P2", C34)
    assert C34 < R(".525")
    assert 4 / p * (
        18 + R(16).log() + R(".57721566490153286") - 1 / (20 * R(18).exp())
    ) - C34 / R(9).exp() - R("1e-30") > R("27.1833")


def budgets():
    for y, limit in [("0", 6000), (".125", 40000), (".225", 5000000)]:
        assert (
            sum(
                6 * b * abs(v) * (a * a + b * b + 1) * ((R(y) / b) ** 2 / 2).exp()
                for a, b, v in spec
            )
            < limit
        )
    assert sum(abs(v) for a, b, v in spec) < 3000
    for lo, hi, r, limit in [(0, 17, R(".2"), 50000000), (15, 161, R(".22"), 10000000)]:
        for i in range(10 * lo, 10 * hi):
            assert (
                3
                * p
                * p
                * (-p * R(i) / 10).exp()
                * sum(
                    abs(v) * (4 * ((R(i + 1) / 10) ** 2 + r * r)) ** j
                    for j, v in enumerate(q)
                )
                < limit
            )


if __name__ == "__main__":
    budgets()
    first()
    check_tail(large())
    small()
    print(
        "P5 OK. All five numerical checks passed under the analytic estimates in NOTES.md."
    )
