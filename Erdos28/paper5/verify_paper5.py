"""
Audits for the proposed Paper #5.

[V1] M = 2: the exact split of   f(x)^2 + sum_n eps(n mod 2) a_n x^{2n} = c/(1-x)
     into even and odd parts, plus the closed scalar Mahler equations.
     Correct split (y = x^2, f = u0(y) + x u1(y)):
        (O)  2 u0 u1 = R1
        (E)  u0^2 + y u1^2 + eps0 u0(y^2) + eps1 y u1(y^2) = R0
     Eliminating u1 = R1/(2u0) gives the *uniform* closed equation
        (C)  u0^2 + y R1^2/(4 u0^2) + eps0 u0(y^2)
                 + eps1 y R1(y^2)/(2 u0(y^2)) = R0 .
     The "mirrored" equation in u1 with the shape of the eps1 = 0 case is
     tested and expected to FAIL.

[V2] inverted formula  f(x^2) = sum_r c_r (R(xi^r x) - f(xi^r x)^2),
     c_r = (1/M) sum_n eps(n)^{-1} omega^{-nr},  xi^2 = omega,  p nmid M.

[V3] p | M counterexample: p = 3, M = 3, eps = (0,0,1), R = 1/(1-x),
     f = prod_k (1 - x^{3^k}) = (1-x)^{-1/2} in F_3[[x]].

[V4] classification of nonnegative integer matrices with row sums <= 3 and
     spectral radius sqrt(3), up to simultaneous permutation of states.
"""

import itertools
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", ".local", "Erdos28"))
from theoremG_audit import GF, poly_roots_quadratic  # tested field implementation

# ---------------------------------------------------------------------------
# series over F_p
# ---------------------------------------------------------------------------


def inv_series(a, N, p):
    out = [0] * (N + 1)
    out[0] = pow(a[0], p - 2, p)
    for n in range(1, N + 1):
        out[n] = (-sum(a[i] * out[n - i] for i in range(1, n + 1)) * out[0]) % p
    return out


def mul(a, b, N, p):
    out = [0] * (N + 1)
    for i, ai in enumerate(a):
        if not ai:
            continue
        for j in range(0, min(len(b), N - i + 1)):
            if b[j]:
                out[i + j] = (out[i + j] + ai * b[j]) % p
    return out


def sh(a, N):
    """a(y^2) from a(y) truncated at y^N."""
    out = [0] * (N + 1)
    for i in range(N // 2 + 1):
        out[2 * i] = a[i]
    return out


def ysh(a, N):
    """y * a(y)."""
    out = [0] * (N + 1)
    for i in range(1, N + 1):
        out[i] = a[i - 1]
    return out


def add(a, b, p, N):
    return [(a[i] + b[i]) % p for i in range(N + 1)]


def sub(a, b, p, N):
    return [(a[i] - b[i]) % p for i in range(N + 1)]


def sc(s, a, p, N):
    return [s * a[i] % p for i in range(N + 1)]


def zero(a):
    return all(x == 0 for x in a)


def solve_f(p, M, eps, c, N):
    """f^2 + sum_n eps(n mod M) a_n x^{2n} = c/(1-x), triangular recursion."""
    roots = poly_roots_quadratic((p - 1), eps[0], (p - c) % p) if False else \
        [t for t in range(p) if (t * t + eps[0] * t - c) % p == 0]
    if not roots:
        return None
    f = [0] * (N + 1)
    f[0] = roots[0]
    i2 = pow(2 * f[0] % p, p - 2, p)
    for n in range(1, N + 1):
        s = sum(f[i] * f[n - i] for i in range(1, n)) % p
        rhs = (c - s) % p
        if n % 2 == 0:
            rhs = (rhs - eps[(n // 2) % M] * f[n // 2]) % p
        f[n] = rhs * i2 % p
    return f


def master_residual(f, p, M, eps, c, N):
    f2 = mul(f, f, N, p)
    T = [0] * (N + 1)
    for n in range(N + 1):
        if f[n] and 2 * n <= N:
            T[2 * n] = (T[2 * n] + eps[n % M] * f[n]) % p
    return [(f2[n] + T[n] - c) % p for n in range(N + 1)]


# ---------------------------------------------------------------------------
# [V1]
# ---------------------------------------------------------------------------


def check_M2(p, M, eps, c, N=80):
    assert M == 2 and len(eps) == 2
    f = solve_f(p, M, eps, c, N)
    if f is None:
        return "no root of t^2+eps0 t-c"
    res = master_residual(f, p, M, eps, c, N)
    if not zero(res):
        return "MASTER EQUATION FAILS (pid=%s)" % [i for i, v in enumerate(res) if v][:5]
    Mh = N // 2
    u0 = [f[2 * i] for i in range(Mh + 1)]
    u1 = [f[2 * i + 1] if 2 * i + 1 <= N else 0 for i in range(Mh + 1)]
    R0 = [c] * (Mh + 1)
    R1 = [c] * (Mh + 1)
    e0, e1 = eps
    u0sq = mul(u0, u0, Mh, p)
    u1sq = mul(u1, u1, Mh, p)
    odd = sub(sc(2, mul(u0, u1, Mh, p), p, Mh), R1, p, Mh)
    even = add(add(u0sq, ysh(u1sq, Mh), p, Mh),
               add(sc(e0, sh(u0, Mh), p, Mh),
                   sc(e1, ysh(sh(u1, Mh), Mh), p, Mh), p, Mh), p, Mh)
    even = sub(even, R0, p, Mh)
    system_ok = zero(odd) and zero(even)

    R1sq = mul(R1, R1, Mh, p)
    i4 = pow(4, p - 2, p)
    yR1sq = sc(i4, ysh(mul(R1sq, inv_series(u0sq, Mh, p), Mh, p), Mh), p, Mh)
    term2 = ysh(mul(sh(R1, Mh), inv_series(sh(u0, Mh), Mh, p), Mh, p), Mh)
    C = add(add(u0sq, yR1sq, p, Mh),
            add(sc(e0, sh(u0, Mh), p, Mh), sc(e1 * pow(2, p - 2, p) % p, term2, p, Mh),
                p, Mh), p, Mh)
    closed_ok = zero(sub(C, R0, p, Mh))

    # mirrored candidate in u1 (shape of the eps1 = 0 case)
    mirror_ok = None
    if u1sq[0]:
        t = mul(R1sq, inv_series(u1sq, Mh, p), Mh, p)
        yt = sc(i4, ysh(t, Mh), p, Mh)
        B = add(add(u1sq, yt, p, Mh), sc(e1, sh(u1, Mh), p, Mh), p, Mh)
        mirror_ok = zero(sub(B, R0, p, Mh))

    # dual equation in u1:  R1^2/(4u1^2) + y u1^2 + e0 R1(y^2)/(2u1(y^2)) + e1 y u1(y^2) = R0
    dual_ok = None
    if u1sq[0]:
        t = mul(R1sq, inv_series(u1sq, Mh, p), Mh, p)
        du = add(t, ysh(u1sq, Mh), p, Mh)
        u1sh = sh(u1, Mh)
        if u1sh[0]:
            du = add(du, sc(e0, ysh(mul(sh(R1, Mh), inv_series(u1sh, Mh, p), Mh, p), Mh),
                            p, Mh), p, Mh)
            du = add(du, sc(e1, ysh(u1sh, Mh), p, Mh), p, Mh)
            dual_ok = zero(sub(du, R0, p, Mh))
    return "system=%s closed(C)=%s mirror=%s dual=%s" % (
        system_ok, closed_ok, mirror_ok, dual_ok)


# ---------------------------------------------------------------------------
# [V2]
# ---------------------------------------------------------------------------

def s_mul_gf(a, b, N, F):
    out = [0] * (N + 1)
    for i, ai in enumerate(a):
        if not ai:
            continue
        for j in range(min(len(b), N - i + 1)):
            if b[j]:
                out[i + j] = F.add(out[i + j], F.mul(ai, b[j]))
    return out


def solve_f_gf(F, M, eps, c, N):
    roots = poly_roots_quadratic(F, eps[0], F.neg(c))
    if not roots:
        return None, roots
    f = [0] * (N + 1)
    f[0] = roots[0]
    inv2f0 = F.inv(F.add(f[0], f[0]))
    for n in range(1, N + 1):
        acc = 0
        for i in range(1, n):
            if f[i] and f[n - i]:
                acc = F.add(acc, F.mul(f[i], f[n - i]))
        rhs = F.add(c, F.neg(acc))
        if n % 2 == 0:
            rhs = F.add(rhs, F.neg(F.mul(eps[(n // 2) % M], f[n // 2])))
        f[n] = F.mul(rhs, inv2f0)
    return f, roots


def check_inverted(p, M, eps_vals, N=100):
    d = 1
    while True:
        if (p ** d - 1) % (2 * M) == 0:
            F = GF(p, d)
            eps = [F.from_int(e % p) for e in eps_vals]
            if all(e != 0 for e in eps):
                fs, roots = solve_f_gf(F, M, eps, F.from_int(1), N)
                if fs is not None:
                    break
        d += 1
        if d > 8:
            return False, "no field"
    f = fs
    order = F.q - 1
    omega = F.pow(F.g, order // M)
    xi = F.pow(F.g, order // (2 * M))
    assert F.mul(xi, xi) == omega
    c = F.from_int(1)
    invM = F.inv(F.from_int(M % p))
    cr = []
    for r in range(M):
        acc = 0
        for n in range(M):
            acc = F.add(acc, F.mul(F.inv(eps[n]), F.pow(omega, (-r * n) % M)))
        cr.append(F.mul(acc, invM))
    # f(xi^r x)
    fshift = []
    for r in range(M):
        fshift.append([F.mul(f[n], F.pow(xi, (r * n) % (2 * M))) for n in range(N + 1)])
    lhs = [f[n // 2] if n % 2 == 0 else 0 for n in range(N + 1)]
    rhs = [0] * (N + 1)
    for n in range(N + 1):
        acc = 0
        for r in range(M):
            Rc = F.mul(c, F.pow(xi, (r * n) % (2 * M)))
            sq = 0
            for i in range(n + 1):
                sq = F.add(sq, F.mul(fshift[r][i], fshift[r][n - i]))
            acc = F.add(acc, F.mul(cr[r], F.add(Rc, F.neg(sq))))
        rhs[n] = acc
    for n in range(N + 1):
        if lhs[n] != rhs[n]:
            return False, "mismatch at n=%d (d=%d)" % (n, d)
    return True, "ok (F_{%d^%d})" % (p, d)


# ---------------------------------------------------------------------------
# [V3]
# ---------------------------------------------------------------------------

def check_p_divides_M(N=150):
    p, M = 3, 3
    f = [0] * (N + 1)
    f[0] = 1
    k = 0
    while 3 ** k <= N:
        q = 3 ** k
        for n in range(N, q - 1, -1):
            f[n] = (f[n] - f[n - q]) % p
        k += 1
    f2 = mul(f, f, N, p)
    ok_sq = all(f2[n] == 1 for n in range(N + 1))
    ok_supp = all(f[n] == 0 for n in range(2, N + 1, 3))
    return ok_sq, ok_supp, f[:20]


# ---------------------------------------------------------------------------
# [V4]
# ---------------------------------------------------------------------------

def charpoly(A):
    import sympy as sp
    t = sp.symbols("t")
    return sp.expand(sp.Matrix(A).charpoly(t).as_expr())


def radius_exactly_sqrt3(A):
    import sympy as sp
    t = sp.symbols("t")
    cp = charpoly(A)
    q, r = sp.div(cp, t ** 2 - 3, t)
    if sp.expand(r) != 0:
        return False
    if sp.degree(q, t) <= 0:
        return True
    for rr in sp.Poly(q, t).all_roots():
        if abs(complex(rr)) > 3 ** 0.5 + 1e-9:
            return False
    return True


def strongly_connected(A):
    n = len(A)
    reach = [[A[i][j] > 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        reach[i][i] = True
    for k in range(n):
        for i in range(n):
            if reach[i][k]:
                for j in range(n):
                    reach[i][j] = reach[i][j] or reach[k][j]
    return all(reach[i][j] for i in range(n) for j in range(n))


def canonical(A):
    n = len(A)
    best = None
    for perm in itertools.permutations(range(n)):
        B = tuple(tuple(A[perm[i]][perm[j]] for j in range(n)) for i in range(n))
        if best is None or B < best:
            best = B
    return best


def classify(n):
    rows = [r for r in itertools.product(range(n + 2), repeat=n) if sum(r) <= 3]
    irr, red = set(), set()
    for rs in itertools.product(rows, repeat=n):
        A = [list(r) for r in rs]
        if not radius_exactly_sqrt3(A):
            continue
        (irr if strongly_connected(A) else red).add(canonical(A))
    return irr, red


if __name__ == "__main__":
    print("=" * 78)
    print("AUDITS FOR PAPER #5")
    print("=" * 78)

    print("\n[V1] M = 2 split and closed equations (mod y^80)")
    print("     c = 1 + eps0 so that u0(0) = 1 is always a root")
    bad = 0
    for p in (3, 5, 7, 11, 13):
        for eps in ([1, 0], [0, 1], [1, 2], [2, 1], [1, 1]):
            c = (1 + eps[0]) % p
            out = check_M2(p, 2, eps, c, N=81)
            flag = "ok" if ("system=True closed(C)=True" in out) else "CHECK"
            if flag != "ok":
                bad += 1
            print("   p=%-2d eps=%-7s c=%-2d : %-70s %s" % (p, eps, c, out, flag))
    print("   -> rows not matching 'system=True closed(C)=True':", bad)

    print("\n[V2] inverted formula")
    for (p, M) in [(7, 3), (17, 4), (11, 5), (13, 6), (5, 3), (3, 4)]:
        ok, msg = check_inverted(p, M, [1] * M)
        print("   p=%-2d M=%d : %-5s %s" % (p, M, "PASS" if ok else "FAIL", msg))

    print("\n[V3] p | M counterexample")
    ok_sq, ok_supp, pref = check_p_divides_M()
    print("   f^2 = 1/(1-x) mod x^150 :", "PASS" if ok_sq else "FAIL")
    print("   a_{3m+2} = 0            :", "PASS" if ok_supp else "FAIL")
    print("   f[:20] =", pref)

    print("\n[V4] spectral classification")
    for n in (2, 3):
        irr, red = classify(n)
        print("   %dx%d : irreducible %d classes, reducible %d classes"
              % (n, n, len(irr), len(red)))
        print("        irreducible reps:", sorted(irr))
        if n == 3:
            print("        reducible reps:")
            for A in sorted(red):
                print("          ", A)
