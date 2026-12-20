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

[V5] the self-contained four-step proof of Theorem G (all M >= 1).

[V6] eventually periodic {0,1} solutions of the free 2A congruence H1 over F_3:
     the exact linear criterion, the minimal period M_min = 16, and the
     explicit period-16 example with n_0 = 22.
"""

import itertools
import sys
import os


# ---------------------------------------------------------------------------
# Self-contained finite field F_{p^d} (previously imported from .local/)
# ---------------------------------------------------------------------------
class GF:
    def __init__(self, p, d):
        self.p = p
        self.d = d
        q = p ** d
        self.q = q
        mod = self._find_modulus()
        self.mod = mod
        self.modc = [(mod // p ** i) % p for i in range(d)]
        self.ADD = [[self._add_raw(a, b) for b in range(q)] for a in range(q)]
        self.MUL = [[self._mul_raw(a, b) for b in range(q)] for a in range(q)]
        self.g = self._primitive()

    def _add_raw(self, a, b):
        p, d = self.p, self.d
        out = 0
        for i in range(d):
            out += (((a // p ** i) + (b // p ** i)) % p) * p ** i
        return out

    def _mul_raw(self, a, b):
        p, d, modc = self.p, self.d, self.modc
        A = [(a // p ** i) % p for i in range(d)]
        B = [(b // p ** i) % p for i in range(d)]
        C = [0] * (2 * d - 1)
        for i, ai in enumerate(A):
            if ai:
                for j, bj in enumerate(B):
                    if bj:
                        C[i + j] = (C[i + j] + ai * bj) % p
        for i in range(len(C) - 1, d - 1, -1):
            c = C[i] % p
            if c:
                for j in range(d):
                    C[i - d + j] = (C[i - d + j] - c * modc[j]) % p
                C[i] = 0
        out = 0
        for i in range(d):
            out += (C[i] % p) * p ** i
        return out

    def _find_modulus(self):
        p, d = self.p, self.d
        q = p ** d
        for low in range(p ** d):
            coeffs = [(low // p ** i) % p for i in range(d)] + [1]
            if coeffs[0] == 0:
                continue

            def mul(a, b):
                A = [(a // p ** i) % p for i in range(d)]
                B = [(b // p ** i) % p for i in range(d)]
                C = [0] * (2 * d - 1)
                for i, ai in enumerate(A):
                    if ai:
                        for j, bj in enumerate(B):
                            if bj:
                                C[i + j] = (C[i + j] + ai * bj) % p
                for i in range(len(C) - 1, d - 1, -1):
                    c = C[i] % p
                    if c:
                        for j in range(d):
                            C[i - d + j] = (C[i - d + j] - c * coeffs[j]) % p
                        C[i] = 0
                out = 0
                for i in range(d):
                    out += (C[i] % p) * p ** i
                return out

            ok = True
            for a in range(1, q):
                if not any(mul(a, b) == 1 for b in range(1, q)):
                    ok = False
                    break
            if ok:
                return low
        raise RuntimeError("no modulus")

    def _primitive(self):
        q = self.q
        order = q - 1
        n, pr = order, []
        f = 2
        while f * f <= n:
            if n % f == 0:
                pr.append(f)
                while n % f == 0:
                    n //= f
            f += 1
        if n > 1:
            pr.append(n)
        for e in range(1, q):
            if all(self.pow(e, order // r) != 1 for r in pr):
                return e
        raise RuntimeError("no primitive element")

    def pow(self, a, e):
        r = 1
        while e:
            if e & 1:
                r = self.MUL[r][a]
            a = self.MUL[a][a]
            e >>= 1
        return r

    def inv(self, a):
        return self.pow(a, self.q - 2)

    def add(self, a, b):
        return self.ADD[a][b]

    def mul(self, a, b):
        return self.MUL[a][b]

    def neg(self, a):
        p, d = self.p, self.d
        out = 0
        for i in range(d):
            out += ((-(a // p ** i)) % p) * p ** i
        return out

    def from_int(self, n):
        p, d, out = self.p, self.d, 0
        for i in range(d):
            out += (n % p) * p ** i
            n //= p
        return out

    def as_int(self, a):
        return a


def poly_roots_quadratic(F, b, c):
    """Roots of X^2 + b X + c over F, brute force."""
    return [x for x in range(F.q) if F.add(F.mul(x, x), F.add(F.mul(b, x), c)) == 0]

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
    roots = [t for t in range(1, p) if (t * t + eps[0] * t - c) % p == 0]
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
        i2 = pow(2, p - 2, p)
        t = sc(i4, mul(R1sq, inv_series(u1sq, Mh, p), Mh, p), p, Mh)
        du = add(t, ysh(u1sq, Mh), p, Mh)
        u1sh = sh(u1, Mh)
        if u1sh[0]:
            du = add(du, sc(e0 * i2 % p, mul(sh(R1, Mh), inv_series(u1sh, Mh, p), Mh, p),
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
    """Exact check (zero float64) that charpoly(A) is divisible by t^2 - 3 and
    all remaining roots satisfy |r| <= sqrt(3)."""
    import sympy as sp
    t = sp.symbols("t")
    cp = charpoly(A)
    q, r = sp.div(cp, t ** 2 - 3, t)
    if sp.expand(r) != 0:
        return False
    deg = sp.degree(q, t)
    if deg <= 0:
        return True
    poly_q = sp.Poly(q, t, domain=sp.QQ)
    coeffs = [sp.Rational(c) for c in poly_q.all_coeffs()]
    if deg == 1:
        a, b = coeffs
        return b ** 2 <= 3 * a ** 2
    if deg == 2:
        a, b, c = coeffs
        if a < 0:
            a, b, c = -a, -b, -c
        disc = b ** 2 - 4 * a * c
        if disc < 0:
            return c <= 3 * a
        return (b ** 2 <= 12 * a ** 2) and (3 * a + c >= 0) and ((3 * a + c) ** 2 >= 3 * b ** 2)
    raise NotImplementedError("Exact radius_exactly_sqrt3 supports deg(q) <= 2 (matrix size <= 4)")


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


# ---------------------------------------------------------------------------
# [V5] the self-contained four-step proof of Theorem G (all M >= 1)
# ---------------------------------------------------------------------------

def _ff_modulus(p, d):
    import sympy as sp
    x = sp.Symbol("x")
    for low in range(p ** d):
        cs = [(low // p ** i) % p for i in range(d)] + [1]
        if cs[0] == 0:
            continue
        if sp.Poly(list(reversed(cs)), x, modulus=p).is_irreducible:
            return cs
    raise RuntimeError("no irreducible modulus")


class FFp:
    """Small self-contained model of F_{p^d}; elements are coefficient tuples."""

    def __init__(self, p, d):
        self.p, self.d = p, d
        self.q = p ** d
        self.mod = _ff_modulus(p, d)
        self.zero = tuple([0] * d)
        self.one = tuple([1] + [0] * (d - 1))
        self.g = self._primitive()

    def add(self, a, b):
        p = self.p
        return tuple((a[i] + b[i]) % p for i in range(self.d))

    def neg(self, a):
        p = self.p
        return tuple((-a[i]) % p for i in range(self.d))

    def sub(self, a, b):
        return self.add(a, self.neg(b))

    def mul(self, a, b):
        p, d, mod = self.p, self.d, self.mod
        C = [0] * (2 * d - 1)
        for i in range(d):
            if a[i]:
                for j in range(d):
                    if b[j]:
                        C[i + j] = (C[i + j] + a[i] * b[j]) % p
        for i in range(len(C) - 1, d - 1, -1):
            c = C[i] % p
            if c:
                for j in range(d):
                    C[i - d + j] = (C[i - d + j] - c * mod[j]) % p
                C[i] = 0
        return tuple(C[i] % p for i in range(d))

    def pow(self, a, e):
        r = self.one
        while e:
            if e & 1:
                r = self.mul(r, a)
            a = self.mul(a, a)
            e >>= 1
        return r

    def inv(self, a):
        return self.pow(a, self.q - 2)

    def from_int(self, n):
        p, d = self.p, self.d
        out = []
        for _ in range(d):
            out.append(n % p)
            n //= p
        return tuple(out)

    def is_zero(self, a):
        return a == self.zero

    def _primitive(self):
        qm1, n, primes = self.q - 1, self.q - 1, []
        f = 2
        while f * f <= n:
            if n % f == 0:
                primes.append(f)
                while n % f == 0:
                    n //= f
            f += 1
        if n > 1:
            primes.append(n)
        for e in range(1, self.q):
            a = self.from_int(e)
            if all(self.pow(a, qm1 // r) != self.one for r in primes):
                return a
        raise RuntimeError("no primitive element")

    def rank(self, rows):
        rows = [list(r) for r in rows]
        nr, nc = len(rows), len(rows[0]) if rows else 0
        rank = 0
        for col in range(nc):
            piv = None
            for r in range(rank, nr):
                if rows[r][col] != self.zero:
                    piv = r
                    break
            if piv is None:
                continue
            rows[rank], rows[piv] = rows[piv], rows[rank]
            inv = self.inv(rows[rank][col])
            rows[rank] = [self.mul(inv, x) for x in rows[rank]]
            for r in range(nr):
                if r != rank and rows[r][col] != self.zero:
                    fac = rows[r][col]
                    rows[r] = [self.sub(x, self.mul(fac, y))
                               for x, y in zip(rows[r], rows[rank])]
            rank += 1
            if rank == nr:
                break
        return rank


def _ff_minimal_d(p, M):
    d = 1
    while (p ** d - 1) % (2 * M) != 0:
        d += 1
    return d


def _ff_solve_f(F, M, eps, c, N):
    """f^2 + sum_n eps(n mod M) a_n x^{2n} = c/(1-x), with a_0 = 1."""
    f = [F.zero] * (N + 1)
    f[0] = F.one
    inv2 = F.inv(F.add(F.one, F.one))
    for m in range(1, N + 1):
        acc = F.zero
        for i in range(1, m):
            acc = F.add(acc, F.mul(f[i], f[m - i]))
        rhs = F.sub(c, acc)
        if m % 2 == 0:
            rhs = F.sub(rhs, F.mul(eps[(m // 2) % M], f[m // 2]))
        f[m] = F.mul(rhs, inv2)
    return f


def check_G4_identity(p, M, N=100):
    d = _ff_minimal_d(p, M)
    F = FFp(p, d)
    omega = F.pow(F.g, (F.q - 1) // M)
    xi = F.pow(F.g, (F.q - 1) // (2 * M))
    assert F.pow(xi, 2) == omega
    eps = [F.pow(F.g, 3 * j + 1) for j in range(M)]
    assert all(not F.is_zero(e) for e in eps)
    c = F.add(F.one, eps[0])
    f = _ff_solve_f(F, M, eps, c, N)
    invM = F.inv(F.from_int(M))

    fsh, rsh = [], []
    for s in range(2 * M):
        z = F.pow(xi, s)
        fsh.append([F.mul(f[n], F.pow(z, n)) for n in range(N + 1)])
        rsh.append([F.mul(c, F.pow(z, n)) for n in range(N + 1)])

    for a in (0, 1, M, M + 1):
        T = [[F.zero] * M for _ in range(M)]
        for r in range(M):
            for k in range(M):
                acc = F.zero
                for j in range(M):
                    acc = F.add(acc, F.mul(eps[j],
                                            F.pow(omega, ((a + r - k) * j) % M)))
                T[r][k] = F.mul(acc, invM)
        for r in range(M):
            s = (a + r) % (2 * M)
            for n in range(N + 1):
                sq = F.zero
                for i in range(n + 1):
                    sq = F.add(sq, F.mul(fsh[s][i], fsh[s][n - i]))
                v = F.sub(rsh[s][n], sq)
                acc = F.zero
                for k in range(M):
                    if n % 2 == 0:
                        uk = F.mul(f[n // 2],
                                   F.pow(omega, (k * n // 2) % M))
                    else:
                        uk = F.zero
                    acc = F.add(acc, F.mul(T[r][k], uk))
                if acc != v:
                    return False, (p, M, a, r, n)
    return True, (p, M, d)


def check_G4_invertibility(p, M):
    d = _ff_minimal_d(p, M)
    F = FFp(p, d)
    omega = F.pow(F.g, (F.q - 1) // M)
    eps = [F.pow(F.g, 2 * j + 1) for j in range(M)]
    invM = F.inv(F.from_int(M))
    bad = []
    for a in range(2 * M):
        T = []
        for r in range(M):
            row = []
            for k in range(M):
                acc = F.zero
                for j in range(M):
                    acc = F.add(acc, F.mul(eps[j],
                                           F.pow(omega, ((a + r - k) * j) % M)))
                row.append(F.mul(acc, invM))
            T.append(row)
        if F.rank(T) != M:
            bad.append(a)
    return bad


def check_G4_equivalence(p, M, trials=12):
    d = _ff_minimal_d(p, M)
    F = FFp(p, d)
    omega = F.pow(F.g, (F.q - 1) // M)
    invM = F.inv(F.from_int(M))
    bad = []
    import random
    rng = random.Random(12345 + M)
    for t in range(trials):
        if t == 0:
            base = [F.pow(F.g, j + 1) for j in range(M // 2)]
            eps = base + base
        else:
            eps = [F.pow(F.g, rng.randrange(1, F.q - 1)) for _ in range(M)]
        eps_hat = []
        for r in range(M):
            acc = F.zero
            for j in range(M):
                acc = F.add(acc, F.mul(eps[j], F.pow(omega, (r * j) % M)))
            eps_hat.append(F.mul(acc, invM))
        lhs = all(F.is_zero(eps_hat[r]) for r in range(1, M, 2))
        rhs = all(eps[j] == eps[j + M // 2] for j in range(M // 2))
        if lhs != rhs:
            bad.append((t, lhs, rhs))
    return bad


# ---------------------------------------------------------------------------
# [V6] eventually periodic {0,1} solutions of H1 over F_3
# ---------------------------------------------------------------------------

def _h1_cyc(b, r, M):
    return sum(b[s] * b[(r - s) % M] for s in range(M)) % 3


def _h1_low(b, r):
    return sum(b[x] * b[r - x] for x in range(r + 1)) % 3


def _h1_active(M, b):
    """Residues r for which H1 really constrains the class n = qM + r."""
    if M % 2 == 1:
        return list(range(M))
    out = []
    for r in range(M):
        if r % 2 == 1:
            out.append(r)
        else:
            h = r // 2
            if not (b[h] and b[(h + M // 2) % M]):
                out.append(r)
    return out


def _solve3(A, rhs, n):
    """Gaussian elimination over F_3; returns (consistent, particular, basis)."""
    A = [row[:] for row in A]
    rhs = rhs[:]
    m = len(A)
    row = 0
    piv = []
    for col in range(n):
        q = None
        for i in range(row, m):
            if A[i][col] % 3:
                q = i
                break
        if q is None:
            continue
        A[row], A[q] = A[q], A[row]
        rhs[row], rhs[q] = rhs[q], rhs[row]
        inv = pow(A[row][col] % 3, 1, 3)  # x^{-1} = x for x in F_3^*
        A[row] = [(x * inv) % 3 for x in A[row]]
        rhs[row] = (rhs[row] * inv) % 3
        for i in range(m):
            if i != row and A[i][col] % 3:
                f = A[i][col] % 3
                A[i] = [(A[i][j] - f * A[row][j]) % 3 for j in range(n)]
                rhs[i] = (rhs[i] - f * rhs[row]) % 3
        piv.append(col)
        row += 1
        if row == m:
            break
    for i in range(row, m):
        if all(A[i][j] % 3 == 0 for j in range(n)) and rhs[i] % 3:
            return False, None, None
    part = [0] * n
    for i, c in enumerate(piv):
        part[c] = rhs[i] % 3
    free = [j for j in range(n) if j not in piv]
    basis = []
    for j in free:
        v = [0] * n
        v[j] = 1
        for i, c in enumerate(piv):
            v[c] = (-A[i][j]) % 3
        basis.append(v)
    return True, part, basis


def _periodic_scan(maxM=18):
    """All B for which the exact prefix system is consistent over F_3^M."""
    hits = []
    for M in range(1, maxM + 1):
        for mask in range(1 << M):
            b = [(mask >> i) & 1 for i in range(M)]
            act = _h1_active(M, b)
            if not all(_h1_cyc(b, r, M) == 0 for r in act):
                continue
            A, rhs = [], []
            for r in act:
                A.append([(2 * b[(r - s) % M]) % 3 for s in range(M)])
                rhs.append((2 - _h1_low(b, r)) % 3)
            ok, part, basis = _solve3(A, rhs, M)
            if ok:
                hits.append((M, b, part, basis))
    return hits


def _example_period16(N=2000):
    """Direct data for the explicit period-16 example of Section 6."""
    M = 16
    B = {0, 2, 3, 7, 8, 9, 10, 11, 13, 15}
    P0 = {0, 1, 2, 3, 4, 5, 11, 12, 13, 15}
    Bv = [1 if s in B else 0 for s in range(M)]

    def a(n):
        return n in P0 or (n >= M and (n % M) in B)

    A = [n for n in range(N + 1) if a(n)]
    r = [0] * (N + 1)
    for x in A:
        for y in A:
            if x + y <= N:
                r[x + y] += 1

    bad = [n for n in range(22, N + 1)
           if not (n % 2 == 0 and a(n // 2)) and r[n] % 3 != 2]
    last = (r[21] % 3, 21 in {2 * a for a in A})
    rec_bad = [n for n in range(32, N - 15)
               if (r[n + 16] - r[n]) % 3 != _h1_cyc(Bv, n % 16, M)]
    per_bad = [n for n in range(32, N - 47)
               if (r[n + 48] - r[n]) % 3 != 0]
    n_vals = {n: r[n] % 3 for n in range(32, N + 1)}
    n_period = next(d for d in range(1, 100)
                    if all(n_vals[n + d] == v for n, v in n_vals.items()
                           if n + d in n_vals))
    a_vals = {a: r[2 * a] % 3 for a in range(16, N // 2 + 1)}
    a_period = next(d for d in range(1, 100)
                    if all(a_vals[x + d] == v for x, v in a_vals.items()
                           if x + d in a_vals))
    three = [r[2 * a] % 3 for a in (16, 18, 19)]
    return (not bad, last, not rec_bad, not per_bad, n_period, a_period,
            three, len(A))


def check_free2A_periodic(maxM=18, N=2000):
    hits = _periodic_scan(maxM)
    counts = {M: sum(1 for h in hits if h[0] == M)
              for M in range(1, maxM + 1)}
    ok = (counts.get(16, 0) == 32
          and all(counts[M] == 0 for M in range(1, maxM + 1) if M != 16))
    Bs = {tuple(h[1]) for h in hits}
    # every surviving B has minimal period 16
    min_periods = []
    for b in Bs:
        d = next(d for d in (1, 2, 4, 8, 16) if all(b[i] == b[i % d]
                                                     for i in range(16)))
        min_periods.append(d)
    ok = ok and all(d == 16 for d in min_periods)
    # the 32 sets are one orbit under rotations and reversals
    B0 = tuple(int(x) for x in "1011000111110101")
    def rot(b):
        return b[1:] + b[:1]
    def rev(b):
        return tuple(reversed(b))
    orbit = set()
    for start in (B0, rev(B0)):
        x = start
        for _ in range(16):
            orbit.add(x)
            x = rot(x)
    ok = ok and len(orbit) == 32 and orbit == Bs
    # the explicit example is one of them
    ok = ok and B0 in Bs
    # its prefix vector satisfies the linear system
    M = 16
    b = list(B0)
    v = [1 if p in {0, 1, 2, 3, 4, 5, 11, 12, 13, 15} else 0
         for p in range(M)]
    act = _h1_active(M, b)
    ok = ok and all(
        (2 * sum(v[s] * b[(r - s) % M] for s in range(M))) % 3
        == (2 - _h1_low(b, r)) % 3 for r in act)
    # direct verification of the example
    direct = _example_period16(N=N)
    ok = ok and all(direct[:4]) and direct[4] == 48 and direct[5] == 24 \
        and sorted(direct[6]) == [0, 1, 2] and direct[7] > N // 2
    msg = ("counts=%s, orbit=%d, direct(ok,last21,rec,per48,nper,aper,vals,K)="
           "%s" % (counts, len(orbit), direct))
    return ok, msg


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
            if c == 0:
                c = (4 + 2 * eps[0]) % p  # u0(0) = 2 is a root, c != 0
            out = check_M2(p, 2, eps, c, N=81)
            flag = "ok" if ("system=True closed(C)=True" in out) else "CHECK"
            if flag != "ok":
                bad += 1
            print("   p=%-2d eps=%-7s c=%-2d : %-70s %s" % (p, eps, c, out, flag))
    assert bad == 0, f"[V1] failed on {bad} rows"
    print("   -> rows not matching 'system=True closed(C)=True':", bad)

    print("\n[V2] inverted formula (minimal period M)")
    for (p, M) in [(7, 3), (17, 4), (11, 5), (13, 6), (5, 3), (3, 4)]:
        mask = [1, 2] + [1] * (M - 2)
        ok, msg = check_inverted(p, M, mask)
        assert ok, f"[V2] failed for p={p}, M={M}: {msg}"
        print("   p=%-2d M=%d mask=%s : %-5s %s" % (p, M, mask, "PASS" if ok else "FAIL", msg))

    print("\n[V3] p | M counterexample")
    ok_sq, ok_supp, pref = check_p_divides_M()
    assert ok_sq and ok_supp, "[V3] failed"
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

    print("\n[V5] four-step proof of Theorem G (all M >= 1)")
    pairs = [(5, 4), (7, 4), (7, 6), (5, 3), (7, 5)]
    print("   (a) isometry v_r^(a) = sum_k T f(omega^k x^2) mod x^100")
    for p, M in pairs:
        ok, info = check_G4_identity(p, M, N=100)
        assert ok, f"[V5a] failed: {info}"
        print("       p=%-2d M=%d : %-5s %s"
              % (p, M, "PASS" if ok else "FAIL", info))
    print("   (b) invertibility of T^(a) when eps(j) != 0")
    for p, M in pairs:
        bad = check_G4_invertibility(p, M)
        assert not bad, f"[V5b] failed for p={p}, M={M}: {bad}"
        print("       p=%-2d M=%d : %-5s" % (p, M, "PASS" if not bad else "FAIL " + str(bad)))
    print("   (c) odd eps_hat vanish  <=>  eps(j+M/2) = eps(j)  (M even)")
    for p, M in [(5, 4), (7, 4), (7, 6)]:
        bad = check_G4_equivalence(p, M)
        assert not bad, f"[V5c] failed for p={p}, M={M}: {bad}"
        print("       p=%-2d M=%d : %-5s" % (p, M, "PASS" if not bad else "FAIL " + str(bad)))

    print("\n[V6] eventually periodic solutions of H1 (free 2A, F_3)")
    ok, msg = check_free2A_periodic()
    assert ok, f"[V6] failed: {msg}"
    print("   %-5s %s" % ("PASS" if ok else "FAIL", msg))
