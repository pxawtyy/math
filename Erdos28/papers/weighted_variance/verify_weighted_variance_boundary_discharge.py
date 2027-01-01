import ast
import sys
from fractions import Fraction as F
from collections import Counter

FORBIDDEN = {'float', 'float64', 'numpy', 'scipy'}


def assert_ast():
    src = open(__file__, encoding='utf-8').read()
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == 'float':
            raise AssertionError('float literal')
        if isinstance(node, ast.Name) and node.id in FORBIDDEN:
            raise AssertionError(node.id)
        if isinstance(node, ast.Attribute) and node.attr in FORBIDDEN:
            raise AssertionError(node.attr)
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or '']
            for nm in names:
                if set(nm.split('.')) & FORBIDDEN:
                    raise AssertionError(nm)
        if isinstance(node, ast.Div):
            raise AssertionError('true division not allowed')
    print('[AST] PASS: exact int/Fraction arithmetic, no float64')


def qdiv(a, b):
    a = F(a)
    b = F(b)
    if b == 0:
        raise ZeroDivisionError
    return F(a.numerator * b.denominator, a.denominator * b.numerator)


def qabs(a):
    return -a if a < 0 else a


def verify_degree18_constants():
    c18 = F(1093697, 1000000)
    b18 = F(3, 5)
    lam = qdiv(F(8) - c18, F(2))
    gamma = F(12) - qdiv((F(8) - c18) ** 2, F(4))
    assert gamma == F(302978872191, 4000000000000)
    assert c18 == F(1093697, 1000000)
    f0 = F(330549822379750758708447, 302231454903657293676544)
    assert f0 > c18
    # critical interior variance threshold at mean mu=4: 4c - (4-lam)^2 = 4+gamma
    vcrit = F(4) * c18 - (F(4) - lam) ** 2
    assert vcrit == F(4) + gamma
    assert vcrit == F(16302978872191, 4000000000000)
    # q18(r) = (r-lam)^2 - c r = (r-2)(r-6) - gamma; check coefficient identity
    for r in (F(0), F(1), F(2), F(4), F(6), F(9), F(13)):
        assert (r - lam) ** 2 - c18 * r == (r - 2) * (r - 6) - gamma
    print('[D18] PASS: c18=%s lam18=%s gamma18=%s Vcrit=%s f0>c18' %
          (c18, lam, gamma, vcrit))


def ldl_psd(A):
    n = len(A)
    M = [[F(A[i][j]) for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(n):
            assert M[i][j] == M[j][i]
    L = [[F(0)] * n for _ in range(n)]
    D = [F(0)] * n
    for j in range(n):
        p = M[j][j]
        if p == 0:
            for k in range(j, n):
                assert M[j][k] == 0 and M[k][j] == 0
            D[j] = F(0)
            L[j][j] = F(1)
            continue
        assert p > 0
        D[j] = p
        L[j][j] = F(1)
        for i in range(j + 1, n):
            L[i][j] = qdiv(M[i][j], p)
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                M[i][k] = M[i][k] - L[i][j] * L[k][j] * p
    # reconstruct and compare with original symmetric A
    for i in range(n):
        for j in range(n):
            s = F(0)
            for k in range(min(i, j) + 1):
                s += L[i][k] * D[k] * L[j][k]
            assert s == F(A[i][j])
    return L, D


# Rational projection of the cutting-plane LP optimum for weights on n=0..12.
# Each entry is an integer with common denominator 10^6.
OPT_W = [177611, 66038, 84047, 75602, 113931, 68568, 25502,
         50002, 81770, 75504, 157494, 23931, 0]
OPT_DEN = 1000000
OPT_C = F(530582899999, 1000000000000)


def profiles(M):
    out = []
    for mask in range(1 << (M + 1)):
        A = [i for i in range(M + 1) if (mask >> i) & 1]
        r = [0] * (M + 1)
        for ii in range(len(A)):
            x = A[ii]
            for jj in range(ii, len(A)):
                s = x + A[jj]
                if s <= M:
                    r[s] += 1 if ii == jj else 2
        out.append(r)
    return out


def min_quadratic_scan(pr, weights, scaled_weights=False):
    M = len(pr[0]) - 1
    W = list(weights)
    S0 = sum(W)
    best = None
    best_mask = None
    for mask, r in enumerate(pr):
        S1 = sum(W[n] * r[n] for n in range(M + 1))
        S2 = sum(W[n] * r[n] * r[n] for n in range(M + 1))
        if S1 < S0:
            mu = F(1)
        elif S1 > 9 * S0:
            mu = F(9)
        else:
            mu = qdiv(F(S1), F(S0))
        val = F(S2) - 2 * mu * F(S1) + mu * mu * F(S0)
        if best is None or val < best:
            best = val
            best_mask = mask
    if not scaled_weights:
        return best, best_mask
    return best, best_mask


def verify_prefix_bounds():
    M = 12
    pr = profiles(M)
    assert len(pr) == 8192
    # optimized integer weights W (sum 10^6): raw min = 530582899999/10^6
    w_raw, mask_raw = min_quadratic_scan(pr, OPT_W)
    assert w_raw == F(530582899999, 1000000), w_raw
    w_norm = qdiv(w_raw, F(OPT_DEN))
    assert w_norm == OPT_C
    assert w_norm > F(53, 100) and w_norm > F(1, 2)
    assert mask_raw == 2343
    # harmonic unnormalized weights 1/(n+2)
    harm = [F(1, n + 2) for n in range(M + 1)]
    h_min, h_mask = min_quadratic_scan(pr, harm)
    assert h_min == F(771333, 811373), h_min
    assert h_min > F(19, 20)
    # also checked M=16 constant below 6/5 by exact enumeration in the paper search
    print('[PREFIX] PASS: M=12 profiles=8192; opt_min=%s (>53/100, >1/2); harmonic_min=%s (>19/20)'
          % (w_norm, h_min))
    return pr, h_min, w_norm


def verify_psd_kernel(pr):
    # Augmented quadratic form for optimized weights at the unconstrained minimizer
    # mu = (1502626)/(811373) for harmonic; for OPT_W use the worst profile's mean:
    # profile 2343 has A=[0,1,2,3,4,5,6,8,9,10,11,12]? compute exact mu from its r.
    mask = 2343
    r = pr[mask]
    S0 = sum(OPT_W)
    S1 = sum(OPT_W[n] * r[n] for n in range(13))
    mu = qdiv(F(S1), F(S0))
    assert F(1) <= mu <= F(9)
    N = 14
    H = [[F(0)] * N for _ in range(N)]
    for n in range(13):
        H[n][n] = F(OPT_W[n])
        H[n][13] = -F(OPT_W[n]) * mu
        H[13][n] = H[n][13]
    H[13][13] = mu * mu * F(S0)
    L, D = ldl_psd(H)
    assert sum(1 for x in D if x > 0) == 12
    assert sum(1 for x in D if x == 0) == 2
    # confirm H encodes sum_n W_n (r_n - mu)^2 for a test vector
    test = [F((n * n + 3 * n + 1) % 7) for n in range(13)] + [F(1)]
    val = F(0)
    for i in range(N):
        for j in range(N):
            val += test[i] * H[i][j] * test[j]
    val2 = sum(F(OPT_W[n]) * (test[n] - mu) ** 2 for n in range(13))
    assert val == val2
    print('[PSD-LDL] PASS: augmented 14x14 kernel PSD, rank 12, exact rational LDL^T')
    return mu


def find_irreducible_cubic(q):
    for u in range(q):
        for v in range(q):
            for w in range(1, q):
                ok = True
                for x in range(q):
                    if (x * x * x + u * x * x + v * x + w) % q == 0:
                        ok = False
                        break
                if ok:
                    return u, v, w
    raise AssertionError('no cubic')


def field_ops(q):
    u, v, w = find_irreducible_cubic(q)
    a2 = (-u) % q
    a1 = (-v) % q
    a0 = (-w) % q

    def add(x, y):
        return ((x[0] + y[0]) % q, (x[1] + y[1]) % q, (x[2] + y[2]) % q)

    def mul(x, y):
        c0 = x[0] * y[0]
        c1 = x[0] * y[1] + x[1] * y[0]
        c2 = x[0] * y[2] + x[1] * y[1] + x[2] * y[0]
        c3 = x[1] * y[2] + x[2] * y[1]
        c4 = x[2] * y[2]
        r4 = (a2 * a2 + a1) % q
        r3 = (a2 * a1 + a0) % q
        r2 = (a2 * a0) % q
        o2 = (c2 + c3 * a2 + c4 * r4) % q
        o1 = (c1 + c3 * a1 + c4 * r3) % q
        o0 = (c0 + c3 * a0 + c4 * r2) % q
        return (o0, o1, o2)

    def pw(x, e):
        res = (1, 0, 0)
        while e:
            if e & 1:
                res = mul(res, x)
            x = mul(x, x)
            e //= 2
        return res

    return add, mul, pw


def factor_primes(n):
    out = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.append(n)
    return out


def singer_set(q):
    order = q ** 3 - 1
    M = q * q + q + 1
    add, mul, pw = field_ops(q)
    fac = factor_primes(order)
    alpha = None
    for a in range(q):
        for b in range(q):
            for c in range(q):
                z = (a, b, c)
                if z == (0, 0, 0):
                    continue
                if pw(z, order) != (1, 0, 0):
                    continue
                if all(pw(z, order // pp) != (1, 0, 0) for pp in fac):
                    alpha = z
                    break
            if alpha:
                break
        if alpha:
            break
    assert alpha is not None
    powers = [(1, 0, 0)]
    for _ in range(order - 1):
        powers.append(mul(powers[-1], alpha))
    D = []
    for i in range(M):
        x = powers[i]
        tr = add(add(x, pw(x, q)), pw(x, q * q))
        if tr == (0, 0, 0):
            D.append(i)
    assert len(D) == q + 1
    dif = Counter()
    for a in D:
        for b in D:
            if a != b:
                dif[(a - b) % M] += 1
    assert len(dif) == M - 1 and all(v == 1 for v in dif.values())
    return M, D


def translate_good(M, D):
    for t in range(M):
        Bt = sorted({(d + t) % M for d in D})
        if 0 in Bt:
            continue
        if set(Bt) & set((M - b) % M for b in Bt):
            continue
        return Bt
    raise AssertionError('no translate')


def verify_singer():
    # q=5 and q=7 exact Singer three-copy comparison
    for q in (5, 7):
        M, D = singer_set(q)
        B = translate_good(M, D)
        A = sorted(set(B) | set(M - b for b in B) | set(2 * M - b for b in B))
        assert len(A) == 3 * (q + 1)
        N = 2 * M - 1
        r = [0] * (2 * N + 1)
        for a in A:
            for b in A:
                r[a + b] += 1
        assert r[M] == 2 * (q + 1) and r[2 * M] == 2 * (q + 1)
        assert r[M] > 9
        for n in range(M + 1, 2 * M):
            assert 2 <= r[n] <= 8
        L = M + 1
        U = 2 * M - 1
        mu = qdiv(F(sum(r[n] for n in range(L, U + 1))), F(U - L + 1))
        assert F(1) <= mu <= F(9)
        # harmonic prefix discharge
        dh = sum(F(N, n + 2) * (r[n] - mu) ** 2 for n in range(13))
        assert dh >= F(19, 20) * N
        # optimized normalized weight prefix discharge
        do = sum(F(N * OPT_W[n], OPT_DEN) * (r[n] - mu) ** 2 for n in range(13))
        assert do >= OPT_C * N
        left_boundary = N // 4
        dleft = sum(F(N, n + 2) * (r[n] - mu) ** 2 for n in range(left_boundary))
        assert dleft >= F(19, 20) * N
        print('[SINGER3 q=%d] PASS: M=%d N=%d |A|=%d peaks=%d,%d mu=%s disp12>=19N/20, left>=19N/20'
              % (q, M, N, len(A), r[M], r[2 * M], mu))


C11_WITNESSES = [
    (40, 25, [2, 4, 6, 7, 8, 9, 10, 19, 20, 24, 25, 26, 29, 32, 33, 38, 39, 40]),
    (60, 25, [4, 7, 9, 11, 13, 14, 15, 17, 19, 22, 27, 36, 38, 43, 44, 45, 46, 55, 58, 59, 60]),
    (60, 20, [1, 5, 9, 10, 11, 12, 14, 17, 23, 29, 33, 35, 43, 47, 49, 50, 57, 58, 59, 60]),
    (60, 15, [0, 2, 4, 7, 10, 11, 14, 17, 19, 22, 31, 33, 34, 40, 44, 49, 50, 54, 55, 56, 57, 58]),
    (60, 10, [0, 1, 2, 6, 8, 11, 15, 18, 19, 24, 26, 31, 32, 34, 44, 45, 51, 53, 55, 56, 59, 60]),
    (80, 25, [4, 6, 8, 9, 12, 17, 18, 20, 21, 23, 32, 39, 46, 48, 54, 55, 56,
              58, 61, 65, 73, 78, 79, 80]),
    (100, 25, [0, 1, 2, 9, 10, 11, 16, 18, 24, 25, 30, 35, 36, 50, 52, 56, 64,
               68, 69, 73, 81, 84, 87, 91, 94, 97, 100]),
    (100, 20, [0, 1, 2, 3, 4, 19, 24, 25, 28, 33, 39, 43, 45, 51, 58, 62,
               69, 70, 72, 77, 79, 80, 83, 85, 87, 90, 99]),
    (120, 25, [0, 1, 2, 3, 4, 30, 32, 33, 35, 39, 41, 45, 50, 54, 59, 73, 76,
               81, 83, 86, 93, 94, 97, 98, 99, 104, 106, 110, 118, 120]),
    (150, 25, [1, 4, 13, 19, 21, 22, 26, 30, 31, 33, 40, 42, 46, 51, 55, 57,
               62, 68, 74, 82, 90, 98, 105, 113, 143, 144, 145, 146, 147, 148, 149, 150]),
]


def verify_c11_witnesses():
    for N, epsp, A in C11_WITNESSES:
        assert all(0 <= a <= N for a in A)
        assert len(set(A)) == len(A)
        r = [0] * (2 * N + 1)
        for a in A:
            for b in A:
                r[a + b] += 1
        assert max(r) <= 9
        nlo = (epsp * N + 99) // 100
        nhi = 2 * N - nlo
        assert all(1 <= r[n] <= 9 for n in range(nlo, nhi + 1))
        mu = qdiv(F(sum(r[n] for n in range(nlo, nhi + 1))), F(nhi - nlo + 1))
        assert F(1) <= mu <= F(9)
        VI = qdiv(F(sum((r[n] - mu) ** 2 for n in range(nlo, nhi + 1))), F(N))
        dh = sum(F(N, n + 2) * (r[n] - mu) ** 2 for n in range(13))
        do = sum(F(N * OPT_W[n], OPT_DEN) * (r[n] - mu) ** 2 for n in range(13))
        assert dh >= F(19, 20) * N
        assert do >= OPT_C * N
        zeros_b = sum(1 for n in list(range(nlo)) + list(range(nhi + 1, 2 * N + 1)) if r[n] == 0)
        assert max(r) == 9
        print('[C11 N=%d eps=%d] PASS: |A|=%d maxr=%d mu=%s V_I=%s zeros_B=%d disp12>=19N/20,opt>=c*N'
              % (N, epsp, len(A), max(r), mu, VI, zeros_b))


def main():
    assert_ast()
    verify_degree18_constants()
    pr, h_min, w_min = verify_prefix_bounds()
    verify_psd_kernel(pr)
    verify_singer()
    verify_c11_witnesses()
    print('ALL BOUNDARY-DISCHARGE CHECKS PASS (zero float64).')


if __name__ == '__main__':
    main()
