"""
Audit script for Paper #3:
  "Full Algebraic Independence and Mahler Transcendence for Additive Bases
   over F_p"

The script checks:
  (1) the CRT isolation lemma (randomised, 200 trials);
  (2) the polynomial identities f(x^{2^a}) = G_a(x,f) and
      f(x^{2^a p^b}) = G_a(x,f)^{p^b};
  (3) absence of k-Mahler relations for f (full column rank) over F_p;
  (4) algebraic independence of (f(x), f(x^u2), f(x^u3)) up to total
      degree 3 with coefficient polynomials of degree <= 8;
  (5) the p = 5 multi-pole instance (poles of multiplicative orders 1, 2, 4);
  (6) the same for the Erdos--Turan congruence f^2 + 2 f(x^2) = 2/(1-x).

All ranks are computed by exact Gaussian elimination over F_p.
"""

import random

print("=" * 78)
print("AUDIT SCRIPT FOR PAPER #3 (MODULAR MAHLER THEORY)")
print("=" * 78)

# ----------------------------------------------------------------------
# 1. CRT ISOLATION LEMMA  (Lemma 3.1)
# ----------------------------------------------------------------------
def order_solution(n, A, u):
    """Solve u x = A/n in Q/Z; return the order of the solution of maximal
    order.  Requires gcd(A,n)=1 and gcd(u,p)=1 (p irrelevant here)."""
    for k in range(u):
        num = A + k * n
        if num == 0:
            continue
        from math import gcd
        if gcd(num, n * u) == 1:
            return n * u
    return None

def crt_test(trials=200, seed=7):
    from math import gcd
    random.seed(seed)
    primes = [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
    ok = 0
    for _ in range(trials):
        p = random.choice(primes)
        # n coprime to p, arbitrary odd/even
        while True:
            n = random.randint(1, 500)
            if gcd(n, p) == 1:
                break
        while True:
            u = random.randint(1, 40)
            if gcd(u, 2 * p) == 1:
                break
        A = random.randrange(n)
        while gcd(A, n) != 1:
            A = random.randrange(n)
        got = order_solution(n, A, u)
        assert got == n * u, (p, n, A, u, got)
        ok += 1
    return ok

n_ok = crt_test()
print(f"[PASS] 1. CRT isolation: {n_ok}/200 random trials give a root of order n*u")

# ----------------------------------------------------------------------
# Series arithmetic over F_p
# ----------------------------------------------------------------------
def mul(a, b, N, p):
    c = [0] * N
    for i, ai in enumerate(a[:N]):
        if ai % p:
            for j in range(min(len(b), N - i)):
                c[i + j] = (c[i + j] + ai * b[j]) % p
    return c

def comp(a, k, N, p):
    c = [0] * N
    for i, ai in enumerate(a[:N]):
        if k * i < N:
            c[k * i] = ai % p
    return c

def shift(a, s, N, p):
    c = [0] * N
    for i in range(N - s):
        c[i + s] = a[i] % p
    return c

def build(eps, R, N, p):
    """f^2 + eps f(x^2) = R over F_p; R is a list of coefficients."""
    roots = [t for t in range(p) if (t * t + eps * t - R[0]) % p == 0]
    assert roots, (p, eps, R[0])
    f = [0] * N
    f[0] = roots[0]
    inv = pow((2 * f[0]) % p, -1, p)
    for n in range(1, N):
        s = sum(f[j] * f[n - j] for j in range(1, n)) % p
        if n % 2 == 0:
            s = (s + eps * f[n // 2]) % p
        f[n] = ((R[n] - s) * inv) % p
    return f

def rank_mod(A, p):
    """Rank of a matrix (list of rows) over F_p."""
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

def pow_ser(a, e, N, p):
    res = [0] * N
    res[0] = 1
    base = [x % p for x in a[:N]]
    while e > 0:
        if e & 1:
            res = mul(res, base, N, p)
        e >>= 1
        if e:
            base = mul(base, base, N, p)
    return res

def mahler_rank(f, k, N, p, B=12):
    """Columns: x^d * 1 and x^d * f(x^{k^j}) for all j with k^j < N and 0<=d<=B."""
    J = 0
    while k ** (J + 1) < N:
        J += 1
    one = [1] + [0] * (N - 1)
    shifts = [one] + [comp(f, k ** j, N, p) for j in range(J + 1)]
    cols = []
    for g in shifts:
        for d in range(B + 1):
            cols.append(shift(g, d, N, p))
    rows = [[cols[c][n] for c in range(len(cols))] for n in range(N)]
    return rank_mod(rows, p), len(cols)

print()
print("[INFO] k-Mahler rank tests (full rank = no nontrivial relation).")
for p, eps, name in [(3, 1, "p=3, R=2/(1-x)")]:
    N = 600
    R = [2 % p] * N
    f = build(eps, R, N, p)
    for k in [2, 3, 4, 5, 6, 7, 9, 10]:
        r, c = mahler_rank(f, k, N, p)
        assert r == c, (k, r, c)
        print(f"  {name}: k={k:2d}: rank {r}/{c}")
print("[PASS] 2. no k-Mahler relation for any tested k")

# f(x^{2^a}) = G_a(x,f),  f(x^{2^a p^b}) = G_a(x,f)^{p^b}
p, N = 3, 400
R = [2 % p] * N
f = build(1, R, N, p)
g = [f]
for a in range(1, 5):
    Ra = comp(R, 2 ** (a - 1), N, p)
    sq = mul(g[-1], g[-1], N, p)
    g.append([(pow(1, -1, p) * (Ra[n] - sq[n])) % p for n in range(N)])
assert all(comp(f, 2 ** a, N, p) == g[a] for a in range(1, 5))
for a in range(0, 4):
    for b in range(0, 3):
        assert pow_ser(g[a], p ** b, N, p) == comp(f, (2 ** a) * (p ** b), N, p)
print("[PASS] 3. f(x^{2^a})=G_a(x,f) and f(x^{2^a p^b})=G_a(x,f)^{p^b}")

# ----------------------------------------------------------------------
# Algebraic independence test
# ----------------------------------------------------------------------
def algind_rank(f, us, N, p, deg=3, B=8):
    Ys = [comp(f, u, N, p) for u in us]
    # monomials of total degree <= deg
    monomials = []
    def rec(i, remaining, cur):
        if i == len(Ys):
            monomials.append(tuple(cur))
            return
        for e in range(remaining + 1):
            cur.append(e)
            rec(i + 1, remaining - e, cur)
            cur.pop()
    rec(0, deg, [])
    # build monomial series
    ser = []
    for exps in monomials:
        h = [0] * N
        h[0] = 1
        for u, e in zip(us, exps):
            for _ in range(e):
                h = mul(h, comp(f, u, N, p), N, p)
        ser.append(h)
    cols = []
    for h in ser:
        for d in range(B + 1):
            cols.append(shift(h, d, N, p))
    rows = [[cols[c][n] for c in range(len(cols))] for n in range(N)]
    return rank_mod(rows, p), len(cols)

p, N = 3, 600
R = [2 % p] * N
f = build(1, R, N, p)
r, c = algind_rank(f, [1, 5, 7], N, p, deg=3, B=8)
assert r == c, (r, c)
print(f"[PASS] 4. algebraic independence of (f(x),f(x^5),f(x^7)): rank {r}/{c}")

# ----------------------------------------------------------------------
# p = 5 multi-pole instance
# ----------------------------------------------------------------------
p, N = 5, 300
# R = 1/(1-x) + 1/(1+x) + 1/(1-2x); coefficients 1 + (-1)^n + 2^n mod 5
R = [(1 + ((-1) ** n) + pow(2, n, p)) % p for n in range(N)]
eps = None
for e in range(1, p):
    if any((t * t + e * t - R[0]) % p == 0 for t in range(p)) and (2 * [t for t in range(p) if (t * t + e * t - R[0]) % p == 0][0]) % p:
        eps = e
        break
assert eps is not None
f = build(eps, R, N, p)
print(f"[INFO] p=5 multi-pole: eps={eps}, poles 1, -1, 1/2 (orders 1, 2, 4)")
for k in [3, 6, 7]:
    r, c = mahler_rank(f, k, N, p, B=12)
    assert r == c, (k, r, c)
    print(f"  p=5: k={k}: rank {r}/{c}")
r, c = algind_rank(f, [1, 3, 7], N, p, deg=3, B=8)
assert r == c, (r, c)
print(f"[PASS] 5. p=5 multi-pole: algebraic independence rank {r}/{c}")

# ----------------------------------------------------------------------
# Erdos--Turan congruence, p = 3, c = 0  (eps = 2)
# ----------------------------------------------------------------------
p, N = 3, 600
R = [2 % p] * N
f = build(2, R, N, p)
for k in [2, 5, 10]:
    r, c = mahler_rank(f, k, N, p)
    assert r == c, (k, r, c)
    print(f"  p=3, eps=2: k={k}: rank {r}/{c}")
print("[PASS] 6. eps=2 instance (c=0 congruence) is non-k-Mahler")

print("\nALL AUDITS PASSED (exact arithmetic over F_p).")
