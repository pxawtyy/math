"""
Extra audits for the Paper #5 package.

[A] M = 3 over F_5: for each of the 7 nonempty support patterns (eps = 1 on the
    support, 0 elsewhere) solve f and test whether f is 2-Mahler / 3-Mahler
    (rank of the linear system f(x^k) relations).  Full rank = no relation.

[B] M = 2 mixed eps = (1,0): Hasse-Schmidt derivatives D^{[m]}u, m = 0..3,
    independence over F_3(y) by a bounded-degree linear system.

[C] structural dump of the reducible 3x3 classes with rho = sqrt(3).
"""

import itertools
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_paper5 import solve_f, inv_series, mul

# ---------------------------------------------------------------------------
# linear algebra over F_p
# ---------------------------------------------------------------------------


def rank_mod(rows, p):
    mat = [r[:] for r in rows]
    nrow = len(mat)
    ncol = len(mat[0]) if nrow else 0
    pr = 0
    for col in range(ncol):
        piv = None
        for r in range(pr, nrow):
            if mat[r][col] % p:
                piv = r
                break
        if piv is None:
            continue
        mat[pr], mat[piv] = mat[piv], mat[pr]
        inv = pow(mat[pr][col] % p, p - 2, p)
        mat[pr] = [(inv * x) % p for x in mat[pr]]
        for r in range(pr + 1, nrow):
            if mat[r][col] % p:
                f = mat[r][col]
                mat[r] = [(mat[r][c] - f * mat[pr][c]) % p for c in range(ncol)]
        pr += 1
        if pr == nrow:
            break
    return pr


def mahler_rank(f, p, k, N, J, B):
    """rank of { f(x^{k^j}) : 0<=j<=J } over F_p(x), deg_x <= B, mod x^N."""
    cols = [(j, b) for j in range(J + 1) for b in range(B + 1)]
    rows = []
    for n in range(N):
        row = []
        for (j, b) in cols:
            m = n - b
            if m < 0 or m % (k ** j) != 0:
                row.append(0)
            else:
                idx = m // (k ** j)
                row.append(f[idx] if idx < len(f) else 0)
        rows.append(row)
    return rank_mod(rows, p), len(cols)


def run_M3():
    p = 5
    M = 3
    N = 300
    c = 1
    print("[A] M = 3, p = 5, c = 1, 7 support patterns")
    for mask in range(1, 8):
        eps = [1 if (mask >> j) & 1 else 0 for j in range(3)]
        f = solve_f(p, M, eps, c, N)
        if f is None:
            print("   eps=%s : no root in F_5" % eps)
            continue
        line = "   eps=%s :" % (eps,)
        for k in (2, 3):
            J = 0
            while k ** (J + 1) < N // 2:
                J += 1
            r, ncol = mahler_rank(f, p, k, N - 30, J, 2)
            line += "  k=%d rank %d/%d%s" % (k, r, ncol, "" if r == ncol else "  <-- RELATION")
        print(line)


# ---------------------------------------------------------------------------
# [B] Hasse-Schmidt independence
# ---------------------------------------------------------------------------


def binom_mod(n, m, p):
    if m < 0 or m > n:
        return 0
    import math
    return math.comb(n, m) % p


def hasse(u, m, p):
    """D^{[m]} u from the series u."""
    out = [0] * (len(u) - m)
    for n in range(m, len(u)):
        out[n - m] = u[n] * binom_mod(n, m, p) % p
    return out


def mul_trunc(a, b, N, p):
    out = [0] * N
    for i, ai in enumerate(a):
        if not ai or i >= N:
            continue
        for j in range(min(len(b), N - i)):
            if b[j]:
                out[i + j] = (out[i + j] + ai * b[j]) % p
    return out


def hs_independence(p, u, D, B, N):
    """rank of { y^b prod_{i=0}^D (D^{[i]}u)^{e_i} : sum e_i <= D, b <= B } mod y^N."""
    assert N <= len(u) - D, f"N={N} exceeds valid derivative length {len(u) - D}"
    H = [hasse(u, m, p)[:N] for m in range(D + 1)]
    # monomials
    series = []

    def rec(i, remaining, cur):
        if i == D + 1:
            for b in range(B + 1):
                s = [0] * N
                for n in range(N - b):
                    s[n + b] = cur[n]
                series.append(s)
            return
        # exponent of H[i]
        for e in range(remaining + 1):
            if e == 0:
                rec(i + 1, remaining, cur)
            else:
                nxt = mul_trunc(cur, H[i], N, p)
                for _ in range(e - 1):
                    nxt = mul_trunc(nxt, H[i], N, p)
                rec(i + 1, remaining - e, nxt)

    rec(0, D, [1] + [0] * (N - 1))
    ncol = len(series)
    rows = [[series[c][n] for c in range(ncol)] for n in range(N)]
    return rank_mod(rows, p), ncol


def run_hs():
    p = 3
    M = 2
    N = 1200
    f = solve_f(p, M, [1, 0], 2, N)
    Mh = N // 2
    u = [f[2 * i] if 2 * i <= N else 0 for i in range(Mh + 1)]
    # refresh: need full coefficient list
    u = [f[2 * i] for i in range(Mh + 1)]
    print("\n[B] M = 2, eps = (1,0), p = 3: Hasse-Schmidt independence")
    print("    u =", u[:16])
    for (D, B) in [(1, 8), (2, 6), (2, 10), (3, 4), (3, 6), (4, 3)]:
        N_valid = len(u) - D
        r, ncol = hs_independence(p, u, D, B, N_valid)
        print("    deg <= %d, deg_y <= %-2d (N=%d) : rank %d/%d %s"
              % (D, B, N_valid, r, ncol, "FULL -> independent" if r == ncol else "RELATION"))


# ---------------------------------------------------------------------------
# [C] structure of the reducible 3x3 classes
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    run_M3()
    run_hs()
