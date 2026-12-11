#!/usr/bin/env python3
"""
Verification of Theorems P1-P3 for Paper #5 §8 Item 2 (M = 2^a: M = 4, 8, ...):
block-diagonalization of C_{2^a}(eta), exhaustive M=8 rank classification,
closed-form rational resolution of (1,1,1,1,1,1,1,0) mod x^{120} in F_17[[x]],
exact nilpotent characteristic polynomial of T_O, and Step-2 backward pole survival.
"""

from itertools import product
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import GF


def verify_block_diag(M, eps, p, z):
    invM = pow(M, p - 2, p)
    ehat = [sum(eps[r] * pow(z, (-r * k) % M, p) for r in range(M)) * invM % p for k in range(M)]
    H, Q = M // 2, M // 4
    max_rk = 0
    for eta in product([1, -1], repeat=H):
        C = [[(ehat[(k - 2 * j) % M] + eta[k] * ehat[(k + H - 2 * j) % M]) % p for k in range(H)] for j in range(H)]
        for j in range(Q):
            for k in range(H):
                assert C[j + Q][k] == (eta[k] * C[j][k]) % p
        rk_full = DomainMatrix([[GF(p)(v) for v in row] for row in C], (H, H), GF(p)).rank()
        Kp = [k for k in range(H) if eta[k] == 1]
        Km = [k for k in range(H) if eta[k] == -1]
        rk_p = DomainMatrix([[GF(p)(C[j][k]) for k in Kp] for j in range(Q)], (Q, len(Kp)), GF(p)).rank() if Kp else 0
        rk_m = DomainMatrix([[GF(p)(C[j][k]) for k in Km] for j in range(Q)], (Q, len(Km)), GF(p)).rank() if Km else 0
        assert rk_full == rk_p + rk_m
        if rk_full > max_rk:
            max_rk = rk_full
    return max_rk


def main():
    print("=========================================================================")
    print("AUDIT [P1]-[P5]: PAPER #5 §8 ITEM 2 — M = 2^a (M = 4, 8, ...)")
    print("=========================================================================")

    p, zeta = 17, 2
    assert pow(zeta, 4, p) == p - 1 and pow(zeta, 8, p) == 1

    # [P1] Exact block-diagonalization and 7/8 rank drop
    assert verify_block_diag(4, (1, 1, 1, 0), 5, 2) == 2
    assert verify_block_diag(4, (1, 1, 4, 4), 5, 2) == 1
    assert verify_block_diag(8, (1, 1, 1, 1, 1, 1, 1, 0), 17, 2) == 3
    assert verify_block_diag(8, (1, 2, 3, 4, 5, 6, 7, 8), 17, 2) == 4
    print("[P1] PASS: Block-diagonalization C_{2^a}(eta) = B_+ (+) B_- exact; M=8 (1,1,1,1,1,1,1,0) exact 7/8!")

    # [P2] Exhaustive classification of all 240 primitive {0,1} patterns in M = 8
    counts = {}
    for eps in product([0, 1], repeat=8):
        if sum(eps) == 0 or all(eps[r] == eps[r + 4] for r in range(4)):
            continue
        mr = verify_block_diag(8, eps, 17, 2)
        counts[mr] = counts.get(mr, 0) + 1
    assert counts == {1: 8, 2: 48, 3: 112, 4: 72}
    print(f"[P2] PASS: Exhaustive M=8 primitive {{0,1}} classification (240 patterns): {counts}!")

    # [P3] Formal power series verification of closed-form f_7(x^2) mod x^{120} in F_17[[x]]
    N_ser = 120
    eps_8 = (1, 1, 1, 1, 1, 1, 1, 0)
    a = [0] * N_ser
    a[0] = 1
    inv2 = pow(2, p - 2, p)
    for n in range(1, N_ser):
        s = sum(a[k] * a[n - k] for k in range(1, n)) % p
        t = (eps_8[(n // 2) % 8] * a[n // 2]) % p if n % 2 == 0 else 0
        a[n] = ((1 - s - t) * inv2) % p

    def smul(u, v):
        out = [0] * N_ser
        for i in range(N_ser):
            ui = u[i]
            if ui == 0:
                continue
            for j in range(N_ser - i):
                out[i + j] = (out[i + j] + ui * v[j]) % p
        return out

    sadd = lambda u, v: [(u[i] + v[i]) % p for i in range(N_ser)]
    ssub = lambda u, v: [(u[i] - v[i]) % p for i in range(N_ser)]
    sscl = lambda u, c: [(u[i] * c) % p for i in range(N_ser)]

    R_base = [2] + [1] * (N_ser - 1)
    F = [[(a[n] * pow(zeta, (j * n) % 8, p)) % p for n in range(N_ser)] for j in range(4)]
    R = [[(R_base[n] * pow(zeta, (j * n) % 8, p)) % p for n in range(N_ser)] for j in range(4)]
    g = [ssub(R[j], smul(F[j], F[j])) for j in range(4)]

    f7_sq = [0] * N_ser
    for n in range(7, N_ser // 2, 8):
        f7_sq[2 * n] = a[n]
    D0_sq = [0] * N_ser
    D1_sq = [0] * N_ser
    i_17 = pow(zeta, 2, p)
    for n in range(1, N_ser // 2, 2):
        D0_sq[2 * n] = 2
        D1_sq[2 * n] = (2 * pow(i_17, n % 4, p)) % p

    assert smul(sscl(sadd(g[0], g[2]), 2), f7_sq) == ssub(D0_sq, ssub(smul(g[0], g[0]), smul(g[2], g[2])))
    assert smul(sscl(sadd(g[1], g[3]), (2 * i_17) % p), f7_sq) == ssub(ssub(smul(g[1], g[1]), smul(g[3], g[3])), D1_sq)
    print(f"[P3] PASS (F_17[[x]] mod x^{N_ser}): BOTH closed-form rational identities for f_7(x^2) ZERO RESIDUAL!")

    # [P4] Exact nilpotent characteristic polynomial of T_O
    lam = sp.Symbol("lam")
    for M, eps, L, pp, zz in [(4, (1, 1, 1, 0), 3, 5, 2), (4, (0, 1, 1, 1), 3, 5, 2), (8, eps_8, 2, 17, 2)]:
        invM = pow(M, pp - 2, pp)
        ehat = [sum(eps[r] * pow(zz, (-r * k) % M, pp) for r in range(M)) * invM % pp for k in range(M)]
        dim = M * L
        T_mat = sp.zeros(dim, dim)
        for j in range(M):
            for i in range(L):
                for k in range(M):
                    T_mat[j * L + i, k * L + ((i + 1) % L)] = ehat[(k - 2 * j) % M]
        cp = sp.Poly(T_mat.charpoly(lam).as_expr(), lam, modulus=pp)
        expected = sp.Poly(lam ** ((M - 1) * L) * (lam**L - pow(eps[0], L, pp)), lam, modulus=pp)
        assert cp == expected
    print("[P4] PASS (SymPy GF(p)): Exact charpoly chi_{T_O}(lam) = lam^{(2^a-1)L}(lam^L - eps_0^L) verified!")

    # [P5] Step-2 backward pole survival for M = 8, (1,1,1,1,1,1,1,0): 0/256 dead sign branches
    nr = 3
    def sqrt2(val):
        val %= p
        if val == 0:
            return (0, 0)
        for r in range(1, p):
            if (r * r) % p == val:
                return (r, 0)
        b2 = (val * pow(nr, p - 2, p)) % p
        for r in range(1, p):
            if (r * r) % p == b2:
                return (0, r)
        raise RuntimeError

    inv8 = pow(8, p - 2, p)
    ehat8 = [sum(eps_8[r] * pow(zeta, (-r * k) % 8, p) for r in range(8)) * inv8 % p for k in range(8)]
    L1 = [ehat8[(-2 * j) % 8] for j in range(4)]
    ys = [sqrt2((-L1[j]) % p) for j in range(4)]
    dead = 0
    for signs in product([1, -1], repeat=8):
        c1 = [((signs[j] * ys[j % 4][0]) % p, (signs[j] * ys[j % 4][1]) % p) for j in range(8)]
        if all(
            (sum(ehat8[(k - 2 * m) % 8] * c1[k][0] for k in range(8)) % p == 0
             and sum(ehat8[(k - 2 * m) % 8] * c1[k][1] for k in range(8)) % p == 0)
            for m in range(4)
        ):
            dead += 1
    assert dead == 0
    print("[P5] PASS (F_{17^2}): M=8 (1,1,1,1,1,1,1,0) backward pole survival at Step 2: 0/256 dead sign branches!")
    print("=========================================================================")
    print("ALL 5 AUDIT PILLARS [P1]-[P5] PASSED!")
    print("=========================================================================")


if __name__ == "__main__":
    main()
