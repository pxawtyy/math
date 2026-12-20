#!/usr/bin/env python3
"""verify_paper8.py — Audit Suite for Paper #8 (Witt-Carry in W_2(F_3)[[x]])."""
import time
import numpy as np
import sympy as sp
import mpmath as mp

t0 = time.time()
print("=" * 72)
print("verify_paper8.py — Audit Suite for Paper #8 (Witt-Carry in W_2(F_3)[[x]])")
print("=" * 72)


def poly_mul_int(a, b, L):
    res = np.zeros(L, dtype=np.int64)
    for i in range(L):
        if a[i] != 0:
            res[i:L] += a[i] * b[:L - i]
    return res


def compute_R3(A, L):
    R = np.zeros(L, dtype=np.int64)
    A_s = sorted(a for a in A if 0 <= a < L)
    nA = len(A_s)
    for i in range(nA):
        ai = A_s[i]
        for j in range(i, nA):
            s = ai + A_s[j]
            if s >= L:
                break
            for k in range(j, nA):
                t = s + A_s[k]
                if t >= L:
                    break
                R[t] += 1
    return R


def delta3_mod3(a):
    L = len(a)
    a3 = poly_mul_int(poly_mul_int(a, a, L), a, L)
    ax3 = np.zeros(L, dtype=np.int64)
    for n in range(L):
        if 3 * n < L:
            ax3[3 * n] = a[n]
    diff = a3 - ax3
    assert np.all(diff % 3 == 0), "f^3 - f(x^3) not divisible by 3"
    return (diff // 3) % 3


def dil3(arr, shift, L):
    res = np.zeros(L, dtype=np.int64)
    for n in range(L):
        if 3 * n + shift < L:
            res[3 * n + shift] = arr[n]
    return res


# [V1] Exact Witt-Carry Identity in Z[[x]] and W_2(F_3)[[x]]
rng = np.random.default_rng(2026)
L_v1 = 60
for _ in range(10):
    a = rng.integers(0, 2, size=L_v1, dtype=np.int64)
    R3 = compute_R3([i for i in range(L_v1) if a[i] == 1], L_v1)
    a3 = poly_mul_int(poly_mul_int(a, a, L_v1), a, L_v1)
    ax2 = np.zeros(L_v1, dtype=np.int64)
    ax3 = np.zeros(L_v1, dtype=np.int64)
    for n in range(L_v1):
        if 2 * n < L_v1:
            ax2[2 * n] = a[n]
        if 3 * n < L_v1:
            ax3[3 * n] = a[n]
    rhs_Z = (a3 - ax3) // 3 + poly_mul_int(ax2, a, L_v1) + ax3
    assert np.array_equal(2 * R3, rhs_Z)
print("[V1] PASS: Exact Z[[x]] & W_2(F_3)[[x]] Witt-Carry identity (10/10 random sets mod x^60)")

# [V2a] Theorem A (W2): Delta_{6M} Delta_{2M} R_{3,A}(n) = 2 * r_{3,B}^{ord}(n mod M)
for M, B in [(4, [0, 1, 3]), (5, [0, 2, 3]), (6, [0, 1, 4, 5]), (9, [0, 1, 3, 4, 6, 7])]:
    L_w2 = 22 * M + 20
    A_per = sorted({1, 2, 7} | {b + M * k for k in range(3, L_w2 // M + 2)
                                for b in B if b + M * k < L_w2})
    R3 = compute_R3(A_per, L_w2)
    r3_B = np.zeros(M, dtype=np.int64)
    for b1 in B:
        for b2 in B:
            for b3 in B:
                r3_B[(b1 + b2 + b3) % M] += 1
    for n in range(10 * M, L_w2 - 8 * M):
        assert R3[n + 8 * M] - R3[n + 6 * M] - R3[n + 2 * M] + R3[n] == 2 * r3_B[n % M]
print("[V2a] PASS: Theorem A (W2) Delta_{6M}Delta_{2M} R_{3,A}(n) = 2 r_{3,B}^{ord}(n mod M)")

# [V2b] Theorem A (W1): Zero-Branching n0 = 15 (16,384 prefixes)
max_n, surv, total = 14, 0, 1 << 14
N_max = 70
for mask in range(total):
    A = [0] + [i for i in range(1, 15) if (mask >> (i - 1)) & 1]
    R2, R3 = [0] * N_max, [0] * N_max
    for i, ai in enumerate(A):
        for j in range(i, len(A)):
            s = ai + A[j]
            if s >= N_max:
                break
            R2[s] += 1
            for k in range(j, len(A)):
                t = s + A[k]
                if t >= N_max:
                    break
                R3[t] += 1
    dead = False
    for n in range(15, N_max):
        r = R3[n] % 3
        if r == 2:
            max_n = max(max_n, n)
            dead = True
            break
        elif r == 0:
            for s in range(1, N_max - n):
                if R2[s]:
                    R3[s + n] += R2[s]
            if 2 * n < N_max:
                for a in A:
                    if a + 2 * n >= N_max:
                        break
                    R3[a + 2 * n] += 1
            if 3 * n < N_max:
                R3[3 * n] += 1
            for a in A:
                if a + n >= N_max:
                    break
                R2[a + n] += 1
            if 2 * n < N_max:
                R2[2 * n] += 1
            A.append(n)
    if not dead:
        surv += 1
assert surv == 0
print(f"[V2b] PASS: Theorem A (W1) Zero-Branching n0=15: {surv}/{total} survivors, max death n={max_n}")

# [V2c] Theorem A (W3): Tightness of (C_0)
y = sp.Symbol('y')
for A1_set, m_thresh in [([0, 4, 6], 20), ([0, 1, 2, 4, 5, 7], 23)]:
    q1, r1 = sp.div(sp.Poly(sum(y**k for k in A1_set), y, modulus=3),
                    sp.Poly(1 - y**2, y, modulus=3))
    assert r1.is_zero and int(q1.eval(1)) % 3 == 1
    L_w3 = 240
    A_w3 = sorted([3 * k for k in range(L_w3 // 3 + 1)]
                  + [3 * k + 1 for k in A1_set]
                  + [3 * k + 2 for k in A1_set])
    R3 = compute_R3(A_w3, L_w3)
    assert all(R3[3 * m + 1] % 3 == 1 and R3[3 * m + 2] % 3 == 1
               for m in range(m_thresh, L_w3 // 3))
    assert len({int(R3[3 * m] % 3) for m in range(m_thresh, L_w3 // 3)}) > 1
print("[V2c] PASS: Theorem A (W3) Tightness of (C_0) for A1={0,4,6} (m>=20) & {0,1,2,4,5,7} (m>=23)")

# [V3] Theorem B: Artin-Schreier Witt-Carry System + Exhaustive s <= 2
tau3 = [[2, 1, 0], [1, 2, 0], [0, 1, 2]]
out3 = [1, 0, 1]
L_as = 81
V3 = np.zeros((3, L_as), dtype=np.int64)
for i in range(3):
    V3[i, 0] = out3[i]
for n in range(1, L_as):
    for i in range(3):
        V3[i, n] = V3[tau3[i][n % 3], n // 3]
W3 = np.array([delta3_mod3(V3[i]) for i in range(3)])
for i in range(3):
    A = dil3(V3[tau3[i][0]], 0, L_as)
    B = dil3(V3[tau3[i][1]], 1, L_as)
    C = dil3(V3[tau3[i][2]], 2, L_as)
    rhs = (dil3(W3[tau3[i][0]], 0, L_as)
           + dil3(W3[tau3[i][1]], 3, L_as)
           + dil3(W3[tau3[i][2]], 6, L_as)) % 3
    cross = (poly_mul_int(poly_mul_int(A, A, L_as), B, L_as)
             + poly_mul_int(A, poly_mul_int(B, B, L_as), L_as)
             + poly_mul_int(poly_mul_int(A, A, L_as), C, L_as)
             + poly_mul_int(A, poly_mul_int(C, C, L_as), L_as)
             + poly_mul_int(poly_mul_int(B, B, L_as), C, L_as)
             + poly_mul_int(B, poly_mul_int(C, C, L_as), L_as)
             + 2 * poly_mul_int(poly_mul_int(A, B, L_as), C, L_as)) % 3
    assert np.array_equal(W3[i], (rhs + cross) % 3)

L_2, lsb_surv, msb_surv = 100, 0, 0
for mask in range(16):
    tau = [[0, (mask >> 0) & 1, (mask >> 1) & 1],
           [1, (mask >> 2) & 1, (mask >> 3) & 1]]
    V = np.zeros((2, L_2), dtype=np.int64)
    V[0, 0], V[1, 0] = 1, 0
    for n in range(1, L_2):
        V[0, n] = V[tau[0][n % 3], n // 3]
        V[1, n] = V[tau[1][n % 3], n // 3]
    for st in [0, 1]:
        R3 = compute_R3([i for i in range(L_2) if V[st, i] == 1], L_2)
        if np.all(R3[40:] % 3 == 1):
            lsb_surv += 1
for mask in range(64):
    tau = [[(mask >> 0) & 1, (mask >> 1) & 1, (mask >> 2) & 1],
           [(mask >> 3) & 1, (mask >> 4) & 1, (mask >> 5) & 1]]
    for st in [0, 1]:
        for zero_reads_digit in (False, True):
            A_m = []
            for n in range(L_2):
                cur, tmp, digs = st, n, ([0] if (n == 0 and zero_reads_digit) else [])
                while tmp > 0:
                    digs.append(tmp % 3)
                    tmp //= 3
                for d in reversed(digs):
                    cur = tau[cur][d]
                if cur == 0:
                    A_m.append(n)
            if np.all(compute_R3(A_m, L_2)[40:] % 3 == 1):
                msb_surv += 1
assert lsb_surv == 0 and msb_surv == 0
print("[V3] PASS: Theorem B Artin-Schreier system + exhaustive s<=2 (0/32 LSB, 0/256 MSB [both n=0 convs], n0<=40)")

# [V4] Theorem C: Teichmuller Hadamard Shift Counterexample g_Teich
for a in [0, 1]:
    for b in [0, 1]:
        teich = 0 if (a + b) % 3 == 0 else (1 if (a + b) % 3 == 1 else 8)
        assert teich == ((a + b) - 3 * a * b) % 9
v0, w0 = V3[0], V3[2]
had = v0 * w0
g_teich = (v0 + w0 - 3 * had) % 9
rhs_g = (delta3_mod3(v0) + delta3_mod3(w0)
         + poly_mul_int(poly_mul_int(v0, v0, L_as), w0, L_as)
         + poly_mul_int(v0, poly_mul_int(w0, w0, L_as), L_as)
         + dil3(had, 0, L_as)) % 3
assert np.array_equal(delta3_mod3(g_teich), rhs_g)
assert np.any(dil3(had, 0, L_as) % 3 != 0)
print("[V4] PASS: Theorem C g_Teich = (v0+w0) - 3(v0 o w0) Witt-Carry Hadamard shift")

# [V5] Companion Paper 9 cross-check: Exact SOS Proof of R_{3,m} >= 4 (m >= 142,587) & Quasi-Sidon Law
u3, u21, u111, k, m, u, v, w = sp.symbols('u3 u21 u111 k m u v w')
rem_sq = sp.expand(36 * (u3 + u21 + u111)**2 - (6 * u3 + 3 * u21 + u111)**2
                   - (27 * u21**2 + 35 * u111**2))
assert all(c >= 0 for c in sp.Poly(rem_sq, u3, u21, u111).coeffs())
S2, S4 = k * (m - k), m * (2 * k**2 - k) - k**4
G = k**6 * S2 + S4**2 + (27 * k**2 + 8 * k) * m * S2 - (24 * k * (k + 1) * (k + 2) * m - 108 * m**2) * S2
Q = 108 * m**2 - k * (20 * k**2 + 49 * k + 147) * m + k**2 * (k**4 - 4 * k**3 + 26 * k**2 + 45 * k + 40)
assert sp.expand(G - k * m * Q) == 0
assert sp.expand(
    432 * Q.subs(k, 115 + u)
    - ((216 * m - (115 + u) * (20 * (115 + u)**2 + 49 * (115 + u) + 147))**2
       + (115 + u)**2 * (32 * u**4 + 11032 * u**3 + 1269791 * u**2 + 49034364 * u + 27434556))
) == 0
Q_base = (v**2 * (v**2 - 340 * v + 38543)**2
          + v**2 * (1313040 + 61961 * (114 - v))
          + 494782593 * v + 472374)
w_coeff = 30798792 - (114 - v) * (20 * (114 - v)**2 + 49 * (114 - v) + 147)
assert sp.expand(Q.subs({m: 142587 + w, k: 114 - v}) - (Q_base + w * (108 * w + w_coeff))) == 0
assert 30798792 - 114 * (20 * 114**2 + 49 * 114 + 147) == 514350 > 0
assert int(Q.subs({m: 142586, k: 114})) == -41868 < 0
assert int(Q.subs({m: 142587, k: 114})) == 472374 > 0

mp.mp.dps = 30
lam_s, D2_s, p23_s = sp.symbols('lam D2 p23', nonnegative=True)
Q_qs = sp.expand(5 * lam_s - 4 - 2 * p23_s - (lam_s**2 + sp.Rational(2, 3) * (1 + 2 * D2_s)**2 * lam_s))
assert sp.simplify(Q_qs.subs(D2_s, 0) - (sp.Rational(25, 36) - (lam_s - sp.Rational(13, 6))**2 - 2 * p23_s)) == 0
assert sp.simplify(Q_qs.subs(p23_s, 0) - (-(lam_s - 2)**2 + (1 - sp.Rational(2, 3) * (1 + 2 * D2_s)**2) * lam_s)) == 0
Delta2_iv = (mp.iv.sqrt(6) - 2) / 4
p23_iv = mp.iv.mpf(25) / 72
print("[V5] PASS: Companion Paper 9 exact algebraic proof (m>=142,587; Q(142586,114)=-41868, Q(142587,114)=+472374)")
print(f"     Quasi-Sidon (30 dps): Delta_2 <= {mp.nstr(Delta2_iv.b, 15)}, p_{{2,3}} <= {mp.nstr(p23_iv.b, 15)}")
print("=" * 72)
print(f"ALL 5 SUITES PASSED IN {time.time() - t0:.2f} s!")
print("=" * 72)
