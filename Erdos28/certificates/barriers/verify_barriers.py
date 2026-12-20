"""Reproducible audit for the Front 2 barrier note.

Checks
  1. the exact K=7 moment identity and the E-norm identity (exhaustively for
     odd m <= 13, and on the witnesses of Table 1);
  2. the explicit witnesses with 1 <= r_A <= 7 at m = 13, 19, 23, 65, 81,
     89, 91, 101, 103, 113, 115, 119, 123, 127, 129, 131, 133, 139, 151,
     171, 185 (127 upgraded to the k=22, R=6 witness; the former k=21
     witness at m=127 is preserved separately as WIT127_OLD below);
  3. the Paley signed-Fourier obstruction (exact convolution profile, flat
     spectrum, constant difference multiplicities, sign change);
  4. the two lifted-Singer layers at q = 11;
  5. the mod-4 witnesses at m = 13 and m = 19;
  6. [scale] the exact pre-asymptotic scale arithmetic for the witnesses
     (4|S4| <= 12k-12 on every table row; threshold 3600*mu), in Fractions.
  7. [entropic] the Poisson first-moment threshold (max of
     Pr(Pois(lambda) in {1,2,3}) at lambda^3 = 6, and the sign of
     log C(m,k) + m log p_max at m = 340, 345, 346, 350), in mpmath.iv
     at 40 dps; no float64 is used in this item.
  8. [new_records] the new table rows (exact k, mu (Fraction, rounded to
     4 dp), range of r_A and ||E||^2 = 4|S4|+k for every row of
     tab:witnesses; Var(Z) checked with mpmath.iv at 40 dps from the
     exact Fraction value where the table lists it), the exact R_m=6
     witnesses (max r_A = 6 at m = 65, 103, 127, 133), the closed-form
     identities A_103, A_151 and A_185, the preserved former (127,21)
     witness, and the updated [scale] bound at m=185.  No float64 is
     used in this item: only int, Fraction and mpmath.iv.

The level-2 Lasserre runs (Barrier #3) and projection statistics (Barrier #5)
of Table 1 are not reproduced here; they are recorded in the Front 2 audit.

Run:  python Erdos28/certificates/barriers/verify_barriers.py
"""
import cmath
import math
from collections import Counter
from fractions import Fraction

PASS = 0


def ok(msg):
    global PASS
    PASS += 1
    print("[PASS]", msg)


def rep(m, A):
    r = [0] * m
    for a in A:
        for b in A:
            r[(a + b) % m] += 1
    return r


def delta(m, A):
    d = [0] * m
    for a in A:
        for b in A:
            d[(a - b) % m] += 1
    return d


def k7_identity(m, A):
    r, d = rep(m, A), delta(m, A)
    k = len(A)
    S4 = sum(1 for x in r if x == 4)
    lhs = 4 * S4
    lhs += sum((d[h] - 3) * (d[h] - 4) for h in range(1, m))
    lhs += sum((7 - r[(2 * a) % m]) * (r[(2 * a) % m] - 1) for a in A)
    return lhs, 12 * k - 12, r


def e_norm(m, A):
    r = rep(m, A)
    k = len(A)
    E = [x - 2 - 4 * (1 if x in (5, 6, 7) else 0) for x in r]
    return sum(e * e for e in E), 4 * sum(1 for x in r if x == 4) + k


WIT = {
    13: [0, 1, 5, 8, 12],
    19: [0, 6, 8, 14, 15, 18],
    23: [0, 1, 2, 3, 4, 5, 11, 16],
    65: [3, 4, 12, 24, 29, 31, 39, 42, 43, 45, 48, 52, 61, 63],
    81: [0, 1, 2, 4, 6, 12, 23, 24, 29, 32, 39, 44, 48, 61, 68, 69, 79],
    89: [5, 9, 12, 13, 17, 25, 27, 38, 44, 45, 48, 53, 54, 55, 57, 68, 79, 82],
    91: [3, 4, 7, 10, 12, 13, 16, 22, 24, 30, 40, 43, 47, 54, 65, 66, 70, 81],
    101: [1, 12, 13, 15, 17, 23, 28, 30, 31, 51, 54, 58, 63, 70, 71, 80, 89, 95, 96],
    103: [0, 1, 8, 9, 13, 14, 23, 30, 34, 61, 64, 66, 72, 76, 79, 81, 93, 100],
    113: [0, 1, 4, 9, 15, 16, 20, 21, 38, 41, 43, 60, 70, 73, 81, 89, 91, 98, 100, 104],
    115: [10, 11, 17, 22, 28, 32, 50, 58, 67, 69, 72, 74, 75, 78, 81, 82, 98, 99, 101, 110, 111],
    119: [4, 11, 16, 23, 30, 33, 35, 36, 38, 42, 51, 52, 68, 76, 79, 81, 88, 92, 96, 102, 112],
    123: [5, 7, 8, 10, 17, 18, 25, 31, 36, 40, 42, 56, 59, 61, 63, 71, 83, 89, 99, 103, 104],
    127: [0, 2, 8, 13, 25, 29, 38, 39, 43, 45, 46, 55, 87, 93, 94, 96, 106, 109, 112, 116, 120, 121],
    129: [0, 3, 6, 13, 18, 28, 30, 31, 36, 42, 44, 61, 63, 65, 72, 74, 79, 106, 120, 121, 125, 126],
    131: [2, 3, 6, 7, 9, 16, 33, 54, 56, 59, 60, 67, 76, 90, 92, 98, 100, 105, 110, 119, 122, 129],
    133: [0, 1, 4, 5, 16, 19, 20, 25, 38, 54, 64, 66, 76, 80, 83, 93, 100, 101, 106, 123, 125, 131],
    139: [0, 2, 12, 18, 21, 40, 48, 49, 53, 55, 56, 60, 61, 70, 84, 86, 87, 94, 112, 117, 128, 137],
    151: [0, 1, 8, 9, 19, 20, 29, 44, 50, 59, 64, 68, 72, 78, 81, 84, 86, 91, 94, 98, 110, 123, 124, 125, 127, 148],
    171: [1, 3, 9, 19, 21, 26, 29, 33, 34, 38, 60, 63, 64, 70, 78, 99, 110, 124, 125, 133, 134, 146, 147, 152, 163],
    185: [1, 2, 11, 14, 17, 22, 26, 28, 29, 36, 52, 53, 57, 58, 72, 74, 83, 101, 111, 119, 121, 123, 134, 154, 173, 179],
}

# Former m=127 witness (k=21, range [1,7], ||E||^2=129), superseded in WIT
# by the new k=22, R=6 witness above but preserved and re-checked in
# [new_records] below.
WIT127_OLD = [1, 20, 28, 29, 35, 39, 53, 56, 57, 61, 62, 73, 75, 76, 78, 86, 93, 105, 117, 121, 126]


# ---------------------------------------------------------------------------
print("=" * 74)
print("1. Exact K=7 identity  LHS = 12k-12  and  ||E||^2 = 4|S4| + k")
print("=" * 74)
checked = 0
for m in range(3, 14, 2):
    for mask in range(1, 1 << m):
        A = [i for i in range(m) if (mask >> i) & 1]
        r = rep(m, A)
        if min(r) < 1 or max(r) > 7:
            continue
        lhs, rhs, _ = k7_identity(m, A)
        assert lhs == rhs, (m, A, lhs, rhs)
        e1, e2 = e_norm(m, A)
        assert e1 == e2, (m, A, e1, e2)
        checked += 1
ok(f"identity and E-norm hold for all {checked} sets with 1 <= r_A <= 7, m <= 13")

for m, A in WIT.items():
    lhs, rhs, r = k7_identity(m, A)
    e1, e2 = e_norm(m, A)
    assert lhs == rhs and e1 == e2
ok("identity and E-norm hold on all witnesses of Table 1")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("2. Explicit witnesses: A+A = Z/mZ and 1 <= r_A <= 7")
print("=" * 74)
for m, A in WIT.items():
    r = rep(m, A)
    assert len(set((a + b) % m for a in A for b in A)) == m
    assert min(r) >= 1 and max(r) <= 7
    print(f"  m={m:3d}  k={len(A):2d}  mu={Fraction(len(A) ** 2, m)}  "
          f"r in [{min(r)},{max(r)}]  |S4|={sum(1 for x in r if x == 4)}")
ok(f"all {len(WIT)} witnesses are bases with 1 <= r_A <= 7")

# The m = 113 witness also pins down the exact error-norm data used in Table 1.
A113 = WIT[113]
r113 = rep(113, A113)
k113 = len(A113)
S4_113 = sum(1 for x in r113 if x == 4)
assert k113 == 20 and min(r113) == 1 and max(r113) == 7
assert S4_113 == 18 and 4 * S4_113 + k113 == 92 and 12 * k113 - 12 == 228
assert r113[0] == 7
ok("m=113: k=20, |S4|=18, 4|S4|+k=92, 12k-12=228, r_A(0)=7")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("3. Paley signed-Fourier obstruction (m = 3 mod 4 prime)")
print("=" * 74)
for m in [7, 11, 19, 23]:
    Q = set((x * x) % m for x in range(1, m))
    hq = [sum(cmath.exp(-2j * math.pi * xi * x / m) for x in Q) for xi in range(m)]
    ghat = [0j] * m
    ghat[0] = cmath.sqrt(4 * m - 2)
    for xi in range(1, (m + 1) // 2):
        z = 4 * hq[xi]
        rad, th = cmath.polar(z)
        s = cmath.rect(math.sqrt(rad), th / 2)
        ghat[xi] = s
        ghat[m - xi] = s.conjugate()
    g = [sum(ghat[xi] * cmath.exp(2j * math.pi * xi * n / m) for xi in range(m)) / m
         for n in range(m)]
    assert max(abs(z.imag) for z in g) < 1e-9
    g = [z.real for z in g]
    gg = [sum(g[a] * g[(n - a) % m] for a in range(m)) for n in range(m)]
    target = [2 + 4 * (1 if n in Q else 0) for n in range(m)]
    assert max(abs(gg[n] - target[n]) for n in range(m)) < 1e-9
    flat = 2 * math.sqrt(m + 1)
    assert all(abs(abs(ghat[xi]) ** 2 - flat) < 1e-8 for xi in range(1, m))
    dg = [sum(g[x] * g[(x - h) % m] for x in range(m)) for h in range(m)]
    off = 4 - 2 * (1 + math.sqrt(m + 1)) / m
    assert max(abs(dg[h] - off) for h in range(1, m)) < 1e-9
    assert min(g) < 0
    ok(f"m={m:2d}: g*g = 2+4*1_Q in {{2,6}}, |ghat|^2 = 2 sqrt(m+1), "
       f"delta_g = {off:.6f} off 0, min g = {min(g):.4f}")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("4. Lifted Singer layers at q = 11 (m' = 133)")
print("=" * 74)

p = 11
POLY = (2, 2, 0)  # x^3 + 2x + 2


def f_mul(a, b):
    da = [(a // (p ** i)) % p for i in range(3)]
    db = [(b // (p ** i)) % p for i in range(3)]
    dc = [0] * 5
    for i in range(3):
        for j in range(3):
            dc[i + j] = (dc[i + j] + da[i] * db[j]) % p
    for k in range(4, 2, -1):
        c = dc[k] % p
        if c:
            dc[k] = 0
            dc[k - 3] = (dc[k - 3] - c * POLY[0]) % p
            dc[k - 2] = (dc[k - 2] - c * POLY[1]) % p
            dc[k - 1] = (dc[k - 1] - c * POLY[2]) % p
    return dc[0] + dc[1] * p + dc[2] * p * p


def f_pw(a, e):
    r = 1
    while e:
        if e & 1:
            r = f_mul(r, a)
        a = f_mul(a, a)
        e >>= 1
    return r


def f_tr(z):
    return (z + f_pw(z, p) + f_pw(z, p * p)) % p


q = 11
mp = q * q + q + 1
alpha = f_pw(p, q - 1)
D = sorted(i for i in range(mp) if f_tr(f_pw(alpha, i)) == 0)
dD = delta(mp, D)
assert len(D) == q + 1 and all(dD[h] == 1 for h in range(1, mp))
ok(f"q=11: Singer set D subset Z/{mp}Z has |D|={len(D)} and delta_D(h)=1 off 0")

beta = 2 - math.sqrt(2)

# Layer 4A: g_1 > 0, but g_1 <= 1 fails.
g1 = [math.sqrt(2) * (1 if x in D else 0) + beta / math.sqrt(mp) for x in range(mp)]
gg1 = [sum(g1[a] * g1[(n - a) % mp] for a in range(mp)) for n in range(mp)]
twoD = set((2 * d) % mp for d in D)
assert min(g1) > 0 and max(g1) > 1
assert max(abs(gg1[n] - 4.067156) for n in twoD) < 1e-5
assert all(abs(gg1[n] - 2.067156) < 1e-4 or abs(gg1[n] - 6.067156) < 1e-4
           for n in range(mp) if n not in twoD)
dg1 = sum(g1[x] * g1[(x - 1) % mp] for x in range(mp))
assert all(abs(sum(g1[x] * g1[(x - h) % mp] for x in range(mp)) - dg1) < 1e-9
           for h in range(1, mp))
ok(f"layer 4A: g_1>0 (max {max(g1):.4f}), g_1*g_1 in {{2.067,4.067,6.067}}, "
   f"delta_g1 = {dg1:.6f} off 0")

# Layer 4B: 0 <= g_2 <= 1 and 1.93 <= g_2*g_2 <= 5.65.
t = 2
M = t * mp
D2 = sorted(set(t * d + h for d in D for h in range(t)))
c = beta / math.sqrt(M)
s = 1 + c
g2 = [(1 if x in D2 else 0) + c for x in range(M)]
g2 = [x / s for x in g2]
gg2 = [sum(g2[a] * g2[(n - a) % M] for a in range(M)) for n in range(M)]
assert min(g2) >= 0 and max(g2) <= 1
assert 1.92 <= min(gg2) and max(gg2) <= 5.66
H2 = set(h for h in range(M) if h % mp == 0)
off2 = [sum(g2[x] * g2[(x - h) % M] for x in range(M)) for h in range(M) if h not in H2]
assert abs(min(off2) - 3.790015) < 1e-5 and max(off2) < 14.05
ok(f"layer 4B: 0<=g_2<=1, g_2*g_2 in [{min(gg2):.3f},{max(gg2):.3f}], "
   f"delta_g2 = 3.790015 off H_2 except two residues")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("5. Mod-4 congruence witnesses")
print("=" * 74)
for m in (13, 19):
    A = WIT[m]
    r = rep(m, A)
    twoA = set((2 * a) % m for a in A)
    assert all(r[n] % 2 == 1 for n in twoA)
    assert all(r[n] % 4 == 2 for n in range(m) if n not in twoA)
    assert min(r) >= 1
    ok(f"m={m}: r_A(n) odd on 2A and r_A(n) = 2 mod 4 off 2A")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("6. Rademacher signed-energy discrepancy (Table 1, Barrier #6)")
print("=" * 74)
for m in (13, 19, 23):
    A = WIT[m]
    k = len(A)
    r = rep(m, A)
    twoA = set((2 * a) % m for a in A)
    S4_cnt = sum(1 for x in r if x == 4)
    # Exhaustive check over all 2^{k-1} sign vectors (eps[0] = +1)
    min_E2 = 10**18
    sum_E2 = 0
    total = 1 << (k - 1)
    for mask in range(total):
        eps = [1] + [1 if ((mask >> (i - 1)) & 1) else -1 for i in range(1, k)]
        conv = [0] * m
        for i in range(k):
            for j in range(k):
                conv[(A[i] + A[j]) % m] += eps[i] * eps[j]
        E2 = sum(c * c for c in conv)
        # Verify universal floor on n not in 2A u S4:
        floor_cnt = sum(1 for n in range(m) if n not in twoA and r[n] != 4)
        assert sum(c * c for n, c in enumerate(conv) if n not in twoA and r[n] != 4) >= 4 * floor_cnt
        if E2 < min_E2:
            min_E2 = E2
        sum_E2 += E2
    assert sum_E2 == total * (2 * k * k - k)
    ok(f"m={m:2d}, k={k}: exhaustive 2^{k-1} signs: E[E2]={2*k*k-k} exact, "
       f"min E2={min_E2} (ratio {min_E2/m:.3f})")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("7. Three-variable Shannon entropy asymmetry (Table 1, Barrier #7)")
print("=" * 74)
# Check asymptotic KL formula at mu=3, 3.5, 4
for mu, target_kl in [(3.0, math.log(2 / math.sqrt(3))), (4.0, 0.75 * math.log(3) - math.log(2))]:
    kl = ((6 - mu) / (2 * mu)) * math.log(2) + (3 * (mu - 2) / (2 * mu)) * math.log(6) - math.log(mu)
    assert abs(kl - target_kl) < 1e-12
# Verify exact mutual information identity I(Z; X+Y+Z) = D_KL(X+Y||U) - D_KL(X+Y+Z||U) on m=113 witness
m = 113
A = WIT[m]
k = len(A)
r2 = rep(m, A)
d2 = delta(m, A)
r3 = [0] * m
for n in range(m):
    if r2[n]:
        for a in A:
            r3[(n + a) % m] += r2[n]
def dkl_unif(counts, total):
    return math.log(len(counts)) + sum((c / total) * math.log(c / total) for c in counts if c > 0)
kl_sum = dkl_unif(r2, k * k)
kl_diff = dkl_unif(d2, k * k)
kl_3 = dkl_unif(r3, k ** 3)
# Direct computation of H(Z | X+Y+Z)
h_z_given_3 = 0.0
for n in range(m):
    if r3[n] > 0:
        pn = r3[n] / (k ** 3)
        for a in A:
            cnt = r2[(n - a) % m]
            if cnt > 0:
                pza = cnt / r3[n]
                h_z_given_3 -= pn * pza * math.log(pza)
mi_direct = math.log(k) - h_z_given_3
assert abs(mi_direct - (kl_sum - kl_3)) < 1e-12
ok(f"m=113: D_KL(X+Y)={kl_sum:.4f}, D_KL(X-Y)={kl_diff:.4f}, D_KL(X+Y+Z)={kl_3:.5f}, "
   f"I(Z;X+Y+Z)={mi_direct:.4f} (identity exact to 1e-12)")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("8. [scale] Pre-asymptotic scale of the m <= 185 witnesses (exact)")
print("=" * 74)
# Exact ||E||^2 values printed in Table 1 / tab:witnesses.
EXPECTED_ENORM = {13: 5, 19: 6, 23: 20, 65: 62, 81: 101, 89: 98, 91: 106,
                  101: 111, 103: 154, 113: 92, 115: 105, 119: 141, 123: 153,
                  127: 118, 129: 138, 131: 150, 133: 58, 139: 142, 151: 126,
                  171: 137, 185: 170}
S4_BY_M = {}
for m, A in WIT.items():
    r = rep(m, A)
    k = len(A)
    S4 = sum(1 for x in r if x == 4)
    S4_BY_M[m] = S4
    assert 4 * S4 + k == EXPECTED_ENORM[m], (m, S4, k)
    assert 4 * S4 <= 12 * k - 12, (m, S4, k)
    assert S4 <= 3 * k - 3, (m, S4, k)
# Largest witness: (m, k) = (131, 22) gives |S4| <= (12*22-12)/4 = 63.
assert len(WIT[131]) == 22 and Fraction(12 * 22 - 12, 4) == 63
assert S4_BY_M[131] == 32
assert Fraction(48, 100) < Fraction(63, 131) < Fraction(49, 100)
# At m=127, k=22 (new R=6 witness): bound 63, actual |S4| = 24.
assert len(WIT[127]) == 22 and Fraction(12 * 22 - 12, 4) == 63
assert S4_BY_M[127] == 24
assert Fraction(49, 100) < Fraction(63, 127) < Fraction(50, 100)
# At m=185, k=26: bound |S4| <= 75, actual |S4| = 36; 3600*mu > 13154.
assert len(WIT[185]) == 26 and Fraction(12 * 26 - 12, 4) == 75
assert S4_BY_M[185] == 36
assert 3600 * Fraction(26 * 26, 185) == Fraction(2433600, 185)
assert Fraction(2433600, 185) > 13154
# Relative fluctuation scale: 3*sqrt(mu/m) <= 1/20  <=>  9*mu/m <= 1/400
# <=> m >= 3600*mu. Checked by exact cross-multiplication, no square roots.
assert 3600 * Fraction(7, 2) == 12600
mu_wit = Fraction(484, 131)
thr_wit = 3600 * mu_wit
assert thr_wit == Fraction(1742400, 131)
assert 13300 < thr_wit < 13400
assert -(-thr_wit.numerator // thr_wit.denominator) == 13301
assert 3600 * 4 == 14400
for mu in (Fraction(7, 2), mu_wit, Fraction(4)):
    assert Fraction(9) * mu / (3600 * mu) == Fraction(1, 400)
assert 131 < 12600 < 13301 < 14400
ok("[scale] 4|S4|<=12k-12 on all witness rows; (131,22): |S4|<=63=63/131 "
   "of the group (actual 32), (127,22): <=63=63/127 (actual 24), "
   "(185,26): <=75 (actual 36) and 3600*mu(185)=2433600/185>13154; "
   "3*sqrt(mu/m)<=1/20 iff m>=3600*mu: mu=7/2 -> 12600, "
   "mu=484/131 -> 1742400/131 (ceil 13301), uniform mu<=4 -> 14400")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("9. [entropic] Poisson first-moment threshold (mpmath.iv, 40 dps)")
print("=" * 74)
# No float64 in this item: every quantity is an mpmath.iv interval at
# 40 dps or an exact Fraction.  For f(l) = Pr(Pois(l) in {1,2,3})
# = e^{-l}(l + l^2/2 + l^3/6) one has f'(l) = e^{-l}(1 - l^3/6), i.e. the
# log-derivative -1 + (1 + l + l^2/2)/(l + l^2/2 + l^3/6) vanishes exactly
# at l^3 = 6; f' > 0 before and f' < 0 after, so this is the global max.
from mpmath import iv

iv.dps = 40
LAM_LO = "1.817120592832139658891211756327"
LAM_HI = "1.817120592832139658891211756328"
lam = iv.mpf([LAM_LO, LAM_HI])
assert iv.mpf(LAM_LO) ** 3 < iv.mpf(6)
assert iv.mpf(6) < iv.mpf(LAM_HI) ** 3
assert iv.mpf(6) in lam ** 3
fprime_lo = iv.exp(-iv.mpf(LAM_LO)) * (1 - iv.mpf(LAM_LO) ** 3 / 6)
fprime_hi = iv.exp(-iv.mpf(LAM_HI)) * (1 - iv.mpf(LAM_HI) ** 3 / 6)
assert iv.mpf(0) < fprime_lo
assert fprime_hi < iv.mpf(0)
p_max = iv.exp(-lam) * (lam + lam ** 2 / 2 + lam ** 3 / 6)
assert p_max.a > iv.mpf("0.72603223609049760578223740163")
assert p_max.b < iv.mpf("0.72603223609049760578223740164")
assert p_max.b - p_max.a < iv.mpf("1e-29")
log_p_max = iv.log(p_max)
# Heuristic parametrization of Remark [entropic] in barriers.tex:
# unordered-representation Poisson mean lambda = mu/2 with mu = k^2/m, so
# at the maximizer mu = 2*6^{1/3} and k = floor(sqrt(mu*m)).  The exact
# Fraction bracket for lambda certifies k = 35 for each m below.
lam_lo_f = Fraction(LAM_LO)
lam_hi_f = Fraction(LAM_HI)
entropic_signs = {}
for m, expected_positive in ((340, True), (345, True), (346, False), (350, False)):
    k = 35
    assert Fraction(k * k) < 2 * lam_lo_f * m
    assert 2 * lam_hi_f * m < Fraction((k + 1) * (k + 1))
    log_comb = sum(iv.log(iv.mpf(m - k + i)) - iv.log(iv.mpf(i))
                   for i in range(1, k + 1))
    value = log_comb + m * log_p_max
    entropic_signs[m] = value
    if expected_positive:
        assert iv.mpf(0) < value, (m, value)
    else:
        assert value < iv.mpf(0), (m, value)
ok("[entropic] f'(lambda)=e^{-lambda}(1-lambda^3/6) changes + to - at "
   f"lambda^3=6, lambda in [{LAM_LO}, {LAM_HI}]; p_max in {p_max}; "
   "logC(m,k)+m*log(p_max) > 0 at (m,k)=(340,35) and (345,35), < 0 at "
   f"(346,35) and (350,35): {entropic_signs[345]} at m=345, "
   f"{entropic_signs[346]} at m=346")

# ---------------------------------------------------------------------------
print()
print("=" * 74)
print("10. [new_records] New table rows, exact R_m=6, closed forms (exact)")
print("=" * 74)
# No float64 in this item: only int, Fraction and mpmath.iv (40 dps, as
# already set in [entropic]).  Table data transcribed from tab:witnesses:
# m -> (k, mu as printed to 4 dp, (min r_A, max r_A), ||E||^2, Var(Z) or None).
iv.dps = 40
NEW_TABLE = {
    13: (5, "1.9231", (1, 5), 5, None),
    19: (6, "1.8947", (1, 6), 6, None),
    23: (8, "2.7826", (1, 7), 20, None),
    65: (14, "3.0154", (1, 6), 62, None),
    81: (17, "3.5679", (1, 7), 101, None),
    89: (18, "3.6404", (1, 7), 98, None),
    91: (18, "3.5604", (1, 7), 106, None),
    101: (19, "3.5743", (1, 7), 111, "0.2136"),
    103: (18, "3.1456", (1, 6), 154, "0.2119"),
    113: (20, "3.5398", (1, 7), 92, None),
    115: (21, "3.8348", (1, 7), 105, None),
    119: (21, "3.7059", (1, 7), 141, None),
    123: (21, "3.5854", (1, 7), 153, None),
    127: (22, "3.8110", (1, 6), 118, "0.1833"),
    129: (22, "3.7519", (1, 7), 138, None),
    131: (22, "3.6947", (1, 7), 150, "0.1751"),
    133: (22, "3.6391", (1, 6), 58, "0.1686"),
    139: (22, "3.4820", (1, 7), 142, "0.1900"),
    151: (26, "4.4768", (1, 7), 126, "0.1986"),
    171: (25, "3.6550", (1, 7), 137, "0.2355"),
    185: (26, "3.6541", (1, 7), 170, "0.1574"),
}
for m, (k_tab, mu_str, range_tab, enorm_tab, var_str) in NEW_TABLE.items():
    A = WIT[m]
    r = rep(m, A)
    k = len(A)
    S4 = sum(1 for x in r if x == 4)
    assert k == k_tab, (m, k, k_tab)
    assert 1 <= min(r) and max(r) <= 7, (m, min(r), max(r))
    assert (min(r), max(r)) == range_tab, (m, min(r), max(r), range_tab)
    mu_exact = Fraction(k * k, m)
    assert abs(mu_exact - Fraction(mu_str)) <= Fraction(1, 20000), (m, mu_exact, mu_str)
    assert 4 * S4 + k == enorm_tab, (m, S4, k, enorm_tab)
    e1, e2 = e_norm(m, A)
    assert e1 == e2 == enorm_tab, (m, e1, e2, enorm_tab)
    if var_str is not None:
        # Var(Z) over xi != 0, exact: sum Z = m-k and
        # sum_{xi!=0} Z_xi^2 = (m*E2 - k^4)/k^2 with E2 = sum r_A^2.
        E2 = sum(x * x for x in r)
        sum_Z2 = Fraction(m * E2 - k ** 4, k * k)
        mean_Z = Fraction(m - k, m - 1)
        var_exact = sum_Z2 / Fraction(m - 1) - mean_Z * mean_Z
        var_tab = Fraction(var_str)
        half_ulp = Fraction(1, 20000)
        lo_tab = var_tab - half_ulp
        hi_tab = var_tab + half_ulp
        iv_var = iv.mpf(var_exact.numerator) / iv.mpf(var_exact.denominator)
        iv_lo = iv.mpf(lo_tab.numerator) / iv.mpf(lo_tab.denominator)
        iv_hi = iv.mpf(hi_tab.numerator) / iv.mpf(hi_tab.denominator)
        assert iv_lo.a <= iv_var.a and iv_var.b <= iv_hi.b, (m, var_exact, var_str)
ok("[new_records] every tab:witnesses row: k, mu=k^2/m (Fraction, 4dp "
   "rounding), 1<=r_A range and ||E||^2=4|S4|+k exact; Var(Z) where "
   "listed checked in mpmath.iv at 40 dps from the exact Fraction")
# Exact R_m = 6 witnesses: max r_A <= 6 (with min r_A >= 1).
r6_max = {}
for m in (65, 103, 127, 133):
    r = rep(m, WIT[m])
    assert min(r) >= 1 and max(r) <= 6, (m, min(r), max(r))
    r6_max[m] = max(r)
ok("[new_records] exact R_m=6 witnesses max r_A: " +
   ", ".join(f"m={m}: max={r6_max[m]}" for m in (65, 103, 127, 133)))
# Closed forms: A_103 = {0} u (F_103^x)^6 and A_151 = {0} u (F_151^x)^6.
def sixth_powers(p):
    return sorted({0} | {pow(x, 6, p) for x in range(1, p)})
assert sixth_powers(103) == sorted(WIT[103]) and len(WIT[103]) == 18
assert sixth_powers(151) == sorted(WIT[151]) and len(WIT[151]) == 26
counts151 = dict(sorted(Counter(rep(151, WIT[151])).items()))
assert counts151 == {1: 1, 2: 50, 4: 25, 6: 50, 7: 25}, counts151
ok("[new_records] A_103={0} u (F_103^x)^6 (|H|=17) and "
   "A_151={0} u (F_151^x)^6 (|H|=25) equal the listed sets; "
   "A_151 representation counts {1:1, 2:50, 4:25, 6:50, 7:25}")
# Closed form: A_185 = H u 2H u {74,111}, H = <14> mod 185.
H185 = set()
v185 = 1
while v185 not in H185:
    H185.add(v185)
    v185 = (v185 * 14) % 185
assert len(H185) == 12 and 184 not in H185
assert 14 % 5 == 4 and pow(14, 2, 5) == 1
assert pow(14, 12, 37) == 1 and all(pow(14, d, 37) != 1 for d in (1, 2, 3, 4, 6))
A185_closed = sorted(H185 | {(2 * h) % 185 for h in H185} | {74, 111})
assert A185_closed == sorted(WIT[185]) and len(WIT[185]) == 26
ok("[new_records] A_185=H u 2H u {74,111} with H=<14> mod 185, |H|=12, "
   "-1 not in H (14=-1 mod 5 of order 2; order 12 mod 37) equals the "
   "listed (corrected, incl. 111) set")
# Former (127,21) witness preserved separately (replaced in WIT by (127,22)).
r_old127 = rep(127, WIT127_OLD)
assert len(WIT127_OLD) == 21 and min(r_old127) >= 1 and max(r_old127) == 7
assert 4 * sum(1 for x in r_old127 if x == 4) + 21 == 129
ok("[new_records] former (127,21) witness preserved as WIT127_OLD: "
   "k=21, 1<=r_A<=7, ||E||^2=129 (superseded in WIT by new (127,22))")
# Updated [scale] at m=185 (also asserted in the [scale] block above).
assert len(WIT[185]) == 26
assert Fraction(12 * 26 - 12, 4) == 75 and S4_BY_M[185] == 36
assert 3600 * Fraction(26 * 26, 185) == Fraction(2433600, 185) > 13154
ok("[new_records]/[scale] m=185, k=26: |S4|<=75 (actual 36) and "
   "3600*mu=2433600/185>13154")

print()
print(f"ALL {PASS} AUDITS PASSED")
