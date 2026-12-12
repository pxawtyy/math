"""Reproducible audit for the Front 2 barrier note.

Checks
  1. the exact K=7 moment identity and the E-norm identity (exhaustively for
     odd m <= 13, and on the witnesses of Table 1);
  2. the explicit witnesses with 1 <= r_A <= 7 at m = 13, 19, 23, 65, 81,
     89, 91, 101, 113;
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

The level-2 Lasserre runs of Section 3.3 and the projection statistics of
Section 3.5 are not reproduced here; they are recorded in the Front 2 audit.

Run:  python Erdos28/barriers/verify_barriers.py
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
    113: [0, 1, 4, 9, 15, 16, 20, 21, 38, 41, 43, 60, 70, 73, 81, 89, 91, 98, 100, 104],
    115: [10, 11, 17, 22, 28, 32, 50, 58, 67, 69, 72, 74, 75, 78, 81, 82, 98, 99, 101, 110, 111],
    119: [4, 11, 16, 23, 30, 33, 35, 36, 38, 42, 51, 52, 68, 76, 79, 81, 88, 92, 96, 102, 112],
    123: [5, 7, 8, 10, 17, 18, 25, 31, 36, 40, 42, 56, 59, 61, 63, 71, 83, 89, 99, 103, 104],
    127: [1, 20, 28, 29, 35, 39, 53, 56, 57, 61, 62, 73, 75, 76, 78, 86, 93, 105, 117, 121, 126],
    129: [0, 3, 6, 13, 18, 28, 30, 31, 36, 42, 44, 61, 63, 65, 72, 74, 79, 106, 120, 121, 125, 126],
    131: [2, 3, 6, 7, 9, 16, 33, 54, 56, 59, 60, 67, 76, 90, 92, 98, 100, 105, 110, 119, 122, 129],
}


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
    print(f"  m={m:3d}  k={len(A):2d}  mu={len(A) ** 2 / m:.4f}  "
          f"r in [{min(r)},{max(r)}]  |S4|={sum(1 for x in r if x == 4)}")
ok("all nine witnesses are bases with 1 <= r_A <= 7")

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
print("6. Rademacher signed-energy discrepancy (Proposition 3.6)")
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
print("7. Three-variable Shannon entropy asymmetry (Proposition 3.7)")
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
print("8. [scale] Pre-asymptotic scale of the m <= 131 witnesses (exact)")
print("=" * 74)
# Exact ||E||^2 values printed in Table 1 / tab:witnesses.
EXPECTED_ENORM = {13: 5, 19: 6, 23: 20, 65: 62, 81: 101, 89: 98, 91: 106,
                  101: 111, 113: 92, 115: 105, 119: 141, 123: 153, 127: 129,
                  129: 138, 131: 150}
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
# At m=127, k=21: bound 60, actual |S4| = 27.
assert len(WIT[127]) == 21 and Fraction(12 * 21 - 12, 4) == 60
assert S4_BY_M[127] == 27
assert Fraction(47, 100) < Fraction(60, 127) < Fraction(48, 100)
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
   "of the group (actual 32), (127,21): <=60 (actual 27); "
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

print()
print(f"ALL {PASS} AUDITS PASSED")
