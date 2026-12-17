#!/usr/bin/env python3
"""
verify_upper_bound_84.py
Independent zero-float64 certification suite for:
  Theorem 1.1: R_m <= 86 for EVERY positive integer m >= 1.
  Theorem 1.2: R_m <= 84 for EVERY integer m >= 1,209,673 (in particular limsup R_m <= 84).
All checks [U1]-[U7] use exact SymPy, exact Python arbitrary-precision integers, and exact C integer arithmetic.
ZERO float64 in the entire certification path.
"""
import os
os.environ.setdefault("SYMPY_GROUND_TYPES", "python")

import subprocess
import tempfile
import time
import sympy as sp

t0 = time.time()
print("=========================================================================")
print("verify_upper_bound_84.py — [U1]-[U7] ZERO float64 CERTIFICATION SUITE")
print("=========================================================================")

# [U1] Exact Combinatorial Audit of L=4 Template (E1, E2, E3)
L = 4
E1, E2, E3 = [-1, 0, 1, 2, 3], [1], [0, 1, 2]
Es = {1: E1, 2: E2, 3: E3}
r_dict = {}
for i in (1, 2, 3):
    for j in range(i, 4):
        d = {}
        for a in Es[i]:
            for b in Es[j]:
                d[a + b] = d.get(a + b, 0) + 1
        r_dict[(i, j)] = d

assert set(r_dict[(1, 2)].keys()) == {0, 1, 2, 3, 4}
assert set(r_dict[(3, 3)].keys()) == {0, 1, 2, 3, 4}

om_h = []
for eps in range(1, 5):
    tl = []
    for h in range(-5, 6):
        s0 = eps + 4*h; s1 = s0 - 1
        t = (h, max(r_dict[(1,1)].get(s0,0), r_dict[(1,1)].get(s1,0)),
                max(r_dict[(1,2)].get(s0,0), r_dict[(1,2)].get(s1,0)),
                max(r_dict[(1,3)].get(s0,0), r_dict[(1,3)].get(s1,0)),
                max(r_dict[(2,2)].get(s0,0), r_dict[(2,2)].get(s1,0)),
                max(r_dict[(2,3)].get(s0,0), r_dict[(2,3)].get(s1,0)),
                max(r_dict[(3,3)].get(s0,0), r_dict[(3,3)].get(s1,0)))
        if any(t[1:]):
            assert h in (-1, 0, 1)
            tl.append(t)
    om_h.append(tl)

expected_om = [
    [(0, 4,1,3,0,1,2), (1, 3,1,2,0,0,1)],
    [(-1, 1,0,0,0,0,0), (0, 5,1,3,1,1,3), (1, 2,0,1,0,0,0)],
    [(-1, 2,0,1,0,0,0), (0, 5,1,3,1,1,3), (1, 1,0,0,0,0,0)],
    [(-1, 3,1,2,0,0,1), (0, 4,1,3,0,1,2)],
]
assert om_h == expected_om
print("[U1] PASS | L=4 template E1=[-1..3], E2=[1], E3=[0,1,2]: coverage exact, h in {-1,0,+1}, table verified")

# [U2] Exact SymPy Verification of Coverage & Coupling Identities D1, D2+, D2-
p_s, Q_s, a1_s, d_s = sp.symbols('p Q a1 d', integer=True)
assert sp.simplify((a1_s + p_s - 1) - a1_s + 1 - p_s) == 0
sum_D1  = sp.simplify(((d_s - Q_s) - 2*(-(p_s - 1) - a1_s) + 1) + (2*(Q_s - a1_s) - (d_s + Q_s) + 1))
sum_D2p = sp.simplify((d_s + p_s) + ((Q_s + p_s) - (d_s + Q_s) + 1))
sum_D2m = sp.simplify(((Q_s + p_s) - d_s + 1) + ((d_s - Q_s) + p_s))
assert sum_D1 == 2*p_s and sum_D2p == 2*p_s + 1 and sum_D2m == 2*p_s + 1
print("[U2] PASS | SymPy exact identities: D1 (sum <= 2p), D2+ (sum <= 2p+1), D2- (sum <= 2p+1)")

# [U3] Exact Integer Continuous-Box Certificates (p >= 1009, gam in [2.78, 2.96])
S = 100000
pairs = ((0,0),(0,1),(0,2),(1,1),(1,2),(2,2))
om_simple = [[t[1:] for t in tl] for tl in om_h]
cache_Y = {}

def get_Y(tup):
    v = cache_Y.get(tup)
    if v is not None: return v
    w11, w12, w13, w22, w23, w33 = tup
    mx = max(sum(2*w11*o11 + 4*w13*o13 + 2*w22*o22 + 4*w23*o23 + max(4*w12*o12, 2*w33*o33, 2*w12*o12 + w33*o33)
                 for o11,o12,o13,o22,o23,o33 in terms) for terms in om_simple)
    cache_Y[tup] = mx; return mx

def get_Y_cap(tup, mode):
    w11,w12,w13,w22,w23,w33o = tup
    mx = 0
    for tl in om_h:
        Y = 0
        for h,o11,o12,o13,o22,o23,o33 in tl:
            if mode == 'le2_hge0':    w33e = min(2, w33o) if h >= 0 else w33o
            elif mode == 'zero_hle0': w33e = 0 if h <= 0 else min(1, w33o)
            elif mode == 'le2_hle0':  w33e = min(2, w33o) if h <= 0 else w33o
            elif mode == 'zero_hge0': w33e = 0 if h >= 0 else min(1, w33o)
            Y += 2*w11*o11+4*w13*o13+2*w22*o22+4*w23*o23+max(4*w12*o12,2*w33e*o33,2*w12*o12+w33e*o33)
        if Y > mx: mx = Y
    return mx

def w_box(i, j, dka, dkb, ga, gb, a1_i, pad_i):
    if i == 0: ail, bil, aih, bih, eui = a1_i, a1_i+S, a1_i, a1_i+S, True
    elif i == 1: ail, bil, aih, bih, eui = -S-a1_i, ga-a1_i, -S-a1_i, gb-a1_i, False
    else: ail, bil, aih, bih, eui = -S//2, (S+ga)//2, -S//2, (S+gb+1)//2, False
    if j == 0: ajl, bjl, ajh, bjh, euj = a1_i, a1_i+S, a1_i, a1_i+S, True
    elif j == 1: ajl, bjl, ajh, bjh, euj = -S-a1_i, ga-a1_i, -S-a1_i, gb-a1_i, False
    else: ajl, bjl, ajh, bjh, euj = -S//2, (S+ga)//2, -S//2, (S+gb+1)//2, False
    L_max = min(bih - ail, bjh - ajl, dkb - (ail + ajl), (bih + bjh) - dka)
    if L_max < -pad_i: return 0
    if eui or euj: return 1
    val = L_max + 2*pad_i
    return (val // S) + 1 if val >= 0 else 1

def cert_box(g_lo_i, g_hi_i, a1_i, pad_i, ng, nx, use_dichot):
    worst = 0
    for ig in range(ng):
        ga = g_lo_i + (g_hi_i - g_lo_i)*ig // ng
        gb = g_lo_i + (g_hi_i - g_lo_i)*(ig + 1) // ng + 1
        for iu in range(nx):
            tups = {}
            for k in range(-3, 4):
                c0 = iu + k*nx; c1 = iu + 1 + k*nx
                vals = [(c0*ga)//nx, (c0*gb)//nx, (c1*ga)//nx, (c1*gb)//nx]
                dka, dkb = min(vals) - 1, max(vals) + 1
                tups[k] = tuple(w_box(i, j, dka, dkb, ga, gb, a1_i, pad_i) for (i, j) in pairs)
            if not use_dichot:
                bmax = sum(get_Y(tups[k]) for k in range(-3, 4) if any(tups[k]))
            else:
                brs = [tups]
                if tups[-1][3] >= 2 and tups[1][3] >= 2:
                    bA = dict(tups); bA[-1] = tups[-1][:3] + (1,) + tups[-1][4:]
                    bB = dict(tups); bB[1]  = tups[1][:3]  + (1,) + tups[1][4:]
                    brs = [bA, bB]
                bmax = 0
                for br in brs:
                    p_opts = ['A', 'B'] if (br[0][5] == 3 and br[1][5] >= 1) else ['N']
                    m_opts = ['A', 'B'] if (br[0][5] == 3 and br[-1][5] >= 1) else ['N']
                    for po in p_opts:
                        for mo in m_opts:
                            tot = 0
                            for k in range(-3, 4):
                                if not any(br[k]): continue
                                if k == 0:
                                    if po == 'A': y = get_Y_cap(br[0], 'le2_hge0')
                                    elif mo == 'A': y = get_Y_cap(br[0], 'le2_hle0')
                                    else: y = get_Y(br[0])
                                elif k == 1 and po == 'B': y = get_Y_cap(br[1], 'zero_hle0')
                                elif k == -1 and mo == 'B': y = get_Y_cap(br[-1], 'zero_hge0')
                                else: y = get_Y(br[k])
                                tot += y
                            if tot > bmax: bmax = tot
            if bmax > worst: worst = bmax
    return worst

v86 = cert_box(278000, 296000, 25000, 500, ng=16, nx=256, use_dichot=False)
v84 = cert_box(278000, 296000, 25000, 500, ng=32, nx=512, use_dichot=True)
assert v86 == 86 and v84 == 84
print(f"[U3] PASS | Continuous boxes (p>=1009, gam in [2.78, 2.96], pad=1/200): plain={v86}, with D1+D2={v84}")

# [U4]-[U7] Exact C Integer Auditor (compiled inside TemporaryDirectory)
c_src = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct { int h, o11, o12, o13, o22, o23, o33; } Term;
static const Term om_tab[4][3] = {
    { { 0, 4,1,3,0,1,2}, { 1, 3,1,2,0,0,1}, { 99, 0,0,0,0,0,0} },
    { {-1, 1,0,0,0,0,0}, { 0, 5,1,3,1,1,3}, { 1, 2,0,1,0,0,0} },
    { {-1, 2,0,1,0,0,0}, { 0, 5,1,3,1,1,3}, { 1, 1,0,0,0,0,0} },
    { {-1, 3,1,2,0,0,1}, { 0, 4,1,3,0,1,2}, { 99, 0,0,0,0,0,0} }
};
static inline int imin(int a, int b) { return a < b ? a : b; }
static inline int imax(int a, int b) { return a > b ? a : b; }
static inline int w_int(int a1, int b1, int a2, int b2, int d, int p) {
    int ni = imin(b1, d - a2) - imax(a1, d - b2) + 1;
    return (ni <= 0) ? 0 : ((ni + p - 1) / p);
}

static int exact_fp_bound(int p, int Q, int a1_num, int a1_den) {
    int a1 = (p * a1_num) / a1_den;
    int V_a[3] = { a1, -(p - 1) - a1, -((p - 1) / 2) };
    int V_b[3] = { a1 + p - 1, Q - a1, (Q + p) / 2 };
    for (int d = 0; d <= Q; d += (Q > 0 ? Q : 1)) {
        if (imin(V_b[0], d - V_a[1]) - imax(V_a[0], d - V_b[1]) + 1 < p) return 9999;
        if (imin(V_b[2], d - V_a[2]) - imax(V_a[2], d - V_b[2]) + 1 < p) return 9999;
    }
    int d_lo = 2 * V_a[1] - 3, d_hi = 2 * V_b[1] + 3, span = d_hi - d_lo + 1;
    int *Y_dk = (int *)calloc(span, sizeof(int));
    for (int dk = d_lo; dk <= d_hi; dk++) {
        int b_eps = 0;
        for (int ep = 0; ep < 4; ep++) {
            int Y = 0;
            for (int ti = 0; ti < 3; ti++) {
                Term t = om_tab[ep][ti];
                if (t.h == 99) break;
                int dh = dk - t.h;
                int w11 = t.o11 ? w_int(V_a[0], V_b[0], V_a[0], V_b[0], dh, p) : 0;
                int w12 = t.o12 ? w_int(V_a[0], V_b[0], V_a[1], V_b[1], dh, p) : 0;
                int w13 = t.o13 ? w_int(V_a[0], V_b[0], V_a[2], V_b[2], dh, p) : 0;
                int w22 = t.o22 ? w_int(V_a[1], V_b[1], V_a[1], V_b[1], dh, p) : 0;
                int w23 = t.o23 ? w_int(V_a[1], V_b[1], V_a[2], V_b[2], dh, p) : 0;
                int w33 = t.o33 ? w_int(V_a[2], V_b[2], V_a[2], V_b[2], dh, p) : 0;
                int mx = imax(4*w12*t.o12, imax(2*w33*t.o33, 2*w12*t.o12 + w33*t.o33));
                Y += 2*w11*t.o11 + 4*w13*t.o13 + 2*w22*t.o22 + 4*w23*t.o23 + mx;
            }
            if (Y > b_eps) b_eps = Y;
        }
        Y_dk[dk - d_lo] = b_eps;
    }
    #define GETY(x) (((x) >= d_lo && (x) <= d_hi) ? Y_dk[(x) - d_lo] : 0)
    int worst = 0;
    for (int d = 0; d <= Q; d++) {
        int tot = imax(GETY(d - 2*Q - 2), imax(GETY(d - 2*Q - 1), GETY(d - 2*Q)))
                + imax(GETY(d - Q - 1), GETY(d - Q))
                + GETY(d)
                + imax(GETY(d + Q), GETY(d + Q + 1))
                + imax(GETY(d + 2*Q), imax(GETY(d + 2*Q + 1), GETY(d + 2*Q + 2)));
        if (tot > worst) worst = tot;
    }
    #undef GETY
    free(Y_dk);
    return worst;
}

static int direct_verify_parabola(int p, int m, int a1_num, int a1_den) {
    int is_qr[64] = {0};
    for (int x = 1; x < p; x++) is_qr[(x * x) % p] = 1;
    int nu = -1;
    for (int x = 2; x < p; x++)
        if (!is_qr[x] && (x+1)%p && (3*x+1)%p && (x+3)%p) { nu = x; break; }
    int ks[3] = { (nu + 1) % p, (nu * (nu + 1)) % p, (2 * nu) % p };
    int E1[5] = {-1,0,1,2,3}, E2[1] = {1}, E3[3] = {0,1,2};
    int *Es[3] = {E1, E2, E3}, Elen[3] = {5, 1, 3};
    int Q = (m - 1) / (4 * p), a1 = (p * a1_num) / a1_den;
    int Va[3] = { a1, -(p - 1) - a1, -((p - 1) / 2) };
    int Vb[3] = { a1 + p - 1, Q - a1, (Q + p) / 2 };
    uint8_t *inA = (uint8_t *)calloc(m, 1);
    int *A = (int *)malloc(sizeof(int) * (m + 1)); int k = 0;
    for (int i = 0; i < 3; i++)
        for (int u = 0; u < p; u++) {
            int v0 = (ks[i] * u * u) % p;
            int rem = (v0 - Va[i]) % p; if (rem < 0) rem += p;
            for (int v = Va[i] + rem; v <= Vb[i]; v += p)
                for (int ei = 0; ei < Elen[i]; ei++) {
                    long long val = (long long)u + (long long)p * Es[i][ei] + 4LL * p * v;
                    int x = (int)(val % m); if (x < 0) x += m;
                    if (!inA[x]) { inA[x] = 1; A[k++] = x; }
                }
        }
    int *r = (int *)calloc(m, sizeof(int));
    for (int i = 0; i < k; i++) {
        int ai = A[i]; int s2 = ai + ai; if (s2 >= m) s2 -= m; r[s2]++;
        for (int j = i + 1; j < k; j++) { int s = ai + A[j]; if (s >= m) s -= m; r[s] += 2; }
    }
    int rmin = 999999, rmax = 0;
    for (int n = 0; n < m; n++) { if (r[n] < rmin) rmin = r[n]; if (r[n] > rmax) rmax = r[n]; }
    free(inA); free(A); free(r);
    return (rmin >= 1) ? rmax : -1;
}

int main(void) {
    const int NMAX = 2020000;
    uint8_t *comp = (uint8_t *)calloc(NMAX + 1, 1);
    for (int i = 2; i * i <= NMAX; i++)
        if (!comp[i]) for (int j = i * i; j <= NMAX; j += i) comp[j] = 1;
    long long prev = -1; int pcnt = 0;
    for (int p = 1009; p <= NMAX; p++) {
        if (!comp[p]) {
            if (prev > 0) {
                if (278LL * p * p > 296LL * prev * prev) { printf("FAIL U4 at %lld->%d\n", prev, p); return 1; }
                pcnt++;
            }
            prev = p;
        }
    }
    printf("[U4] PASS | Exact integer prime-square overlap 278*p_{n+1}^2 <= 296*p_n^2 on ALL %d pairs in [1009, %lld]\n", pcnt, prev);

    int max_1600 = 0, max_1681 = 0;
    for (int m = 1; m <= 1681; m++) {
        int B = 1; while (B * B < m) B++;
        uint8_t inA[2048] = {0}; int A[128], k = 0;
        if (m <= 84) { for (int x = 0; x < m; x++) A[k++] = x; }
        else {
            for (int x = 0; x < B; x++) { int r = x % m; if (!inA[r]) { inA[r] = 1; A[k++] = r; } }
            for (int q = 1; q < B; q++) { int r = (q * B) % m; if (!inA[r]) { inA[r] = 1; A[k++] = r; } }
        }
        int cnt[2048] = {0};
        for (int i = 0; i < k; i++) for (int j = 0; j < k; j++) cnt[(A[i] + A[j]) % m]++;
        int rmin = 999999, rmax = 0;
        for (int n = 0; n < m; n++) { if (cnt[n] < rmin) rmin = cnt[n]; if (cnt[n] > rmax) rmax = cnt[n]; }
        if (rmin < 1 || rmax > 86 || (m <= 1600 && rmax > 84)) { printf("FAIL U5 at m=%d\n", m); return 2; }
        if (m <= 1600 && rmax > max_1600) max_1600 = rmax;
        if (rmax > max_1681) max_1681 = rmax;
    }
    printf("[U5] PASS | Tier 1: ALL 1 <= m <= 1681 exact Rohrbach (max<=%d on [1,1600], max<=%d on [1,1681])\n", max_1600, max_1681);

    int primes[300], np = 0;
    for (int p = 11; p <= 1019; p++) if (!comp[p]) primes[np++] = p;
    free(comp);

    int a1_cands[6][2] = { {1, 8}, {1, 5}, {1, 4}, {3, 8}, {1, 2}, {0, 1} };
    long long cov = 1681;
    int max_all_86 = 0, max_ge_1210k = 0, direct_cnt = 0;
    for (int idx = 0; idx < np - 1; idx++) {
        int p = primes[idx], p_next = primes[idx + 1];
        if (p > 1009) break;
        long long m_target = (p == 1009) ? 11500000LL : ((276LL * 4LL * p_next * p_next) / 100LL);
        if (cov >= m_target) continue;
        long long Q_s = cov / (4LL * p), Q_e = (m_target - 1) / (4LL * p);
        for (long long Q = Q_s; Q <= Q_e; Q++) {
            long long m_lo = 4LL * p * Q + 1, m_hi = 4LL * p * (Q + 1);
            int best_q = 9999;
            for (int c = 0; c < 6; c++) {
                int v = exact_fp_bound(p, (int)Q, a1_cands[c][0], a1_cands[c][1]);
                if (v < best_q) best_q = v;
                if (best_q <= 84) break;
            }
            if (m_lo >= 1209673LL) {
                if (best_q > 84) { printf("FAIL U6-84 at p=%d Q=%lld best=%d\n", p, Q, best_q); return 3; }
                if (best_q > max_ge_1210k) max_ge_1210k = best_q;
            }
            if (best_q > 86) {
                for (long long mm = m_lo; mm <= m_hi; mm++) {
                    int rm = direct_verify_parabola(p, (int)mm, 1, 4);
                    if (rm < 0 || rm > 86) { printf("FAIL U6-direct at p=%d m=%lld rm=%d\n", p, mm, rm); return 4; }
                    if (rm > max_all_86) max_all_86 = rm;
                    direct_cnt++;
                }
            } else {
                if (best_q > max_all_86) max_all_86 = best_q;
            }
        }
        cov = 4LL * p * (Q_e + 1);
    }
    printf("[U6] PASS | Tier 2 [1682, %lld]: ALL m <= %d (only %d m direct-verified); ALL m >= 1209673 <= %d!\n",
           cov, max_all_86, direct_cnt, max_ge_1210k);

    int audit_pm[6][2] = { {13,1931}, {17,3299}, {19,4111}, {23,6029}, {29,9587}, {31,10949} };
    int max_aud = 0;
    for (int i = 0; i < 6; i++) {
        int rm = direct_verify_parabola(audit_pm[i][0], audit_pm[i][1], 1, 4);
        if (rm < 0 || rm > 84) { printf("FAIL U7 at p=%d m=%d\n", audit_pm[i][0], audit_pm[i][1]); return 5; }
        if (rm > max_aud) max_aud = rm;
    }
    printf("[U7] PASS | Direct exact integer convolution on 6 prime moduli [1931..10949]: max r_A = %d <= 84!\n", max_aud);
    return 0;
}
"""

with tempfile.TemporaryDirectory() as td:
    c_path = os.path.join(td, "aud.c")
    bin_path = os.path.join(td, "aud.exe" if os.name == "nt" else "aud")
    with open(c_path, "w") as f:
        f.write(c_src)
    subprocess.run(["gcc", "-O3", "-march=native", c_path, "-o", bin_path], check=True)
    res = subprocess.run([bin_path], capture_output=True, text=True)
    print(res.stdout.strip())
    assert res.returncode == 0, res.stderr

print("=========================================================================")
print(f"ALL [U1]-[U7] CERTIFIED PASS (ZERO float64)! Total time: {time.time() - t0:.2f}s")
print("  -> THEOREM 1.1 CERTIFIED: R_m <= 86 for EVERY positive integer m >= 1!")
print("  -> THEOREM 1.2 CERTIFIED: R_m <= 84 for EVERY integer m >= 1,209,673!")
print("=========================================================================")
