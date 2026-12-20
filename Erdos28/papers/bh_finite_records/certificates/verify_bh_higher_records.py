#!/usr/bin/env python3
"""
Standalone zero-float64 verifier for the upgraded finite B_h[g] records in
Erdos28/papers/bh_finite_records/:
  [BH-3M9] h=3, M=9: M_3 >= 87/200  = 0.435  ==> C_3 = 400/29   < 13.793104
  [BH-5M8] h=5, M=8: M_5 >= 119/400 = 0.2975 ==> C_5 = 48000/119 < 403.361345
  [BH-6M8] h=6, M=8: M_6 >= 13/50   = 0.260  ==> C_6 = 36000/13 < 2769.230770

Pure int64_t/__int128 (with compile-time _Static_assert overflow proofs and
gcc -O3 -Wall -Wextra -Werror) + fractions.Fraction only -- ZERO float64.
Usage: python3 verify_bh_higher_records.py [--only 3|5|6]
"""
from fractions import Fraction
import math, os, subprocess, sys, tempfile, time

C_TEMPLATE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>

#define M %%M%%
#define H_VAL %%H%%
#define D_BITS %%DBITS%%
#define D_VAL (1LL << D_BITS)
#define T_NUM %%TNUM%%LL
#define T_DEN %%TDEN%%LL

typedef __int128 i128;

_Static_assert(sizeof(i128) == 16, "Need 128-bit integers");
_Static_assert(((H_VAL * M - H_VAL + 2) * (H_VAL * M - H_VAL + 1)) / 2 <= 1024, "WINS buffer overflow");
#if H_VAL == 3
_Static_assert(3 * D_BITS < 63, "H=3 shift overflow");
_Static_assert((1ULL << (3 * D_BITS)) < (uint64_t)INT64_MAX, "H=3 int64 overflow");
#elif H_VAL == 5
_Static_assert(5 * D_BITS < 63, "H=5 shift overflow");
_Static_assert((1ULL << (5 * D_BITS)) < (uint64_t)INT64_MAX, "H=5 knap/L^5 int64 overflow");
_Static_assert((15ULL * (1ULL << (3 * D_BITS))) < (uint64_t)INT64_MAX, "H=5 u_r overflow");
#elif H_VAL == 6
_Static_assert(6 * D_BITS < 63, "H=6 shift overflow");
_Static_assert((1ULL << (6 * D_BITS)) < (uint64_t)INT64_MAX, "H=6 knap/L^6 int64 overflow");
_Static_assert((41ULL * (1ULL << (4 * D_BITS))) < (uint64_t)INT64_MAX, "H=6 u_r overflow");
#endif

typedef struct { int A, B, len; } Win;
static i128 D_POW_H, SCALE_M_TDEN;
static Win WINS[1024];
static int N_WINS;
static i128 WIN_RHS[1024];
static uint64_t NODE_COUNT = 0, PRUNE_0 = 0, PRUNE_1 = 0, PRUNE_2 = 0, PRUNE_3 = 0;
static int ABORTED = 0;

static inline i128 knap_min_i128(const i128 coeff[M], const int64_t w[M], int64_t R) {
    int ord[M], n_act = 0;
    for (int i = 0; i < M; i++) if (w[i] > 0) ord[n_act++] = i;
    for (int a = 1; a < n_act; a++) {
        int key = ord[a]; i128 cv = coeff[key]; int b = a - 1;
        while (b >= 0 && coeff[ord[b]] > cv) { ord[b+1] = ord[b]; b--; }
        ord[b+1] = key;
    }
    i128 total = 0; int64_t rem = R;
    for (int a = 0; a < n_act && rem > 0; a++) {
        int i = ord[a]; int64_t take = w[i] < rem ? w[i] : rem;
        total += coeff[i] * (i128)take; rem -= take;
    }
    return total;
}

static inline int64_t knap_min_i64(const int64_t coeff[M], const int64_t w[M], int64_t R) {
    int ord[M], n_act = 0;
    for (int i = 0; i < M; i++) if (w[i] > 0) ord[n_act++] = i;
    for (int a = 1; a < n_act; a++) {
        int key = ord[a]; int64_t cv = coeff[key]; int b = a - 1;
        while (b >= 0 && coeff[ord[b]] > cv) { ord[b+1] = ord[b]; b--; }
        ord[b+1] = key;
    }
    int64_t total = 0, rem = R;
    for (int a = 0; a < n_act && rem > 0; a++) {
        int i = ord[a]; int64_t take = w[i] < rem ? w[i] : rem;
        total += coeff[i] * take; rem -= take;
    }
    return total;
}

static inline int64_t psum(const int64_t *ps, int max_idx, int lo, int hi) {
    if (lo < 0) lo = 0;
    if (hi > max_idx) hi = max_idx;
    return (lo > hi) ? 0 : (ps[hi + 1] - ps[lo]);
}

static inline i128 psum128(const i128 *ps, int max_idx, int lo, int hi) {
    if (lo < 0) lo = 0;
    if (hi > max_idx) hi = max_idx;
    return (lo > hi) ? 0 : (ps[hi + 1] - ps[lo]);
}

typedef struct {
    int64_t ps1[M + 1], ps2[2*M], ps3[3*M - 1];
#if H_VAL >= 5
    int64_t ps4[4*M - 2];
    i128    ps5[5*M - 3];
#endif
#if H_VAL == 6
    int64_t ps5_i64[5*M - 3];
    i128    ps6[6*M - 4];
#endif
} ConvPS;

static void compute_convs(const int64_t L[M], ConvPS *C) {
    int64_t c2[2*M-1], c3[3*M-2];
    C->ps1[0] = 0; for (int i = 0; i < M; i++) C->ps1[i+1] = C->ps1[i] + L[i];
    memset(c2, 0, sizeof(c2));
    for (int i = 0; i < M; i++) if (L[i]) for (int j = 0; j < M; j++) c2[i+j] += L[i]*L[j];
    C->ps2[0] = 0; for (int i = 0; i < 2*M-1; i++) C->ps2[i+1] = C->ps2[i] + c2[i];
    memset(c3, 0, sizeof(c3));
    for (int i = 0; i < 2*M-1; i++) if (c2[i]) for (int j = 0; j < M; j++) c3[i+j] += c2[i]*L[j];
    C->ps3[0] = 0; for (int i = 0; i < 3*M-2; i++) C->ps3[i+1] = C->ps3[i] + c3[i];
#if H_VAL >= 5
    int64_t c4[4*M-3];
    memset(c4, 0, sizeof(c4));
    for (int i = 0; i < 3*M-2; i++) if (c3[i]) for (int j = 0; j < M; j++) c4[i+j] += c3[i]*L[j];
    C->ps4[0] = 0; for (int i = 0; i < 4*M-3; i++) C->ps4[i+1] = C->ps4[i] + c4[i];
#if H_VAL == 5
    i128 c5[5*M-4];
    memset(c5, 0, sizeof(c5));
    for (int i = 0; i < 4*M-3; i++) if (c4[i]) for (int j = 0; j < M; j++) c5[i+j] += (i128)c4[i]*(i128)L[j];
    C->ps5[0] = 0; for (int i = 0; i < 5*M-4; i++) C->ps5[i+1] = C->ps5[i] + c5[i];
#else
    int64_t c5[5*M-4]; i128 c6[6*M-5];
    memset(c5, 0, sizeof(c5));
    for (int i = 0; i < 4*M-3; i++) if (c4[i]) for (int j = 0; j < M; j++) c5[i+j] += c4[i]*L[j];
    C->ps5_i64[0] = 0; for (int i = 0; i < 5*M-4; i++) C->ps5_i64[i+1] = C->ps5_i64[i] + c5[i];
    memset(c6, 0, sizeof(c6));
    for (int i = 0; i < 5*M-4; i++) if (c5[i]) for (int j = 0; j < M; j++) c6[i+j] += (i128)c5[i]*(i128)L[j];
    C->ps6[0] = 0; for (int i = 0; i < 6*M-5; i++) C->ps6[i+1] = C->ps6[i] + c6[i];
#endif
#endif
}

static inline i128 top_window_sum(const ConvPS *C, int lo, int hi) {
#if H_VAL == 3
    return (i128)psum(C->ps3, 3*M-3, lo, hi);
#elif H_VAL == 5
    return psum128(C->ps5, 5*M-5, lo, hi);
#else
    return psum128(C->ps6, 6*M-6, lo, hi);
#endif
}

static int check_win_exact(int idx, const ConvPS *C, const int64_t w[M], int64_t R, int order) {
    int lo = WINS[idx].A, hi = WINS[idx].B - H_VAL;
    i128 rhs = WIN_RHS[idx], c0 = top_window_sum(C, lo, hi);
    if (SCALE_M_TDEN * c0 >= rhs) { PRUNE_0++; return 1; }
#if H_VAL == 3
    if (order == 1) {
        int64_t g[M]; for (int i = 0; i < M; i++) g[i] = psum(C->ps2, 2*M-2, lo - i, hi - i);
        if (SCALE_M_TDEN * (c0 + 3 * (i128)knap_min_i64(g, w, R)) >= rhs) { PRUNE_1++; return 1; }
        return 0;
    }
    int64_t q_s[2*M-1]; for (int s = 0; s < 2*M-1; s++) q_s[s] = psum(C->ps1, M-1, lo - s, hi - s);
    i128 lin[M];
    if (order == 2) {
        for (int i = 0; i < M; i++)
            lin[i] = 3*(i128)psum(C->ps2, 2*M-2, lo-i, hi-i) + 3*(i128)knap_min_i64(q_s+i, w, R);
        if (SCALE_M_TDEN * (c0 + knap_min_i128(lin, w, R)) >= rhs) { PRUNE_2++; return 1; }
        return 0;
    }
    int64_t ind[3*M-2], q_eff[2*M-1];
    for (int s = 0; s < 3*M-2; s++) ind[s] = (s >= lo && s <= hi) ? 1 : 0;
    for (int r = 0; r < 2*M-1; r++) q_eff[r] = 3*q_s[r] + knap_min_i64(ind+r, w, R);
    for (int i = 0; i < M; i++)
        lin[i] = 3*(i128)psum(C->ps2, 2*M-2, lo-i, hi-i) + (i128)knap_min_i64(q_eff+i, w, R);
    if (SCALE_M_TDEN * (c0 + knap_min_i128(lin, w, R)) >= rhs) { PRUNE_3++; return 1; }
    return 0;
#elif H_VAL == 5
    if (order == 1) {
        int64_t g[M]; for (int i = 0; i < M; i++) g[i] = psum(C->ps4, 4*M-4, lo - i, hi - i);
        if (SCALE_M_TDEN * (c0 + 5 * (i128)knap_min_i64(g, w, R)) >= rhs) { PRUNE_1++; return 1; }
        return 0;
    }
    int64_t q_s[2*M-1]; for (int s = 0; s < 2*M-1; s++) q_s[s] = psum(C->ps3, 3*M-3, lo - s, hi - s);
    i128 lin[M];
    if (order == 2) {
        for (int i = 0; i < M; i++)
            lin[i] = 5*(i128)psum(C->ps4, 4*M-4, lo-i, hi-i) + 10*(i128)knap_min_i64(q_s+i, w, R);
        if (SCALE_M_TDEN * (c0 + knap_min_i128(lin, w, R)) >= rhs) { PRUNE_2++; return 1; }
        return 0;
    }
    int64_t v_u[4*M-3], t_eff[3*M-2]; i128 q_eff[2*M-1];
    for (int s = 0; s < 4*M-3; s++) v_u[s] = psum(C->ps1, M-1, lo - s, hi - s);
    for (int s = 0; s < 3*M-2; s++) t_eff[s] = 10*psum(C->ps2, 2*M-2, lo-s, hi-s) + 5*knap_min_i64(v_u+s, w, R);
    for (int r = 0; r < 2*M-1; r++) q_eff[r] = 10*(i128)q_s[r] + (i128)knap_min_i64(t_eff+r, w, R);
    for (int i = 0; i < M; i++)
        lin[i] = 5*(i128)psum(C->ps4, 4*M-4, lo-i, hi-i) + knap_min_i128(q_eff+i, w, R);
    if (SCALE_M_TDEN * (c0 + knap_min_i128(lin, w, R)) >= rhs) { PRUNE_3++; return 1; }
    return 0;
#else
    if (order == 1) {
        int64_t g[M]; for (int i = 0; i < M; i++) g[i] = psum(C->ps5_i64, 5*M-5, lo - i, hi - i);
        if (SCALE_M_TDEN * (c0 + 6 * (i128)knap_min_i64(g, w, R)) >= rhs) { PRUNE_1++; return 1; }
        return 0;
    }
    int64_t q_s[2*M-1]; for (int s = 0; s < 2*M-1; s++) q_s[s] = psum(C->ps4, 4*M-4, lo - s, hi - s);
    i128 lin[M];
    if (order == 2) {
        for (int i = 0; i < M; i++)
            lin[i] = 6*(i128)psum(C->ps5_i64, 5*M-5, lo-i, hi-i) + 15*(i128)knap_min_i64(q_s+i, w, R);
        if (SCALE_M_TDEN * (c0 + knap_min_i128(lin, w, R)) >= rhs) { PRUNE_2++; return 1; }
        return 0;
    }
    int64_t w1[5*M-4], v_eff[4*M-3], t_eff[3*M-2]; i128 q_eff[2*M-1];
    for (int s = 0; s < 5*M-4; s++) w1[s] = psum(C->ps1, M-1, lo - s, hi - s);
    for (int s = 0; s < 4*M-3; s++) v_eff[s] = 15*psum(C->ps2, 2*M-2, lo-s, hi-s) + 6*knap_min_i64(w1+s, w, R);
    for (int s = 0; s < 3*M-2; s++) t_eff[s] = 20*psum(C->ps3, 3*M-3, lo-s, hi-s) + knap_min_i64(v_eff+s, w, R);
    for (int r = 0; r < 2*M-1; r++) q_eff[r] = 15*(i128)q_s[r] + (i128)knap_min_i64(t_eff+r, w, R);
    for (int i = 0; i < M; i++)
        lin[i] = 6*(i128)psum(C->ps5_i64, 5*M-5, lo-i, hi-i) + knap_min_i128(q_eff+i, w, R);
    if (SCALE_M_TDEN * (c0 + knap_min_i128(lin, w, R)) >= rhs) { PRUNE_3++; return 1; }
    return 0;
#endif
}

static void dfs(int64_t L_in[M], int64_t U_in[M]) {
    if (ABORTED) return;
    NODE_COUNT++;
    int64_t L[M], U[M], sumL = 0, sumU = 0;
    for (int i = 0; i < M; i++) {
        L[i] = L_in[i]; U[i] = U_in[i];
        if (L[i] > U[i]) return;
        sumL += L[i]; sumU += U[i];
    }
    if (sumL > D_VAL || sumU < D_VAL || L[0] > U[M-1]) return;
    if (U[0] > U[M-1]) { sumU -= (U[0] - U[M-1]); U[0] = U[M-1]; }
    if (L[M-1] < L[0]) { sumL += (L[0] - L[M-1]); L[M-1] = L[0]; }
    if (sumL > D_VAL || sumU < D_VAL) return;
    for (int pass = 0; pass < 2; pass++) {
        int changed = 0;
        for (int i = 0; i < M; i++) {
            int64_t nL = D_VAL - (sumU - U[i]);
            if (nL > L[i]) { sumL += (nL - L[i]); L[i] = nL; changed = 1; }
            int64_t nU = D_VAL - (sumL - L[i]);
            if (nU < U[i]) { sumU -= (U[i] - nU); U[i] = nU; changed = 1; }
            if (L[i] > U[i]) return;
        }
        if (L[0] > U[M-1]) return;
        if (!changed) break;
    }
    int64_t R = D_VAL - sumL, w[M], sumW = 0;
    for (int i = 0; i < M; i++) { w[i] = U[i] - L[i]; sumW += w[i]; }
    int64_t x_mid[M], rem = R;
    for (int i = 0; i < M; i++) {
        int64_t d_i = (sumW > 0) ? (int64_t)(((i128)R * w[i]) / sumW) : 0;
        if (d_i > w[i]) d_i = w[i];
        x_mid[i] = L[i] + d_i; rem -= d_i;
    }
    for (int i = 0; i < M && rem > 0; i++) {
        int64_t add = (U[i] - x_mid[i]) < rem ? (U[i] - x_mid[i]) : rem;
        x_mid[i] += add; rem -= add;
    }
    ConvPS CM; compute_convs(x_mid, &CM);
    int cands[1024], n_cands = 0; i128 margins[1024];
    for (int wi = 0; wi < N_WINS; wi++) {
        i128 val = SCALE_M_TDEN * top_window_sum(&CM, WINS[wi].A, WINS[wi].B - H_VAL);
        if (val >= WIN_RHS[wi]) {
            cands[n_cands] = wi;
            margins[n_cands] = (val - WIN_RHS[wi]) / WINS[wi].len;
            n_cands++;
        }
    }
    if (n_cands == 0) { ABORTED = 2; return; }
    int top_k = n_cands < 10 ? n_cands : 10;
    for (int a = 0; a < top_k; a++) {
        int best = a;
        for (int b = a + 1; b < n_cands; b++) if (margins[b] > margins[best]) best = b;
        if (best != a) {
            int tc = cands[a]; cands[a] = cands[best]; cands[best] = tc;
            i128 tm = margins[a]; margins[a] = margins[best]; margins[best] = tm;
        }
    }
    ConvPS C; compute_convs(L, &C);
    for (int c = 0; c < n_cands; c++) if (check_win_exact(cands[c], &C, w, R, 1)) return;
    for (int c = 0; c < n_cands; c++) if (check_win_exact(cands[c], &C, w, R, 2)) return;
    if (R > 0) {
        int k3 = n_cands < 4 ? n_cands : 4;
        for (int c = 0; c < k3; c++) if (check_win_exact(cands[c], &C, w, R, 3)) return;
    }
    int best_i = -1; int64_t best_w = 0;
    for (int i = 0; i < M; i++) if (w[i] > best_w) { best_w = w[i]; best_i = i; }
    if (best_w <= 1) { ABORTED = 3; return; }
    int64_t mid = L[best_i] + best_w / 2;
    int64_t L1[M], U1[M], L2[M], U2[M];
    memcpy(L1, L, sizeof(L)); memcpy(U1, U, sizeof(U));
    memcpy(L2, L, sizeof(L)); memcpy(U2, U, sizeof(U));
    U1[best_i] = mid; L2[best_i] = mid;
    dfs(L1, U1); dfs(L2, U2);
}

int main(void) {
    D_POW_H = 1; for (int k = 0; k < H_VAL; k++) D_POW_H *= (i128)D_VAL;
    SCALE_M_TDEN = (i128)M * (i128)T_DEN;
    N_WINS = 0;
    for (int A = 0; A < H_VAL * M; A++)
        for (int B = A + H_VAL; B <= H_VAL * M; B++) {
            WINS[N_WINS].A = A; WINS[N_WINS].B = B; WINS[N_WINS].len = B - A;
            WIN_RHS[N_WINS] = (i128)(B - A) * (i128)T_NUM * D_POW_H;
            N_WINS++;
        }
    int64_t L[M], U[M];
    for (int i = 0; i < M; i++) { L[i] = 0; U[i] = D_VAL; }
    dfs(L, U);
    printf("PROVEN=%d NODES=%llu P0=%llu P1=%llu P2=%llu P3=%llu WINS=%d\n",
           ABORTED == 0 ? 1 : 0, (unsigned long long)NODE_COUNT,
           (unsigned long long)PRUNE_0, (unsigned long long)PRUNE_1,
           (unsigned long long)PRUNE_2, (unsigned long long)PRUNE_3, N_WINS);
    return ABORTED == 0 ? 0 : 2;
}
"""

SPECS = {
    3: ("BH-3M9", 3, 9, 14, 87, 200, [4491, 330, 564, 361, 687, 616, 566, 385, 2000], Fraction(4435, 10000)),
    5: ("BH-5M8", 5, 8, 11, 119, 400, [3762, 118, 0, 224, 742, 747, 772, 3635], Fraction(2982, 10000)),
    6: ("BH-6M8", 6, 8, 10, 13, 50, [3170, 366, 433, 503, 315, 323, 274, 4616], Fraction(2618, 10000)),
}


def eval_witness_frac(ints, h, M):
    D = sum(ints)
    assert len(ints) == M and all(v >= 0 for v in ints)
    c = list(ints)
    for _ in range(h - 1):
        nxt = [0] * (len(c) + M - 1)
        for i, ci in enumerate(c):
            if ci:
                for j, pj in enumerate(ints):
                    nxt[i + j] += ci * pj
        c = nxt
    ps = [0]
    for v in c:
        ps.append(ps[-1] + v)
    Dh, best = D ** h, Fraction(0)
    for A in range(h * M):
        for B in range(A + h, h * M + 1):
            val = Fraction(M * (ps[B - h + 1] - ps[A]), (B - A) * Dh)
            if val > best:
                best = val
    return best


def run_spec(h_key):
    tag, h, M, dbits, tnum, tden, wit, wit_ub = SPECS[h_key]
    wval = eval_witness_frac(wit, h, M)
    target = Fraction(tnum, tden)
    assert target < wval < wit_ub
    C_h = Fraction(math.factorial(h), 1) / target
    c_code = (
        C_TEMPLATE.replace("%%M%%", str(M))
        .replace("%%H%%", str(h))
        .replace("%%DBITS%%", str(dbits))
        .replace("%%TNUM%%", str(tnum))
        .replace("%%TDEN%%", str(tden))
    )
    exe_ext = ".exe" if os.name == "nt" else ""
    with tempfile.TemporaryDirectory(prefix=f"bh_{h}_{M}_") as td:
        src, exe = os.path.join(td, "eng.c"), os.path.join(td, "eng" + exe_ext)
        with open(src, "w", encoding="utf-8") as f:
            f.write(c_code)
        subprocess.run(["gcc", "-O3", "-Wall", "-Wextra", "-Werror", src, "-o", exe], check=True, timeout=30)
        t0 = time.perf_counter()
        proc = subprocess.run([exe], capture_output=True, text=True, check=True, timeout=120)
        dt = time.perf_counter() - t0
        line = proc.stdout.strip()
        assert "PROVEN=1 " in line
        d6 = (C_h.numerator * 10**6) // C_h.denominator
        w12 = (wval.numerator * 10**12) // wval.denominator
        print(
            f"[{tag}] PASS: M_{h} >= {tnum}/{tden} -> C_{h} = {C_h} ({d6//10**6}.{d6%10**6:06d}...) "
            f"| wit=0.{w12:012d} | {line} ({dt:.2f}s)"
        )


def main():
    t0 = time.perf_counter()
    targets = [int(sys.argv[2])] if (len(sys.argv) == 3 and sys.argv[1] == "--only") else [3, 5, 6]
    for h_key in targets:
        run_spec(h_key)
    print(f"ALL {targets} CERTIFIED PASS in {time.perf_counter() - t0:.2f} s (zero float64)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
