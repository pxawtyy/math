#!/usr/bin/env python3
"""
Exact zero-float64 verifier certifying G_1^{geom} = S_{2^k} over the physical
field K_0 = L(W_0) (with R(x) = 1/(1-x), evaluated at x_0 in GF(p) with
x_0^M != 1) via Frobenius cycle types and Jordan's theorem for:

  - M = 7,  w = 5 (1/1 AGL_1 orbit,  G_1^{geom} = S_4)
  - M = 7,  w = 4 (2/2 AGL_1 orbits, G_1^{geom} = S_8)
  - M = 7,  w = 3 (2/2 AGL_1 orbits, G_1^{geom} = S_16)
  - M = 11, w = 6 (6/6 AGL_1 orbits, G_1^{geom} = S_32, all 462 masks)
  - M = 11, w = 5 (6/6 AGL_1 orbits, G_1^{geom} = S_64, all 462 masks)

Embeds a compact C11 Macaulay/multiplication-matrix/DDF engine compiled with
gcc in a temporary directory (pure uint64_t mod p arithmetic, zero float64).
For each orbit, the engine verifies:
  1. The affine fiber X_{W_0} over GF(p) is 0-dimensional of exact degree 2^k;
  2. charpoly(M_T) is separable (gcd(P, P') = 1);
  3. The deterministic witnesses produce a 2^k-cycle (transitivity), a prime
     cycle q in (2^{k-1}, 2^k - 3] (for k>=3; q=3 for k=2) giving primitivity
     and A_{2^k} <= G_1^{geom} by Jordan's theorem, and an odd permutation
     (hence G_1^{geom} = S_{2^k}).
Cross-checks M=7, w=5 in pure SymPy GF(p) as an independent audit.
"""
import os
import shutil
import subprocess
import sys
import tempfile
import time
import sympy as sp

# Deterministic witnesses at p = 101 for R_v(x_0) = x_0^v / (1 - x_0^M).
# Format: (M, Z, [(x0, W0_list, ell_list, expected_cycles_dict), ...])
WITNESSES = [
    # M = 7, w = 5 (k = 2, S_4)
    (7, [0, 1], [
        (41, [91, 50, 80, 26, 81], [74, 99], {1: 1, 3: 1}),
        (59, [11, 98, 72, 9, 23], [23, 17], {4: 1}),
    ]),
    # M = 7, w = 4 (k = 3, S_8)
    (7, [0, 1, 2], [
        (86, [60, 55, 68, 75], [24, 39, 9], {1: 1, 2: 1, 5: 1}),
        (25, [59, 12, 0, 28], [3, 7, 21], {8: 1}),
    ]),
    (7, [0, 1, 3], [
        (64, [35, 92, 8, 79], [70, 89, 74], {1: 1, 2: 1, 5: 1}),
        (13, [9, 90, 66, 87], [6, 14, 92], {8: 1}),
    ]),
    # M = 7, w = 3 (k = 4, S_16)
    (7, [0, 1, 2, 3], [
        (57, [56, 52, 92], [20, 66, 61, 52], {1: 1, 4: 1, 11: 1}),
        (58, [38, 66, 21], [78, 76, 96, 18], {16: 1}),
    ]),
    (7, [0, 1, 2, 4], [
        (76, [35, 15, 3], [3, 94, 63, 80], {3: 1, 13: 1}),
        (40, [47, 48, 25], [85, 81, 65, 95], {16: 1}),
    ]),
    # M = 11, w = 6 (k = 5, S_32)
    (11, [0, 1, 2, 3, 4], [
        (61, [8, 50, 32, 25, 2, 35], [47, 52, 49, 22, 11], {1: 4, 3: 1, 6: 1, 19: 1}),
        (90, [15, 83, 76, 29, 8, 34], [89, 40, 76, 60, 38], {32: 1}),
    ]),
    (11, [0, 1, 2, 3, 5], [
        (43, [61, 4, 99, 69, 28, 7], [98, 6, 20, 61, 41], {4: 1, 5: 1, 23: 1}),
        (88, [89, 29, 46, 32, 0, 61], [43, 21, 99, 43, 57], {32: 1}),
    ]),
    (11, [0, 1, 2, 3, 6], [
        (8, [47, 80, 73, 76, 98, 22], [74, 58, 95, 15, 62], {2: 1, 4: 1, 7: 1, 19: 1}),
        (93, [52, 54, 67, 97, 69, 36], [76, 13, 61, 72, 13], {32: 1}),
    ]),
    (11, [0, 1, 2, 3, 7], [
        (97, [27, 70, 67, 50, 6, 17], [86, 71, 99, 51, 27], {32: 1}),
        (30, [46, 92, 92, 54, 95, 7], [12, 21, 59, 36, 80], {1: 2, 2: 1, 4: 1, 5: 1, 19: 1}),
    ]),
    (11, [0, 1, 2, 4, 5], [
        (90, [38, 34, 96, 35, 96, 56], [74, 85, 42, 46, 67], {32: 1}),
        (14, [94, 20, 73, 5, 37, 73], [56, 12, 65, 80, 100], {1: 1, 2: 1, 29: 1}),
    ]),
    (11, [0, 1, 2, 4, 7], [
        (34, [97, 56, 46, 89, 5, 60], [62, 90, 82, 50, 82], {32: 1}),
        (48, [62, 91, 38, 86, 78, 54], [83, 1, 33, 5, 71], {3: 1, 5: 1, 7: 1, 17: 1}),
    ]),
    # M = 11, w = 5 (k = 6, S_64)
    (11, [0, 1, 2, 3, 4, 5], [
        (22, [20, 4, 5, 85, 41], [15, 33, 6, 79, 56, 50], {2: 2, 3: 1, 4: 1, 53: 1}),
        (81, [95, 76, 30, 89, 57], [95, 49, 69, 76, 70, 48], {64: 1}),
    ]),
    (11, [0, 1, 2, 3, 4, 6], [
        (74, [25, 70, 58, 31, 55], [28, 94, 84, 81, 78, 31], {4: 1, 7: 1, 16: 1, 37: 1}),
        (11, [53, 0, 46, 92, 59], [69, 47, 36, 61, 47, 96], {64: 1}),
    ]),
    (11, [0, 1, 2, 3, 4, 7], [
        (61, [95, 59, 71, 2, 96], [47, 70, 52, 19, 96, 90], {1: 1, 2: 1, 61: 1}),
        (40, [96, 30, 9, 99, 90], [28, 16, 4, 32, 4, 15], {64: 1}),
    ]),
    (11, [0, 1, 2, 3, 5, 6], [
        (82, [21, 32, 36, 1, 34], [85, 27, 54, 86, 22, 47], {1: 2, 2: 1, 3: 1, 20: 1, 37: 1}),
        (19, [13, 12, 45, 33, 96], [44, 44, 34, 2, 25, 28], {64: 1}),
    ]),
    (11, [0, 1, 2, 3, 5, 9], [
        (61, [5, 80, 95, 84, 18], [22, 22, 40, 81, 61, 20], {1: 1, 4: 1, 59: 1}),
        (52, [26, 35, 81, 72, 1], [5, 98, 36, 20, 60, 14], {64: 1}),
    ]),
    (11, [0, 1, 2, 4, 5, 7], [
        (25, [37, 69, 38, 36, 99], [32, 16, 66, 12, 73, 28], {1: 1, 2: 1, 12: 2, 37: 1}),
        (97, [74, 53, 65, 6, 47], [3, 30, 18, 73, 51, 88], {64: 1}),
    ]),
]

C_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t p) {
    uint64_t r = 1 % p;
    a %= p;
    while (e) {
        if (e & 1) r = (uint64_t)((__uint128_t)r * a % p);
        a = (uint64_t)((__uint128_t)a * a % p);
        e >>= 1;
    }
    return r;
}

static uint64_t mod_inv(uint64_t a, uint64_t p) {
    return mod_pow(a, p - 2, p);
}

typedef struct {
    int k, D, nmon, ht_sz;
    uint8_t exps[2000][6];
    int deg[2000];
    int *ht, *mul_idx;
} MonSpace;

static uint32_t hash_exp(const uint8_t *e, int k) {
    uint32_t h = 2166136261u;
    for (int i = 0; i < k; i++) { h ^= e[i]; h *= 16777619u; }
    return h;
}

static int ms_lookup(const MonSpace *ms, const uint8_t *e) {
    uint32_t idx = hash_exp(e, ms->k) & (uint32_t)(ms->ht_sz - 1);
    while (ms->ht[idx] >= 0) {
        int m = ms->ht[idx], ok = 1;
        for (int i = 0; i < ms->k; i++) if (ms->exps[m][i] != e[i]) { ok = 0; break; }
        if (ok) return m;
        idx = (idx + 1) & (uint32_t)(ms->ht_sz - 1);
    }
    return -1;
}

static void ms_gen_rec(MonSpace *ms, int d_rem, int var, uint8_t *cur, int tot_d) {
    if (var == ms->k - 1) {
        cur[var] = (uint8_t)d_rem;
        int m = ms->nmon++;
        for (int i = 0; i < ms->k; i++) ms->exps[m][i] = cur[i];
        ms->deg[m] = tot_d;
        return;
    }
    for (int v = d_rem; v >= 0; v--) {
        cur[var] = (uint8_t)v;
        ms_gen_rec(ms, d_rem - v, var + 1, cur, tot_d);
    }
}

static void ms_init(MonSpace *ms, int k, int D) {
    ms->k = k; ms->D = D; ms->nmon = 0;
    uint8_t cur[6] = {0};
    for (int d = 0; d <= D; d++) ms_gen_rec(ms, d, 0, cur, d);
    ms->ht_sz = 1;
    while (ms->ht_sz < ms->nmon * 4) ms->ht_sz <<= 1;
    ms->ht = (int *)malloc((size_t)ms->ht_sz * sizeof(int));
    for (int i = 0; i < ms->ht_sz; i++) ms->ht[i] = -1;
    for (int m = 0; m < ms->nmon; m++) {
        uint32_t idx = hash_exp(ms->exps[m], k) & (uint32_t)(ms->ht_sz - 1);
        while (ms->ht[idx] >= 0) idx = (idx + 1) & (uint32_t)(ms->ht_sz - 1);
        ms->ht[idx] = m;
    }
    ms->mul_idx = (int *)malloc((size_t)ms->nmon * (size_t)k * sizeof(int));
    for (int m = 0; m < ms->nmon; m++) {
        for (int v = 0; v < k; v++) {
            if (ms->deg[m] + 1 > D) { ms->mul_idx[m * k + v] = -1; continue; }
            uint8_t e2[6];
            memcpy(e2, ms->exps[m], 6);
            e2[v]++;
            ms->mul_idx[m * k + v] = ms_lookup(ms, e2);
        }
    }
}

static void ms_free(MonSpace *ms) { free(ms->ht); free(ms->mul_idx); }

typedef struct { int nterms, col[64]; uint32_t val[64]; } QuadEq;

static void build_eqs(const MonSpace *ms, int M, int k, const int *Z, uint64_t p,
                      const uint64_t *W0_full, const uint64_t *Rvals, QuadEq *eqs) {
    int z_to_idx[32];
    for (int i = 0; i < M; i++) z_to_idx[i] = -1;
    for (int i = 0; i < k; i++) z_to_idx[Z[i]] = i;
    int n2 = 0;
    while (n2 < ms->nmon && ms->deg[n2] <= 2) n2++;
    for (int i = 0; i < k; i++) {
        int target = (2 * Z[i]) % M;
        uint64_t acc[64];
        memset(acc, 0, (size_t)n2 * sizeof(uint64_t));
        acc[0] = (p - (Rvals[i] % p)) % p;
        for (int a = 0; a < M; a++) {
            int b = (target - a + M) % M;
            if (a > b) continue;
            uint64_t coef = (a == b) ? 1 : 2;
            int za = z_to_idx[a], zb = z_to_idx[b];
            if (za >= 0 && zb >= 0) {
                uint8_t e[6] = {0}; e[za]++; e[zb]++;
                int m = ms_lookup(ms, e);
                acc[m] = (acc[m] + coef) % p;
            } else if (za >= 0) {
                uint8_t e[6] = {0}; e[za]++;
                int m = ms_lookup(ms, e);
                acc[m] = (acc[m] + coef * W0_full[b]) % p;
            } else if (zb >= 0) {
                uint8_t e[6] = {0}; e[zb]++;
                int m = ms_lookup(ms, e);
                acc[m] = (acc[m] + coef * W0_full[a]) % p;
            } else {
                acc[0] = (acc[0] + coef * W0_full[a] % p * W0_full[b]) % p;
            }
        }
        eqs[i].nterms = 0;
        for (int m = 0; m < n2; m++) if (acc[m]) {
            eqs[i].col[eqs[i].nterms] = m;
            eqs[i].val[eqs[i].nterms] = (uint32_t)acc[m];
            eqs[i].nterms++;
        }
    }
}

static int compute_mult_matrix(const MonSpace *ms, int k, uint64_t p, const QuadEq *eqs,
                               const uint64_t *ell, uint64_t *MT, int *out_nbasis) {
    int nmon = ms->nmon, D = ms->D, N = 1 << k;
    int *piv_of = (int *)malloc((size_t)nmon * sizeof(int));
    for (int i = 0; i < nmon; i++) piv_of[i] = -1;
    int nmult = 0;
    while (nmult < nmon && ms->deg[nmult] <= D - 2) nmult++;
    uint32_t *piv_data = (uint32_t *)malloc((size_t)nmon * (size_t)nmon * sizeof(uint32_t));
    uint32_t *row = (uint32_t *)malloc((size_t)nmon * sizeof(uint32_t));
    int npiv = 0;

    for (int d = 0; d <= D - 2; d++) {
        for (int m = 0; m < nmult; m++) {
            if (ms->deg[m] != d) continue;
            for (int eq_i = 0; eq_i < k; eq_i++) {
                const QuadEq *q = &eqs[eq_i];
                int top_col = 0;
                memset(row, 0, (size_t)nmon * sizeof(uint32_t));
                for (int t = 0; t < q->nterms; t++) {
                    int qc = q->col[t];
                    uint8_t e[6];
                    for (int v = 0; v < k; v++) e[v] = (uint8_t)(ms->exps[m][v] + ms->exps[qc][v]);
                    int prod = ms_lookup(ms, e);
                    row[prod] = (uint32_t)((row[prod] + q->val[t]) % p);
                    if (prod > top_col) top_col = prod;
                }
                int lead = -1;
                for (int c = top_col; c >= 0; c--) {
                    uint32_t v = row[c];
                    if (!v) continue;
                    int pi = piv_of[c];
                    if (pi >= 0) {
                        uint32_t *pr = piv_data + (size_t)pi * nmon;
                        uint64_t f = v;
                        for (int c2 = c; c2 >= 0; c2--)
                            if (pr[c2]) row[c2] = (uint32_t)((row[c2] + p - f * pr[c2] % p) % p);
                    } else { lead = c; break; }
                }
                if (lead >= 0) {
                    if (lead == 0) { free(piv_of); free(piv_data); free(row); *out_nbasis = 0; return 0; }
                    uint64_t inv = mod_inv(row[lead], p);
                    uint32_t *pr = piv_data + (size_t)npiv * nmon;
                    for (int c2 = 0; c2 <= lead; c2++) pr[c2] = (uint32_t)(inv * row[c2] % p);
                    for (int c2 = lead + 1; c2 < nmon; c2++) pr[c2] = 0;
                    piv_of[lead] = npiv++;
                }
            }
        }
    }

    int basis[256], nb = 0, col_to_b[2000];
    for (int i = 0; i < nmon; i++) col_to_b[i] = -1;
    for (int c = 0; c < nmon; c++) if (piv_of[c] < 0) {
        if (nb < 256) basis[nb] = c;
        col_to_b[c] = nb++;
    }
    *out_nbasis = nb;
    if (nb != N) { free(piv_of); free(piv_data); free(row); return 0; }

    memset(MT, 0, (size_t)N * (size_t)N * sizeof(uint64_t));
    for (int bi = 0; bi < N; bi++) {
        int bm = basis[bi];
        for (int v = 0; v < k; v++) {
            uint64_t w = ell[v] % p;
            if (!w) continue;
            int pm = ms->mul_idx[bm * k + v];
            if (pm < 0) { free(piv_of); free(piv_data); free(row); return 0; }
            if (piv_of[pm] < 0) {
                int bj = col_to_b[pm];
                MT[bj * N + bi] = (MT[bj * N + bi] + w) % p;
            } else {
                memset(row, 0, (size_t)nmon * sizeof(uint32_t));
                row[pm] = 1;
                for (int c = pm; c >= 0; c--) {
                    uint32_t rv = row[c];
                    if (!rv) continue;
                    int pi = piv_of[c];
                    if (pi >= 0) {
                        uint32_t *pr = piv_data + (size_t)pi * nmon;
                        uint64_t f = rv;
                        for (int c2 = c; c2 >= 0; c2--)
                            if (pr[c2]) row[c2] = (uint32_t)((row[c2] + p - f * pr[c2] % p) % p);
                    } else {
                        int bj = col_to_b[c];
                        MT[bj * N + bi] = (MT[bj * N + bi] + w * rv) % p;
                    }
                }
            }
        }
    }
    free(piv_of); free(piv_data); free(row);
    return 1;
}

static void charpoly_mod(int N, const uint64_t *A_in, uint64_t p, uint64_t *cp) {
    uint64_t H[64][64];
    for (int i = 0; i < N; i++)
        for (int j = 0; j < N; j++)
            H[i][j] = A_in[i * N + j] % p;
    for (int col = 0; col < N - 2; col++) {
        int piv = -1;
        for (int r = col + 1; r < N; r++) if (H[r][col]) { piv = r; break; }
        if (piv < 0) continue;
        if (piv != col + 1) {
            for (int j = col; j < N; j++) { uint64_t t = H[piv][j]; H[piv][j] = H[col + 1][j]; H[col + 1][j] = t; }
            for (int i = 0; i < N; i++) { uint64_t t = H[i][piv]; H[i][piv] = H[i][col + 1]; H[i][col + 1] = t; }
        }
        uint64_t inv = mod_inv(H[col + 1][col], p);
        for (int r = col + 2; r < N; r++) {
            if (!H[r][col]) continue;
            uint64_t f = H[r][col] * inv % p;
            for (int j = col; j < N; j++) H[r][j] = (H[r][j] + p - f * H[col + 1][j] % p) % p;
            for (int i = 0; i < N; i++) H[i][col + 1] = (H[i][col + 1] + f * H[i][r] % p) % p;
        }
    }
    uint64_t P[65][65];
    memset(P, 0, sizeof(P));
    P[0][0] = 1;
    for (int k = 1; k <= N; k++) {
        for (int d = 0; d < k; d++) {
            P[k][d + 1] = (P[k][d + 1] + P[k - 1][d]) % p;
            P[k][d] = (P[k][d] + p - H[k - 1][k - 1] * P[k - 1][d] % p) % p;
        }
        uint64_t prod = 1;
        for (int i = 1; i < k; i++) {
            prod = prod * H[k - i][k - i - 1] % p;
            uint64_t c = prod * H[k - i - 1][k - 1] % p;
            if (!c) continue;
            for (int d = 0; d <= k - i - 1; d++)
                P[k][d] = (P[k][d] + p - c * P[k - i - 1][d] % p) % p;
        }
    }
    for (int d = 0; d <= N; d++) cp[d] = P[N][d];
}

typedef struct { int deg; uint64_t c[130]; } Poly;

static void poly_trim(Poly *a, uint64_t p) {
    while (a->deg >= 0 && a->c[a->deg] % p == 0) a->deg--;
    for (int i = 0; i <= a->deg; i++) a->c[i] %= p;
}

static void poly_mod(Poly *a, const Poly *m, uint64_t p) {
    poly_trim(a, p);
    uint64_t inv_lc = mod_inv(m->c[m->deg], p);
    while (a->deg >= m->deg) {
        int sh = a->deg - m->deg;
        uint64_t f = a->c[a->deg] * inv_lc % p;
        for (int i = 0; i <= m->deg; i++)
            a->c[i + sh] = (a->c[i + sh] + p - f * m->c[i] % p) % p;
        poly_trim(a, p);
    }
}

static void poly_mul_mod(const Poly *a, const Poly *b, const Poly *m, uint64_t p, Poly *out) {
    Poly r;
    r.deg = (a->deg < 0 || b->deg < 0) ? -1 : a->deg + b->deg;
    if (r.deg >= 0) memset(r.c, 0, (size_t)(r.deg + 1) * sizeof(uint64_t));
    for (int i = 0; i <= a->deg; i++)
        if (a->c[i])
            for (int j = 0; j <= b->deg; j++)
                r.c[i + j] = (r.c[i + j] + a->c[i] * b->c[j]) % p;
    poly_mod(&r, m, p);
    *out = r;
}

static void poly_pow_mod(const Poly *base, uint64_t e, const Poly *m, uint64_t p, Poly *out) {
    Poly r, b = *base;
    r.deg = 0; r.c[0] = 1;
    while (e) {
        if (e & 1) poly_mul_mod(&r, &b, m, p, &r);
        e >>= 1;
        if (e) poly_mul_mod(&b, &b, m, p, &b);
    }
    *out = r;
}

static void poly_gcd(Poly a, Poly b, uint64_t p, Poly *out) {
    poly_trim(&a, p); poly_trim(&b, p);
    while (b.deg >= 0) { poly_mod(&a, &b, p); Poly t = a; a = b; b = t; }
    if (a.deg >= 0) {
        uint64_t inv = mod_inv(a.c[a.deg], p);
        for (int i = 0; i <= a.deg; i++) a.c[i] = a.c[i] * inv % p;
    }
    *out = a;
}

static void poly_div_exact(Poly a, const Poly *b, uint64_t p, Poly *q) {
    poly_trim(&a, p);
    memset(q->c, 0, sizeof(q->c));
    q->deg = a.deg - b->deg;
    if (q->deg < 0) return;
    uint64_t inv = mod_inv(b->c[b->deg], p);
    for (int i = a.deg; i >= b->deg; i--) {
        uint64_t f = a.c[i] * inv % p;
        q->c[i - b->deg] = f;
        if (f) for (int j = 0; j <= b->deg; j++)
            a.c[i - b->deg + j] = (a.c[i - b->deg + j] + p - f * b->c[j] % p) % p;
    }
    poly_trim(q, p);
}

static int ddf_cycle_type(int N, const uint64_t *cp, uint64_t p, int *counts) {
    Poly f; f.deg = N;
    for (int i = 0; i <= N; i++) f.c[i] = cp[i] % p;
    Poly df; df.deg = N - 1;
    for (int i = 1; i <= N; i++) df.c[i - 1] = cp[i] * (uint64_t)i % p;
    Poly g;
    poly_gcd(f, df, p, &g);
    if (g.deg != 0) return 0;
    memset(counts, 0, (size_t)(N + 1) * sizeof(int));
    Poly h; h.deg = 1; h.c[0] = 0; h.c[1] = 1;
    int d = 1;
    while (f.deg >= 2 * d) {
        poly_pow_mod(&h, p, &f, p, &h);
        Poly hm = h;
        hm.c[1] = (hm.c[1] + p - 1) % p;
        poly_trim(&hm, p);
        poly_gcd(hm, f, p, &g);
        if (g.deg > 0) {
            counts[d] = g.deg / d;
            Poly q;
            poly_div_exact(f, &g, p, &q);
            f = q;
            poly_mod(&h, &f, p);
        }
        d++;
    }
    if (f.deg > 0) counts[f.deg] += 1;
    return 1;
}

int main(void) {
    /* Reads test cases from stdin: M k p Z[0..k-1] x0 W0_full[0..M-1] ell[0..k-1] */
    int M, k;
    uint64_t p;
    while (scanf("%d %d %llu", &M, &k, (unsigned long long *)&p) == 3) {
        int Z[6];
        for (int i = 0; i < k; i++) if (scanf("%d", &Z[i]) != 1) return 2;
        uint64_t x0, W0_full[32] = {0}, ell[6], Rvals[6];
        if (scanf("%llu", (unsigned long long *)&x0) != 1) return 2;
        for (int u = 0; u < M; u++) if (scanf("%llu", (unsigned long long *)&W0_full[u]) != 1) return 2;
        for (int i = 0; i < k; i++) if (scanf("%llu", (unsigned long long *)&ell[i]) != 1) return 2;
        uint64_t x0M = mod_pow(x0, (uint64_t)M, p);
        if (x0M == 1) { printf("FAIL_X0\n"); return 3; }
        uint64_t denom = mod_inv((1 + p - x0M) % p, p);
        for (int i = 0; i < k; i++) Rvals[i] = mod_pow(x0, (uint64_t)((2 * Z[i]) % M), p) * denom % p;
        int N = 1 << k;
        int D = (k <= 4) ? k + 1 : (k == 5 ? 6 : 7);
        MonSpace ms; ms_init(&ms, k, D);
        QuadEq eqs[6]; build_eqs(&ms, M, k, Z, p, W0_full, Rvals, eqs);
        uint64_t MT[64 * 64], cp[65];
        int nb = 0;
        if (!compute_mult_matrix(&ms, k, p, eqs, ell, MT, &nb)) { printf("FAIL_DIM nb=%d\n", nb); return 4; }
        charpoly_mod(N, MT, p, cp);
        int counts[65];
        if (!ddf_cycle_type(N, cp, p, counts)) { printf("FAIL_SEP\n"); return 5; }
        int first = 1;
        for (int d = 1; d <= N; d++) if (counts[d]) {
            printf("%s%d:%d", first ? "" : ",", d, counts[d]);
            first = 0;
        }
        printf("\n");
        ms_free(&ms);
    }
    return 0;
}
"""


def check_jordan(counts_list, N: int):
    has_trans = any(c.get(N, 0) == 1 for c in counts_list)
    pcyc_lo = N // 2 + 1
    pcyc_hi = 3 if N == 4 else N - 3
    has_pcyc = any(
        d >= pcyc_lo and d <= pcyc_hi and sp.isprime(d) and cnt == 1
        for c in counts_list
        for d, cnt in c.items()
    )
    has_odd = any(
        sum(cnt for d, cnt in c.items() if d % 2 == 0) % 2 == 1
        for c in counts_list
    )
    return has_trans and has_pcyc and has_odd


def sympy_crosscheck_m7_w5():
    """Independent pure-SymPy GF(101) audit of M=7, w=5 (Z=(0,1), S_4)."""
    p = 101
    M = 7
    Z = [0, 1]
    F0, F1, T = sp.symbols("F0 F1 T")
    for x0, W0, ell, exp_cyc in WITNESSES[0][2]:
        W_full = {u: val for u, val in zip([2, 3, 4, 5, 6], W0)}
        denom = pow((1 - pow(x0, M, p)) % p, -1, p)
        eqs = []
        for z in Z:
            target = (2 * z) % M
            expr = -(pow(x0, target, p) * denom % p)
            for a in range(M):
                b = (target - a) % M
                if a > b:
                    continue
                coef = 1 if a == b else 2
                ta = (F0 if a == 0 else F1) if a in Z else W_full[a]
                tb = (F0 if b == 0 else F1) if b in Z else W_full[b]
                expr += coef * ta * tb
            eqs.append(sp.expand(expr))
        # Eliminate to univariate polynomial in T = ell[0]*F0 + ell[1]*F1
        G = sp.groebner(eqs + [T - ell[0] * F0 - ell[1] * F1], F0, F1, T, order="lex", domain=sp.GF(p))
        uni = sp.Poly(G[-1], T, domain=sp.GF(p))
        assert uni.degree() == 4
        facs = sp.factor_list(uni)[1]
        got = {}
        for f, mult in facs:
            assert mult == 1
            got[f.degree()] = got.get(f.degree(), 0) + 1
        assert got == exp_cyc, (got, exp_cyc)


def main() -> int:
    t0 = time.time()
    p = 101
    if shutil.which("gcc") is None:
        print("ERROR: gcc not found in PATH.")
        return 1

    # Build stdin payload for all 17 orbits
    lines = []
    expected_all = []
    for M, Z, wits in WITNESSES:
        k = len(Z)
        S = [u for u in range(M) if u not in Z]
        for x0, W0, ell, exp_cyc in wits:
            W_full = [0] * M
            for u, val in zip(S, W0):
                W_full[u] = val
            lines.append(
                f"{M} {k} {p} "
                + " ".join(map(str, Z))
                + f" {x0} "
                + " ".join(map(str, W_full))
                + " "
                + " ".join(map(str, ell))
            )
            expected_all.append((M, Z, x0, exp_cyc))

    with tempfile.TemporaryDirectory() as td:
        src = os.path.join(td, "galois_cert.c")
        exe = os.path.join(td, "galois_cert.exe" if os.name == "nt" else "galois_cert")
        with open(src, "w", encoding="utf-8") as f:
            f.write(C_SOURCE)
        comp = subprocess.run(
            ["gcc", "-O2", "-std=c11", "-Wall", "-Wextra", "-o", exe, src],
            capture_output=True, text=True,
        )
        if comp.returncode != 0:
            print("Compile error:\n", comp.stderr)
            return 1
        run = subprocess.run(
            [exe], input="\n".join(lines) + "\n", capture_output=True, text=True
        )
        if run.returncode != 0:
            print("Runtime error:\n", run.stdout, run.stderr)
            return 1
        out_lines = [ln.strip() for ln in run.stdout.strip().splitlines() if ln.strip()]
        assert len(out_lines) == len(expected_all)

    idx = 0
    summary = {}
    for M, Z, wits in WITNESSES:
        k = len(Z)
        w = M - k
        N = 1 << k
        cyc_list = []
        for x0, W0, ell, exp_cyc in wits:
            got_str = out_lines[idx]
            idx += 1
            got = {int(a): int(b) for a, b in (pair.split(":") for pair in got_str.split(","))}
            assert sum(d * cnt for d, cnt in got.items()) == N
            assert got == exp_cyc, ((M, Z, x0), got, exp_cyc)
            cyc_list.append(got)
        assert check_jordan(cyc_list, N), (M, Z, cyc_list)
        summary[(M, w)] = summary.get((M, w), 0) + 1

    # Independent SymPy cross-check on M=7, w=5
    sympy_crosscheck_m7_w5()

    for (M, w), cnt in sorted(summary.items()):
        k = M - w
        print(f"[G-{M}-{w}] PASS: {cnt}/{cnt} AGL_1 orbits certified G_1^{{geom}} = S_{1<<k} over K_0 (p={p}, R=1/(1-x)).")
    print("[G-X] PASS: Independent pure-SymPy GF(101) cross-check of M=7, w=5 (S_4) matched.")
    print(f"\nALL 17/17 ORBITS CERTIFIED G_1^{{geom}} = S_{{2^k}} in {time.time() - t0:.2f} s (zero float64).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
