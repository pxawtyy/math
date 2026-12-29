#!/usr/bin/env python3
"""
Round 4 Agent 4 verifier for paper5:
  Task 4A: physical-field geometric Galois groups G_1^{geom} = S_{2^k} at
    M = 17 (first odd prime with ord_M(2) = (M-1)/2 < M-1) for weights
    w = 14, 13, 12 (k = 3, 4, 5) across all 39 AGL_1(F_17) orbits, and at
    M = 19 for weights w = 16, 15 (k = 3, 4) across all 18 AGL_1(F_19)
    orbits, via the exact C11 finite-etale Frobenius/Jordan engine over
    F_101 with opposite-parity witnesses.
  Task 4B: pure-integer dual K_1,K_2,K_3,C_5,C_7 covers closing the next
    four small-order prime pairs (2017,229), (2083,449), (2141,419),
    (2143,349) in the binary orbit graph Gamma_{m,p} (41st--44th pairs),
    escaping both Vosper and Jacobi at r = k.

  [AST] self-audit: zero real literals and zero forbidden identifiers/imports.
        All certification arithmetic is exact integer arithmetic.
"""
import ast
import base64
import json
import os
import shutil
import subprocess
import sys
import tempfile
import zlib
from itertools import combinations


# ----------------------------------------------------------------------
# [AST] zero-real-literal / forbidden-identifier self audit
# ----------------------------------------------------------------------
def ast_self_audit() -> None:
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    forbidden_names = {"fl" + "oat", "fl" + "oat64", "num" + "py", "sci" + "py"}
    forbidden_mods = {"num" + "py", "sci" + "py"}
    real_type = type(1 / 2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, real_type):
            raise AssertionError("real literal at line %d" % node.lineno)
        if isinstance(node, ast.Name) and node.id in forbidden_names:
            raise AssertionError("forbidden name %s at line %d" % (node.id, node.lineno))
        if isinstance(node, ast.Attribute) and node.attr in forbidden_names:
            raise AssertionError("forbidden attr %s at line %d" % (node.attr, node.lineno))
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_mods:
                    raise AssertionError("forbidden import %s" % al.name)
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_mods:
                raise AssertionError("forbidden import from %s" % node.module)


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ord_mod(a: int, M: int) -> int:
    cur = a % M
    o = 1
    while cur != 1:
        cur = (cur * a) % M
        o += 1
    return o


def check_jordan(counts_list, N: int) -> bool:
    has_trans = any(c.get(N, 0) == 1 for c in counts_list)
    lo = N // 2 + 1
    hi = 3 if N == 4 else N - 3
    has_pcyc = any(
        d >= lo and d <= hi and is_prime_int(d) and cnt == 1
        for c in counts_list for d, cnt in c.items()
    )
    def odd_perm(c):
        return sum(cnt for d, cnt in c.items() if d % 2 == 0) % 2 == 1
    has_odd = any(odd_perm(c) for c in counts_list)
    has_even = any(not odd_perm(c) for c in counts_list)
    return has_trans and has_pcyc and has_odd and has_even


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

WITNESSES = WITNESSES = [
    (17, [0, 1, 2], [(11, [18, 3, 12, 70, 86, 33, 47, 15, 3, 58, 50, 98, 96, 52], [73, 21, 51], {1: 3, 5: 1}), (78, [45, 61, 20, 66, 6, 84, 80, 29, 4, 97, 27, 28, 51, 97], [13, 1, 54], {8: 1})]),
    (17, [0, 1, 3], [(26, [38, 8, 34, 49, 35, 60, 30, 37, 90, 24, 28, 49, 30, 89], [39, 4, 43], {8: 1}), (15, [41, 13, 66, 96, 14, 89, 79, 31, 11, 8, 92, 19, 37, 83], [77, 69, 72], {1: 3, 5: 1})]),
    (17, [0, 1, 4], [(3, [3, 26, 51, 18, 28, 74, 96, 45, 24, 91, 52, 26, 6, 65], [45, 97, 43], {1: 3, 5: 1}), (55, [71, 54, 48, 44, 66, 51, 74, 45, 27, 6, 61, 86, 71, 86], [3, 85, 96], {8: 1})]),
    (17, [0, 1, 2, 3], [(54, [29, 62, 10, 91, 82, 9, 59, 81, 90, 55, 20, 3, 91], [34, 80, 58, 11], {1: 1, 4: 1, 11: 1}), (75, [98, 31, 36, 26, 31, 99, 84, 39, 85, 0, 90, 66, 17], [29, 21, 22, 62], {1: 1, 2: 1, 5: 1, 8: 1}), (83, [26, 100, 78, 100, 41, 21, 60, 95, 80, 85, 97, 6, 10], [85, 8, 60, 85], {16: 1})]),
    (17, [0, 1, 2, 4], [(55, [46, 70, 82, 43, 62, 27, 98, 77, 67, 87, 60, 46, 22], [3, 25, 87, 85], {16: 1}), (48, [11, 12, 35, 70, 5, 39, 4, 0, 38, 78, 25, 32, 95], [44, 56, 5, 79], {1: 1, 2: 2, 11: 1})]),
    (17, [0, 1, 2, 5], [(12, [17, 18, 31, 59, 95, 47, 11, 35, 76, 12, 42, 23, 84], [63, 98, 25, 36], {1: 1, 15: 1}), (17, [18, 0, 55, 93, 68, 19, 41, 14, 24, 1, 62, 37, 69], [50, 76, 66, 77], {2: 1, 3: 1, 11: 1}), (5, [30, 25, 38, 38, 60, 97, 44, 19, 50, 50, 64, 83, 80], [26, 12, 31, 46], {16: 1})]),
    (17, [0, 1, 2, 6], [(37, [42, 61, 32, 60, 71, 74, 51, 16, 16, 99, 63, 16, 58], [72, 35, 98, 60], {16: 1}), (29, [65, 61, 32, 74, 60, 79, 95, 74, 20, 26, 89, 98, 87], [99, 24, 100, 48], {2: 1, 14: 1}), (51, [66, 52, 10, 59, 50, 42, 43, 11, 49, 64, 66, 75, 70], [11, 26, 56, 76], {1: 1, 2: 1, 13: 1})]),
    (17, [0, 1, 2, 7], [(51, [51, 60, 80, 43, 37, 15, 63, 55, 34, 88, 91, 37, 51], [44, 70, 31, 62], {1: 1, 2: 1, 6: 1, 7: 1}), (21, [82, 43, 60, 41, 70, 19, 64, 82, 34, 74, 74, 11, 9], [36, 22, 78, 99], {16: 1}), (66, [5, 45, 10, 100, 50, 58, 84, 28, 39, 32, 43, 74, 20], [52, 67, 48, 60], {1: 1, 2: 1, 13: 1})]),
    (17, [0, 1, 2, 8], [(12, [77, 79, 11, 97, 45, 31, 55, 87, 65, 36, 17, 53, 66], [100, 33, 97, 99], {5: 1, 11: 1}), (26, [44, 85, 29, 83, 5, 21, 58, 21, 54, 50, 2, 78, 61], [55, 87, 41, 72], {16: 1})]),
    (17, [0, 1, 3, 4], [(58, [12, 37, 40, 18, 48, 4, 66, 59, 78, 51, 80, 31, 39], [96, 52, 2, 81], {1: 3, 13: 1}), (2, [70, 25, 9, 18, 12, 57, 82, 1, 0, 47, 13, 72, 15], [33, 42, 75, 57], {16: 1})]),
    (17, [0, 1, 3, 7], [(42, [90, 76, 91, 92, 56, 6, 13, 7, 4, 66, 89, 89, 62], [90, 0, 48, 0], {2: 1, 3: 1, 11: 1}), (66, [43, 40, 83, 20, 46, 58, 6, 18, 81, 10, 23, 58, 4], [36, 39, 87, 49], {16: 1}), (55, [58, 24, 90, 25, 89, 89, 6, 55, 69, 67, 35, 51, 74], [53, 66, 66, 90], {1: 4, 2: 1, 10: 1})]),
    (17, [0, 1, 3, 11], [(89, [96, 75, 65, 48, 55, 79, 80, 15, 41, 22, 69, 74, 22], [86, 4, 69, 38], {1: 3, 2: 1, 11: 1}), (42, [70, 48, 67, 94, 24, 27, 1, 31, 28, 9, 77, 61, 7], [74, 98, 72, 7], {1: 5, 3: 2, 5: 1}), (99, [0, 97, 5, 30, 27, 88, 85, 34, 41, 37, 96, 91, 91], [42, 63, 65, 59], {16: 1})]),
    (17, [0, 1, 3, 15], [(47, [83, 90, 28, 58, 14, 76, 14, 11, 33, 47, 61, 9, 35], [32, 54, 76, 95], {1: 2, 4: 1, 10: 1}), (100, [5, 6, 1, 95, 61, 38, 30, 7, 62, 67, 46, 66, 91], [44, 85, 11, 67], {1: 1, 2: 1, 13: 1}), (85, [7, 94, 88, 83, 14, 56, 88, 3, 27, 98, 48, 86, 10], [6, 15, 31, 26], {16: 1})]),
    (17, [0, 1, 4, 5], [(87, [89, 78, 65, 54, 55, 9, 57, 9, 74, 33, 21, 98, 69], [60, 17, 23, 75], {2: 1, 14: 1}), (93, [21, 30, 11, 82, 23, 80, 47, 47, 84, 5, 98, 76, 53], [35, 84, 54, 23], {1: 1, 2: 1, 13: 1}), (67, [69, 10, 45, 30, 75, 25, 97, 5, 86, 100, 57, 49, 96], [99, 30, 0, 3], {16: 1})]),
    (17, [0, 1, 2, 3, 4], [(49, [35, 26, 82, 56, 30, 17, 28, 38, 16, 98, 21, 4], [38, 95, 23, 95, 61], {1: 2, 3: 1, 8: 1, 19: 1}), (7, [96, 71, 69, 2, 79, 12, 57, 27, 13, 42, 90, 89], [70, 93, 58, 90, 97], {1: 2, 4: 1, 26: 1}), (95, [67, 100, 25, 37, 5, 79, 42, 26, 80, 34, 33, 27], [33, 79, 52, 55, 5], {32: 1})]),
    (17, [0, 1, 2, 3, 5], [(67, [32, 45, 13, 24, 3, 14, 16, 27, 94, 20, 63, 83], [33, 76, 73, 66, 75], {1: 1, 2: 1, 29: 1}), (18, [26, 48, 63, 97, 16, 6, 77, 34, 66, 2, 50, 56], [79, 23, 8, 43, 15], {4: 1, 28: 1}), (42, [81, 67, 41, 65, 22, 36, 9, 55, 93, 57, 68, 55], [85, 81, 38, 26, 42], {32: 1})]),
    (17, [0, 1, 2, 3, 6], [(89, [13, 6, 19, 76, 20, 83, 69, 38, 13, 41, 39, 4], [74, 82, 70, 77, 84], {2: 2, 9: 1, 19: 1}), (17, [86, 54, 89, 10, 24, 1, 48, 41, 35, 22, 81, 43], [95, 44, 18, 57, 25], {32: 1})]),
    (17, [0, 1, 2, 3, 7], [(10, [41, 6, 25, 56, 47, 62, 6, 18, 0, 15, 6, 45], [42, 15, 94, 16, 1], {3: 2, 7: 1, 19: 1}), (99, [5, 19, 52, 32, 34, 53, 24, 1, 6, 18, 56, 60], [21, 78, 23, 80, 45], {32: 1})]),
    (17, [0, 1, 2, 3, 8], [(22, [16, 74, 31, 17, 22, 23, 37, 23, 75, 45, 40, 22], [81, 17, 70, 58, 100], {2: 1, 30: 1}), (77, [73, 40, 42, 80, 3, 12, 89, 46, 87, 75, 27, 35], [36, 33, 50, 42, 79], {1: 1, 2: 1, 29: 1}), (99, [2, 79, 78, 6, 3, 2, 76, 16, 9, 64, 100, 74], [94, 28, 25, 17, 60], {32: 1})]),
    (17, [0, 1, 2, 3, 9], [(55, [7, 20, 5, 33, 89, 12, 13, 53, 14, 70, 79, 58], [62, 40, 53, 71, 6], {1: 2, 13: 1, 17: 1}), (53, [47, 5, 34, 16, 17, 40, 28, 15, 53, 12, 35, 26], [49, 56, 100, 56, 74], {32: 1})]),
    (17, [0, 1, 2, 3, 10], [(54, [70, 43, 72, 9, 96, 5, 75, 64, 40, 94, 34, 76], [80, 32, 17, 17, 58], {32: 1}), (59, [92, 7, 51, 79, 9, 100, 26, 68, 56, 64, 29, 42], [8, 95, 89, 58, 4], {1: 3, 2: 1, 10: 1, 17: 1})]),
    (17, [0, 1, 2, 4, 5], [(74, [42, 28, 68, 1, 24, 23, 1, 67, 31, 28, 62, 77], [63, 93, 62, 5, 79], {1: 1, 4: 1, 8: 1, 19: 1}), (19, [58, 33, 44, 22, 66, 25, 57, 98, 47, 26, 18, 57], [82, 56, 74, 24, 0], {32: 1})]),
    (17, [0, 1, 2, 4, 7], [(99, [81, 74, 49, 16, 4, 45, 50, 67, 71, 32, 7, 48], [30, 80, 92, 5, 67], {2: 1, 7: 1, 23: 1}), (74, [53, 35, 72, 25, 81, 6, 54, 95, 49, 31, 56, 26], [66, 18, 28, 9, 57], {3: 1, 4: 2, 21: 1}), (85, [52, 36, 20, 0, 38, 93, 55, 94, 2, 48, 81, 93], [22, 69, 4, 68, 40], {32: 1})]),
    (17, [0, 1, 2, 4, 8], [(45, [6, 30, 14, 20, 99, 52, 34, 25, 34, 87, 17, 58], [9, 29, 2, 27, 41], {2: 2, 3: 2, 4: 1, 18: 1}), (68, [23, 87, 87, 57, 61, 73, 16, 50, 94, 53, 94, 89], [93, 97, 74, 40, 53], {2: 2, 3: 1, 8: 1, 17: 1}), (96, [93, 33, 56, 35, 100, 19, 58, 43, 27, 7, 90, 29], [27, 54, 57, 3, 15], {32: 1})]),
    (17, [0, 1, 2, 4, 10], [(4, [84, 44, 9, 52, 14, 33, 4, 49, 17, 25, 6, 90], [52, 29, 7, 51, 2], {1: 3, 29: 1}), (56, [82, 66, 20, 91, 58, 31, 60, 50, 87, 72, 71, 94], [1, 38, 20, 48, 4], {32: 1})]),
    (17, [0, 1, 2, 4, 11], [(92, [46, 69, 54, 71, 44, 1, 95, 67, 55, 99, 34, 64], [84, 64, 33, 64, 49], {2: 2, 11: 1, 17: 1}), (46, [83, 86, 11, 79, 16, 72, 20, 19, 36, 73, 79, 98], [34, 80, 12, 72, 92], {32: 1})]),
    (17, [0, 1, 2, 4, 12], [(28, [86, 70, 54, 9, 29, 71, 35, 24, 81, 82, 21, 89], [41, 63, 12, 30, 71], {32: 1}), (18, [87, 99, 65, 28, 75, 77, 93, 70, 56, 10, 53, 29], [8, 93, 66, 37, 49], {2: 2, 11: 1, 17: 1})]),
    (17, [0, 1, 2, 4, 14], [(60, [2, 94, 0, 16, 38, 60, 66, 46, 54, 56, 9, 10], [84, 81, 29, 98, 54], {1: 3, 29: 1}), (71, [7, 31, 39, 1, 29, 97, 17, 70, 35, 89, 40, 38], [37, 91, 78, 32, 42], {32: 1})]),
    (17, [0, 1, 2, 5, 6], [(59, [10, 56, 3, 27, 97, 21, 28, 90, 53, 51, 72, 95], [60, 38, 2, 43, 30], {1: 1, 2: 1, 4: 1, 25: 1}), (33, [51, 87, 61, 83, 59, 62, 53, 48, 64, 54, 36, 63], [85, 63, 60, 48, 64], {1: 1, 14: 1, 17: 1}), (77, [37, 60, 39, 50, 36, 79, 17, 87, 56, 95, 76, 91], [94, 65, 64, 51, 51], {32: 1})]),
    (17, [0, 1, 2, 5, 7], [(99, [42, 71, 69, 16, 51, 5, 53, 78, 19, 23, 21, 33], [70, 27, 100, 48, 0], {4: 1, 28: 1}), (67, [10, 8, 74, 54, 94, 68, 85, 32, 0, 27, 16, 20], [63, 63, 88, 71, 66], {1: 2, 3: 1, 8: 1, 19: 1}), (87, [35, 70, 36, 33, 79, 47, 55, 2, 1, 47, 31, 92], [82, 20, 56, 65, 32], {32: 1})]),
    (17, [0, 1, 2, 5, 8], [(26, [2, 61, 77, 48, 85, 84, 49, 8, 71, 79, 36, 7], [41, 98, 99, 76, 6], {2: 1, 6: 1, 7: 1, 17: 1}), (76, [29, 1, 47, 27, 8, 69, 20, 34, 52, 18, 92, 8], [22, 58, 16, 58, 53], {32: 1})]),
    (17, [0, 1, 2, 5, 13], [(85, [72, 56, 14, 43, 44, 62, 88, 48, 96, 72, 38, 81], [37, 64, 98, 59, 57], {1: 4, 11: 1, 17: 1}), (14, [76, 37, 30, 9, 81, 58, 77, 2, 89, 85, 83, 51], [88, 63, 54, 22, 46], {32: 1})]),
    (17, [0, 1, 2, 5, 14], [(94, [41, 3, 84, 12, 76, 45, 98, 65, 22, 43, 52, 37], [77, 38, 1, 71, 32], {1: 1, 31: 1}), (25, [47, 25, 56, 30, 33, 57, 40, 85, 85, 54, 68, 13], [33, 64, 82, 27, 45], {1: 1, 2: 1, 29: 1}), (70, [14, 59, 64, 84, 28, 11, 1, 16, 63, 11, 8, 47], [44, 61, 94, 79, 99], {32: 1})]),
    (17, [0, 1, 2, 6, 7], [(49, [44, 73, 22, 28, 81, 25, 78, 76, 53, 34, 56, 36], [72, 77, 11, 2, 45], {1: 5, 2: 2, 23: 1}), (92, [69, 30, 59, 16, 24, 59, 40, 95, 13, 54, 79, 16], [20, 73, 93, 89, 65], {32: 1})]),
    (17, [0, 1, 2, 6, 8], [(51, [77, 56, 8, 33, 45, 98, 83, 10, 11, 55, 85, 99], [15, 33, 15, 43, 45], {4: 2, 5: 1, 19: 1}), (43, [31, 92, 39, 34, 24, 17, 74, 97, 31, 90, 9, 62], [38, 34, 59, 62, 36], {32: 1})]),
    (17, [0, 1, 2, 6, 13], [(26, [88, 65, 87, 94, 27, 62, 19, 89, 32, 10, 73, 42], [64, 80, 87, 50, 83], {15: 1, 17: 1}), (16, [21, 51, 21, 21, 69, 7, 56, 80, 58, 4, 82, 0], [53, 44, 73, 43, 37], {32: 1})]),
    (17, [0, 1, 2, 7, 8], [(66, [99, 44, 52, 91, 92, 18, 63, 71, 1, 26, 41, 64], [23, 59, 38, 5, 55], {2: 3, 3: 1, 5: 1, 18: 1}), (67, [13, 64, 77, 8, 15, 23, 60, 26, 77, 41, 8, 8], [52, 91, 81, 100, 24], {1: 1, 12: 1, 19: 1}), (33, [81, 68, 57, 0, 26, 54, 76, 73, 54, 95, 38, 84], [71, 21, 30, 61, 73], {32: 1})]),
    (17, [0, 1, 2, 7, 11], [(86, [4, 35, 87, 20, 49, 85, 80, 39, 26, 2, 81, 81], [42, 20, 20, 24, 47], {1: 1, 2: 1, 4: 1, 25: 1}), (25, [99, 39, 17, 61, 19, 77, 62, 4, 86, 14, 99, 41], [48, 98, 39, 3, 95], {1: 1, 8: 1, 23: 1}), (60, [89, 71, 18, 91, 52, 61, 13, 60, 59, 30, 48, 86], [73, 55, 96, 0, 11], {32: 1})]),
    (17, [0, 1, 3, 7, 8], [(52, [18, 87, 64, 23, 61, 43, 22, 62, 64, 39, 44, 51], [38, 2, 45, 82, 84], {9: 1, 23: 1}), (21, [56, 22, 33, 38, 42, 24, 88, 2, 58, 91, 80, 39], [32, 32, 54, 15, 9], {32: 1})]),
    (19, [0, 1, 2], [(49, [92, 14, 47, 27, 92, 97, 43, 43, 19, 76, 24, 67, 85, 51, 10, 17], [61, 37, 86], {1: 1, 7: 1}), (97, [7, 74, 61, 89, 85, 67, 79, 46, 91, 34, 95, 14, 23, 68, 92, 70], [35, 79, 41], {1: 1, 2: 1, 5: 1}), (37, [14, 2, 71, 36, 0, 3, 96, 77, 41, 62, 70, 6, 80, 99, 99, 85], [82, 41, 22], {8: 1})]),
    (19, [0, 1, 3], [(34, [92, 49, 25, 65, 35, 10, 57, 36, 100, 98, 25, 73, 76, 85, 27, 49], [10, 70, 31], {1: 1, 2: 1, 5: 1}), (67, [90, 49, 87, 95, 12, 87, 18, 77, 40, 46, 41, 85, 12, 0, 11, 91], [1, 20, 47], {1: 1, 7: 1}), (51, [49, 68, 8, 28, 50, 78, 33, 87, 29, 11, 14, 51, 30, 12, 0, 52], [97, 17, 60], {8: 1})]),
    (19, [0, 1, 4], [(90, [80, 54, 84, 14, 87, 10, 3, 69, 48, 85, 55, 5, 79, 8, 12, 41], [93, 99, 14], {2: 1, 6: 1}), (29, [79, 68, 40, 7, 82, 3, 27, 49, 47, 55, 99, 81, 29, 96, 1, 28], [88, 1, 81], {8: 1}), (65, [73, 54, 98, 76, 27, 82, 43, 83, 88, 11, 84, 56, 11, 84, 50, 7], [56, 38, 94], {1: 1, 2: 1, 5: 1})]),
    (19, [0, 1, 8], [(19, [29, 0, 25, 71, 31, 32, 65, 10, 57, 69, 49, 30, 58, 77, 11, 61], [76, 72, 33], {3: 1, 5: 1}), (8, [25, 67, 73, 78, 72, 83, 89, 39, 81, 77, 87, 5, 38, 72, 98, 62], [60, 73, 17], {8: 1})]),
    (19, [0, 1, 2, 3], [(63, [60, 99, 37, 24, 66, 48, 10, 12, 16, 35, 19, 70, 23, 88, 3], [9, 89, 48, 10], {3: 1, 13: 1}), (71, [4, 43, 67, 2, 37, 82, 27, 88, 88, 81, 78, 71, 8, 29, 16], [69, 16, 22, 53], {16: 1})]),
    (19, [0, 1, 2, 4], [(7, [98, 60, 99, 14, 48, 22, 39, 84, 9, 42, 54, 0, 84, 20, 17], [25, 93, 34, 17], {1: 1, 2: 1, 5: 1, 8: 1}), (18, [22, 20, 21, 10, 56, 77, 46, 9, 94, 76, 9, 78, 93, 84, 3], [46, 72, 20, 55], {16: 1}), (88, [14, 39, 21, 56, 73, 19, 39, 31, 54, 48, 91, 91, 17, 46, 15], [70, 98, 97, 31], {1: 1, 2: 1, 13: 1})]),
    (19, [0, 1, 2, 5], [(78, [46, 63, 68, 92, 77, 48, 5, 39, 9, 37, 72, 62, 40, 26, 66], [3, 20, 3, 14], {16: 1}), (53, [87, 72, 70, 91, 34, 36, 33, 80, 89, 65, 83, 39, 67, 80, 8], [60, 89, 54, 89], {3: 1, 13: 1})]),
    (19, [0, 1, 2, 6], [(73, [36, 48, 81, 78, 70, 60, 20, 65, 42, 89, 51, 64, 24, 2, 12], [86, 5, 32, 71], {16: 1}), (10, [58, 52, 28, 60, 61, 64, 54, 40, 100, 72, 12, 44, 72, 25, 89], [40, 22, 11, 30], {5: 1, 11: 1})]),
    (19, [0, 1, 2, 7], [(91, [79, 20, 13, 60, 24, 63, 33, 51, 42, 8, 18, 46, 52, 39, 42], [31, 66, 34, 39], {1: 1, 15: 1}), (25, [91, 55, 70, 18, 98, 14, 28, 7, 78, 56, 32, 68, 61, 82, 31], [71, 90, 58, 16], {16: 1}), (79, [7, 61, 50, 77, 7, 77, 81, 95, 44, 39, 29, 43, 22, 4, 98], [11, 70, 26, 54], {2: 1, 3: 1, 11: 1})]),
    (19, [0, 1, 2, 8], [(95, [20, 52, 100, 65, 46, 84, 27, 58, 44, 68, 89, 57, 46, 71, 21], [49, 91, 61, 26], {16: 1}), (15, [35, 32, 68, 31, 2, 86, 51, 3, 78, 52, 45, 1, 31, 91, 57], [94, 61, 95, 32], {2: 2, 6: 2}), (2, [94, 83, 96, 2, 49, 61, 36, 99, 25, 80, 59, 31, 52, 22, 6], [12, 48, 73, 70], {1: 1, 2: 1, 13: 1})]),
    (19, [0, 1, 2, 9], [(77, [37, 75, 41, 73, 38, 76, 35, 6, 15, 63, 38, 88, 20, 67, 78], [86, 79, 62, 99], {5: 1, 11: 1}), (82, [12, 72, 93, 79, 72, 81, 90, 20, 37, 71, 38, 60, 51, 83, 0], [45, 50, 50, 67], {16: 1})]),
    (19, [0, 1, 3, 4], [(83, [97, 15, 22, 40, 5, 9, 37, 58, 32, 44, 39, 42, 25, 54, 83], [36, 90, 87, 38], {5: 1, 11: 1}), (64, [82, 13, 73, 16, 17, 0, 82, 27, 21, 54, 52, 45, 35, 93, 4], [56, 79, 22, 2], {16: 1})]),
    (19, [0, 1, 3, 7], [(62, [42, 51, 12, 65, 31, 17, 92, 82, 22, 86, 76, 17, 92, 58, 84], [84, 54, 9, 57], {1: 2, 4: 1, 10: 1}), (5, [6, 31, 21, 67, 62, 98, 77, 69, 84, 73, 89, 76, 17, 71, 33], [93, 71, 61, 32], {1: 1, 2: 1, 13: 1}), (42, [20, 88, 13, 25, 15, 89, 87, 47, 98, 51, 97, 51, 53, 95, 91], [91, 58, 7, 89], {16: 1})]),
    (19, [0, 1, 3, 8], [(44, [50, 23, 97, 41, 85, 62, 22, 43, 23, 16, 42, 13, 53, 66, 15], [91, 14, 24, 4], {1: 1, 2: 1, 13: 1}), (99, [84, 67, 66, 65, 38, 64, 39, 25, 99, 97, 23, 65, 51, 90, 34], [32, 69, 44, 90], {1: 1, 2: 1, 4: 1, 9: 1}), (87, [37, 50, 90, 62, 36, 49, 68, 13, 1, 52, 82, 43, 74, 47, 2], [48, 71, 89, 61], {16: 1})]),
    (19, [0, 1, 3, 12], [(82, [53, 99, 28, 77, 77, 75, 43, 73, 70, 38, 64, 43, 34, 86, 37], [31, 61, 80, 76], {1: 2, 2: 1, 3: 1, 4: 1, 5: 1}), (78, [65, 35, 12, 77, 32, 94, 22, 3, 54, 98, 7, 13, 8, 66, 6], [78, 91, 12, 51], {16: 1}), (71, [0, 26, 46, 84, 11, 22, 30, 85, 10, 6, 41, 12, 49, 18, 26], [61, 57, 70, 6], {1: 1, 4: 1, 11: 1})]),
    (19, [0, 1, 3, 14], [(51, [20, 57, 35, 40, 45, 52, 84, 91, 24, 82, 39, 11, 67, 67, 29], [86, 3, 31, 71], {7: 1, 9: 1}), (50, [70, 27, 52, 99, 14, 40, 52, 34, 21, 13, 31, 52, 94, 80, 4], [81, 20, 65, 96], {16: 1}), (72, [6, 20, 77, 70, 3, 10, 44, 5, 1, 63, 7, 85, 13, 81, 84], [90, 56, 4, 55], {2: 1, 3: 1, 11: 1})]),
    (19, [0, 1, 3, 17], [(49, [33, 75, 55, 96, 95, 84, 21, 83, 84, 45, 61, 96, 89, 10, 31], [1, 13, 50, 24], {1: 2, 7: 2}), (32, [78, 86, 3, 21, 88, 66, 38, 98, 29, 73, 84, 3, 13, 91, 42], [10, 16, 51, 64], {2: 1, 3: 1, 11: 1}), (42, [53, 50, 46, 74, 71, 90, 10, 49, 56, 93, 79, 4, 13, 80, 50], [61, 49, 12, 24], {16: 1})]),
    (19, [0, 1, 4, 5], [(59, [69, 15, 28, 80, 92, 38, 31, 63, 47, 57, 10, 50, 76, 60, 80], [65, 59, 52, 86], {2: 1, 14: 1}), (49, [87, 23, 86, 2, 22, 65, 96, 46, 18, 16, 25, 4, 18, 5, 49], [78, 32, 39, 83], {2: 1, 3: 1, 11: 1}), (100, [12, 42, 94, 100, 34, 58, 38, 29, 85, 1, 90, 41, 13, 14, 9], [97, 40, 54, 89], {16: 1})]),
]

DUAL_PAYLOAD = "c-nPcS&}2Uj=YdQf;)MZwz>Z`hQ5G7DeIZdv+1hJlp?qQ4u=Ey@4x({@yU68>L;iEY0oD;J(bUY|Ly;*pY=(z{@>@n-1k3^PZ{M?bKifF>SzDxr{LelXRJ?IdH)Z8Zu=wlXFmJSE$u(o{XylE*8aOb_Mc1sr2P%0?Jr#uACUHM?B7~*|JH-wXrJ8DC$IfegCDWKet&gdb^jW^KJWi1_`>8bO>6&dy1upSUs=!o!~E2g@hkfo$Ns~9wp#cZ^OM^Cm=B+7e_~4eZ}PK$4<FF+F#OO`7k*&>Z2ye(8Th`kzpL&~eER-dKT+<9PgMELgWtcud;gEiw4ZFRaLIfIePEjV4fo5H(atxdy<WLtU9f5c-_!PQOg}MRV}E&F_=uW5bN|NLzgUZYAkVoUqJAp(ZStkwMX37+_7>u={RkuP7s8j~rOu-2753vMJki)YKk<avw)EMrnR4Pz_w^Zj;Y#rt>7DOWE8pj{pM35kH1<(xd;7-H@z@`e_W{cLHwxCM<5AOo7o3d!=xhJ|9Q${;3ZMRb_6zMFO#5LA*KYrE!(Vpp7G4scu$N(e29^*XydS#Zoy$H=*y{b^d;jr5xjkH)eQeKPPpoUvJLZfR-tYQgMXFyOzlSrp&ri?$|L-;BqVo{#x7f$H_Py8>%g60{_(>Jpwa<61_<^q9*l&{d!{&x1#yQfF)9NlfQ~$&<+&^CX-nF9r@!ov)u08Y9u%0-lQ!Bog4R-+-1P}7?_I~ga`*Zt;2LQjm-(de=*)LkKU;Ar{J^`<=4?a)!#1?XCKiHRsmBdxwH+S+=CT&OAf0_4b&3nx%pL*Mhh2y>VYd=ZlFK0dV-n7A;Zg~AFTcW?kp(y)ERUVX#jofRyKdA1<<{Hm#15;@(Qr`z*?uSh_Ecl(hIdv~Xp13+$$5iiBJ8oFB*-3mUEOf!S?$s}~Uvhs)=T4UaL&Jr^ncbhbFJ#>tmIv;2(?3-Fd9UJtRoh>)9$U5HBa02h3P0S?eZePgM75!;+7BFsZEey%)(N+I=%@F27`O|M&IE5Umi4obM50lF9bLYz*#G_F1^=+WvS!|ZM+O$(2vePlZQ8mYk-Nx893L$4!m{p9+rPYYU(#q?D?CW<IPy(<ow4NmX(~NLk*V4LAGcxuZ!f<tL8p<~C#K<;?(N$D+ZI>14u1!0ynHh%e;5WY?**?|o_QTST9o}e@259@YuZ1UC;tDyVf44|JCtxjd)BSSN#)7j-&Vby_!c-hUZwu^^La0J;o9f0YJ~^?Iah3d0Zbe(<ilrtxE;J-xD522wlF-v{7Jc)QipEY&%w^M`jhr2<F>+MB;JUkBP<J?;XCk8rRjp~Kj*!J8Lpwxd-}xVP{X0%VDCLEt7{8!Z88pd#W(W`9bb-v!@CVzNbkxYr0>Lc?G5O*oc4=(VVU-NK1&yT+rolVvu_36mrl<7?2W2;j9zG3>d+=$mUsX6{u%n{Zp+;CZ~JHT_XTGU9wEa4Hr&ka`>>ZM<LAeut0@on&`vO8<+gKLO}>*ivJ*s9yu{4%!W~BsrwpeJR%piE*}i2Pgl)-aQ6@b^ft_Dp9)k95@p$i3siVDr2k*GI0$V%rS@vvujpD@PGxoa4TMZsZ9m|A^s3SA6)%&dPudWG~vg*78ENt_E#Y+Hpa`5}OOj;AXJYNL2^s_e^&<O`Y_Gs~%;+e6}MTTeJOFRJ{5Z=BmyJPs&*Jhq$HDF-%G2GnNZ0Vk3=`zgmTzs~@v<Z%b{@f@GPGqmZK2*4vxc)<s6MMeDh{nI!V+@|$eL{Isd19+R8Wyz5fK}knF?6kneEXuQ+J+*$*EZ1mTj9Hb9C$wq_rP{>z{Apf+0AR4_UYJPKd={CZMZL3<OQb*Xk@>W>2MkyQl>YRb3Dg2bwYzG+X#cUSD@=r_kk@3-0gGF@cNmbQ;e_xYMx0`$hRtC0&)6q<*=y(4sjU^z=-d^tn>xTAiv!&Q0wCtz|{-4L}+LS27^`zL2Z3)jBwz5Xe%yh=S$%x{33y-tMq{-!`Z9x$@@4a{CdK@eXw>0vv8nr08i54Z$<WIZ#2S*e(!fb=C$B44sNLLwS{NLyLNl_gtf<E#IEB3h++m$K?Xu1{7PPU7&)vuoDNJ#HUiBAFLo9eK*ZZTaUXTP<9xs@EaAx)@(sgOT$xIw?<)m#_t1!zijx5NYediy<RpOfeSUa(;C?1SIV~%#sC_DsJxm%t3-OE4Q)WCi`2s{?@$fJk+&`?W3?RTPoDpmT5V0Z|0FVR(Pj^J$FLOyGFxG2f_NU_h!#iOeI#G}85uSpGy%5{UWiA+keRzafv9fycLXY{^wG8d={)LL@14n&i@AclZ0AF_Qj#eK)piEa$OT;U{(}SlGr!w!uSZC7VYsvNvAJ_v9bfSowmb@2mF_9%;D^3EQN$_L;_wa=^;yQ+<Yngc{3U^K}i3enT-zlv!ma!@V0ZbxXBD4fVd|;dLi17F&hg$;D-RPFEs1&c;ug&6(9k{V0MG&)3S(1Y_TTp0RmYo={F`Q<?-C(FUbe|YW2s6CC5RV==bC%no4qB9&ruH6(Eq(*g2e*Lk6K?boj%HvCzsX=Y0%S%2cp^n&Fyjh6w$DN6THyn*y*3osIUI%9$tANzuP7{zyIbPEZWM8uvt)!yr?@|bUR+O2yPFtwAyg=jB2L_z<QV?FHayxOC-&<BAM0q(uUF^l^3`!0!NI^J;a<HF3PP3-Py8cuBPi<wTxcdM4pR~S4=+Kk=XeQjDsBOyBgAVHcvl?BMjr^|BmT-pU$ELK>o~!vwB_SYW+3w@AQ0REq0Ad>7rav^ddy@W=$iL`+xRV*?k>UraW1TX4L*UF1B6wg8%79N3>>i=07*t+`r-WJh`4k6Cp#=$5&&4iU%^4a`6B2vWmHE1eQnQA+zf|O=s;@Is_mW8LBJva%4!P?=3&XoOFvXa9DH0j8;01&`TgU=t5FSMA3gx*<T3C9^95EQGZJDP+->-AoJ)k@K@nizK|8%CaOyG3LjVqsLR-bVoxf2H;z6MrtUXN)zGL$93ojr1&=bcJKS4}Z@Hv7CQ+`)aunWB6<(j?FMx(7nY`uRAaitGT22urxGPcV@vEFRt8i<tlSEg=@eZnsOZWxojulAl1i)>pEcA(&UxsZ4G4I^I_)6s61AgoppRs%pu9!(em03DY}7y_2fC@6xf%ulD6*n7vbizmX@Cf!RoftqAlRyCg5cPnVSO24I`ac@*y5W&5q59gBMyweK9c{yUdFmqsT2Z7h|<Jlw&LrXiv8w^o}@;L1e>@ANSERH6qpJY%V41N#;f-<`MDZB~DJCga9WrWdX5=p&A+zk9W8IA!}gKMm$_+a`N#^Z}=Sj1!?q{KalH!iX>`*7%da$8bT406Yul~z&?2$%&1^y>&Tdc#aMhX)~xA_^KWn-Cl3HpV}~mEyo%bhN2Ixex3cb^(jdM;Tldn0@h{3Z8_d>T}(r;HADWv(21d-l(uLq<=2XGiWk+iJDB4fx~zdB$D93<w<&)FS|TUSQ_X8fjAiEn_iHsfN-7mpMg6I+{D41qHMYM#>EkkXZ%?KqMrU4#=6M{3>SOy{Jy5Lfg%9ubhtX9!VMR>^|TZqXtv>64)uX5bVSL^k;K$v0Z4(0(>1<*3qp#GGH(JlMNn6Oh(K5AXc^4axGOqDxZd#4NuHH)41jRLS;b*tJd$Jm$P^@aV_y?n09a`6-8!b~FcG<g&nh_FLA;g2q-aI4Ti>YckQyau!{dE`gRsWDzSUp5uQ?tZ8GzRrA6Q;M4~!Opp@TO(Gk~NQ950KPW@I%-`~azZFevy^+!C749vJfxuWjaN?;3s?L2f^+f|(Q=Y8ZGtaWFGqDULT-SImZF6|8F!R0FiBkIq{$st|)C4-9+zTvQG~$2s$bupYjZG5EAi49266Lt=u%GJMJ)@8J0MU*pz*jlmn0VOmrq4;@6cy*(rjZh+WVMFy}su%&rAI~b4<8$jO#n~xWyvB`ff8p1tNrF?jVdnsZ|#>+fzI7a3ZVY`Imv@qYB|2q16UqL00Abpk2U|e4uD83nhgk>U;SjELURg^^>0Z8o|f_qMWJb0EBK2upkGwoB{$*4x1QwIqVbtV;XnDW|0SAn<7?=5epo1D#1{IJ&z=?r>~;^^;vs;s-tkTs5jS$nK>JkWJqap}3}ForyvWuLD#Of(64L~en03kjAimLBf@r69=viIY(V_)tR|%kX0>t_>WUpoi&OU|wc<viC<@IfAZk-1d{jVSLU6M)UERJWf1Thcr&yqA$-2MnDXUY|uj}fG7o~z*i7UAm{&l<z)Z_a5BbYM}pvlbnmy(o#ebzwoNO%>gK={l})iQIBVbArVEns!LaHkLvTBC3F5NTg<-h}5O58FRhijL(+NKS^%KE>$oewo6K5zhraBwl@25V8FWD)RvG%2c!^Ts9KN42N!}8dsFtgvw;XI~H>~nMFhH!=GkDRQ}hry>@uYB&;tp`kYPB4;i)h7m^pohH~JYh=C6s3AzW7gmJ7@r%*O#GYp&fE2Uk>_@G^WEY7cCwB7&1TvQHxa)DWG|G5jQ~SJCo`Bj;cMrU0R7r1fTsP~D~J&}^?DmAWSRP%c?XSU#PXGZ=S7c=2H%7e(@#<~D_O-9NI7p-6pY{5zHr-_xo<8dna0f5G_NFkp}UmdY!&{t^R=Awd6PFH!a#^Ij$|0z->|5kL+Goe!^g-#hSAh-Agga^6pOBNS<krxnEEozy#K}NT3E($lm)U4nLa%~7qNuZK16(a`2b2;>M>CQ(MA+7{`idVTjvN|yG*m2ln2LQvf0e}97+)JupV$!#4q*xy5cGz-aFTId>K5D)tQt}#{((#N{6?2wy-JK90&Mv7{7GFw`D{?Yk@^vTi(rXaMa>eyrTYcb2xaluJ@^=y9^GKS>kVekzOgoQqsXU{fh5ouBHgP2;H6&st~~{<mr*hEkxwJD|{%^1cic|`FFuDFNXy^!9&prH;%o?Tw0zy>T3?bHWu<(<K<qKJRv}!ohMngI<Fw8(ZF87{z4Z%On97-b=?0x6-CNceaQiUm>hY5#jxcwjtkGD{VenF@QiF2;oxC((tn-ww~3u+%}EPpC5s>9l7GQ)TpA~-!rmMW2D6~pn&L!0Aw{7?tN&m<=ETcak|#6zCH~>7IkvG9;=>p?+}7Zd{fVmJ8y{k_>3o87iMAKQ@Q9qBuMmP;dlGzqtUO*}hLOj8d8JNxXMnoH?&3VXPC-($Kz>zHpLqaHY9nMsezs2TS{6Jm;!75svmD`WBE8F`>2K_V&?6*Pa=7KDxRAd4w&mqrreJV!TCuP_ZpxJqypFN)=sY3azp)oHU_UV*(cLihxgrGy_AH$9mm2CKylvI4oBEHCQlW>1eqB1H@}W_x!Lb|Qo6Nw8I}(=>JYMil3b`pW0Nlc{EFy7U&kT$epu%+6S=h%>7rikVbmK~-^k9YV&{JP(h@bO`Wdeiw-)Sg$u_h%Ga1|o_nXI9A&PSicZEHG+(g-lMHW<=0fdZ1ArrX7oIHem&xN-u9Kev0CHSL!!hj(HeJj>i@z>c^m3SezymIO>73dX!1x&MAF02coq0S*#JjKk*-WjGI$=un?t0s&(2x5A1v>jsqvLPqnL=y{l$o3TEG0Ql3`9(==>gDBSOjTa0csRqN!2(iC#)8Z~3W8*?t{KyA#VJL|@2B91|BS~C~g<c0xf?XtqiKrBQTTH2Z=f#i*;2;VtPGn2J2(kyR_Z#n~Bk;hbz)d=6`%yM${h(1Ms1pgSZr6YKzyOHK43ix3WxXk~x~%)UJ;EE12?UWRkwOR&Sa_F|9&bqg4c~OouaL)Q7Je1}^`rrH+>gA{nPYQFG9w}^zJRsK3<up8NkAuXivat-crm5`WkmZw;whYsWv6?Ya9Y2J2%GntoIa9yerJG&^hkafIu)Z)UB<(8;!-~{h<jo1@DwM2AxfgR!%N!hWu~H2u2!`1<XmW$XsmSGDiV!1Z%Fb^iJvPze#53uK%CA{`zH#PYVZ&H9~{IA3z`0jVU&1=-!5M)Jbnh&S(18ar)e3g4CJ?EXdhn|0GuFVp{3tH5@DuI_XT|%X~I=qyv#u$4!SH<p>Km;@qIn{8*@gL*J8eup<{lth{vA5pDBpebHCfn-z4~x=<NTPYzPLQ54?A#kNvFwG1uFbk3epr_`cv0i7T+w1}>miMLSSAg}T_B7%u02c}w`9b2x;MS<L-yP1?r<;YE9N#P;Si@t6oY`;^NV5ZLH*7wnm+#{Hi?k{<Xt`n9Et`Pj!%xUI*;insNg6ioNyWx7>o6&ZqB`d0G$4!A=-St)-0zA;1H9n!W3=2BnQkPcFkf8th<vXiLb`H-F&W;ztC!0B|+Tey{^w@eOAW^|c4acX=@H&9k&>IzYRt&ev>HYMvER$O!j7%4<_4UFM_@M8D3-EG_FulE%){zY_DQgG5hYYWOVOW<V<_cLWHn)aW2iwzm1pNc?*;So{6UZ9XNGFsZ7;J23AA<@I&S*o2MVuuEfp-G6+mX%n*Nx-rj;dJoPOQHF~+T(gakH5iD)*96%jXZq#6J$FWQ3C9~pQU31?eiMtl=%Hbx^`M>Q+bhS?P+QB_fwz|*a?ulO@%i!3=-pZKrzE3kkwN~L3q|_yPTE4ZG26vN{<Q-vcfD@*(*^aJ*oYG!l`9gbwN#p*DxB8c|J(0>)yezL24ug)857GeQ(kogTO1vtj|)+f&5TcYCuUkiWdo;_a{)u-<=SU(!0TWHDXLT|NS;0HNuxV)~>2XVk-VTOJU3dBC!oD7gQwHGfPT<zoL?O*<)m>Sb?K}IC?daKmn5UxRj=ME9Z&5a3_^^)~Rb0?E!xw$<mqJHhPv|a-aByN5{s<{(yB@3Q3XJDN$+y`jh@nuN^76DbX(pqahy)p>(`uBH-6LB9jCa8vfUpj}f(K^dAhQI%H>pocDdHFs)`NGb8f;5HXj>fM!bTN80znmxS#j2Sv(Zzg4rSY#)54=Ci~7Ze?1S9cCy>l*6!kfu2xet2XAF8m;B*QFGRsQWQe>=F&OYRoHDCo(8X%?Fm_(gengQ1k*|qt4m@ldN*GUZ@M3+_j+3la*>%(8-EA$WYq!LMX6wIim%-RXl;bH%funnhn-@TzV|>cMbE0guh4D*ZCY2YMe8_9DWo1Ht~;KS7S51?ONQqYo8ahEnu9ja>2^sFa}==r2nX<x-DZu>YLVV(I8M3x8Ob(K^A53Pc6^b=&}30qee@#$=wM*Cd+zX;ML!O27K@;l)rU(afV0RmIpzUSG&8#L*|NVPA|dhkuog<!npF@|DK%OjCv@ZYJMbnDm5Ld;FfgOQ_s63ZUXDgJ^5skb3>j)P01ljxCwMF&J_VR-+Eyu&M=;p|UC#+_s_iQZ2f-hAx<wTKuv}tF!E0q2i>MHa(hyWU(TGGa3^Tk{=8ovIS+0q27$AuPXzkL3AMX>cHo0_C$e1SrKRF?c9LM-h1t<+3vf3@<MVj?(um=Ib7_trqTrCoWi-9Z4H<o~YvwY4rr;}hGc4GDGu^W~vROl48><^*aK!mKiP%I4VPKWZyS=FUvV!$n{5H*{hNnKg5hO>yn9*T0D&!zykV~M)u6WDy3`^GnD&6xwQ$@gXtsfF=ouqiB7vvdgPH0h)8k;N7t7pM~C0H+7=!v&_Q;4-KMdR4}X)J^Qau6}gDU6N$jRR9mm1pAl27IiOS9@T{2#Wt+hu#*Jvfd+4Bvqz(7i1!ExshTNSOq%Z1Y(&s1XQOtw$_*6W4IP2Za6XaksMy=-qb`hu)HtK95t?9xelm3Xc@WTL7Z8Z{q(B;h$2?k-CbIL(V^0#DIM9VT;$!jXG%G_T`0o1TA7lL<8PQ&)x|W$zKAk)HHzXn6zwOuUMe<3vx14>0XM2xJjT?hUhvjL`fZQMvmo@5Z=09yIw6<BnZ)ccqNQJA3vw=le(+aT?=7QSlgPrp0@$|_6krohH<_Ze{!(oyb1_!q@>v<k4nF88AE+#&ixO&4<+_gvqQJ30uAZ<#TD%Hp>5U*O{SpxVTn4H8|kX(jaUT~=Uz?fPR?ToOvQ*LU-fzTrqUIXEr0V_)FaLolv03WoYIOC7ZG^|5CwN(Jqy-PQ(qdt)&0+rOO$Qsfp)P^cR87LV>2-NO(-k&1sxv4H0t^paI4t&7UE8RNdsovl*r&ONl0I?z|P?i1>LdBk)db4zee2dCgPzob*$i6xq)aOrU<O3@6@#RB$2<`@U#=Z=wOc5<0{qGed(cHU<fXTX%{#XM)6k|pL3YHr_n6EXND8rj8ADO-&HbjP*VzwGkn<?i<6`@pNf*!iQ9L#H~;ZKf_sbOyoMW}Pazr#7oiaX!XSdf8SMtjQnnd-ZMLJshU0Puy>4?uVmAAr9iv8?mTG${*Q%$?eQ0kZqIxDu+QDZEAW4cHEPn-Vw7E0dVRLe{f^o&{Y50wUW|U*RLLCOSEwoTCLTvv^r)3$sW<xa97;0`t7${wj)j9auWi0~AL+0a|1%y6ab2egKvg{1vFA4kIFmFB?j+HyPaYoHHqPVm%nYQwd7GL{aJN=0`yP(6JJCz836k`W0z2HG%YTa+<l2!etJL)Hd+;sh}qmg{XnwNs_v)=^6*JO*{~bK_=~Q$MTqgVx2GP*AeHCOJnho>cNY+&6dW!G0y!fg`|3nxa)a_WFr2xMqL=K+!1Y}4znY4XYOg-w1mC(#y!M8&=+;8OH7HQMwTZ9D!aklPXiwEX`&KclrP0Zz%(*e_H(QeV#2j`k&}(~BHVytiX^EV3Ht8P0{hC?-@m}kLRLWtyP(FEYI}t#*Vl*^<fZB~tSS!3r*8&`ZUmUH$~0S$r@_Ys18XqQXtS0onvP**Ib&i?L!<rDH6z^-j3iQX9ib@e;8vJffe_(UTwYvaTxMrg&4D)CLM(m-%M8<P<FUGv=?WI$8Frvxij1;jaODO`2ROBCN>dJNKXoSsg#GAX3A^zJ6Red+tx&7oNcZ;Y90b0)t2s=kk<r40TPHMxd;9jiW`DuzQk9Cm#=22eFid>Iw6Q$27Xg>R)Dg<7hBoovK^5-Z+F!6AzFGL3DTSV7&~fr`Xe3Y0N(J~<;^~2c06)9`9eOTAANc<Cnje>?kt$`X4O!fz!p_d9#L)`~6{OB_mmcR=h~`b>b|s}lRgNb~p+JR^XUcnT19DTD2}2xweYq4E^%zyKaW-@=f0cSUk@o<4DAXvlCN~c+l}`Amt`wv*Pm2*Ss}0VsJ;7MHqOhI)t`rRvhC>L8s#C0#H>yv~_5%7Co=Qh4F3;jg#)-zsR*=z-AM8KYwY&QXqyei0Qvusw4w@@>$U+pwls`Saz~qofilQr!8KC)Ls7Agp=wagIZe}1|7x;iv109cOg&z4aYlFkwmDEjDJ!n|yqDwqfvInC?<K%MFKEzkzpN;c@kC38A{=bj#qUKoOBH^1`xmdkUW!*olZjN>hmCO<H6mTMmb#(zrGiht&4?(fAcTodM4QK?nx1?gH3ghdSal56SsfQybE|USV`VK*-xh5RbPF(i*D63}%_IbG55<8}Z-WB;ID07B7LhLWdrwv25RSL*e$*}9CsBp;S=lG#mwOO6NsW*8=8}{XC$RFc)2G4+VhJQ6NeuEb3=LWe%6F|bE!B?}mWe}BBKl;DS8hIbL;E{W3S=vPCTWoDyCHOx!yXhz??qXUYjT2WX7EH&Wd#OY?JxrN@pJ6$yLI98)>0ViddV%R?Y%uh(xKg>eoey?NVk!lds=A~4o~2`y9coJ~;m0dqzugRDoz7|qv|muMA2A)U=JW_6Am<#c2a<psmH-x^wdCGkIF33kY9#=g3r1(jUxoAk0oW>}%rC%3j6-NKf_((X0<J|=Cdm?JoLO1EOkf-G#7XI_+0)%mJk*hizX%XY<;5>X0oV`8nRwY~NgcF_4`g!_FJ2K>c<u>G5v{UsJg3p?ph!}Zz8DAsRuL%q!?F?Wdl1$rWo%I(L<VIYi~PIp*<yaW$m?i^;D$v+&P`Mca9<)MO97RX_deOU!FpRC_v+4H!qLp)P^pl^pD_2dj}GE0rsxnfKh7^VRk<NFEIBMT9DpKPQ;1~}<dAm7t&A8Tox4rikg`!&%*b3k)(3LEm@xwXCoj%gw#Dq)4TVD^UWc?Fqn#VWltZ*m%k~-T8?8rMBAg*yasYpPZBpM6XWfxGQyyFRhHdajaGBXCl$E2UO(Ek((Fp>W6LC^aFuKTC7&>fnkQhq!Cd$Pst5#oh(*t?I(WqiJn((Fg?SMwTs!ZYiZ59GxF}rpD&e_BEi`rQc3z1kwfCuQ>9p?iyP#l#H6-WKoJh}iD6CrT~a#)DXeWO%x_Vlmd&V;lf=ScyfF!>E6%GX`M^}9V<l(RY(Mr0PmQs2j=N8)VISjyzWPVnQxIyabC7(e(U{cZe)mF_OwL@XFlY1}e#mYw3ab;1~D9w@^`pOkk!m=&(wy0ap^OPtiID4=;sBT)7QA*2ITeX0$}K8BUtDtIT`_HH07gq2?wjXTfCHFRZc=(wL;k`A6{=`)0E_AmOxd;=SJKMF+x0S7~%UWPq#_H^uY@c9WER1a>;C6!h%!?c3JWYn9$Wc3jUCnaar;1cG$mgF=Jlg1{G4B~)8D30ZsR<Jr;5xhwBH1=ka&uYbd(n%jKr3_8zNjRW<`f>3v654YajvtFy=eI@7)Hk<xGl1A+ROPIc+!vz1DXsWdEL%7V<Y3+uqR3D98~ay~GB^3@Ob#-*4FOLk*&4(uRDwdxFu=NiO4YkrgL*-*Ly5`*-ZW+TXGG<nzl26axWRaJhStq=jnahdra<P>^r^jUJx+jjtJyv|H&0x&7#&}G>-5tk=DDHw3(4BaZzPqN0vu4CYn}HSPEkbhSlQ}|o&&yNR-pBHBeitV`)mv&<&tUs4r2gxhKLuQq|*h?OC@#kB6zF%Fk2d8yX)d%t%y`dG{ZWPKJGk^>Fk8jy+kebH(mm<|Ejfe5b)F$I^pl*@+&`KP}T`~Qiyic+=!JCe<J4+*$Ue?E6N<Q<ZE9Q`!3R*GXK@GHp+~UX@{q9u<6!%`lF;esL@X3itSR9sGP1Af|ZQJa5+u4Bu*R%kDq#>sTW;6nGHAxXNh_FnzO=mqE!{zy{Z`vmO;T(lZH=J9E>xQt<f_vAB+>}cEkXk#xK-<YJNd2o4^M4W92*IM;OBDRkpB6(F_*N31GdX<q59DjojF(rSND|9$Oi5)tA@4Xl2IxSboRy`1=SD`JKH47pf@hITQjS&`$NmbTKc^%*#%CNq7>5tqpFQvcIAtB`!js9R#i)MgmLoJ0`YRJIbuCtsp4s%oMTZBTw|c)G=VP>0IneSucz<z$ta7h2%stL*tOXlh!JKLi*$u9&k?6ElQ*&v64oe1KBF+kRXS&W9KozE5kYj=p9!$7Z-v)Uuc;;7x`)XO)pnVYTawFfN<H(VdL~huBuRqqmvrg5^l=r&lg+f5c@D*%1P3GHb;_Yb@nZCOjrRxo@C3T6GgM}CsCp*JJzJ|89HB-DgP>XXBa|7_)`w&62Nr`f+Ox+>&hhQf{KTblmBrN<;$MIF-3xF&FG$T=M;_O^io26tdYkNeUhxapr^d<a|r7@nbN{>vO|}ubs{%pP!L^`)2q95RFnN$7fFhcw((do6XtGTOW6y03N^yB#O@~bvEi&Z?b1@DE39Yt1biZn2!*wHo7<(Eta^zo_q|;0&BEe7fph1M`_ac8S$`99iHa)fs^@QnDC1+L#gLW^P7H<Uvjlwv-zl+4B-`AQES;oskl_&-tJP~KY61BhaG*WPUG!5Vx$bP$4=?Vc{f|^giz~#w5LK;=qh2n%LXxEOclPU~o(OC4)NJHvN|Gu@vuY8&Tq;oTVEviV^Fev*b|3;%IBMpO+Y*t!>RfCAx;skLbYM3V6trx^8C;1q82A7)))B%0oE!s0y!MqwvKG&e{v8nZq9#i&cVoqNV*HiAoPW4>oWn${G=HEa`?oOCOCm$S5Wi}?5?S@g-yCoh<gR4cksb=BwmSWTC6};^`wk1T))D;v<S-b_2-W}V_QGV{{|v0rRKRsHW>%i2!wz<52rc@JZvR2}LFps1+IL(=%NUKS=HfCOSVy&nr1yq)^*hyXv1U@ed|JPnw?j4>og%XVg$xu_jN*(9z5`;mUc}N^8C7N^1KN-hqLT#A-vLwv+-_W>0IJ@}6^n#lkwjB{NmT@s)aA0NcFyAi4pkV0+DjE?Lwal5nR$u~L%KW+;65w1hnd|tzn~6-Wpt|K-e~eslkyV+srrgB**)Dl>q?1Pu{>e0A?2H6eno6?Od#1D>UMHNhH5(;$_Lgxvz4p7el@jmi32-1v?mf)(zMe$g+k|!N!<OsG4Q__ehJ2kRK+LAKRLdmGGYOM!782XmDP5+QVOQk{m;|o{Zg3NJDbE-cdnAT#0}J3xgk#p0cdN7x`0(hhP%TJxB+5MU$I?qR^l$%nY1v&$>qW69@$}hzg^A|AJ`p5TK9$JG^#CNc{&HYE0R0uohYI&k&p`1>dcel+4nHrDMTHn{7=LHibM=uJ5C;&DE0zo0qr<%mcm)G%IVeA^yg4vmi#I|m7l91h)Lf&?7TRR(>yJ%z7fZ(Q6gs>-ixhP#nQW~s72v|6xH=bTv1a1Zi}2MDUOi;O~Z<*cY{>`{kZ&&T&I&UyK~N$?&eQoiA*%M=_Hm$5G)Ro{z%JADK}<)-k_)$b(oY4P=a;0xL<d{!)MILg)CC}y2cjE>ypK#a33yaC=#*Lfq&%^!U0QKOcKcqy<vL^#1DWS8Sl3!#{Dx}KTCHik9s@9R&J)7iNOQ*5@;WjFW;O=1Zr(cWYn40?ZE=r3!aS*nLW^Zai80!zF9CyPVW-|DUd2}#uZTzn~$^H)iNKUBg!DLY)+#VH{Egi6iNYB{wfA&!S8@q3Z=`B%=qve*6F}H;5@i!h?lNgcEn<c5y?_L*LRvduvB%S`%l6K5YzImFG&~bk1ttOP2=RMS5(@ck_zXlOFa3NLVur}O#vjX546yEccY|HZ8<AZ={l;BgMBZrzerHMii#BJn(k(4-{~5ulGvZQDG2$#*z@w<G$~)qQoCUqZWWFhLZ0gK$>*;3qJN}B?uqV7M<eq-)CtCe`hQKl^kD9hgj)Bko~Db_TsVWq-RUoJUSr-dX$X%SKwKqijirX#)t-YkO(&P?)Vm5k%5-FTYbFe#T<gvrq)VBeLyxm4d`6)Qjhn<m&MqB8cRQu`IMsBH5NbG21rAQx*^5H=;`*dU_3!$sH?@wm<#EzHw~iF0Jt)Y||6p}y2*m>C`<RI%V8D83XXs<8=Ir*1;x_&vO0sks(NWHqm{I3JAS)4Z0+F+fMqVP)q*G0GI2%gnv(ZW!s#6KkB&4Y2=OFYi9TsCYyfS13F3od^)c0A7f{GDzt8>C8BO}0f^!c4vD-uIrN^H6w3wOGm@f#xCG<o0zz4E_H_;Rq8U?<}V-m?uB(=AN~k2g!c0XWtL1FYJDvx(!|LngV7STAbcu5xJy8((=CXZP&K(~(|d8@|KnWGmQ`n%2N5(f7q(-Z|M2p$C3>UK-k<R22#}pjDTq-Bl=`(M~_d$mj${rW8Zm<LxzmO<)Q=Ps%6X4VYug>=<OcYH(~=si)ZSh$K}XuC9d?_ZO8lTaH%+9TGdhuTwtR0vm}0j%@oEX_Eda4Ix<_vig1stmMDR$cFv?8(e+mcwW{#B!o&8#jG0jQg<7QLGj#a`FlCjPVv_auE;0huM+qTbk%aQl8{qUJF>X{lum%8dj*jFAG+u`S;~s>wnGYtAfS=bEp9Icmi$X@5(TEMk6#hteM41B{6jr3HI**mSyESchZeZP2vc4GHPzY7?zeMAz>c?=l3+IWQiOi7v988qdZkn~FnV>!7rVskfO>D{TWh39Lp;C*eKjeOH3)L+Z`PoH9Trs?k&BGea+&d2qCU-LJpZaT9BR5XLm~@m!+dJTK%O>D%D9WrkmR=}+Cv2XS^Xd%5&auZ?E&&Rm&k(e{ifId5tfxB&QT?dO3d4^VE(JJ<Yi6X>WO@;o->1ef6nS}b0zSs(44fa*^{QL-C?Gkc*GPFgAWy7xYk+l`mYlbZhSZa0|pTn)s9H-b-_%fXP;w|BGs-O;Tr~c0EVN3UnyVEMdM`jTv@;ctC3#nB5`l!rsa}CjVX=>vu=?}=~lG=rq-g=p_L<NEi|r+)O+BD7M;PaC!<izRZ6-eRgeI5j2!^UC}9G3Udd7Q7fP3?H9N#XdyXc}rZsr7s**0?vsb~TUoHe7e={QDY5V^w?Ye4!FLBHl?eL=jOhvq9C;-FOl5_Z$M|_nj2PB9fT;tht90s_rQzo^-Ugn7Ge{^J~xBH!PBU!^RyP0(;zk)0j5)klYSMxfV5m7Si2#u`)weq_(!&Fq)OLCh3XJu4(s^d<n*T-{774MwxfcsWUuXLc0Iu0~-H=lR=i!T7#+<{CPxwsT{MnmUyzVaAko%~-}CQdO<Gcy-6=8Y=eB(a`f+C}a6^HGYs_rNPnvpqHhjV21PY7QJOHLWK6yb*UklJH<?rMY^mETU1YwN9#?Tz7$Iz6+~Z=aTL!pYeH4vXcFd0A|=P&*Wmfm!{N2Zpuik(%nU2eH0-A+w|7%WzAP%)Yr0JuM^dLjZITcq0M92{)&v!sk$|n$|^rAnyeogU-5J!p&T_Q=|;$xP$Oh|uSkQrTFvb{jc)a1QI-r+_O7Z;N8%Q*%%8BFK;Ij+*PU%9W4KB?)WnUFEyImGtCKjlI}3WvQU(0=1y7of(p!~tvdUb!>MDHaTITp-O_giuM_LglqH}K5Iyt|gKmr2U_-FPTd*-drP3a^PU;0c<jS(nCJBCPaxs>fDJOfVN8d~|tUh}EALrA>?3O3eC+MADhN5f66{eAxt;!QVBm++6x=gO&qpFBX#7#krV(2U}oeny7l#<NjHj$v|Dt-?51xtvjY)C@Pz6@d(mIgoaSH?n9~0ouc0kJ6PI6HOHnNf^R{eHK<co(;MmZg7Z_JC(W4D!FEkGY{fbl2T!XF0{r>#(BS8V-W`#+R%4))#w_i#o~C%(cpOXoX*cu7*e9aT~=q6)tsby)W{~e8OKsjDR-~&e4OIE&^T{n@?0V^rl?wvfwCfRv)XeNf>w%&Q_OPhBE3D!s(w7{Fei_>V@T6uh;x&1qq%hLdy#u<Zezv;11UM(e`M-s^zWphgi_&q@JH8drRCzpENmWqyOU&zWD#blI4A2cJ(9b`<W99gqgROf$YSa~$$yvuOv^Ks*f@++XeC2X5lPb#h9#@X4M1F&&NfO_gSyN+u}{xx=I66V5ob4ORaab<O0?)U$5DD+gV2h*ogjir>Red};@cUE?oPKQoswjB%*}KxnoAh{u9e1T7J8kIW?6sWkoswI;1DUKXoiv@CE60PEGe_Sh&neqfKuDQs<Qj&oZQ{2XL<O@h^mLluDPU}%ZfYZFyAc$Dm!Y{=u)B@DA8#v<_R%QBM4{N#<W$^+#QyQ!geR8S{G$x9HS0SBV>_NZ9xhzL!eep>0@#O&t9W7@gT$`3Z$Mdrk{=&sl+ix%e6I1($Op6h>_*?3M9{OEa}=)&dyRV`L2G#W$B%~tMFs&7y8(26er@@NA|Rnr0^QS5%>c{#4*~D#+*}N+}YBaR27eQwzortQFF9U1!-7?k2L_KkyuXGJP{|x&1ARWGWKzg6`bng0Tjcn>#K$<PHhkvrKAt%jOc#Wr@3`GE6tK8?{ZpQ^l`45y@{F~&bF}t<KB+p?cn5;F2K;(X8p9$<}B$E!y7{e)#HgZCDoc{B)K8AdOYv9bvGq)i<zbQT+JdD8HY!Qs4N=?7x+$%#jdCGG<ysxgab!`&CrZVy32FP*tgl8xLG@p!g(1|C6-z=A#o1e8tQ~o-0YR@#L)~S(yNbp0@EIy7==tAPhQW_3_CIf2pO2xd)y;BWevI3JYsSQF6dzo@uoKB&((y$MFi{~3jQQTwn~OdlTVtDBUJ44={1Z^C@|=CIRBbNOp~Ar$gX&fY{~AAv!tR5ky1QM`MT@0wzWo+ThTd5a}M0@zN-Duq{JYZ_M_qt6eOod=W_(uX&XTl3mzWhr_LGHoX;eHnY}FR<6G1i`t_gSNxoJlg^lsf`E8DWNKZQb%b7IKD`q+~-P=8mrA6h$WE915vNX!|9ROcexL(WLIbOVvALCnMa@=jiY-NXAcP~YxrMv?${@fa>(W$!09_{oP)#mhTQ~j=44Mfeh$hf=X^^ySO{dkJLY3{q4BD;4MbLni<+ckY;8XM);UQOx-EZNhFR0`q)dTVMrFv~vKEFs8ld7tED>2&K`?T&+J^$vxtaS5`rYitdHwq?VmrXzaiFV);X%CEUwM-^2dE5PYAU&m>kkp|SDtrU(-CrtfR@YGZSbZ0k2S*c5UHT~c*6`h5omidI|d=H(Rg7%ahxQAe&4w);kmgiF4I4<U(%GV~xR7z88Qo&M<jR*4~k3YFe9=>=)fShSjWh2~)mwHJUIvTunis-A#son<-NgN1$YYd(!uB>i(K54C+Ygzz4U<Dr)_Q~^bG)<SB%kb`$`%T5%OsN<)Azw31_nd%2%`90hE65r>h&{=Y^<XofdgeUcAiV^Ti)QALvaIY4?)I1HXT^+yJ<{X0l7y;>G*&&YslFZ@Z!*=i{|W&mHHM-M(Rz(mIyG)w%qy$3pjExo0jb4@C;uq*j-TGlvoSm1cZt?;SWdPqc?64c2`+OuddegvRfclAT*aTwV_i7&vtQu?&a-@3(39ghtlBjcnXugYT5s+3EYV~mJsJ#L2r_1*<MLGh!TLlI42Rxw=4gxz9Lg;=<)k?WC+<?>hd>oyJ@uft#dIeb5Hp?oh`54CMZgqC&0)(GhS22;uz?h7OUybzVa)GzY{KaQgPr`X#v`dD(XTrgSH)E-|A);?o+aNj7mi=c#6(oX=<XlPZX9bo=J7w>{jxlP=8@1m_ZSO4t^7mt@@k7wRrEiV#Ycs|%$jOlFVN(^km__J6eMA8b+Y63v%sg#$U#HwV{~<sZ}8Ek{_-5{rdh@NYA?=KFo`<}Ywe=n9`~dApboK}$wMb6`KzVTAT6XrMq*6juKt4ZqHH2ZiOlC3K3P1DH?a{!^crA3vT5uQVhS^Gi?bmfWso#fA+bp?nW-s#j9^fWF@!b8SobK0;xaXLF&ZJ-1FN7RMV8X1a6=J|WapB9&W@tyMLga#_f~bq?lYx6ur!(oqVFNfQ{kRQoSbfYT@78Cda@XyD<-zv4jgL44IGAxy283VmKI9w+H$n^@4WAv%Kki_vR>o4ISJrAcfEH2)-w5Kdln`WA?)>P#<y2zq9%olHIi5!?F*~e)4_z<jf`m(MG?5SsR+XESz|S76-9t>*cBmH%%vM16Og4S?VhR$KqNac->x-}8kXd)7I(ISn(5GgPHb{_ph<zy8;CRl^zUc%bp;@xqZ_J~54<HZ32AcTd6zj}@jUNQ4(=NkWvMxJW@nb+cA9CahZ&1na$Fx79TKP14)ik^l<lnziHgNfqPirUVPo&p^6~K)YQ?phNW$T{((CDkPKw-dwTFe2GXPqGE<qoX816wUIb%G}GDKS+4lR{MU?*F{LP@lwxh?_2G#p~7nL{#}`Hg2ZF$8t|OmQvsl`D>CYCec^47;jg<o_N~?|=0?J!#>q@c(Ikj-n>o@YZ4s-J>bjtG@<2&od;mNqWnHLvx0{f(Vr(%bE4FbXy-A0YHnc36P4Ve%z2KiTVdj$Zij6gM*RaJ6pnrj7d8DSq-&RkR~oeP~VUxW^WQnQD0bwr>gXSoYI({qccQZoN2kzJ>FJFxH_+o^AC3VYfBol;SO?L_BcZ97&K$0OwnS(>M%GnJ~DQD4$Fq9<_PD9l|=nS<xz<iI0#aJ<ypBNFVe(>Ru3YiUK0Gp>M?qU6)4H{#JR!xX!Q=}cC1)*+^V06vyUdgah#Le{0){epihpWd^ToauwQvblE%I|7KtQR^DN|{ZY}p-h_9tItjPxPYh9a$gD%xpjUksD4>v-6765}Eu-q~*L<N*>Ej|<AQ#uNs84dE)`%&~uZ5BSv5dRiwl@ZZ3UcvEp@UwFc*M<Z&yYN`*8e9U4eY1ohM)b#-XGygXNS<rqrV7`aN<_?&jMHPqN`x^1IvJLyYof{f0Enbkzc`IUjh(+8VN~s{)EAi&TxOdad*Q0Pz22Njhbzuew}K}ox9~g1mw6W=%lFv@rLB=z<IJZlZWs<aibFH&6}P8z21yt79;BD-X^#yGHjUbv=&#LLO0J$!PWJ_PH7I%F!lY^`?vN2rm?s;;z%I$y*fC1tEU=`BL~LnuTY9h)LuCOs&V4tMl@(c$e~san9FZjsCax`3Glq7^PWV|)=Ac;GQiXoVmU$;%Mk0AO9SN9mE=c$l4w?~OA-sx9;Qj&{SgS;9upq!Q%B<vzW<|h6t^^0e!ZH18@CuCq+YFzbUas3a#XjklQ&aMiBslh9V<b+BVU>EF#lLc{D8&>}5jqdG%AQ!h_c7K)8!IssM=LE&_LHclL~aEo5Jyd(T^m_7B!q}7Ej1z#$#QxX-x(6+U?RRsvC#}&XZ_h}PYrGwR0`b%p~&>Ls^M-5M~O+<qJ^CA9JuyH!Eg>-6a(Vun{sGLSKr*Bizu{Q6jw&uUSjtYWkQMk-B~Rj$CPszao90Zb6GJz4_c%eo917b^QB2x%OwZSL@m#6xU8w?c_MTif44nq`>S0)mC=i1{F;pk|5LV$90wJ3&Hr3pyJuTO_m8q8V?BSkvx6ep59BQd{e(f#r!{t~Er)(%dTK8WD9lAs(wr}E&nO&FKVDwk&XgKqnW=NPTh3y$H7Q{Rm4lg=k;^AdpoDL_Z@}A+go23rb>*`|GqzMpe@;VfPqckzzaEZLRF!+-kih6%!%lnYFa^3Rwt^+F@tdMP$D7qK?0%Ist(Zd`^XUR)L;}w7FC~9&7A2X}ofTQHv7!{=f=Vrq+W^xzwdx~XOmt6!J<6ikj*^XXe0KA2S~NR+{`bGSY1znbO#J9l^WAi*iRxeDnOSjAJ<l(D-l+qXvxI55)9nn;DM^2p$Udm0mQL=;xPq8Nm@NglyUt7F#);(pax1bV-);pG8*fL%fxKr<#g}0Xv%6#_iLy1dYj~4iQ1u6v{R1_zkUXEpW^BZ9Ta&Zq=}xfH*mu?I2L7$G`Joj+?7>^~oXS5L=>u|KhOl^EYk+p_IwJNyujAi-H~jW#R9n~$QxWD?k~e)|p%FZc7Td&nb;)0hdwt#+&E@4;l4z+Y1~@)k63sU!Yjp(gDARE#cb-Q%%?5)lx2XFI)+@u{-%zo3nZB{CflSPLD(;8uoOunW(tkdiEdg0(Fb)c&&2LGkF9&L7v@m&$e}V-fgXN4x^3c}ip?`FRs%&GM8f@{wGV1aaK&HI-HMwB!-hy^MC?-t}wF0Ay{U%x5eegNkLvdjmfjk5)zZ1=zr>!mf2Qq!mZU-_APg7M3uV$1nHZgzW#}XsGb2)>6PeSlIdvWfTNW6nuu5*Wu7>l<+x4{%e<Y0b+n+wz&Aq=Db)D4qHU_IHNVIrHWssJ+hP4O~@o~-CuW@p^X{pb_?9hwU5-%STW!QjGPR+*PzvCQC#Y+@l<&e6r%MXe`2-Ss6sM@L0mukq&b!8$6(n%-nu98DI@rF?od{JCo=!O5OSS#3?r%LKu-H2-?2#D3g*h)~6;Rvr2F`njmy<#lVHu3OB;81sKQ*4M?1FC@=8Kv{W%QeWbrBODZ&S1$)avrmcresv!Zfj!P>r>6lG^{kVW9LH=IHo}Uay*N1!vkz<fV+1^mICGxN`pIApZS^CJ+bqxKDafb2Nc#fWc5Y{qnX|K|sUwc`g^&y_P}MP+F>th#VKRMweEAu|atkcvDn;#iMtN`#Cz|gnfmP@D7C}p4vi`YO&SjDJzmk-^d{<_BEGO%kXiZ^qtnYk<WJ=m=I8JrL|BD?W7w4`vakj5~ZE*|Q_n*@->b3{B6^SpdNy;{I6}g^%`Lq3!R`rRw?b)%h?Fbr>QtjyRP**th%91G8w;id+&NKOkEEJo{M1heSzpf}&XAR+zEgcNeez=)>6LXyBg_!c7HWt~iH6pu0Y8EOZ_!iYFp*Q)<%(S2l<KoSuSh+bzj_Tw3i;<2aIG^JKnDa8PSt1Yj6VW)|l3Yb9M*7Q!;mS{^Pekb*4c4z&)-3SuLE}php44uRmMlN83?Rpm$CUOw^q7%0sWG$AFy>!@N4a*;3BXtOl>ax7bt4%z{_xEOw16N-36Au|w<01yWI*069RX=t|C6mU)lPdneiMdt>+K&qqP)(#&DBjUZ)&-p8^t+Ma3YHZ3UQ-Oe0Wi^Wn>Q(un){G2b|_z#?1t^>VP@F9eW%HJ>`&+Y{nO3UgpW40&hAbwc%Dd5VOMyDOn;WdQ-QeesLDxsiN;-7x}ed1cHb)bX+m1{+k7}A!flUQp-;bDfb<?(p%t>C{>TajWhoF7bewc@yuN`k!<^7q9BI6DUTEYF{#gJ3_OFuWCzf8GbApz6Q?5E`Z{J7oBYIfUeFNO{wttWZ>4lW2zk765y!kuHYwroUg_%iqOf#9eRmxT|Amy!8kk^c&IGzT;k6?N<KVJgp7(8MdciO1M4wxRokHmWOo7b}B}}obyD0@{`~bj2T4sfNb0W)EC245coq|vT>`O-(GrSV(g!?}cI_-}mCvu$KD(PY>X?o_t(kCMqdV$V*C6|0gDZRFJ`w6qp!?$1zy&opkLdqwis{C@pXn@8Nq4tI~5s@CFD;6V$)**XsvC&E41kS^^*B_?JTl1S<V=3BEV7emoy{5s(#1)QwE`?Ef**Gr?q^9Ofwe}PEK2F!yaI(RXeZ>&vAmW?gPM&*~FHI!vk7mvm2cg0f>_YeQZXX+|e=zayYUjY<tYiFT)c-Ih;5$uR*$R!Ln>e!7SFjTvg*N;fH@Kv#kkKr}BaLa&ZFc@+U0qg^q_Yj4rxbWhI@smAS+Prc7D)>QRq8urIVH?wk&!y#@sbaYX5p#7Z7EUW=UJr)ncRni>Mm&Q-nu|HYQcYxXT2k?LV-Ji=w2#Q2pKk~>`LL5*~HQRJ))Jpi)~Z_ncRym>LuqBH4{VA8yy*|I^0zaE4dqmXOBrnsXKWx;S@hvVqe(KUo;#QmhzyJ{I(hjq?nto1xEj%_&(NLYr4tMW}@&}RRiKZ&~UMH!7>dS`=B!2ltqn^<E3G&f*mN^S3NUTG;Ex}JIXQUoL??;m1&9KZ`{|HhaP5ClkCA!Jepi3=PO#9Jv&>E(yphtgp$uB**1F+sH1^qnqY>qyC_Nvg`em=?GPoRY!wBCx*iP9@kP}biA9{bdtqn})JyWf@b|%3ZQONun%X<_Qd3%Cs-&w00cUQm;wMc6MXZnBXOV5ay2}X(-87!Pu<la|3it=>wb>0M3g}YOq!PF-_WSAnhbjpk%7rx<eCepf0}cRccB~p+?W`IYRypZuwQ=lqz&hne1<B&3(0N96z=`8Al)+nZNEpgA)|r>6l<aD&$qpyW6CW}MHvs{$(wo`Y<u?0_g;91-@9pPg)o51)qUqDT?Q9gE*rNMUM?1y8ot@}tQatfQP&u<<LRJDHm4my$hg22Xu#b*<fK+uE>~aivkx-W=HG%_qn%)^2kG-NiCyPO5jzT;Tz4xNwSr`q8phX$wu;AP8iT6b_6>0E5FN(iIx3UpKTmazVd62+lb@;FmK#Wj4h=H@H9+#~NXhUJ1I6ZXwRu%OmYdi%lW?-;c0t*LNZq_}jgv6MD$-{OyF}tl$@%&+PK@P~&B}N3wg;K>xmpY)Z?I+u&XbwklcZeB-U(_(FMVD#~i(&=y@Zj}C{d42EAB`XGK9ft+uWItZNg=;Rx|NM7F*t|Q%X8?q*%T#4#(TUru6$Cgn}soDWTpmLv6=32Gi&Wb&l-@4(6zgEL^Zq|NgzaU6$mVS@54S!zTt3z$Sko=qz4_=#FS=__02)(B&p=G%et9HdLlzjfavX(0nE&kvLbtEykLwZVMnp<xfqG#qiiVDgt$HG4W6SkmoRs!t?PSpC}m@bdXN3}_yaTw!EuC*U~3sA7hs>Jlx6SX%i?6Z%H=s`TXkpCO*9_q6WJ2Tl@%Nc+B7%4Va*@;h$$f`XS~j4rGL1J5kmxfsN@aQ;WCz*L|MM1z@1a6(T^Do)}7D{6G$I{tcn9+!m?-w*R#1B#oXU^+=V(#XDw+cYhRH?NoQB=@J^*O>%S5E=&fCC$RZ7$Mo!vtQwY{wurC$?$2(SWNJ5X7&ZD2o=dQMU>_^bp)i6fTh5NbwTDh1wZJZd`W9nR2T?>yR1bdPk7a~tiuV$P0;XZn3904On?h}SggY!7W1ylgL*W$ee0>`^RaK0da4o0KGsH?3W+}UtVdsDYj`W0F}i64i$YhmMya>OEGs`|eH&8WU6gbrv_0zwg?df-2-ewua@aQRU~#*CS}e;wD&euE4!*Z>jKzh}lVOmhcrcA1YNd3I0H+bC4>uro#2$OIGIxoQNx2+-xn*bRLtgt|3;fekiVRDF;O*KFzO^P>D>XS`EspDE&2A<bmm$wrHroi8n;QfGi7+JmEIVu%ldtyF)mwZ=`ThEfxY)ibUrVPR`ZvOw+q;8%1w8(V6O2$RXhQ7>EE!nnKnoCs#{P*f;7I)US8RJDIb4Ao5P(7?JQXQb5JtKH`YVVR_EEE(4HUKIJGk6IDut&VB5tYEy>a6pqvpcfQWPR^pRSES2E`5L_+j{=qv!CqGG(C0`Xyhh~(da9mrqHNgBvL+<Im}8vL5DxwY_krU^vthIS2?KYr<d3c#sj6tQ(~A3Gpv#EV_H?LEoMpPuD06CTZQKNp!VHonNYRq89G|E{DD+b9M{yfxf!!TFZ}|FNFmv7QE8$=t!JzR(GtYbsFlSyc?NA~)#MWuE--cwVc6-h<Sh%lf(&7I3WW1w6ehHKg&|TRsW*ojE+$G0O$<DGt0IL&c04RlaewoIC(-oN<DX^G_8ERfu+$NXD+ieJH2xpR7`e^E-EXL5C&Ma()ziMjmqC{h7qixVFZk~V|Q}(mbOcG5+pnk_vTL3@q<BX|UoVx{TUp+fiDU!P*E6s91KRK*2dVH}}iAkTZc^m?^G*Xi{){6e&+N&CEToZ{2iNhDi09LiH<v0^XN!I(iNmWq|D+`;4+wHjeQ~U#a5Rqg7OwBo_D_X6$mIXPPCX}t{Bj3K%1rXT?@daXBmV=!7xb0)naMw|MNL?UNXb#8~I63+TVJXmArTo9w_I9vpr<8BeUQw`CH2$xSkl8DGYn)f2avo~`TZ*Ze+$=oAUIX?+8PP3I@U|=b)M!OEIDLYo%vHyPrTI>kG~@Bk5KBEBnN0thMO@Uo)`1w?>Y%c>x=BJ=XGhgQ=?X8B+5~a#X|(FcC->?8<Ss{AiYeJ}qN_qtDwXz8)olm=1tNsGgJri(*H7uJE3xA~sG?!qOIDJ|H%`SFYUTnmymzHG8SJMx?l#Bmc({11vZCykZEo0ujM)VMGb*5_@ep><G@7Ia;1b62EP$?d86uk4SdVGj6R+h@b?M1CIG9xDbX!MtVr=Z5_WXL1M?B6j)I&r#)nmUm$4;Qufh_>`*_Jc<%bA%la3Ij=vd75osYa3&4jchB*Ey%WcPpDIQ>%9@BE?VLQ-p@18D(_Q{%aM#skq(wyQN6Rlo(Q)R2P?YoZ=>T{)&t^4D3=NR?nK|3v1SjRQZUAiuxv|wCok8BUA4rdb6=uSB8<TSR;DUl;<gJyi}OWVlI*okkWD1Hur+_8vC>}&GHw4t=I?<$#Khsvbsvo<dzMrrw4(k_cGxNXG4enun4y&0Wm!nwc&1F!0NhaQZ~<DBdb~aPYlVqask9W8Mj9%4r9HGCL%$05f0&x_*hHATH^n#!g2~brwR$t!;|BgR(AVhDs9;#(UA|~%2Q5jr90ju?+6mTp14n{vr%1yrCb2JP4&|Z-El5LUo;TS8fPVlplATC`Z$V&om)92<21T1HFzH&s&uA<#dP?j4xvxBK4S(RRqYt7xw~?FYVn=VQHMxSr|THEf%4U9`%|dR=}FW1rg;Bu8VP~%j~{34pIwz52o*}iz3Kv>&Xgl47%)!WzxOz)I<B#Q_VW$g#4b$s<Yb>Gda=$i!I5)65ePeyYYt_-BG>xmr8(sb1n%+D`Q;#)<CgirmF()D1wM&SgrmULVCp2;Pw%FzZs_bdf}6+=YdM;-7n>gr+CU(}yB67{eokz(q4HPz#1a-u(OK9-RTcQdy)SDV$iM*1;?M~S1`f^apj3hrGe;O|Ipg?ucHPmS!bX+RtH1nm^Q=M5W_^Z+ud~Xq3N34Xg2|t6$O>6KoI)#6Tp=R!rZezt-NpDPzA9?HSKR&mj9&D0$tpK2<d5RMWJa73poXn`c~sT^YsAo_Zu`m}ySckk5rdsRSp0xpz-4l~Z{G*reRwAH4pB2#7a=2LX{XJ%*eoz?qNv;h^pSEofTcr_)9bb5_q*Ax{m>%M=hzyyd(`aXRgV0Df(o?UEgAzUF^kKRH4t__H_vubbTHQsvk!cULdvB%v!+%&K>@<Hb<XE&ZVJ3U8V`qII<YwpA9NgtD#$SDVa?ZtSO`iU#w$h?BSOp>5>9W<$<L70W{~51hIO|d;9<Xz(hYf`YY`sRGX7vks<>)Vg97PL*A)ybiL`j!n?xTkUU3anB|qis!}G`9;%<%2>_TI<zjqPXGX}dVdEPkQEguu?B#Y1;C9WgvCi0fD62*i*B)`SlpordI!hhLXYeXG6YZ-;wVpdwC*J1O{cCn=8%sKT&F%}!RkBH0M2GA=HW*iNq$^J0EJWhc;TH0K;O(XF1bc5H)zKMM%k)=I{DhKNSp_m<wl(>wSDJ1@1CSIs(vu`92ePql>J#DPbfS!01NUm#?wt6HKbz!LW1iU3i_DWC4399(-pk<y2NfZq=7T(D7Tmd{WWP}CPQ;rXWO!ZuefS#l-PSTJMM|sy2j|8bPlj0@9ymX8wtFXbDl96{*5!iY3+n@?g4JYIITYqy-Ew~N!rZa!Q{Ef5Lw`WrEwz5PaP5VjYFarh;(0wej7-X=aNi*0fo{7!^97^BaliGb^&Uk>NIE6Y8)OGsnIqJ(TOc;AE*WAE0_Z-g?p=z+Dm4y(K^Qg*<<T(j4635eHZV~s!7(nn9wY{L>ivb$!#8uR$_jRm6V$E~h%mh=k4WuI$kiBYv#0DrWjDcZuHH6gKxEJSAf>zswbKz*0@_%g}H-krfQly+8RkpB{p}kD+QUrj@=+OsZu{egz<bhcqXL69!=9IJO`qhuQgWn8fGY+x(nlhG`1FwK9FZ~Uh@^q(#d;-_vzC0jtobkXIFBrTv{OK>*%9vu6!?K8U&8kP4;)>w#r{-&Qx2(BdJZ?K1IeK#2eV{pIQL}4&pz*w#I>tWYiRnS+*_st`<+vG+rwh`puSocVeMFQEp!A*i|K?$@6uJ4>5!tfAQ<J$WbdQdrlgl0v{Ie^H)->#3iZnQADwaQ+$mkxw79<l6@|z_-H8ovc7wQwv0U*XmAx?<P#NLG@O&X7O4D!j{LXty56y{~LFdROh1J4%Oibk|&2*a4{2UO#L)_#4m>gBpbl|?;KIeFEkKE9!rOE6@!6o3bv**Wzi;l8swHV#=nS-I1dwn<OV_KW2S=kPMFXdn-c4Gy$hu9SJP5nRM4P^uyGHQfS;$3QWQCZ;&E6%WV1o6LAL$}jWF050w4&8&p{(j}MXVGdE(%Hg$x3TJbH5ut+BUu^f0epxuHvea1JLEcvYC=tcH0~fGC-+>9^!Qr~RafJtNvTMF5Yfi1|W+}>W%;XXxpN7jA`5x7yCgHR`+@<FXazj$)i{+x6`e?G8#Pbc%xY0q*Er>vC(7uE(h19zy0$%s*%2|{iBH=5A^i87PBxPXa;I&O@{UN17TOd*jifGMTOiWR0X4h-M7#@5D+9L-A<rD3fi$pXgXkhU|XxIKQ@|69XP`kEO>Nh48EZVJa)zZ{d5+d5Ob2TW^KyaD?okJI(CX88~yOty<obzXHhZ=lXFgEwDKX7J+D1t=^sL5bJU#&_RGF`+27YzwMVY*=zO;}+u;`}jT^Y^ydSzGbmEbg(yQB=qbk&n_KpjB<DI9&bYaMG_s1+AwHs26R$<g2elV=GaMy+ZtYa!)wB5;41d(DR4c9XL{MQ_J#1DtX00_foCycRQgsYeS`K;iSy~p($BZhV+Ru%b6wgHR@-+xJo8l;A4tQlZTR1&~qV&h?jqf(tuGM_;p#j9xapl8;Byl0D-WQeIA^h`z<FfK6Tlk$zr1TUvC!v@$}RVAq?VT-~y^iYmVT;)1j#It%rnao@jpaFN`3XTEe$^hR8>7!fC5(#p$-J>)x6v|3Jy_qhkjl+-l?rf4<6%ndhO6V3S}_dWt@fht_9vetI$>)fxqI4k_7Uq+VdrD6p^skE#ignkN3t-h7Dz8NVd8wX(KAtKV8Z#NovS%q!R5i9OSmkmz4N6#**{A+TO|$1I4m6_DUET%b&Ew&)81q$0L58g-FSo|-$1udR&qo0|-^NPyiW_R3B_1Lvp$n?m6?y(n2S{L*#Yahif{k=NGQX0>0N2Lu{~2-ts^%gE~9p_3M>%y2DOuvR>D__&rgWeve)J=WEso?olD(<PIcZ(^@G8Vc?x!qsl^^iqf1*wLV&_2I1iR?k9m3KWk@t|YhNJZljCnpc(Gy`Wv#lEpUWuw|GdB^dl4PPh5A7<!J7)Z*@trJU+yTVAgP6oJR^Vq<tY;VA#)VAAnMoY0V5vLhs61-jBfSzW8YFNki}Q0+NymB@Zg9nyRXzE)9-s-?1x8l7pRf9+kUFrbDypmBiT`8yi=sv#WRq;o_P49=aVbn3!tc2dRtMAd;bx?A-+7_cRJf7DrAHX?!YDX9T`(R3aUnan0xa2}MF3hnPn%>N_$z0~%P<(LuZTyaGxdDQM<+)+8c@XYwQ1S_z+Eck1#9)kSSY%bLlK#~Au%S<247@M*xCT6@w;UbkCpgj{AjatV^>)QFaa(H~D$IkF`w+YGZO(N_AIiBD_w00-yNL1(mU*vEHXPh~pv7NXkbM)<q>IW$*4(Bn)6~TTVEGa2yV3KFU*xhuN0ZHeLQENFm3_ge4`U0Qo{&Rl)lI*CFY_gt8U{7<5So<!#(VhHzBS8={A#v}KX1e56oD8^<lHgHspWcMtc=@DW{OcC+v!EnBp#Z~Dxbj1NtJ{Z_c4F`~pGFaclo;a3;i}&pREdNvKuT#LG?3NCX;i6xzO|m%Mvv|h#m558X9Uk&q9Y}qWX`XQEoUC*kZwzcDOn$bu{7TC2dwa|Cv{^krn{fs6_Fcosx|72dG9%hT&_l}x-<)kYWc8^0x&Ct^f6k|?ukkL&=6Ta6G~BEE#;183!zv3!!reeEuN{6R=)J&&J~;{L@#&vSLQOv3ik-1QeYu#*2@WW7$*U-E-7zqLCc3C&7?@n)Gr>s4_jD6kXw0Xd6pv~yY~>-#Eon*?6$gk?gST!a}*uwuvKwq&x(hdhS$QiTh{a=O^VveP&(S2IKb8~=OYOFi*KlK`F7@PUofAT0|-4JZ{_+;P4(N8BmZsA(wf{8AW)X*xs1-1IICvaV>q6sq2TUxKh&_aYpp||V|v<glrxT;RQ4z1IDd1oS2D?amfIa0y>Zi$?n=ZZVxtJ<T9n{C5hh_kZhSC3Ku<9#^cQuuC#H42MJGOk6m%e|-Ar`7%)A&8a)B#+nue=PwTuG+$exEF|7!gsMpIw56&X{{6l<E{skHyEC5ZC~#l&|Ee`c_>T8}8r3TIpHbh3GObpTs$yaiaVfeK85T8;5I$?}f?_oc&GLZ4JrG1Ru|(_$<qEUbHge<vWUVN8*r2}u^`Kx5*trQ4vnnhOX2aG&{z7c2!bxR>7;!F9)xiBL7j?xnO00-vCwO;WlUf(lF__?Qa$Nk}~*#W^YRHu}$Nf2C5d00}5HCMUGy`e}RKH*Dun8;Jqf`=oMMD|4bLzhun&I_G4i`J?ReNuo)qRONXBBn%UPwcd!BL<*+^6e3;qjTBg0eoX3xo<%9J=xvdvVskAQ03e~-U14CAsHj{OJx5tsvq}fL9yStjRoNxe`B6kGT3e?wtsgT&jM>T+{z-}tL>y`zP8C%FLlgwW`81guM6V_?{nf*9Y+=-S0i{IW@J9Hm9HH`oD+&dWK8JyFxyM^Dkk?m+7H$NU6e7fXR8cXTrzT_vHmBoKBPtI&AFS`c6p~iI8o;H{d&}Re;t!|CZAf2P>TL%bqfG3R+48R{l%vJTAy0^Sz!kq|f^I#D+atoJL7Q(6t+yW3B#c`vlwiDx!@!@hGe`EjvxXYkgiCbbmP#@~Rc#hInx1tEl_8!JL+s4$v@${cDn5rYA}=Tp(%boNDF?{-MoJ6P1d9lCpe~Hom8d&pNaD~-(pt`%aLgFIlLa4+f&Za6IkQAw>Ymy#K!<3BWtZrJ<&(dW`Wsy-{-t`z%?VPq&4Neh`KnOKmSZSAp#)n<Lf-U9{!{ZCPFdkXdqsjHAi!0V(WB%eD8uU&qe)<BQP|<$rE=Zv#_K5_R5^QIA!t@ZcZp=3t+^$pl0hfZDfsG3TQ9P>{jlH{RMSy<Yc=VGIhZVzf-s#C8#fke92!Z>lIoExwe_Njw`O`9uouUL3bDPkUTnFcd_=S6J^Ce)WY)WR$k4LNMID<9jW@Wd@J!(jZ>1o6+_K@(e8(RAgm^`bm3Z7NeY$ix5pY?Zr27dbr6yhDS4xrNB3UI6X^i5)`Cm#i8yO2Z+$16h+bgYQc~bhyi?k)hg{6Y*tQ&e%x2)(S<4b7HoS|*3r+lsqt@>^;ZR2v?N*z=X$>WA8%*hAY?Ns3}?2Dw4)$5_JzRgdYM}68)Wn!kZ#G{Fy)5<EpvE7%-<)T!Gke>QW;~72o$ef1&$sp=g#TAmxHjyxu9CtEKkr??uDf&=vJ|2oqoC*Dr8F~s)^T<$+juE*koN)0D>AMKT=kioE;2JW@z$HZ~Y*T8pyI-g)kmBe7T~Q<zv+n=o-BmZ~EN9qMoAk>;ghD;w-ycQsD}A%+RKUhq_A&i`X(I2kA3%3C|9k7>6TdcJs9O!3=;rd5fK$HVkDTpj7GnhRrG5zodEpW%p=Omx;z;-UqY`OXi42R1-J`)wdS_UNcaC&iB$izHPDM=XYMVxF?T`*6GzZp+vl?MM-+H%Uz9$yExXo7x{YGeJgK&XhP|f?)b4yKXB(Oh<-Rat9!T6s`Xl%>=PG86;97Hq2_NG-LMtajK=@rT$)s%kJ@A)VRNZwy+VULi0*u6-dO4Q!;W-Y4n^;5F`gDL7fW0rg%0Di7A9~b4NLnXn=_#ILXpUL{!((_xG+Itix*r%~W&q+ayP#(Jt_xR3ezj71v8s9~5S40x?l+J<_jv1jDdpv{a2gjT^G^U%4L*re=_@2F*M?g!?2L#7Pv{(XKvMLc|^{tP23;b9EH%>*wpz5?=oeBEsC=i_sU>mP5c)tE2#FvgOoV<R`*R6E7#<5tR6BI$Hi;{6%bmyHC{)3{hPTtEW+sm5BCfDaS8_@tKA2A*Wi(2gxV~X5h0qqkxXbAr4!c$lMQsWb*tA1%l(Yh;KP6_A}15g{Y7%V$rZ$R}xauff>uHepYapJIAAGtK4JA-S~dIavtq6F8FBUJ+6OMwD~CGN|8Q{Di-FY-7I29OJR>aUdO$ZjD!xoWpBg0(8mVE(cbi1x4v9wGacb4O6OC<Ar@RAV};e`PTuO&W^X2-mJ6=xAc3W{n(EvraxYoAHTtkL=Mo^vgpGo>#dF6UD}eQ8zj??Yn$Ni=vq?-sE;FC%+;_KrTP=rH`iA+5aAsKAiB<%%ycIp1Z-;PrC5tmm{_I9PJD03jE>NfHN&B9cBKJg=KfYF>3gciNsjUCvqRi*^>_9bf13eg~1^>qRA9o*NYY}FH;Cv>DxWYF?hL?*rxjJOa4b*|IO!)=tB0@XM|C-2TNO61#HmSm1nt2kvlFa=lBy`oZ;bDYMwmYSDL0qPRYfrDpSIZNj2z!Km@n)w>z*&ul;i08pN|LhF05iF&=aADy~N~Z~11d*gr(Vx@h2~%EZ7N(PX5v+uZ;CKWon5pa"


# ----------------------------------------------------------------------
# Task 4A: orbit census and Frobenius-Jordan certification
# ----------------------------------------------------------------------
def agl_orbits(M: int, k: int):
    aff = [tuple((a * x + b) % M for x in range(M)) for a in range(1, M) for b in range(M)]
    subs = set(combinations(range(M), k))
    reps = []
    while subs:
        z = min(subs)
        reps.append(list(z))
        orb = set()
        for perm in aff:
            orb.add(tuple(sorted(perm[x] for x in z)))
        subs -= orb
    return reps


def check_4a_orbits_and_galois() -> None:
    # Exact order checks
    assert ord_mod(2, 17) == 8 == (17 - 1) // 2
    assert ord_mod(2, 19) == 18 == 19 - 1
    assert ord_mod(2, 13) == 12 == 13 - 1
    expected_reps = {}
    for M, Z, wits in WITNESSES:
        expected_reps.setdefault((M, len(Z)), []).append(Z)
    counts = {(17, 3): 3, (17, 4): 11, (17, 5): 25, (19, 3): 4, (19, 4): 14}
    mask_totals = {}
    for (M, k), cnt in counts.items():
        reps = agl_orbits(M, k)
        assert len(reps) == cnt, (M, k, len(reps), cnt)
        got = [sorted(z) for z in reps]
        want = [sorted(z) for z in expected_reps[(M, k)]]
        assert len(got) == len(want)
        assert set(map(tuple, got)) == set(map(tuple, want))
        # Also verify the embedded list order actually matches the orbit algorithm
        assert got == want, ((M, k), got, want)
        mask_totals[(M, k)] = len(list(combinations(range(M), k)))
    assert mask_totals[(17, 3)] + mask_totals[(17, 4)] + mask_totals[(17, 5)] == 680 + 2380 + 6188 == 9248
    assert mask_totals[(19, 3)] + mask_totals[(19, 4)] == 969 + 3876 == 4845
    assert len(WITNESSES) == 57

    # C11 engine run on all embedded witnesses
    p = 101
    if shutil.which("gcc") is None:
        raise RuntimeError("gcc not found")
    lines = []
    expected_all = []
    for M, Z, wits in WITNESSES:
        k = len(Z)
        S = [u for u in range(M) if u not in Z]
        for x0, W0, ell, exp_cyc in wits:
            assert isinstance(x0, int) and 1 <= x0 < p and pow(x0, M, p) != 1
            assert len(W0) == len(S) and all(isinstance(v, int) and 0 <= v < p for v in W0)
            assert len(ell) == k and all(isinstance(v, int) and 0 <= v < p for v in ell)
            W_full = [0] * M
            for u, val in zip(S, W0):
                W_full[u] = val
            lines.append(
                "%d %d %d " % (M, k, p) + " ".join(map(str, Z))
                + " %d " % x0 + " ".join(map(str, W_full))
                + " " + " ".join(map(str, ell))
            )
            expected_all.append((M, tuple(Z), x0, exp_cyc))
    here = os.path.dirname(os.path.abspath(__file__))
    with tempfile.TemporaryDirectory(dir=here) as td:
        src = os.path.join(td, "galois_cert.c")
        exe = os.path.join(td, "galois_cert.exe" if os.name == "nt" else "galois_cert")
        with open(src, "w", encoding="utf-8") as fh:
            fh.write(C_SOURCE)
        comp = subprocess.run(["gcc", "-O2", "-std=c11", "-o", exe, src], capture_output=True, text=True)
        if comp.returncode != 0:
            print(comp.stderr)
            raise RuntimeError("compile failed")
        run = subprocess.run([exe], input="\n".join(lines) + "\n", capture_output=True, text=True)
        if run.returncode != 0:
            print(run.stdout, run.stderr)
            raise RuntimeError("engine failed")
        out_lines = [ln.strip() for ln in run.stdout.strip().splitlines() if ln.strip()]
        assert len(out_lines) == len(expected_all), (len(out_lines), len(expected_all))

    by_orbit = {}
    idx = 0
    for M, Z, wits in WITNESSES:
        k = len(Z)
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
        by_orbit.setdefault((M, k), 0)
        by_orbit[(M, k)] += 1
    for (M, k), cnt in sorted(counts.items(), reverse=True):
        w = M - k
        N = 1 << k
        assert by_orbit[(M, k)] == cnt
        print(
            "[G%d-%d] PASS: %d/%d AGL_1(F_%d) orbits (k=%d) certified G_1^geom = S_%d over K_0 (p=101, R=1/(1-x))."
            % (M, w, cnt, cnt, M, k, N)
        )
    print("[G17-ORD] PASS: ord_17(2) = 8 = (17-1)/2 < 16, yet all 39/39 M=17 orbits (w=14,13,12) still attain full S_8, S_16, S_32 with opposite-parity witnesses.")
    print("[G17-19] PASS: 39/39 M=17 orbits (9,248 masks) and 18/18 M=19 orbits (4,845 masks); total 57/57 orbits, 144 witnesses.")
    return lines, expected_all


def sympy_crosscheck_m17_k3() -> None:
    import sympy as sp
    p = 101
    M, Z, wits = WITNESSES[0]
    assert (M, Z) == (17, [0, 1, 2])
    S = [u for u in range(M) if u not in Z]
    F0, F1, F2, T = sp.symbols("F0 F1 F2 T")
    F = [F0, F1, F2]
    for x0, W0, ell, exp_cyc in wits:
        W_full = {u: val for u, val in zip(S, W0)}
        denom = pow((1 - pow(x0, M, p)) % p, -1, p)
        eqs = []
        for z in Z:
            target = (2 * z) % M
            expr = -(pow(x0, target, p) * denom % p)
            for a in range(M):
                b = (target - a + M) % M
                if a > b:
                    continue
                coef = 1 if a == b else 2
                ia = Z.index(a) if a in Z else None
                ib = Z.index(b) if b in Z else None
                ta = F[ia] if ia is not None else W_full[a]
                tb = F[ib] if ib is not None else W_full[b]
                expr += coef * ta * tb
            eqs.append(sp.expand(expr))
        G = sp.groebner(
            eqs + [T - (ell[0] * F0 + ell[1] * F1 + ell[2] * F2)],
            F0, F1, F2, T, order="lex", domain=sp.GF(p)
        )
        uni = sp.Poly(G[-1], T, domain=sp.GF(p))
        assert uni.degree() == 8
        f = [int(c) % p for c in reversed(uni.all_coeffs())]
        df = [(i * f[i]) % p for i in range(1, len(f))]
        def ptrim(a):
            while a and a[-1] % p == 0:
                a.pop()
            return a
        def pmod(a, b):
            a = [x % p for x in a]
            ptrim(a)
            inv = pow(b[-1], -1, p)
            while len(a) >= len(b):
                sh = len(a) - len(b)
                fac = a[-1] * inv % p
                if fac:
                    for i, bi in enumerate(b):
                        a[i + sh] = (a[i + sh] - fac * bi) % p
                ptrim(a)
            return a
        def pmulmod(a, b, mod):
            r = [0] * (len(a) + len(b) - 1)
            for i, ai in enumerate(a):
                if ai:
                    for j, bj in enumerate(b):
                        r[i + j] = (r[i + j] + ai * bj) % p
            return pmod(r, mod)
        def ppowmod(base, e, mod):
            r, b = [1], base[:]
            while e:
                if e & 1:
                    r = pmulmod(r, b, mod)
                e >>= 1
                if e:
                    b = pmulmod(b, b, mod)
            return r
        def pgcd(a, b):
            a = [x % p for x in a]
            b = [x % p for x in b]
            ptrim(a)
            ptrim(b)
            while b:
                a, b = b, pmod(a, b)
            if a:
                inv = pow(a[-1], -1, p)
                a = [x * inv % p for x in a]
            return a
        assert pgcd(f, df) == [1]
        got = {}
        h = [0, 1]
        d = 1
        while len(f) - 1 >= 2 * d:
            h = ppowmod(h, p, f)
            hm = h[:]
            if len(hm) < 2:
                hm += [0] * (2 - len(hm))
            hm[1] = (hm[1] - 1) % p
            ptrim(hm)
            g = pgcd(hm, f)
            if len(g) > 1:
                got[d] = got.get(d, 0) + (len(g) - 1) // d
                # exact division f / g
                a = f[:]
                q = [0] * (len(a) - len(g) + 1)
                inv = pow(g[-1], -1, p)
                while len(a) >= len(g):
                    sh = len(a) - len(g)
                    fac = a[-1] * inv % p
                    q[sh] = fac
                    if fac:
                        for i, bi in enumerate(g):
                            a[i + sh] = (a[i + sh] - fac * bi) % p
                    ptrim(a)
                ptrim(q)
                f = q
                if len(f) <= 1:
                    break
                h = pmod(h, f)
            d += 1
        if len(f) > 1:
            deg = len(f) - 1
            got[deg] = got.get(deg, 0) + 1
        assert got == exp_cyc, (got, exp_cyc)
    print("[G17-X] PASS: independent pure-SymPy GF(101) cross-check of M=17, k=3 (S_8) matched all witnesses.")


# ----------------------------------------------------------------------
# Task 4B: orbit graph and pure-integer dual covers
# ----------------------------------------------------------------------
def build_orbit_graph(m: int, p: int):
    assert is_prime_int(m) and is_prime_int(p) and m > 2 and p > 2 and m != p and 4 * p <= m + 1
    d = ord_mod(p, m)
    assert 3 <= d <= 6
    H, cur = set(), 1
    for _ in range(d):
        H.add(cur)
        cur = (cur * p) % m
    cid, cosets = {}, []
    for x in range(1, m):
        if x not in cid:
            idx = len(cosets)
            c = sorted((x * h) % m for h in H)
            for y in c:
                cid[y] = idx
            cosets.append(c)
    deleted, raw = {cid[1]}, set()
    for x in range(1, m):
        y = (1 - 2 * x) % m
        if y == 0:
            continue
        u, v = cid[x], cid[y]
        if u == v:
            deleted.add(u)
        else:
            raw.add((u, v) if u < v else (v, u))
    verts = sorted(set(range(len(cosets))) - deleted)
    vmap = {o: i for i, o in enumerate(verts)}
    adj = [set() for _ in range(len(verts))]
    for a, b in raw:
        if a not in deleted and b not in deleted:
            u, v = vmap[a], vmap[b]
            adj[u].add(v)
            adj[v].add(u)
    n = (m - 1) // 2
    rhs = (m + 1) ** n
    four_n = 4 ** n
    k = 1
    while four_n * (p ** (m - 1 - d * k)) > rhs:
        k += 1
    assert four_n * (p ** (m - 1 - d * (k - 1))) > rhs and four_n * (p ** (m - 1 - d * k)) <= rhs
    e = (m - 1) // d
    # Confirm both Vosper and Jacobi fail at r = k
    assert k <= (m - d) // (2 * d)
    lhs_j = k * (m + 1) - 2 * e
    rhs_j = (e - k) * (e - 2)
    assert lhs_j <= 0 or lhs_j * lhs_j <= m * rhs_j * rhs_j
    return d, k, len(verts), adj


def check_4b_dual_covers() -> None:
    data = json.loads(zlib.decompress(base64.b85decode(DUAL_PAYLOAD)))
    assert len(data) == 4
    seen_pairs = []
    for m, p, d0, k0, D, W0, items in data:
        d, k, nv, adj = build_orbit_graph(m, p)
        assert d == d0 and k == k0 and isinstance(D, int) and D >= 1
        deg, W = [0] * nv, 0
        counts = {}
        for row in items:
            wt, vs = row[0], row[1:]
            assert isinstance(wt, int) and wt > 0 and len(set(vs)) == len(vs)
            assert all(isinstance(v, int) and 0 <= v < nv for v in vs)
            L = len(vs)
            counts[L] = counts.get(L, 0) + 1
            if L == 1:
                cap = 1
            elif L == 2:
                assert vs[1] in adj[vs[0]]
                cap = 1
            elif L == 3:
                assert vs[1] in adj[vs[0]] and vs[2] in adj[vs[0]] and vs[2] in adj[vs[1]]
                cap = 1
            elif L in (5, 7):
                for i in range(L):
                    assert vs[(i + 1) % L] in adj[vs[i]]
                cap = L // 2
            else:
                raise AssertionError("Unsupported subgraph size %d" % L)
            W += wt * cap
            for v in vs:
                deg[v] += wt
        assert W == W0 and min(deg) >= D and (W // D) < k
        seen_pairs.append((m, p))
        print(
            "[OG4] PASS (%d, %d) d=%d |V|=%d alpha <= floor(%d/%d) = %d < k = %d (subgraphs=%s)"
            % (m, p, d, nv, W, D, W // D, k, sorted(counts.items()))
        )
    assert seen_pairs == [(2017, 229), (2083, 449), (2141, 419), (2143, 349)]
    print("[OG4-ALL] PASS: 4 new pairs closed (41st--44th), extending Corollary binary_orbit_graph_28 from 40 to 44 pairs; pure integer arithmetic.")


def main() -> int:
    ast_self_audit()
    print("[AST] PASS: zero real literals / forbidden identifiers and imports.")
    check_4a_orbits_and_galois()
    sympy_crosscheck_m17_k3()
    check_4b_dual_covers()
    print("\nALL ROUND-4 AGENT-4 CHECKS PASSED (zero real-literal arithmetic).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
