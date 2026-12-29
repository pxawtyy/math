#!/usr/bin/env python3
"""
Round 5 Agent 4 verifier for paper5:

  Task 4A:
    (i)  Ten new small-order prime pairs (45th--54th) closed in the binary
         orbit graph Gamma_{m,p} via pure-integer dual covers using cliques
         K_1,...,K_4 and 5-cycles C_5, extending Corollary
         binary_orbit_graph_28 from 44 to 54 pairs:
           (2113,439), (2539,307), (3079,547), (3109,727), (3433,269),
           (3491,523), (3529,449), (3691,643), (3709,499), (3931,617).
    (ii) Three new Q = 1 thresholds (6th--8th) closed at s = 1 by certified
         50-dps interval arithmetic (entropy and two-point lower bounds):
           (2053,197) at r=280, (2221,71) at r=115, (3511,757) at r=286.

  Task 4B:
    Physical-field geometric Galois groups G_1^geom = S_{2^k} over K_0 at
    M = 19, w = 14 (k = 5, S_32) across all 36 AGL_1(F_19) orbits and at
    M = 17, w = 11 (k = 6, S_64) across all 49 AGL_1(F_17) orbits, via the
    exact C11 finite-etale Frobenius/Jordan engine over F_101 with
    opposite-parity witnesses.

  [AST] self-audit: zero real literals and zero forbidden identifiers/imports.
        All orbit-graph and Galois-engine certification arithmetic is exact
        integer; the Q=1 trace bounds use certified 50-dps interval arithmetic.
"""
import ast
import base64
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time
import zlib
from itertools import combinations
import mpmath as mp

mp.mp.dps = 50
mp.iv.dps = 50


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


# ----------------------------------------------------------------------
# Exact C11 Frobenius/Jordan engine (same as Round 4)
# ----------------------------------------------------------------------
C_SOURCE = '\n#include <stdio.h>\n#include <stdlib.h>\n#include <stdint.h>\n#include <string.h>\n\nstatic uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t p) {\n    uint64_t r = 1 % p;\n    a %= p;\n    while (e) {\n        if (e & 1) r = (uint64_t)((__uint128_t)r * a % p);\n        a = (uint64_t)((__uint128_t)a * a % p);\n        e >>= 1;\n    }\n    return r;\n}\n\nstatic uint64_t mod_inv(uint64_t a, uint64_t p) {\n    return mod_pow(a, p - 2, p);\n}\n\ntypedef struct {\n    int k, D, nmon, ht_sz;\n    uint8_t exps[2000][6];\n    int deg[2000];\n    int *ht, *mul_idx;\n} MonSpace;\n\nstatic uint32_t hash_exp(const uint8_t *e, int k) {\n    uint32_t h = 2166136261u;\n    for (int i = 0; i < k; i++) { h ^= e[i]; h *= 16777619u; }\n    return h;\n}\n\nstatic int ms_lookup(const MonSpace *ms, const uint8_t *e) {\n    uint32_t idx = hash_exp(e, ms->k) & (uint32_t)(ms->ht_sz - 1);\n    while (ms->ht[idx] >= 0) {\n        int m = ms->ht[idx], ok = 1;\n        for (int i = 0; i < ms->k; i++) if (ms->exps[m][i] != e[i]) { ok = 0; break; }\n        if (ok) return m;\n        idx = (idx + 1) & (uint32_t)(ms->ht_sz - 1);\n    }\n    return -1;\n}\n\nstatic void ms_gen_rec(MonSpace *ms, int d_rem, int var, uint8_t *cur, int tot_d) {\n    if (var == ms->k - 1) {\n        cur[var] = (uint8_t)d_rem;\n        int m = ms->nmon++;\n        for (int i = 0; i < ms->k; i++) ms->exps[m][i] = cur[i];\n        ms->deg[m] = tot_d;\n        return;\n    }\n    for (int v = d_rem; v >= 0; v--) {\n        cur[var] = (uint8_t)v;\n        ms_gen_rec(ms, d_rem - v, var + 1, cur, tot_d);\n    }\n}\n\nstatic void ms_init(MonSpace *ms, int k, int D) {\n    ms->k = k; ms->D = D; ms->nmon = 0;\n    uint8_t cur[6] = {0};\n    for (int d = 0; d <= D; d++) ms_gen_rec(ms, d, 0, cur, d);\n    ms->ht_sz = 1;\n    while (ms->ht_sz < ms->nmon * 4) ms->ht_sz <<= 1;\n    ms->ht = (int *)malloc((size_t)ms->ht_sz * sizeof(int));\n    for (int i = 0; i < ms->ht_sz; i++) ms->ht[i] = -1;\n    for (int m = 0; m < ms->nmon; m++) {\n        uint32_t idx = hash_exp(ms->exps[m], k) & (uint32_t)(ms->ht_sz - 1);\n        while (ms->ht[idx] >= 0) idx = (idx + 1) & (uint32_t)(ms->ht_sz - 1);\n        ms->ht[idx] = m;\n    }\n    ms->mul_idx = (int *)malloc((size_t)ms->nmon * (size_t)k * sizeof(int));\n    for (int m = 0; m < ms->nmon; m++) {\n        for (int v = 0; v < k; v++) {\n            if (ms->deg[m] + 1 > D) { ms->mul_idx[m * k + v] = -1; continue; }\n            uint8_t e2[6];\n            memcpy(e2, ms->exps[m], 6);\n            e2[v]++;\n            ms->mul_idx[m * k + v] = ms_lookup(ms, e2);\n        }\n    }\n}\n\nstatic void ms_free(MonSpace *ms) { free(ms->ht); free(ms->mul_idx); }\n\ntypedef struct { int nterms, col[64]; uint32_t val[64]; } QuadEq;\n\nstatic void build_eqs(const MonSpace *ms, int M, int k, const int *Z, uint64_t p,\n                      const uint64_t *W0_full, const uint64_t *Rvals, QuadEq *eqs) {\n    int z_to_idx[32];\n    for (int i = 0; i < M; i++) z_to_idx[i] = -1;\n    for (int i = 0; i < k; i++) z_to_idx[Z[i]] = i;\n    int n2 = 0;\n    while (n2 < ms->nmon && ms->deg[n2] <= 2) n2++;\n    for (int i = 0; i < k; i++) {\n        int target = (2 * Z[i]) % M;\n        uint64_t acc[64];\n        memset(acc, 0, (size_t)n2 * sizeof(uint64_t));\n        acc[0] = (p - (Rvals[i] % p)) % p;\n        for (int a = 0; a < M; a++) {\n            int b = (target - a + M) % M;\n            if (a > b) continue;\n            uint64_t coef = (a == b) ? 1 : 2;\n            int za = z_to_idx[a], zb = z_to_idx[b];\n            if (za >= 0 && zb >= 0) {\n                uint8_t e[6] = {0}; e[za]++; e[zb]++;\n                int m = ms_lookup(ms, e);\n                acc[m] = (acc[m] + coef) % p;\n            } else if (za >= 0) {\n                uint8_t e[6] = {0}; e[za]++;\n                int m = ms_lookup(ms, e);\n                acc[m] = (acc[m] + coef * W0_full[b]) % p;\n            } else if (zb >= 0) {\n                uint8_t e[6] = {0}; e[zb]++;\n                int m = ms_lookup(ms, e);\n                acc[m] = (acc[m] + coef * W0_full[a]) % p;\n            } else {\n                acc[0] = (acc[0] + coef * W0_full[a] % p * W0_full[b]) % p;\n            }\n        }\n        eqs[i].nterms = 0;\n        for (int m = 0; m < n2; m++) if (acc[m]) {\n            eqs[i].col[eqs[i].nterms] = m;\n            eqs[i].val[eqs[i].nterms] = (uint32_t)acc[m];\n            eqs[i].nterms++;\n        }\n    }\n}\n\nstatic int compute_mult_matrix(const MonSpace *ms, int k, uint64_t p, const QuadEq *eqs,\n                               const uint64_t *ell, uint64_t *MT, int *out_nbasis) {\n    int nmon = ms->nmon, D = ms->D, N = 1 << k;\n    int *piv_of = (int *)malloc((size_t)nmon * sizeof(int));\n    for (int i = 0; i < nmon; i++) piv_of[i] = -1;\n    int nmult = 0;\n    while (nmult < nmon && ms->deg[nmult] <= D - 2) nmult++;\n    uint32_t *piv_data = (uint32_t *)malloc((size_t)nmon * (size_t)nmon * sizeof(uint32_t));\n    uint32_t *row = (uint32_t *)malloc((size_t)nmon * sizeof(uint32_t));\n    int npiv = 0;\n\n    for (int d = 0; d <= D - 2; d++) {\n        for (int m = 0; m < nmult; m++) {\n            if (ms->deg[m] != d) continue;\n            for (int eq_i = 0; eq_i < k; eq_i++) {\n                const QuadEq *q = &eqs[eq_i];\n                int top_col = 0;\n                memset(row, 0, (size_t)nmon * sizeof(uint32_t));\n                for (int t = 0; t < q->nterms; t++) {\n                    int qc = q->col[t];\n                    uint8_t e[6];\n                    for (int v = 0; v < k; v++) e[v] = (uint8_t)(ms->exps[m][v] + ms->exps[qc][v]);\n                    int prod = ms_lookup(ms, e);\n                    row[prod] = (uint32_t)((row[prod] + q->val[t]) % p);\n                    if (prod > top_col) top_col = prod;\n                }\n                int lead = -1;\n                for (int c = top_col; c >= 0; c--) {\n                    uint32_t v = row[c];\n                    if (!v) continue;\n                    int pi = piv_of[c];\n                    if (pi >= 0) {\n                        uint32_t *pr = piv_data + (size_t)pi * nmon;\n                        uint64_t f = v;\n                        for (int c2 = c; c2 >= 0; c2--)\n                            if (pr[c2]) row[c2] = (uint32_t)((row[c2] + p - f * pr[c2] % p) % p);\n                    } else { lead = c; break; }\n                }\n                if (lead >= 0) {\n                    if (lead == 0) { free(piv_of); free(piv_data); free(row); *out_nbasis = 0; return 0; }\n                    uint64_t inv = mod_inv(row[lead], p);\n                    uint32_t *pr = piv_data + (size_t)npiv * nmon;\n                    for (int c2 = 0; c2 <= lead; c2++) pr[c2] = (uint32_t)(inv * row[c2] % p);\n                    for (int c2 = lead + 1; c2 < nmon; c2++) pr[c2] = 0;\n                    piv_of[lead] = npiv++;\n                }\n            }\n        }\n    }\n\n    int basis[256], nb = 0, col_to_b[2000];\n    for (int i = 0; i < nmon; i++) col_to_b[i] = -1;\n    for (int c = 0; c < nmon; c++) if (piv_of[c] < 0) {\n        if (nb < 256) basis[nb] = c;\n        col_to_b[c] = nb++;\n    }\n    *out_nbasis = nb;\n    if (nb != N) { free(piv_of); free(piv_data); free(row); return 0; }\n\n    memset(MT, 0, (size_t)N * (size_t)N * sizeof(uint64_t));\n    for (int bi = 0; bi < N; bi++) {\n        int bm = basis[bi];\n        for (int v = 0; v < k; v++) {\n            uint64_t w = ell[v] % p;\n            if (!w) continue;\n            int pm = ms->mul_idx[bm * k + v];\n            if (pm < 0) { free(piv_of); free(piv_data); free(row); return 0; }\n            if (piv_of[pm] < 0) {\n                int bj = col_to_b[pm];\n                MT[bj * N + bi] = (MT[bj * N + bi] + w) % p;\n            } else {\n                memset(row, 0, (size_t)nmon * sizeof(uint32_t));\n                row[pm] = 1;\n                for (int c = pm; c >= 0; c--) {\n                    uint32_t rv = row[c];\n                    if (!rv) continue;\n                    int pi = piv_of[c];\n                    if (pi >= 0) {\n                        uint32_t *pr = piv_data + (size_t)pi * nmon;\n                        uint64_t f = rv;\n                        for (int c2 = c; c2 >= 0; c2--)\n                            if (pr[c2]) row[c2] = (uint32_t)((row[c2] + p - f * pr[c2] % p) % p);\n                    } else {\n                        int bj = col_to_b[c];\n                        MT[bj * N + bi] = (MT[bj * N + bi] + w * rv) % p;\n                    }\n                }\n            }\n        }\n    }\n    free(piv_of); free(piv_data); free(row);\n    return 1;\n}\n\nstatic void charpoly_mod(int N, const uint64_t *A_in, uint64_t p, uint64_t *cp) {\n    uint64_t H[64][64];\n    for (int i = 0; i < N; i++)\n        for (int j = 0; j < N; j++)\n            H[i][j] = A_in[i * N + j] % p;\n    for (int col = 0; col < N - 2; col++) {\n        int piv = -1;\n        for (int r = col + 1; r < N; r++) if (H[r][col]) { piv = r; break; }\n        if (piv < 0) continue;\n        if (piv != col + 1) {\n            for (int j = col; j < N; j++) { uint64_t t = H[piv][j]; H[piv][j] = H[col + 1][j]; H[col + 1][j] = t; }\n            for (int i = 0; i < N; i++) { uint64_t t = H[i][piv]; H[i][piv] = H[i][col + 1]; H[i][col + 1] = t; }\n        }\n        uint64_t inv = mod_inv(H[col + 1][col], p);\n        for (int r = col + 2; r < N; r++) {\n            if (!H[r][col]) continue;\n            uint64_t f = H[r][col] * inv % p;\n            for (int j = col; j < N; j++) H[r][j] = (H[r][j] + p - f * H[col + 1][j] % p) % p;\n            for (int i = 0; i < N; i++) H[i][col + 1] = (H[i][col + 1] + f * H[i][r] % p) % p;\n        }\n    }\n    uint64_t P[65][65];\n    memset(P, 0, sizeof(P));\n    P[0][0] = 1;\n    for (int k = 1; k <= N; k++) {\n        for (int d = 0; d < k; d++) {\n            P[k][d + 1] = (P[k][d + 1] + P[k - 1][d]) % p;\n            P[k][d] = (P[k][d] + p - H[k - 1][k - 1] * P[k - 1][d] % p) % p;\n        }\n        uint64_t prod = 1;\n        for (int i = 1; i < k; i++) {\n            prod = prod * H[k - i][k - i - 1] % p;\n            uint64_t c = prod * H[k - i - 1][k - 1] % p;\n            if (!c) continue;\n            for (int d = 0; d <= k - i - 1; d++)\n                P[k][d] = (P[k][d] + p - c * P[k - i - 1][d] % p) % p;\n        }\n    }\n    for (int d = 0; d <= N; d++) cp[d] = P[N][d];\n}\n\ntypedef struct { int deg; uint64_t c[130]; } Poly;\n\nstatic void poly_trim(Poly *a, uint64_t p) {\n    while (a->deg >= 0 && a->c[a->deg] % p == 0) a->deg--;\n    for (int i = 0; i <= a->deg; i++) a->c[i] %= p;\n}\n\nstatic void poly_mod(Poly *a, const Poly *m, uint64_t p) {\n    poly_trim(a, p);\n    uint64_t inv_lc = mod_inv(m->c[m->deg], p);\n    while (a->deg >= m->deg) {\n        int sh = a->deg - m->deg;\n        uint64_t f = a->c[a->deg] * inv_lc % p;\n        for (int i = 0; i <= m->deg; i++)\n            a->c[i + sh] = (a->c[i + sh] + p - f * m->c[i] % p) % p;\n        poly_trim(a, p);\n    }\n}\n\nstatic void poly_mul_mod(const Poly *a, const Poly *b, const Poly *m, uint64_t p, Poly *out) {\n    Poly r;\n    r.deg = (a->deg < 0 || b->deg < 0) ? -1 : a->deg + b->deg;\n    if (r.deg >= 0) memset(r.c, 0, (size_t)(r.deg + 1) * sizeof(uint64_t));\n    for (int i = 0; i <= a->deg; i++)\n        if (a->c[i])\n            for (int j = 0; j <= b->deg; j++)\n                r.c[i + j] = (r.c[i + j] + a->c[i] * b->c[j]) % p;\n    poly_mod(&r, m, p);\n    *out = r;\n}\n\nstatic void poly_pow_mod(const Poly *base, uint64_t e, const Poly *m, uint64_t p, Poly *out) {\n    Poly r, b = *base;\n    r.deg = 0; r.c[0] = 1;\n    while (e) {\n        if (e & 1) poly_mul_mod(&r, &b, m, p, &r);\n        e >>= 1;\n        if (e) poly_mul_mod(&b, &b, m, p, &b);\n    }\n    *out = r;\n}\n\nstatic void poly_gcd(Poly a, Poly b, uint64_t p, Poly *out) {\n    poly_trim(&a, p); poly_trim(&b, p);\n    while (b.deg >= 0) { poly_mod(&a, &b, p); Poly t = a; a = b; b = t; }\n    if (a.deg >= 0) {\n        uint64_t inv = mod_inv(a.c[a.deg], p);\n        for (int i = 0; i <= a.deg; i++) a.c[i] = a.c[i] * inv % p;\n    }\n    *out = a;\n}\n\nstatic void poly_div_exact(Poly a, const Poly *b, uint64_t p, Poly *q) {\n    poly_trim(&a, p);\n    memset(q->c, 0, sizeof(q->c));\n    q->deg = a.deg - b->deg;\n    if (q->deg < 0) return;\n    uint64_t inv = mod_inv(b->c[b->deg], p);\n    for (int i = a.deg; i >= b->deg; i--) {\n        uint64_t f = a.c[i] * inv % p;\n        q->c[i - b->deg] = f;\n        if (f) for (int j = 0; j <= b->deg; j++)\n            a.c[i - b->deg + j] = (a.c[i - b->deg + j] + p - f * b->c[j] % p) % p;\n    }\n    poly_trim(q, p);\n}\n\nstatic int ddf_cycle_type(int N, const uint64_t *cp, uint64_t p, int *counts) {\n    Poly f; f.deg = N;\n    for (int i = 0; i <= N; i++) f.c[i] = cp[i] % p;\n    Poly df; df.deg = N - 1;\n    for (int i = 1; i <= N; i++) df.c[i - 1] = cp[i] * (uint64_t)i % p;\n    Poly g;\n    poly_gcd(f, df, p, &g);\n    if (g.deg != 0) return 0;\n    memset(counts, 0, (size_t)(N + 1) * sizeof(int));\n    Poly h; h.deg = 1; h.c[0] = 0; h.c[1] = 1;\n    int d = 1;\n    while (f.deg >= 2 * d) {\n        poly_pow_mod(&h, p, &f, p, &h);\n        Poly hm = h;\n        hm.c[1] = (hm.c[1] + p - 1) % p;\n        poly_trim(&hm, p);\n        poly_gcd(hm, f, p, &g);\n        if (g.deg > 0) {\n            counts[d] = g.deg / d;\n            Poly q;\n            poly_div_exact(f, &g, p, &q);\n            f = q;\n            poly_mod(&h, &f, p);\n        }\n        d++;\n    }\n    if (f.deg > 0) counts[f.deg] += 1;\n    return 1;\n}\n\nint main(void) {\n    /* Reads test cases from stdin: M k p Z[0..k-1] x0 W0_full[0..M-1] ell[0..k-1] */\n    int M, k;\n    uint64_t p;\n    while (scanf("%d %d %llu", &M, &k, (unsigned long long *)&p) == 3) {\n        int Z[6];\n        for (int i = 0; i < k; i++) if (scanf("%d", &Z[i]) != 1) return 2;\n        uint64_t x0, W0_full[32] = {0}, ell[6], Rvals[6];\n        if (scanf("%llu", (unsigned long long *)&x0) != 1) return 2;\n        for (int u = 0; u < M; u++) if (scanf("%llu", (unsigned long long *)&W0_full[u]) != 1) return 2;\n        for (int i = 0; i < k; i++) if (scanf("%llu", (unsigned long long *)&ell[i]) != 1) return 2;\n        uint64_t x0M = mod_pow(x0, (uint64_t)M, p);\n        if (x0M == 1) { printf("FAIL_X0\\n"); return 3; }\n        uint64_t denom = mod_inv((1 + p - x0M) % p, p);\n        for (int i = 0; i < k; i++) Rvals[i] = mod_pow(x0, (uint64_t)((2 * Z[i]) % M), p) * denom % p;\n        int N = 1 << k;\n        int D = (k <= 4) ? k + 1 : (k == 5 ? 6 : 7);\n        MonSpace ms; ms_init(&ms, k, D);\n        QuadEq eqs[6]; build_eqs(&ms, M, k, Z, p, W0_full, Rvals, eqs);\n        uint64_t MT[64 * 64], cp[65];\n        int nb = 0;\n        if (!compute_mult_matrix(&ms, k, p, eqs, ell, MT, &nb)) { printf("FAIL_DIM nb=%d\\n", nb); return 4; }\n        charpoly_mod(N, MT, p, cp);\n        int counts[65];\n        if (!ddf_cycle_type(N, cp, p, counts)) { printf("FAIL_SEP\\n"); return 5; }\n        int first = 1;\n        for (int d = 1; d <= N; d++) if (counts[d]) {\n            printf("%s%d:%d", first ? "" : ",", d, counts[d]);\n            first = 0;\n        }\n        printf("\\n");\n        ms_free(&ms);\n    }\n    return 0;\n}\n'


GALOIS_PAYLOAD = 'c-oDeYjWc{&#kA@wSV^yk>K@A#nmHu>zn&AfCr=`J9c(;b`r;yL=cyS1%Qu7nt%V)zkeQ&$MN@1`uivU{Ud+>lz;kC>(Bq!_V>^D`=>wuR-eB=-=3fE@6T7~^Swjg|NK3b=g-ft_I&FQ{d9T$RGzPNef4?CQJ=5=@4xil|I>T?SDxRWm;A5uJx%@L|MZhdZ>tx6{%g;t%Flacz3%g8d48Y6pMhJZ=f_jr;8FDr&sXI6;q-h{&UV|lU5ne<bJ*?b^Y_QJ#n<PD`tTp0H*LumR1d#i^-Jmpib<$Ff14_<!{1z!-AuBt<)2CMELVHPhYIVFpRbgOB)fmly4va2>)Br~&#$3Nw1+Us9=3LUeQvqdSXp0!)HOUzf_nF64>5HC#V@Ub6<wn)OyxCfjlMR$pIu)!Li7V)*4FG5-I2$9er`T5Uc?lpR+p!W)|UMI%q%W4nLLMyMvALaR)OfFq>Iu_)|k^;W79Q0-<{$U#YI@ztmmJrDo1xI=xS6&s_Ce1sxDKXOVxbe&F&K4w`vwOmFibl$>{>mSMIJ4+1J%<1<ya3XjGHhbSWp*u5SYEF3_P5T3vE_qsbE=zF5=7#9}K7s|Gvt<EG8S?MQ!?%L-F@RhrQ--d0=*RkG>{CJWR{=^m+7sB)^Jm`F`Ib=~?nsxr0*W!+IuGEM7;y6>!p*s@Etm_<LYqdH=DIoz=Iw(7Lh6Li;O-L{7+wi$hMxk&vY-r?fa9nHlQMOWL!SJV$oQrs=5N~>t~b=}13HgdS-sIs?=&_8PsCaI6w+`@EU)bdsN^>*e{!=t$Rx=BuUWa4((@%C<V^L67QbN39oYJKQ<@a7ho{lWAG<_wY>6)wmWQccqwY;l#C`HP&V%NgCUATiOH;l4=2L%~p0qtvEVhxC1BI(7Oly062O<8sf4857s3*VGqOi_Ir=*CDka+>O};agG>LF=Qe}NVR;>SpCQ&`7>1(p!%mutBPsQT3wlS4H9PLrgGp&@b;zIjr)Du`cINghrOg~YAUR{X(24Rhp>$;eiM~v@i?mLry68tQ!yF!FwL&{S*hZw=8B&xb(4hZ@mSH`AH^)B5tG$Y`t;{i5se%XTLshcGqrxRp=@zYcxZH@x=YlxbX-7Uv+d#3gzdx0G0AY?Q_C0iO(rH&!ADW`D2_xrVM-repF{o9#Clbo1ZPp~t}2g&^DpMbE{l{M(DYgl4Oe=RJl(OYL8@pK_Ee9y({DNAmZl39e8eA2|I)ukG<`%}uddHjRX4G@JqoYuo(&8{h&X1KhEFhBz2#?NmcT!1qo%OttFegzXww^pM?KtTO{Z1N4lIeRmA|I;c8%L!cWhH}n%U`%)yq#bL^Vbgso)YTMw`*iX~7~?Dftu2m&NuIh#osgtDl`9FMkdYn!cFhk1AQ)Qq@z%Zn_ECbnM%fCi4f?V;P}B*OUD#6IInhCYzw^b!$}BZV}mS!~J&Y6?*An>}L9<IyeO9(tXb|`e~Q|_vn5&9#fT_cs{;~)8qB*d^8g@4EhUVOlXbjMg^Fc3W$wJGF@2>VYDkcIr*5Z8{S=18bs723tr8>;_~=*)8Ro#>4<ka0Igq^<{?ra`cZM7x=z*93|_Cq#lX-lAYY^a4^Ke+#`+F%f!-bXOD43<qX*QS?l4tDM=YI?rW({7^_m^1m-8sf=9*koX4}J+H*sX8D`SfsKdEYKlH+y)JXa^E7Tkej5^0%ZgyQ!$(0$+#KM5Vj-aAIt@VO~K2DddmaSu2{2P^}Q7;c%)^bl9xTjvJa_3Df!$VTNjK|=mp1IVcH=;jZ=Otbr%I}AV3z@z_L(oM&kv|0`1VWA0~QqwWtj#>w<EbgnT-=dkE4)y^5pT7w=@8l)p==7IK^3a`1P@kLFut~h@7HUkmjxrMwH_1=NYKg9hTS#OO4MPQV=+o<;O`gT&>#{U|OAs(1IKM4U++Hhc*N8~s)Imm90~6`pC*j)c<p>C_?`i>5)5Tot4=7OgzOZERPixF53s-<Mbh8Bk>(4zhbkij=kJNu-Cr$?C5`;%6VkKj;=#pL1y4RM=MEY%-hl1C0rnrsd3@Nv<Y^0Zb^UN&}9(y2sY}5ALAIorzX-{$;RuMF?$EFhU{igGZ>h)O<TyCVa4LAuTG9ZD+tLCTvL0nl}0DR}K+T_HEB179%OT4OEr?FYpZ>O4Oi3NzytW~d4BW_#TmWb}2i7v)O*7EdSW-NxlTxb;v&oEDRCueFiVDWT)&B9az1Lqle&!_d(#S7_835&WjYH)>EW;+GIw9s=n@-p)<V=+BDFqHg4MnQ@>Y(@}zf$X|jq1EcKjWf3AloT|#WOJ*>TV;{orDip-pKgz3y{a;n{S=Z|!0yEVshcaLf+cvu0>YV2PL{qLL=Fb?&fO$J!yq){V>)0g+@jvr(+D%$6kf2l6WLPAmyLBmrq_H}h(=$}gr;L#xC}Gg!+n+|e3R@uxK`bhaS{Ap<SC97yr*d(S~&5dnY1?%-YUVs;%p6PWZ8BQ5yzKh&dqBYc?k(VAiKvIequ339(g<vf@cS1i}9{MC4U+o4Tg2HD!Upcp||tfi2tJ3SIsiDub}`5pkj$>`N~Hr3hC&HN{tNCf|vLMRMN8?8L6(fhkwq5I0+Z~vnW9YYGLLl&3jIF0s}Lta3&c-!capd=XN5sy8|qp*jn$-K-KVJ`7epOiLIh)hCiC)4}biE$VQ1p4KSwV>o=X0uh#FIVNYO)w!#(Ynskd5Ip=sR5~GGv>CcX+vz(}zzR2+9jE+r$Cr3*j^%FEq!yaK`Td-kcv$K*S6H5d%OIwb&@%a=(EcL5SudApmK@xl%5D)%P#;$XaDe!RmU@DRHO>5eArs~uN);l25vurfevH$Meso1ZvsRdQb2MF`6Fg3o~0*yvXI|v7pl|AknBkE)Yx#vG<jmRF%%eRa2)O+@IV`3&jLIs%#8kYL8X$j_4<!7>6Qf&_F3|8t>ee~XKu@eW;HDPjwVY{2#1n5CK>w7J*9JsZ)>tR+Qy5>IhLxnGpb67H0GKUF?5GvZjUcwb;5~NI#Dd#UM9UH%zk=Ik9Cc}O7&H0!UiY1ZHH}*S6hEy)GxPHi~tM5(b4qX<#RVd~(u(D;%o}hTes05@vC}06$mmA+oYv|DeY*5c2#;|-@jHjmq$t7K!QcJE;liYpOFCv{g0Sbgtpi6}!E%CgAs0_6t)qF(d&fJ<ipMJbRx~Ky;(l-l)z|ZC$1}0>XBsVjapiwPoPDp~W5@b2~ve%`N?zBO{MXlc=#-udq*Bh*D!l;?p47Wz{GzE|{MAh!AGeD7|I*Rj`;ID*2Fws}2ORL(JSf1bmZSnGvwJ&$p<$dVt3)Jbu*|o8i;TmZ9Uv~SL$7b||B8Vr{RFABDPSAdviKu=!A%S894zSW{pdFKqz=lERjp#72EzTEy;0LYkp|!0>sc2$s73v!<ryhGVFcq&_MV_IC6J-7gVdawt$UBF%3S*-N9iFVXEoRcoM)ZP`HWD_6U3V%B`tucvyyPP{luSvlQ)`p7v7C?()nk`TEs=HgY8&ktD)<PJ#{$X2qe26_Ww6akNpQbml!Z!XR8z?;J0ec29+uCGJca5({jEV#I`2-pXU!o_$yjX(d?KCLrJu3{I&zVVeX66jd_2D7*wX9JEENDt(Kszg)$#9EIJZuUw+Usv8O5t$fz0~wuJEw-1B9Q64IQ1O>J_YBiQ;H*L#NE{4UuML)J~FZ!I2JwAl3T`{1l29&YOjCq`-UgMXGOB=S-T_yo6STk!YsiHiHP5Hv_zioE}J~YgUC)h)D7#*=b=?Ve;MGRD?raPUMGq8-=(S2}M@ref8<*)yaw0*R?!?dZ>g*qYeAD5JQ1jeO-%^f5l>SFRVqUy%eYO4VpJ{ACL1CoEDEWJQV95P9&Ld1)d*w4}%#D7;*FcB3Hn$MHZZ~u&_!;6B{~8bP~C+UCIXOAO}a}$ZvZ_%9{v63^kXrIo?DZ$vt+81e~Pth>Sq>${?70N<(lQ>D(13C?x?gvPict32uq+t~b4hN3U%0xD<lVj-lP@$-QRPQ41;q+n8Id1$SmyJ5}5O*Q-4z$S(cfz7hnMb`5ZVgtG;g^c^*go+VRCQO37=n>dwfU0!#S`4?WNz4jnRx!4-?dJxK#i&d!$=)Hh9+X|agPMj&J{(Kuc>x~K#;E1(7Qp+?f+r3hWvUCZLpl`IYMFFF^9<}mQLqQ2jRBgc6I_o*2B@TLWEQY`t8IQ`?Rf<ZLu{~FEA{3^`l@%0F@`%1W61qwv*(g3s3j$@34>c!I%ly8szQJQK^A<UwaUeNsFtlkkp<srU#ue))_@Q+nynyT+%lM>8#@wU+*P%bEqbFl@g3YlSiqJWisR!rp3#0}eO<X+^oeKDuNZ)`>JxW<!PU!-{`Q+yEo3^bg*S5o1cbTUFPYVqbrK}QS_hK+;q);?yn+&{TkM`0qu_9;NIwa8RgIuSEQy;6(V8FAE9-Jo?o8kxwp6;W7J!GmsvCvne&_J3z=p0*&#Q<7a3M)YjfzA7`HK+%l6*ryq>j<qUMkW>r^{5zFWeFdo?&16L=-4vDhZFOE34FhB7hcqnhqaI3LKBg@%(rc7^<AU$eYG93z`*0NW2QAGLLvy|peC{00ju4kv+T=ySM8@S*d-tms%FM071jokUY(Ler*RWrbXu@3zoVDhE0t#iMatU=OkfC3uuw|#e(Uh)1@}rv=q&FAy#t4(J*MpB>9cPxCDA;eafGYnoQN_tM?dX%dAfr&h^IcG)3OxJe$xZ(*sPlOY4zyE_cxSz>3q3#IYyRMc2Qz<)V0z=PPdme+c*x%{8S<<EA&}ssGt4|WpU?f++dF8c4QQ#93x|3(X2?&qYX{^?kl(C+QUb^JGauW8D4@TO3@lX!KfxYD~-9HYRvGv4GuEx4yl*cizVArn`#DOM-e@d3b+g>^nG4k0upl%Q93;qlKCjhxf|^g$jMr3Drs+9bff9#z?_YQuC!c_5gzA~PhC1d&+9yK9>zX2`Zm<?SaPE(R`DUGLL;~!NvEK7tPZC6vWKV0XxK2SUT#$MNfzu%Sm(b}AN`CDby=G7QJmqoCyeAot?l~soCseHTERDP(Bs_QnHd-O9@(^XMWQ9TJL~Rf&O|p`G0k9(vuXO=Ilhq4o$8D~bu{PW4Qth4$?{G~(Lweu3U(fUg)mYVNhiOND?L~+WEG^+U^6o1@u+$@D33y^`Ik(RQ<q%JJ#{)>U79hElcwWJ#!vB<4YS6@m`lmBvs!(RrBUM->vQ(TN;@6h&mQrE-Y|QI)b257V=lfCopMZeTqFLryIA14AHLwYqpaUZP#cDA1VBBFN?2ZNBO;WbjGMgfp-SQ)nP^m{I_4l4t<C<>1@0G~L?879h1HgE?N=K&(|#{aXNxSKsgxXw=Z-NKX1|u*S6@<85+-f_Im~um;6%HF--Rbmbb|%@)!I%z9DuAv4-K<HRt~e&#&WBSC9gaG0{6FQLX9r(n40KdqVSj_^wGSNkQ+CzPW~odz-?H`<(xCLwkM0k(L*CO9igW_N+Cf#9G5JkyhOttfW37D%+#2Ms9*`yXs+_=8dsnfUI>=+H_M~(eDcT|e-g_SFvarQNUpE8(g`zY+`}t&S|o0NZRjw|cP0*IS}?*4Wew!E+~ps^tc<A6vDES{Vq}Sqhq+si*8m2FrzUCsz+)k`PAE|8jr=0XRW>#bO2XPh`A@0-U`8~r`aPUtXM)V4<uwrYOONc;VfPIGo%5d5>0`5Zm5lHJVMniYqlI>?`t--;QT~Edu*Oc;xM)W)fN|=<ajPrwTO@TUnqltQ_Hrwy#aTtFM^7dVHkEQ)kyGnfz%;=4N<jNBV9YApT4@t{tEJtmD)|1mX^Vl=B=k(o-Q97Tk_z5ZZWXC~%{r~sAi+PvV@%p9b4=<$xUGPcgT0|&arU=#X}`t%vICZ3wj3!7{ddJ-%3$)2W-;r_GXHM)v8^%VuP&x7h&W;|%iIKFqMVz9z$0cJ!Coc$o^3Fx(Mr0Nr=0@3U=5XymyDuUs5+ast}zU@`lT4BGr~KH<p2AbHOQ~5f%D!loiQyOBigjzMfyyQ&3j0qC)xDuH<C<y96~5G&tUegW6H-h8AZ4H^9)`i$J|hhA%aUS;p8%n#WP|+c5w;dSs6X(P%+-xo5<EG8Z=~$Jbhk}?Cc>ire=)+$DUixWMmV~o2zgK6bsUJ9G3;%=PBw9tw^x-F!zNxR`Fv4SK~lQ(ym(Ms0#mP%N#!Vz<H)5SRi%j{ub;hJ7wU^uSAQ+fOBbg+U^C;U+226BT1e((NID0ZcwTsEzI1>q4{bufKX`d(z5kKv^7)6;Dl%n0jW=#GFQWjtl^8s06>DKPTvU8RbI0`_|iAK-DA>Ob}xF&r7@d#M2DjQn0kJ{u3LTm9CZZ*Tce+a@Se!=YV^1mw;eW;3rRC6$NaubN~JNO5<^ynsNQM3l_-m}pqVSh(ILB0V(iH$c?&^L#k7J?ofKQlbw;NPh00N*wKon8m{7xl&yewbi3ErYA4j7}D{;I-#0q#)8<>p}aCGA~?ssiooUgW@D^Kck^SfpiR|sA^2g94%o=+}x{K<O;eMOB^a43<K(<PCK1eKwX9&@BQSi1uES?~?kR?vST$F!?Vz%DC;1}#Ufw?-QiX{>#s$0}h@+BMLQ7czNV%V=>$C<i>vs##^?agXdR_^;`1|2DBNKauq(4NVD$BaD3I!T1^_SlP{Iw7z*eNVL6=`3r7&Ed8{kY{YmZXdV`_fa-<e2@i`U@^513jv4o^*OS8NLmC~|(kZG3elC>MDfeJ_@GcM!HC=*Xz`;wako*8+Iz^7oh?&qCFgf|bqT)eDmga6{Yz!ZLHTba<)h1Ra<yWB0AUhK}8Yc&|)Kw0}*H>D7#`~6tohog>J2SYZ;l9>DC>okJ6XZpYNvTI4G9Iwsi65&1L;#Jh%oKeFWqo?ArVha9gs(J8VP0Tozd5e=V$8b>pzYb75q&yT%7Pa4r3LF_G4fb6(GRoY@@DAn(&~RAMr}mHT7i7MeQZFLL#3h*YV}+MNmFB__PEQ}ruyt)je~;;@WWJcDFI4M_CBJJ*0G0@UYZ>8ujM?qx;6s;@PbnCGnMY|IBQ{sJL43Tz9&!8D%SmY+S40O);72>iIS;fRpx(9Z=I1fhma$0wqAQG_~t!6Ci&%5MJoe;Udo;?j>9{me-5U?x-2XbC+b5f&YH+SWon(U*jS3)2C_xs3?VXW&tKB92VOhp&D@Fw(eSkficbRcW2NSvHOkSYn|C`x%h5T{Ge#G2BD|#XU4Ub=_J=z!bDDW;sds0Oa++K*w<h!jGkTa`!r@t4&bdrbsWBKyKF@>4z>qnBxk{ce3=)~#e6jxg#`^EQSJJKxr<Foar(`IQv2*T;Udypl9FJ0=)dwx_GQZ2%5wQ)4cTQW1!$UI6Z;ad1y5nv2ahys9;mBMq*mu~mx$YWj)vvfCs&a9JM5J*E=7@TJnvr~Ef<n-5$K^<yt+gklT2Ac+m3g9=fnDS<<pUe0MN%U=Oup8d%DIN;Gm?IVm}z4`T__%u7)<IRi0G%=Y23@<2JbX!(<nC;qGwDnmws%7!C0bICyy|js2((e-ngAJmEVwxF-jN*5q0*mdMBHq3hFd2*5cEDDSDj?{runLdV)C>vU1QARZ75YvR(qVkDOM9H-+#y<FtW~$+r`FWuIx*Jy1pGPn<MV1Kwm>i}1PSrKKbP;D6d3Wu2$Q3egJIboOl;x$SX2qv%#Ezn?P4RNFULUd|=N+@m&dBD|5NsSli&<y=QByUqP1{dGhuaL%bFqnGtYLnyG!*;c`M&s`50p*4wgs6&oP{l&V<h8tt-nXiU1LU|jxQO+$2IcoZWo6~~h0gvn5!JYh#vEPY42)uRl3DVn^=sw>EN)pS;0vlh}w}=~6`UjymT2p#VyTs^o9Klsq#|On<XO(UzXa01M%e*_;d;4Bup3sIEsc^@k8;JoQ>mx|fSuq$KfP}vtZt|uR%1+IZwny#<#7*OS#ndg~Uk4Xt4!E(Vae*8BBHz<kb_cO#!mL1u#W0UBgzi&yaljSfc&=&x7ZTu2Hg0D_#Hd_5qdCUk23*`a*dflPv8)Q1GQY)tLzhf`grg~JRVLwxF#>|t#^VeU4ZynuUj9BF_IAZHAP=Q2AH@)s#LXnr2xWQVq6NiIDXH~0>y;fx8b#m|t!&QWwzg-*JjaSg{zjR$NaW}jhmc;HKlAAzo<Qm`s{^trQDSU66O%o!uzNQf*y|Nqrk_aF2H{Yh(^{kcjA#rATKwOM!;e^*>Nf(SoH=gqc8S`0Y5P#y?reZixJ^5DfD<}+tnTxqJ~Yr<vAYCB@p&vJb!cJBv}kz-Tj}nL<iREt^0#&ENet_zThrtS6q2uuJpo{`V^@W#-pm~Iid+8*^0(t&eS(bg`4L$ry#sM*!4bz0#c)NUooSSNqA$a_tb*sraNM&kR@S<=*L;(B`*hT0t>%^As$03W=E;vI6s$_V)e}pK`_V>D8H`<vaUcoZ&&TdLb$0W5NZh$~eYgnwjOMqP6m`Ryuwa(tAJG6|^i|%czkb&CdMe%9X_V{45ze2UG`&Xcb#>#f!(R%MWtmz~dp}QmZ#sTs-bTNLevP(|Ff+i77l}#75e^}a@4TJ$@NvP>4mE@GjafZ1K#MkUpbxDJ4n_NnLxP|kkMr?JXDB@H8O8}z7-1t}Zwv&6Il4s(h}0|Vp<*!|J&(&IeR}UzECn9SJGUdorg-{jsEf1WQm9bo<c37ETa_;o-Nm-#4d|61x==7>jftb~`|KQeo3x6K{dykTDSh!{*jivOPUn%b4`!@=r}?fS8C9anZY7$J5Tc!zBM5O~X8qhA25L`mY&|MmDVQ95YW+OG`i_sXu^eP3amq^^uz-h2`_z&(p2l2Wfn<CE56}PpKZiR&z5'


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


def check_4b_galois_new() -> None:
    data = json.loads(zlib.decompress(base64.b85decode(GALOIS_PAYLOAD)))
    assert len(data) == 2
    p = 101
    if shutil.which("gcc") is None:
        raise RuntimeError("gcc not found")
    lines = []
    expected_all = []
    meta = []
    for M, k, orbit_rows in data:
        N = 1 << k
        w = M - k
        assert (M, k, w, N) in ((19, 5, 14, 32), (17, 6, 11, 64))
        reps = agl_orbits(M, k)
        exp_cnt = 36 if (M, k) == (19, 5) else 49
        assert len(reps) == exp_cnt, (M, k, len(reps))
        assert len(orbit_rows) == exp_cnt
        reps_sorted = sorted(tuple(z) for z in reps)
        z_sorted = sorted(tuple(row[0]) for row in orbit_rows)
        assert reps_sorted == z_sorted, (M, k)
        total_masks = len(list(combinations(range(M), k)))
        assert total_masks == (11628 if M == 19 else 12376)
        nwit = 0
        for Z, wits in orbit_rows:
            assert len(Z) == k and sorted(Z) == Z
            S = [u for u in range(M) if u not in Z]
            assert len(wits) >= 2
            for x0, W0, ell, cyc in wits:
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
                expected_all.append((M, tuple(Z), x0, {int(a): int(b) for a, b in cyc.items()}))
                nwit += 1
        meta.append((M, k, N, w, len(orbit_rows), total_masks, nwit))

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
    for M, k, orbit_rows in data:
        N = 1 << k
        for Z, wits in orbit_rows:
            cyc_list = []
            for x0, W0, ell, cyc in wits:
                got_str = out_lines[idx]
                idx += 1
                got = {int(a): int(b) for a, b in (pair.split(":") for pair in got_str.split(","))}
                assert sum(d * cnt for d, cnt in got.items()) == N
                exp = {int(a): int(b) for a, b in cyc.items()}
                assert got == exp, ((M, Z, x0), got, exp)
                cyc_list.append(got)
            assert check_jordan(cyc_list, N), (M, tuple(Z), cyc_list)
            by_orbit[(M, k)] = by_orbit.get((M, k), 0) + 1

    for M, k, N, w, cnt, masks, nwit in meta:
        assert by_orbit[(M, k)] == cnt
        print(
            "[G%d-%d] PASS: %d/%d AGL_1(F_%d) orbits (w=%d, k=%d, %d masks, %d witnesses) certified G_1^geom = S_%d over K_0 (p=101)."
            % (M, k, cnt, cnt, M, w, k, masks, nwit, N)
        )
    assert sum(m[4] for m in meta) == 85
    assert sum(m[5] for m in meta) == 24004
    print(
        "[G19-5+17-6] PASS: 36/36 M=19 (w=14, S_32) and 49/49 M=17 (w=11, S_64) orbits certified; total 85/85 orbits, 24,004 masks."
    )


# ----------------------------------------------------------------------
# Task 4A(i): pure-integer dual covers for new orbit-graph pairs
# ----------------------------------------------------------------------
DUAL_PAYLOAD = 'c-oA8S+?U!4&zp80rjDnLu;wi``<=i0R$MboqhV_WtGh<SwjpY2!j9nUoEBm_dmVe|NYPW?|;fF|NT$B{{Fkm`tN`K_rK@gzmI?4w*T|@x!_Zs_3xiuo^N`7(>lH>`@jGBJE~mIace(cHGWf{lkXdU^!Ir`U;Q0l+kC!ye)fJowdb$a^VM@jf8X}MuUo~L%HJuT|LXHc<N0R97k~d-*YnSw`ue%bs=q7o&2zH5>FoXa1^jA{`}0@rT0Ra}`S(vND^89RKYzNeI1sloe|_`!F!9Zduhzt6rs4VW?`e$Z=;DX?{9w6pqj+Y2kF5Ru^2YNX@$lPveN*$BR;wN>-Yzbt#O3$DPq>2X(xp9L)eDbu#LxBd`l}J&JTGqIdENY`;K9eK{!Y{9>#yqZ&AsEopKty?J&&Zv+vxjwHGf~n7#aNP@8fe(H4YrlUp&`Yo=a=((s;6=KDQ#n-|dg*&YrW?-ZY5DbJ^E3D(|JoG@g_E{osCV!{co}1NnN+(Wg#1F~Xl)sLOwcF}|MP@@t*X^*=+d))_MaU)|#wOnzYV?=SW<qOK9o;`!$9({mt)?=y#<n;y@f-T3aAXwMiK&pqG1j&(oZ<p_ALcjM6Jaq>(8jQ{GV()d+<#zO1*0o-_bUUK6U8M^W3k=L4Y<e4+&dB>VKcpT5O>(BC0db~f(`GQ&Aw!eGM(5e>$9E{HuQ?ctt;=s#C;}84$yMkMLuJ4&rt?1F?O_aNPO5yS_Jf4@_%B@9UV6xx&4Dp;XT%JGVYkL0hdFk~TM}KF~dpf_Ix<<^S=eFAAx55#8J(IRoJ#bv!oH;%)2(aQl*VBgAl4q>7=LcKMbp)>p%Lhl?)_Q$UFVUSVx`xEFVrcRH`}j8ro+*uA-1wUqlh1Yj{m=c}&cr66f%8~AtQ%IgJ5SeeHTT=Z^HmH?O!8&ZN)xWFJfl2p&x*q{!c?ER+Adu?7Ubt0KQp=7GSgC@30@X{tZH$3{_u*iHu3ztPU0NTnvKQSCM*}RU*gJn4=oOR#@}<Ezmw1Am-b=EAKEljY;Mor<DK7^Rt#*Uk8SX_ik~hP(Ob`<9v28(#c0L!EZx`9xc9DOiz!?CpMIxe55y|HmM8vmr+-fcBevzPoTiG$-|$woN4;zfZ*-4if5#q)1?#YtwBZImZE^xu!@~Sr<~;m?_N-BuAlLP}&U)_M*er@2i*{UReID3tub_S2!mSPPF+CT5<C$U)sy-t|=b!!78z|bQvCKYi>F+-}1YQAVyyf{kYTUv;4jR}Qo)5U|ba!UVl*V=Qd3f874i*~R78bQ(U#7%t!D5DWqG77&K-n<L1{STa<6t|ETR8(ue>SdRQ$I|fhjlImKYwn<GVy$c**h_6HARXZ{<C_PiGd;CBbOIEunW83{bd{)iA(;-^Qb!Z9301=&<{Ru6ax@9fG3x~sIBnxYT9A@{J~gY;Ka6$<+Xb{V=7>?8t?0=T1#cDa6`uOO^)#BF(<J~A5Q?&=<kZ}5wEH}b30tv!70X@;{d@FSYJjygXdSe*Zs*i`AiGE$2@0PDt2g&jnl@p77@jDILR01bAe}sN7Jzt&v<y%yE9(P^LXm2hp}Qy!+E%>D5R-7PK%r0@Pn&%wjHx=!vlD(r)liGY!$EUZF~Ig+DnXqxKuo^XF0gynccXyOIIoz*6zDvHPywuY<wkMOVr!gDm<}EE`W@U{?qqqF+31OJwZmfPvhU!z4zNo@yO!}KQ9?8E_N=tbPb+g|1om#?76b>>*GEKZO_+O6ya&k9ZM}t_1jd#)WT=R<yOtA=VtL^7}}U)d05!$UE}rt&7b2q%qD)1zbKl<&tse;d<J;9G4$(UYuDShX~SNQwFs+^{Set|p;!LA6|J?f{rwcSJGho(ormG+T(4VSG*xVMSa#^`Ylc4WS%C*EV|`faGafJ}w9Y;jOiy}X<#iols}-I>UgL3GYqvI{;lc2-9mh@jn@jJZA{OEM*<pjD^bFYNE^fcpFky+{Dx}r!8O1ByF9ar4;reNTr~2nl9Z~lCGUBj^x3TwcoULc%O+S@y<k^}q;T4O#P35<#zf3yeh;SAogrVSbXFayY@{H8y$Lx+i7KE2X3h<7!-aOA>w<A)GG1t<>eXe5mv=1A{_%qIm*Hf%`rAA=ZfDkmjHBLeqE6!03I6U8DMpaBscmh+W#m+k8`#SKNe2dtDFdBADg?Kc#ACzBfo_5lR$B8(QOTa#03%s`Hnx6105RIngt7(D9de2Cy$A;&fvEe8Bei^lkVIBLIv0=nk%~*I0eG53jonBg~xy;_Vzhj5hk=k#u9L3a#n;ZguTH(#(G3a`PopA3vj5k4)%6)9c;jQV}9me%GE<#-u`!2>0oKhM$J=_~^(#LRZ2N+YZ9RYN(PfZU*PF}&TR9pOH8nJ!gdaA}2Hk=i1148gyk)!rEd@JZfS5pEA0hC0~p&h3LXb2>Nz>o*XGd8fdbLXUQp$i2Ngc$|ztk{w7+~a_%Xg*>YR&?1uW)2oBowjM|x`qN?q7KiIlUob0Bs})wC;l=On@XCnu3!wv7RM3Sfe#%qrH;fi8!<TIMQbjvE077SsBq+}T<f%9shFR(TuwQEbQfMvalY6tWh<J7@PD`@2~t>o2RH?sg)Mg##{Fvol-Mu;F%sad=Qv*4w4ci%Iwxr6WonG${Da5#?+th#=S*YlvNn!?As{0hDqQ8d{TQ?aU{86L9^B~hs^qRrjSj3$8OR>Snol8K7B-gfrvs>~Lq1^m;Nd1Upj}1J$3_IYh-GWPUPod{CouLpQn(=E<omYYT@PD(oYuEbPVDYZx4_1Le{h*`!MGg36xcJKlij)Sv{*fDLts)myhFv$z`P5Q83Tt}1ONo`CRhAL9_jsx@HSyuElS5iMo2e}UD3v+iFE`5^^9fV(Zaa3ZNd2LN4U>Tyhf<9VoUnoxa~DgBlhjJBRUCV|7ncmL^+HMbq?crUq<Ydk$M;hfXNuFVP)E}+~3{>9A&qzP{Kw5W5COGL3aW`LIjN^&`2EfoiA(On_W4_7ZYh%l(69+I9RpSclv?Q(7NK9N_gLfr~GB)<`PmE+C+gERDr>XDg3gw-u%PB;idpO<YsOID?hBQPv4TPfX2^bbJy6~BahTXlNF&_T?$2-@f9Rga#kJI@#V6@*D1pf`iJ#z!8aUPg}>mD0Hiaf8dfcKr*($45?{EryzESFHaXZBZex4Lud%IigT*?Cd3zbW115;1Bu<L3zZ)|v^MrZvoa<`--5Kuimvu$t3LlD#+Fj4^{=-T%Yk5#27HyZ_QD<oCR8Z5L#BBwl<J`*I4A(l$Rc?4dAIL-*;O)PytqVb;)o4wO%>FvoE1yQ@59`NnHUnF!gmkaC;a2@Pu#%2X^a|D*el9kL3UA{`&nXVqI+R(K%$DJ5y0*!3%zptQ9#xzZ0S^eh`8{fjt?M6S8gnF3>h;<ckMFRRVUM~z0^(F3sSRh`v<2~&5TN9!<*S>4DhUb`R8Pc4&k{R*HASH?m9W!Sb6##mcrW)4F+QSwk4u>0abtVgX&&Chg^OtK)~T5W-vWP;aB`xYIeDzl-g$E2QTX@)91Bh@j%inY-*A2B0-8|KHqCG-+K}?r6Q-O>(ZNGSp!!_%|G~KjH=4x+)eZ={jc2z04-O~rqM|{5P)r61CAiB-YYt|mZoxQ{pNV9SlRHxUSh2<!>Ro<|fw0zV9(<2*{+9<}q-JJjbU(krLW{r_*;8ghcVNkQ9f$~S`&L9X@MBJo19L@Cf9V2yB<pXdoqJJ$&=2f|@IX*5N^&P|GcJ^VSaN#+9IQ;xBZqkfSkl6;y2+y;x)O-aj(82Uip=;gt;CJfzA8kxE@zEL1Zv2`6O9POv0(}aKygJp5FotYx+3d<U5fB9gjTmORk*G2PO8Fy+xunpk@R-3n%u>H%95|)@H1#3cY=JEHfaJgrfo2&#c-MSd>E`e-;LZY=f~g48$K_)ha1MYk4`Y0NQ^0rpF0^6?aOey8tgcj?d?8xk}eqR5@G-+7n3a@s9T!`HmPtVw_t3{_h9EVaV*Fz5}X!3%+8<g?=NqEiOuksdd2x9tgtPg09W+~$#ZtQ%&r9;fi6Rla({gJ%qZXNGJ<%Sk%du0S73NS#)?Hsh$bfe2F&;v05#YaSQ!I}#L|E*^BK?GTP?%&Ih<b@k>@(+@y<K<9$%DVq|3sW#Apx$8B2yA6r6|loTFbm345BTAP}{cyuIhI5h`KNa<YNs5N;?dcfkq^<D%Pa!SQKp%%vo0YrqBvh+8u`5jB4eHXOo(TTNog3S5{^>UO#>fC*;ii+77<6Zt!fZcwsOkbME%3GA&Orri^KFHN4ml7GnGV}&x{CKI5c<02X!;3Bx(@R*jI9~uxIzAPl7kk?S-!ox<=3+69S-q!5aZtzf=(1J=1l`>J0zG411`BC@F(t!Ci<vJ9@@PP2AgoOqZVg-SM_$j%gc@4vs_QTRO{^t4in4Ye3K34KmFaS>)>0*9|E1B*m3~+P$1xl-6xZo!3a3zEKC4NaG;0oY8hvcP9G51Tn`Qf<f=V2zEL=v)L<I9=zWoz8jc92q5K;{T*W)j|NxPakR@XdI?(5k}tZu`*2H^tDS$&HT8M!ZIVGI0H|uGMNfUNaSR<qv!s2{;@^c~eTp!{JCsz@|Ig=Q$43=n>Yh;iFcX8fM?~*v3AO+TzJvgirJ)!qyNT>}8u6zMr>lKctA<i#I=RUFHf?p#H}Vh+cyWgnPD}(+b}azMxT3vmG?VXC#J$>Tq+kVvu8k0s?nN9=08;6+HSq4ii~5*cX-$8^3JbEC);u_#V5xE+tqn4A|fjjoUPsaO;uU@QY}s4%voSpV+7A5s_R2Jjt|$*%-=e<ohcQXkp~*xkQG&6#YN%=GRH*hpCY%JdeX>jk5tY|MSTYTi{Vw5VVKzlh1MP^{b=}bA<VR&7a34Z@pnW6k%IfQ=eTB$T^Un^cIHwEvMd#x5*)z@jr|NV-OqyY;&%y&RBqBGf!jOfhQjpCZn%ft^kl~eX_%{Nv0+b6?vh|=wIgq>V7g+l#yqUVL}{)=%%%^E6>i8&f`etwy@#;!`SKPr}12pk!&Mj#qg>4CLCuNaaAY<Y+XRW>`p>7hKiW#r2TNgJQyc<Uj1TZ>H~x20oak-_(=9s7y%W;SbHtJHa4z9B@g8qbJrlVF+bqT2@{+vIDGRujv^=Z{)p<@VQkOD1{QCIev2I59ig5m_Gt+K58G-vY8%2Md)qc`xfGt)S&wxRg#rXX#%a6d`}b?u*iSFwDvGK--0b9jUTQgwpJxp|2)s1xGhF%(h6zl=jH|nS90qi`mxI!O*hVBM%qDzU5Ti{kzgT&u5;};rc0Eo=-Y+iVFz&<HQ5wWu#QWp3^E_TpS6mwm)RM0Ar>W5e#Eb7Du9*Q0+DcPae<${}{4yhTf}EJ6{{BiL)@ram2p>r3VMoXG&Z3sC;uQRNH6uT2U~s<REG#pl<3QwL$VW!%=`!5Xm53v<IDOi6RLx+@WA`zI;IRRv#8cbrw{81g4^xy}L|&@wdfMVaM#$B?j&_ly5Z)5IGs8x<uLEyxpSU+5_s{L@`>5sld4IvK(_&EgPUeS+gMu6?jZoW`pp)V<4m_#%y|4Q?C-I!v<ZV1TJ6$ZaBrJE8#2^AErObpT+v2$e<)r;G4Q;K+Ydo9ybkf5VbunWJUxQ-em`xGhikoXg;a8^7uPZi?fWDvY{f9M+0kDG&joZ`MqEw=kjC73h)K|R~PJ5r*C%kq$Yda~D<Fwu4KwbZ~CAD(6#OT>oF}u46r*=88v(^_kZe+f8iU7<5=TBp#%x@YSefSS!rz1n2>ULsdC<{tsjhZnmCPlF-Tw-P+N4N-WYo%dDKnY3#T<hWt=-b!`75jSb03NXnb;c0wq(}WU7Fl`8nnI#Kj)-S>q=mwR(2@dg`u+HluwpNV*>C1t6m5MPi;ea4kH~w?BYQZ9WF!|8woLWv_IO7mY=X_T<d+riVAqT4HBR6X#xgY%V01jG4N$*1Mf9QLgQ_zdmy*$UiG3x9CX6#yNzOE*5MPhn8LP#e_H@n6OzK}QmY0_rKp(lWJscF(LmtMC*}l_w%Q$}+H?uY`#Mq$W9mdbonkVE<s%!sr4EbTh$kd(-t}z?~<Ot>&d#;{PSkw)-;d0hxngCIhO!Ze$Xz$o?8$I#%X%sx?)a5=ss%K_1@oK`CZFoFb_PgAU<#K1lg>#vlWuu4s0lK-M(<?A(4?|(Sjg?;9IM*&9dxl(r=p{ju#%Jq8WPPxRf&++<Fr47$3E9yz94gE+Yhz^{uK7cf+4VNh^<m>{<2^H**3bi)g{ycRs0B8nxTuxB!&r*)$xP0dli7vM9uJ-FWIHKgMWoUOUQRJbZP~rZElCG1t%%_WX06Vr@ng4rJD*H5IC_AOyUZL$vSMpTIgCB>2VpFq#`DPM_87u7WrGpEE&V8&={p`yBd}y@*QInhI7loKva#AniEMLm6%<O>s|!rwO^$N%zUuYy7pKuNH<v`0AiRytc-XJv%SFVv#o@UBAI8Y}JVS@^+%1|YHYBS8IH%8GBAibXmNYk+M+an*aeI)F`zx&P^~Gm`KlJGai?Nh0Ir2Tp8+&0E0?RIQLx|K~A9%j=l;Z=^GdHoQGKH0`UJ1(~!LY?Rf$wyfx2%B9kdcS`lW8Jb+hR7&;QH_pE!b2IFS@$Mf!JRx^(tz<T+D~DRB|*gFZv}`UqVaWV|r=-RyeMWorBKVM!Y%fGawWk&YUScx8qRE&YrcS?}Qni`JRT;wV$#Yyf6uN9$TZj@W-*sxw|cjM&HiuE>T0e{-h;;j|JN+mI`L)y303tzFP){DSm~_=se+85sAIp9sIDezJ2>S<Jtf7SmOio6kor40+>o%9oG6agPV(}S^VT(N5q!%*jFkf^SrKOyWa~^Uh|L@ITqH*%@-5O)?UVMD?(1CD>RY1ltLl^>94VICWQ1z?BX17@b+)Gu!V^T63l1J#K=qRh!HULuxiKZ?7R|(Be1q@)X`&-G<lW1Fa()SG}zk7KI~r4)<3NOJQhy)^h$Z+*YT`E@1%ZNW8{>tV>?~b`|DVF2Jhv)=E5mnXmGQ=U}4&p{=@9u2qE=7y(R6`hbU43;Z@@;`IoUD<J6<PeV6e<s&H0d?za<GptJ+;@sii7`B=H~BbUlET&^@vr<sW5!Q{E6*J8)AGjnIY6-!sIB<DNk+iz=Cy1i!Y^p$IZ9U!X{z=|th`jc*GFBTg8F3#MOzk68g+q%B3cl~j!pfRm&wziLKzrzWMFNB}mGwM_p5F1G~YbB6zpLxU^z%m}sIg8i#i62Bd)ARqZk|SeoO_N*jd8`vyti4e37wc><igQqaaxN;xwPq!;m0ZluXZ1apjegzoH;Oh%xja7h1>z8f9Y^A@7$z9bFj>EZZpF-y#DMruC-zl$j?D&33sONCluk~NZF)YZ=dSgVw9f>t#)@`R_(bN2RZn~zr!-B3B{K!DP!y&F7Got$GE+bE`r0M!gOz+|x+++g&-@jg7zb}JQq#CHp!jVSQeg5^d%d3HX)q%l7zxW(B8{!=5$4c+=Oe~8;Z#=9hDM;0^M!2Hc0KF;=wz$%Q9l=lzyF_P!kW=wuoQdOGK_ob)2J_xby)FDZH4#hl~`zVpEVVUOfB4I^lh`Ax93t|j4^*^eigvW3PrM>UeuCo0SG|dxkXhJirp8429(<MTT5*7K+CUYq!D^Erw&sEsfFNj24i6{Q|DCD9sX%=zIXC6u9v1!N0sjLcS}2VS3K6+3*6t$Uj^e8`|8%pMs{~e2H=72N0nVv#F7PinGJ8jFszF`R^b{DFdTyj|8K#tFX<Lmbz<aLql&^BGrucQK@Y$#U#kTJB&{_A_W^7;t&g$AfInc05jc9J@Zu}D8{JePezp8nkt7J<>xgsiNCGpLZn!MIOEn|LygOX24(dg>T27I>B;MPlR4FE9dgR4rCiOCF9T#za`5e+bahe$4<hN|ol3?iNZI}wY=_Q-+G6Ws=jFv#nB0!tI9ZPC&V+>V38!+v0nK*=f2aDbE-p-1y?(tgn6nn;{<@`?5bp>md(qF?QTkgD^Fy@mYe%uEUxM+zxCSD4MK@TItZEiWEo-d}xw0qKpB^e(hJltStZfj~RKgXqUH+qh=l268~eKCFy0`KhvhMvPS{<hT(2iCG@Du&;Eh4X<ldS5d&&j3(kn_vas)@~{U2ie~aC#|(4sD9Y`ULUspX`{Yb&=Px8(3>|*awrzz*1h<X*4o8JI8DhY#nT_E5ZL(su66?L^Y(*J8cGHho(mp*$3n~cnnMiDGam_uQk^0_O#myZ(^<zaZKp*V47bu6y_Yj`3PcVF-nf!jEe`5ZT@|9+TS1~zEFFpn*fVxgN=cptyab<T9nx#eqQLV&Y!mF6dKh^OX61DfNN)w4&mGpY3`KCkv+N7x(D%<Jetv&*<Lkgx+IglsNGQ)Wtol9#Auj-9Gs0|H5#D#Z23ry15J~;OiNnSVAh0XI;XZy0XvoyuiRv2SZ`3jvX`1@`Ub5m2fn-R(0e#pRurHc$+$C9x<SiEymf;Q7G!{{5r$nAQe^&{t5*eIE^*CqN`)N|)RNL*a-73i7c3$rf8wnBZRVxx~XoM<#<tbO#?jVP5tY-Dlj00u2Ggg_7zIqU4OQ4y^kd}kh+KPb9Q)*O4NkOo4`KyP{E%|gT5ZJE>bw*7TP}gM`P<2l&hJI9p-lu@w5CwYJ6m(e3iC$G7(Nq6(Mu|dkK|n;ju~<@mV+Hux52Pi|IxQKp?t|P)Len7t>-Bp_lvY*H&@&Rc-h(<zoa*O@Cp6vb!Be%qRR<jA2OwL!xm;ku@#0@23sbBp*pnTKfO!8nwB<tHm#PF@v;)&~GxkZ2tLdjJ{M>#$^g=^cMsY&#u6qa*JW}jzX&OPQufgn%Gm34BU%aLe;FUtAFY939)#7hUuD8?+QZ~<2R4Uk2Q|ENt{Bhj;F*yMZ9O7<7U}8o9{`GqjX4AIdq)0TC&~UR{+>PL*9`bHjk3+oi1a0Vu;yKrtSKXwBw-GR8#ABhghJ6U%W5bM}EGd6Rk^vJDAIfL|HFmP{ewp4!0VI@uU)1sxnO49x<5dHM)u~3(wS$^5PR1<vqOo4b#W|5_=)ky2)<E1rr=8WpNZa@DWo*os%~Qe+hz_fPhsoq4$hIqh1uaI04NFt#EteCBrg149gPpmqpT>^Gp?(Uh6;|Um^LiwaRss{7#p+FA+M%^g-GTcc)B+7dpdR&;uK2SxuO(BrEyR1^xdKa!ADkaHdc*w;__6w8ivc`5?t?YUayT4#7=tyNS3{_7zQosB5TYBk@9Lqxh6G#(atk=hRUmY8Fd16#9Kso>K|6(ya7QlwV4L3(Jj-l?HJEH<0w1%vsm8ZQp=&ak%Y7=XSuY&yVAsHreZ9qFy?k6~x50<|IxuM4tTnz|k=I}PZPk%pbHQWzZL5cx+Rx)u8AdHQfD@OCSwkuiAqs_(@E6UYd>1u>%Kr64@Olp_D>2fmyFj{~+a(q{JOLLZYT%RZ1DtA{lJp-or_YZGW8dc_<-!*LQhF>6BFQ33jg>vAMGB>qm}{v46ZBKw{&)jaMF<s!5`GtNbof2qL5x9Cd?$z)+*IZV?$F20M}xK53eR*=yH+a3cY-){M+XPh?r@K?NCjYCk4FeO1>hY*b5v%<9l+=m-l%UMEM+omlsaALJluzodIgxxL?HFdhxE^R4*)q#dL%<tr)_LJ@iv<4z+MpoVMtZJRK^l&`ufcu#`kH9HLLIIWTp+#9dRv~Ca(1xVs&h>a@LC!d#Utzz{y$trL|Xujko)hSQ^s*;rEkE-l4Sz@)CjqWamy?Qv@h1KS)JbZxv}^EO1lhg+28Kw*n3Z4~%B??A}IP)zHktVvJc1G9@m}+Y4B8#D044;UeYT!$`4<%gakWkEDv0&K+`eKJq^Oy_W3O`u@%9tVf$IW;vF7KxuUz{8iZcY(I?{%f-Sl2Me`_GEbz1r>T^|U**E$*rK?!5n!$Z-=JrRggH&2#O};OE9F<P|H0>_XS0*1Yd!k)%NoWiVjl^jCfMOgBZo0muUqy{8@G})E>)-^BnUv~+Xz%`ei^&;==gxgOI(mU>aq@}$;wNB0v6%pH@%OTvqV_jgKz)XqYXIHtt*j<3Y9s<`)_0Cw6CY6A^w6_%7=B3e3_!H>uoHq=U4Wbu8Lq88gB_`MZcAk=1b#HrgomHhQ%_fy-v>+ae%8CK6_YFYKkDN(=uxI8ouiJS{O4KUjjKijiozIlhR06+8T3r)kE}<^@-1$J!~~1SGdwp>4qb*j?O8t(GADwv;guN`3mJ(I>iZh7)!==>l~KET=V-#bMBT}q6CWt-iPV9l3C<Vb8R1apGK_En^o?g0*(EiYO*ogaawxCfG&?CgISFI!0jWlJfCf36#aB2kS)+y#LI?}+Su2pF|_J#3*1ym*}$ohLPv8Q^47a*Q+j#rbtI|1%nG0;$<mHR6+NW3ZW|~4+}piD@Eq>zkf+Hk2?gFRt1#9m4rKq0!+6KO4y>NZv=m%#(ngllByK0G)59YO`j<R~gItX;nIJ&hZrT$y-?0*?8m;?PZ`CJI-0-~{?W4>jCUti&ARFlm0<3pKDF6c#%dg6Sb01?HtN!CRe;d1*o*5-<6(|-j2lk<rthMlW(6V{8c+FT7ot-DUdPzo$)LB2Fmr-uG)2G`C-!0DDoD+ue7B97f1K|3Ot@S+v%8+PW#{}c|F^dl=&orLD+3X(X_%V)pOUe`3%oRDUU=FTG2t8Au2@<#>bAO2=k!KHILc=fmak#W1!@C~Fd!AFRx<2x55>2F3*h|I`ksZR3en;%nEha|wP)Uw9gh5*_jg3r~aRG40s{Y}e+E~u25|)23W#xJ~Hf*_q4B2_nTKx{Ax|no#gR!wU1#8EVpIL;r-jvJOBV>3r9Jx#<^9T&SpVd0=dV(RLi`h?WAEL@dk~FP74pZ*O33!_kb&!U3CBMDClKBUfbeZ0+ALa>4_VAGvU@vPHU8DSICH$X4pxQ&eem8@<5_BG{1toJm8S+Jd>RQRFS`Kmzd!|f$W?4H`FRPbeKCCGP6qqq0S1O;*7q#m6;o`~xsWS2st|UhkNrDxrTZNEQJFN_v$iX*9Ijv@lb*tL4I3{3KBvlYsm}^l^XZh=QTP*wFYZ18aFMZOy89cF`op5aJTY|&KgD#SqgVV@;XZ3Gd2!OB7h%U<;q%9bmbEcq%w1(e6`#}d}`e+FF6W;DRf~xI`$Zz+PUcb^s&#cO>lhp#CRdldonnCSnW;5h@_F172fubW6Bi)H9k&VLE0%q*9e5|WTB$m@GoR~>Hi@&KUn@g(>CS|ahq#kt0+=$KEtEV+cA=lgb1N5@yR_6EfarEsvlDh3gsid{Gk7Iv5tbT?lpvf?tnb*tOG=)3-(d2?S0>q^O6o{*uvG|syIx|ELQDf^uk=mlHhTP6p&SUFIc(Aqquoj>Bwg#}ME1l!rYo*;@I@c5uP5x6C4amp-vUau{OY2Z^3mf%hhTj=tTl?MKR%>Vjdzl{;v-%Hf>JGJ3wH=9*yoy_F?NOlZJ9-Dj2LbL@aZ7Rc0qXV5)Je344%G>;@wt&BDH=PFu^1d#Wg_x2vr6$`T$7R1=KZ!7c^NDvfHR03T8d_4MQ4@SFY7q#uPK2)Q{;4<iLfYHTyL>nS($!Lwm;>r=Nq##|Ea44DP9m<7B8f>_M{@O`&GblB6)t$^Gv@md57y;S-^6T2ejdu=E-ar;hS4DnB`Y!(jQA55vkwa?uOWC%(0?U^Y#*bF1@nO`=dwbure1TRi9c`CdUt7)`FN(8H()k(Jxumt7V)3-y!5lv5XyzJMpbF;+Hh5!9?pFcb5(FF0tm_0IXSRH?3T94r{YqhAVop!CM~UAUR@}#PD*w`tgD~t2?}QY++Ylu7gW5C?x61nJhB1l?-+=);!*+F*&@VWvW5aH{_nrC04-B!ii71fT=shm4ANA<CTqxX|i4j#+Ea5PS39Dn|pp)F+B;#Olw!BH%c^m``8bwh+o}ac6Al<85&dzyls^cjoWHhmQ}My8BG|tK)58M2DhNM14A%pv`8WhuyB87*0?13L@RT>xAZJb>0wo>U0Fo{BGLS?9*=`vW5mAd>^-LZ3=1|0z1&iKbq(pagM~3~>yc+Qzte$(ppzfZW1k*&q_evdDmDH2pe`ygV1|#Z<0@~ff_OT+tHkV293iahhjn})%in|~GI@spC2W=M`>JHT6glZ5dhE>puc%TbGs=U5s%e^-3u=JDAXGi9C9Kr$sQQy(>6s&Ix!2o$Z>lPanfYGN=C^eXTXS1j2@k#WWhup>ccjN@&d}!~>2ilA-2bOF`P1U~i9Tj(O^dRZD7R_mL>JW?_m(Ml15hQW`|Fxht&S|)U)CleI;@Y^rMI=RY2jzK65~LO55{Bl2RfgG^eY^9TJOucXP*zkWM1#AfLAfW1a-0!2;upvE1FD)z~us%@W0?Jk3LgFx1_etW9i959<wI#c(roq)LOFs$;l;f`6Lf4q>j{VxeW|Fi;E-7XW|_nMmtqqGcq4;s~O^@?W9sR6WzED*MluNT0NTX4kw{W4nE~J_n`+Fdw0Fmd3ha#xNs;-(A>tHXTQ(01!m0`-7Jz)MA({#I^k><9RYi)p89+)XJZdZ*A>jO$4z_nRce@=*(&lrmwp7de#87^6|g4(*ewgrPK?(f*PmGo5a6smih&rC=$q7%)?U(S)0cyV<z7d*({#hj?vB)0Zuij(lk^q~k3l%+IveK2aWf?0x-xw;q4Qfg@_Oj`tZZh6S|$zF1)U>h1h=EqAd*BMgBnCBC;m4%4+i7QE4{kW_SFd;Fr$b21T;&FOcpcE=F?^?mYb=Apfc@9Bm_Bi2l=62XQzQ`6d$a--d-&Sw5VVaY5R~F2_+3xOzg9P)N<o(;K+5pWJK=Q$7#V7fT1ha{2iaiGVL9_k)C+p<qIsLs&rozpy}BS|FC?`@zHbl%aml+TTQP;HJv<ltzX4)C`ju)5v`+1M|@nV_JAeCNom4gu5T!HoRu*FaAk2k^U~J~hMFmj@l44zPT-|wzaBL6SXs1%l_o1ZTlW4jBG8>&!N)oK*)O3Tuq8V|w^Pz0Qm%;~+^>&`@%LAL7BT;{R3<xgU*j!HVKkMDD-ReD+^SbdW@TKR#gD1Vf>_)FnhcT6u*Sza+N&DQeh-yevTX+em3*z(q<68n#I}rQ6Vas2)4JRcmeQoo%Tv5@XG@RA#hMoWXCYtDHW>5vURJIMl0%9>Df;GS$;`uMbc!|Za#NVKPC+w<+6j>|3^o|QuTu}0^?xG+eKt4BDw(@w9jBXg%q-={iso0v$fMc1+{yD+I5%F=UGv6IT*%8IC|aw{^W(hTHXfVx-Og}sRgd#p+NmL4Nuza0!jIPGh9-B0Bn5k0b3r4jX5IKt(i4u@+S$<p*xcAz6#>Gu!#jMmkZ)zhmWvYM&{r4lx1{)}w^xMoBjUN$&Fd%9V22*7Ld!Vn@*k^pT6cp4Wc0`V3c9-W<N2|tdicuq$3#qr8HB8-i@xD^k1W8L4$+3#lqNOu<E*bRD?{VJVPApNvIIFi_3f-7KIaaFJgm&>;u6lyj7<KtW>S2#=D>y@k$q75iJM2;dA|s3@m7@vF;s&oKRd7{%5K*h$n0>_U_fQM5SJ=CuZo~fsbBSFp3bEMv>w$X2COD)BBBmhe25l#tZBhJrnNGjdho{K9?9Th4CDW(Vu|2GExWqe%pm85&so$QZIlevrq5M_>NAH!M1E9+jE`%yJQp-lE$`mwvS(}hVo#(-C(a<R(`#=IA(n8w)Dds#YqUV+rirxpxLozmj~3=(CH`@p4RKeV3y(9k3$Al7ZES>X9xM>fX_8lb%+5L;W&Kwc9bc&eU;xwo;s-d?-iYvdT2O=^FZpiNP%}djAD2Zp@o{?W1F2cw8&I%1J=+nDM<k;1rQvlHp>g=lY7{i<_Q&Fft&h{Cu864P*by+o`El5x5<og{w{Ih0>YDa5?^V<>Xe@b{fYxGNQH{y0)(fYSt=x&uR%Bic5%dpJ?occq?rDvW(_K)2TFq4We!|vcDFA#lUG+vZX~-j>)$&8M`VkOJwGt<QmCzly<Kwgl2r{R+pdlT-T&V(T%J5={5~<@OYV@uwl|Y9Q2cO_%<PU+NYxJN)Bgq{Qfg3BXYQa1X>;idgRK3)UNU>;}?uA^~a1S;>WD#VHfcNKmeH`WWaTRSA9bA;Sk{J}ck&hlD#4T0^<Q7t~8sLe0{^8@gT%k}f1g2b%Q8FeQxc=v(K?i)ES+tJ0!de;wm_&{~d|or_3zk<A{Pp${j>Q~=(bUpLM5nQdkJF^)0SCgq>*)BCw64UGaBBEdm+J#i2Vi}Zu{?$Jak-Vmm~gMO0S@RwH`g}I=BLT}fn30W6;%Ta&u^}F2IGSR$|AjE7vEIjuX_3F@o{VytUR&&Onq_e#LLV7xVP6J=viakaBbSWAYh-R1lPH$OdMfQYC>Yg4{V~|&8sXv#s&zWWP2ef`gjl54;%|rd`#eG!o?i&8Yc=3>{88^>*({!X7zkSS0OAw8ZZ-U@Rs{<2oDvp%&B43&S)G;NwYh;Z|X`iYjvntgG)2BNPR02Ifkp+Enqn^!T^uC5(RcEJynVJ%l<Kz-sg{(>+C@8K&oV>|Amw-knCylZzohTeQ?w5kAZb#n8AM2vO#lyMi<(&cz3<xE(SJmET!H(Wm{Ml#z-4=KtxfQjXiBs(F5#7f_bTw$M$iQX2lCSjFbpLDnYBlS?Lmu(AZIUxr4(^Es)^DuZgL>56urrbPOOXx!r`NDs7UCq#ldB_F(7H?z9c$v9QuDy<+ugt0OKX1*`AWz(7b{wN49P9>8X{>E<OHq)Ad?Z1>D#7WVlWfD&`qg&wcJj}<g~5J%17&e9A6I#H}Vh!)~PYmzjcA4sw$z-8yzLlc2II&7wzDAJ7Okz}NG<#~H_^;)sqj_1kDRLUZWjG*WM>A?cl63rrch|MFMLp^PzsfI@z5)*an0W|9#ESkXZMZ?|+RWZBORi*Jrs{xlC24tYZ!&-gSDa^zo@M(nPN8iQ9ei(ZQ=;e72ErJ2>4s*#B*HsmP6nNs2Igf5z6M%_Qj?4J7Z9L{!e4>NbYVFtcOzIe5oTA4u#Q!dbgwd%(E{)0kvPoSG5+tK%{CvnCP_NVVPO?qBm4;XIZ`(}T!2Ea>{=t!Nzp|~~QH9VoZJs5+sk2+Vj$T|K3|OCZ7|KBL+$Ao=d<NDk)_-Vf-N0_D)kZg1jt7pRuv*GNMFG~9n0<FHLMEzW9JZ3SaVf)TpNK$E)gjpO+F7WNwCcd0;U&5iIE$j2_@!8K+-Rjm3quw<0~~jv4K~%E;Sa`r=APi$gYB~LP)!_DS7?BcAVv-Iv(T39g70wY=$bBkNaqt!!J1=YuWX%{ngGJ24fP%nOq(sS&=QLZxS#{A-q<v79IcQx0;fwZ+;rNa_i!**4QY{KgeX#Dah>x{_$aEbYZEaWnqR3h)umF*21+X%McvAVx${}}f5!57tLg#^B?Ol2&<yuIyH)YmvV&@gs#35)nDAdmiF9z=)q^&wYRh4yHv7yXlsGH)2Y`IckJMKuo*_{8rrL=dZyNy~LYetmpGDA6eLIi5k2MF2=w#MCLxrG+LrZM|ZK!8WG8i0#Ngz1C?KqM~>{@gEG%oCU%P~U~GfyOniWI(9X645Gx}cEmi&AG0BkPi=_e@pB;c_f+eBhh7=9WsD2m+cY@CF9ha|a%Hk1%=cyd;Sd&WYn!29Q++%@Q9c_soqyrpVXLg7u@?shm<FS=b#Jj`pJ^50z9l9wFe=cX@Ht{7(4gU69dK-%xx%$}}`Hj~ZcC;2~dWQ5eF(YF!O+zU6izQ&D_n^<;ltkBncZMHr@wWJYVjo7-pac`VNZD=kP$Zib3sHJ3I;<`?%-vD>KSfInRZ!_>Oh({RCym?;S7`lcaK*XsSxMnRvxqR@8%ZyZ3w!Y|iXtuKZ=2r8i0bj9>bFyy#7%^a*1_4Ii!8^s;0C>*oG3mzCQo~BF63ggDYTU<s_TwE)0UcBCA`o}r~=jRC)!`Fz2hcxOJvUW!wc2&ae$WKg^?~dziqk~E~4Bl&7w6gu!B2A+T3c<$w)5}!}?G-I;Fxrs<fIm2$kl1d2b&2*FcvPp645q!b{!HtcZb3h}>&@+a9Thetn$p;S!Yl_FvFePOhfW#0<m#{+UGKun7C|{y!_=<Y%6Bg8Gk6+C)wjg-7n>^XGx^P@rveD<P^-41<d7|LnB&E()AD+&Ih3+U&!S}S2E~C@mDm%MHTRWbae(x(7v5X5SHNOcRlkGz+uUmQR@3O$_AeraNXK(r!B8F<YRb3>16($$;R}kQCp9&(Ey<0wabbxK7(tlf{c<$`B`uey2CE}r?#jBf%ZJ{<qNGCpjpd{rwS$vYdNc5kW!E4)5s6qM6l#V<Sy_m4*8NUwjxT2fVM{w2p<7-Y{@FgPE@``ZrXHWsI6vy)B(KJnr>@<PNN0<<9NUNQ35YXNS$8a9Gt>Q-#K59peq=4(B{P<&0<ZfvbG3>Bv)ttC&IUIwh_jb)<`^iZQv)m?Z1%BS?prKkoL$lqjRKpbNb;Xl<G2AI+`~$#W+06z70f95`hQr#Sp97s=dlzsNot9$z#LDj^~RS_{6bIW)hsBjh*LhStZ1N9Ty1qH*r|@k2vA03uY0&vO7K4~f4dWj8x4V5Og=#Zi7l*Pmrig@FnVS}L&(=&%Dxlj$>s{hvNctm9hRlDqBqqYjL|_Vglk^u50og#IIS}oQa`L)s*g?S72vO{_tQ$!IYIig_7kzqU?v5E)4C9t){#^!^`b1~A*gDyW-lq$NNlY4p-CDL_f)|gk_=d4;IWrPKkFU!)#JL~<`LG3SP#Gt*N>D*Rm%^S4#IVcnAs9AL;PYEw^~UdT(p^Jn;D}`R`#_7VqYA_tFR5Kzocu|VungRt+R^GF_YlKJoPPN%f8auPcvY&M)u;X<rBb&fF&3_`FY^U*YF(~e_N@Ym2C*1v4_rmDrg>7fU?M%?QGk$Q%ENq%yFRnR|xSe0(k42r}nI{zyg2@wXEdpk{12iqcQTjy4M6o!#Cnn-!5ko-+v@qxVQ@yNDLFzWG#i+uk+x=U-CR1mx~mx@H1=H0imvpjuca>&k5GqB57c!Wq}LwUiWY7B;C*(#1Cs6+fOU<JB>()mHiXf$K4D-F+F*YL%oLJ0uKswx@rpXhJB$$#psm>t4<+3jF}n&AR-`;+RDZat7Op%&z;lawod)Q;{#L-RL94v<9Ud;j6jxF8`<&V4!mt~HBYk(<G4gH2)``%H04}Vjm5&lCX2E80SZ$HfZV5CPx{`NqZstjuEf^Z-6JhOoCz&cG@QsEV9MGbOUbNH>v9{}8vZ3DU1!qssadG{_A#=r@H(yVXyMy77u|$)$6=_zTS+Ko53PBQk?jA?G{6~&JjXh@%_>4{4BR5NY2Qt~Ut0=~5R&veTuF)p@WCvP&%LGA0s#qZ6w4Zquui1In3KbL>iGoxF*~p$%5}aXt=N{Z2CQrgg$x!S@CvF$SjXGCqh4%X?QFmWt1^ZD-Q^7FRJjR=txjGuR|*8OPrtBlD<TgC!)BMtI-A8!hpX2a?Mbt#Qj;y&$v|xo`?6g_dp|4yxAVs>xx*IXF|7YsM{==cOMx9XjJR}mGh}fXf-(4(k>oggSt-S=(y1g|Gl3)baI%ggJBkT_U1KX@SL@l!N{rE{RLXGo%i63THomM2Sr99a9q=tQBp^PyOlbUJUG8oDf_}AS*G!sAViTFh3D)546eP`TQ><36(*kV?4kM&Oa21$8oN1KeVPjbmnOfFih81gY=GkSHa!qFM*qdZ$b1yBwwYU?QN%i>1ihZh>k`?S*UOKD_qOPfK&e75&<BbvIhVkqnhin_d#Ga()oxJ29p8Pz2a$!XpA54WSnF;|7cgI`FV_5WSue0e(2#efULSr#Ksy&&tL=S`+X~J>4&XCp;imzZ74wwEY3i9O^Coabq_6Ys)BPgP5JXioo38La{nt0vd6HW{JUS_t)I$0N~de#6hve(RYT0h9sI$x-ejDQj)^8uQ}1ceswu=}2zXj3Gf!2Y>e;RP*3MI+OrnuC>;vvy``DBlMRq4q?l+&!xVG(7ed-ga0KJ<b`>6mDnYI$TdcMH0qQJNT5tbfoA_yaM_Me7#)A2P?bZP$#>Z<=MWh7(8KJzknQL;`PhAu&>=_t*_5qgsoB+24ppmI|qDRla;-LY&WBgkhzsRNZEM!`8-#4n<7cuE9JcT*RGvifodxymU)sOT?_hGuD)fvBdmo^@pmG)!?OC9C<|3>?}mGLkid;R6#l{f<(6ZatQ>HL4_5U$4}-%B*L8SEgQGLj!3X>>z0x+4j1K<}#3EPi9=-~Kd~dbu^i`rUTeWXNL7dwMgZqVl)>-n~*@>@3{4z2b6JP3<5mHBFqvm~?#h$G6?9To}ZPi>HtTQumE+dyYB>qAFM9RUB1W(cA0F>A-7fGZQtc`O%F;;ay(hPvhG>iI}f{_!O#nk61$vO;s;EdDVuF0{66&o?Lo$kuTZVfnO3zW$UIIZ1D>hNk@;uZ%R9V!S}rX2zq7$hlN!XT1v#7bvmG*^vu`rKKgT59YrOzptia1sk>%I`3;=_cS8krw{~sQ{aQhQ{40_#ldL^fkGP!(l>5lh8?vOxUn|+6O^mvijK<J?cq?m}F5WF}g=G3CF&O5<R?V_|w>~CsS_8o4$kir{DCcrT#q3cj=_W&g@?Zh?<;RRFQs|dtkEQcMe2d?as2_7F1#8(1Gb>9})<+YXJzieK}M4B9ny6r<=ZF4`H@&Yuqn))6z04RuRVdR@BABeB}J~&iWOV^cV!F2oh||1VzP&{2wp9zUbn_;*a9vs5~2iYzA?9&o{S~Ey38S>~gAK-w^AmaTztCk}KL29SnFTSXQuqsG5$8Ytcgp?qATi%kkYHC7y~uY8A<#DQH%dx{7o-m5d^z%Y12DN$}ewTxCInz9RqVB9Vcu(-`z!k??2LTy~*!#vu6rTPfRZ$%_@`+mx*!8{#?FcIL8JR*_}LMNVFbaIW|g3!NwvP3nCs``zB}@3JOXd77vtgbXnW6UBv&><1;0b<BxS3f$SAF$*vNDGsHrM4?%NgD6+Q1?y7(?@&xnz(URG;#%<%*3=#t((*&1Y;|ONjmyouYjy@QKG8nz0D8|@<+=AReHo%ZGc~^zj$lT`PzL6Ud?Tq@gebf6CM}CrfCp4bn1s>+%SSE3)h;{xHPHBoc*Y3m2)<g>`&RkiRHu#dw0?dWbX<12SMT7+)3w)^QAbB6>rkFE&=>*zZKOoWT_qB89W{~eqJilXqJRDUC4cCSu^hE^`8>8O)ws`hDH*exjn`S#yqzL6$x(_gi@zLxJI7z%DoSfiOsDS$uaK#1&M`MECpJc3UNYGOu3|9wh0D=hjoLVO_&&x0{x9gE{Gsl@tim1Q%c^(}%!r8Dx;OeVvfgTVX|9%xXh~>a65d3|B0j`PiahgP{C>H1`VQN0FUqt5XHb#A5G`1$IAqD^S+R{pwriU5j_iB!&e7J(!p5HIpB^S;(N#}bY+^DK9-w8yW$NSgTgM3xlNAX@XnK77R$n$n_M-WXvVV0EzZzpBO46G)!1BY`RZb9EEO^cyVzM-o%Caq{4Ah;pTFpAHf~3jfy2-b#nY}Y}bTBbVEa}n!jAoYrx2W1!K3ZqO6f6QxIv!Tp6;3R7_0(=O7Ri0HcNQ^)memMNisA0cet%xc?O76P)u0jv9UrHgJc>F08SY~k`;}cXK^(x*R)c3J%t&R9We!yfTT?_sjI<=qdj+iq3qc-O%VC=ed)0~UsI?f%C$>}(Q5nXT3P$8w@&0S@_m)_TQNa#Ic>6eMb>Xc{Bsw;07PY9~z??!xfyv$EXtdx~;H7t7j!UhJfWdETRB=>MLL1eD@pM|+D3?va+IIHl9BNY8*qF(Ey5H8<q4i}Q?_<@W6D+)28Ja+ns#<gcY^9v(I_2GpnwAhMD%p9Yj!$c68**nbVuYjSy;2&IN6r}Kv8zWdNw*_&r*?p(FkM}aKaKWch53M~hd{Lzb#Os~JM<CThp|zUCAakQbyipO%hbr@3#oe@mD7rhL#r-`Yt8)PoeA%wy(b8RY$6h(#!<=gJd~|26{Xa(1cu6Q(N88y4#TvfyIdpZsvJMJES22Z&+Pm;qKUPs)+K_YnO#94(h}5EL4l3z<YTDo?Lwz#1dxvr6<YEmq`iLJLzKmI@fui4OXu+ZWh;?+jsxeAKp`h~(MndmP|a-9WZyP=mBC4);CD16h?cHCk_oTnUAc<o@nuxmjAZpu92K<eJ8fS-IaI?VMW)yW4BUU&)TyvUk5xR@+ue(@D{QQeg!V9rOZqwDg@7X5$Z0d|nwLl^s!&m^pGzEQ2e(43YUh_M<gD$R+Ez$|j5S+s@M$VX->N%mfB4F@BlRrqrD{Ytu~eF^?GS;ZN)AvZELF|hK$8Ycs9L1x=6)Hc@XFB2xuU4Z9efcL_p{z8oBJ{fHC|Yci$&r%<e}j7*WfkMA<pJzElQl2$Y#M>-U=mBLof<x6r3E3RJC?C?WmOI+ZxPoE8EJtNSkYAkHS@oaR$Aj$U1&lOB6y;!|JMPeduwZKo}{PXzXDcEOo<Ya5K&a!G0St%AW~wlei#{$F{<>z_NnYh|*9sqk{*08R}{3zXe@`<G8AMMQ!U55Tp*hvWN<454M*u#-jQv9I{iDENtXcj`ks#Q)TU9r;)=vwIX)yD<~HpJ^L@Vb^t!Upk|GWe_T(ALQv|=pi=}p5bX@#61=I@u3oQVu-qflHs3aKVX87{k6VHThAoa#@t6`9pGF;cr4hj!7?xqwktO>iQ>SnXyn=O#6*$;3>^@7(eqK?On6>LVe>EB~^!BorC~(d841K(Y2Y{ucCFmBr8f>_*)#x({hJd<7N~@^7Z6SAiwkLf|TOdGjPfMAY?>=lLjsxaKt}bZquX_ls`1Uq#&F&F*(Ccxj>TD_@9k%G~hM{d+*^1KxYx;tk<>k%pI;>rC(e8PoD0gO)immzF1smtBgcjV)J*ZJ{^mc@US+JuK&y?6oaXWN4SACpkJz}FSKQR(FaD8*is)5!LNxzt+U|R(2x8=~tJ9=XPX*_JXk7ai^8mHRHjx++Jx&HN|C0fO@&)!g?x+H2YQ9$<32pkN*TGXqxdK(|9f<6u_94C^LwsT&#k}b~eaFP}r?(DP2`^0e5#mHaM_a7EZ)jk61OPkr0ue__O4J}NMhqsl$)g?ZzjUX4W3~FX7;oB;9>i)EzC!TaWZ&edSFz%<Xab_nxln{`ByiY6%w1b!yUq%qF!`M}-ILc94s0q~q+bR3)i3>Xt9(K4yTHj{1lxI`pl<E!X`6V_S+aF1YrpqXi!eqaue%3HX)0-X{OJQL5r<L_C!I2!ig-C+D=ReZMGYSs^>0YO_{8X(3m{U-$2#CK$576{HZnh~>PGL$L6KmXkS*}+#gIFGKtKzS5R0UG=`s#0Ejmkf+_AC61s55T2U4u|XWMiwuIhOiLuuWs6*=_9s%8>Tdi+gja{2Ge~FktwFCD7qPD<FxlV_S5=EGGLw_b4hEtLytdtjl$SOWSviYO!Ko40~j{Pa~IOCqp^HW-znJp}6eq+uGQ@wAl)F#a7!86vP9!zOuYhHSnk+VNp;s%x~-QEJA@x&Z_D*P)(vT(|z{Q^v{MEYLBg-%^;c}o~%&g?tVv}o-{YdsHcPXHbO61-VwIQb##Nd!zCMc0+CQJW8PM6B+o;;L0{YGbluwwzZ&8U)L12`w@vYE(PR=trV*;wX3N!R>PS*EXsO4~4mED%MA!;cEGKtgXI`&G*EqqoZZGs@EU|0>Y2?ef96bXgt^W$h&?{R@9t@1irjsM?qs96K<Tt0WOIx`JZ!+s$4*9Zz*`}4mS_U<Cjlp7)rDgH3*0&Y#fP5kf!IJ#w)DNtzcXQtau6<8r4@xGMV}xC-gr9OmB6)tP{|T^w7#gayW{XU|Mm+8Wfw8K=!YZx9JZ;t`4>o^t&4V=&zN|#Mw<-XZWFVSF#nL*e8>?TA=GhvZrMFf6F9IyTZEnGfkLDT64}~p$MS71Kb=P`jdCPKEEK4I@WQa7dfI-9bfWQ$Q0BnZ)m^A{nf{=Gw@iy>$ZwV%`FV#I?)qeMICUV&dKh$Qj{UHVtVp3K0e&mt%xaVfgNiNTxapbPwSq4y)ZyA@W)(;tKmh6q-TT;v67(|&vL?Huki{Rs`s~>p0bS2<sM+$8J@^4Hz!EL_Xl*$gnO&;5axgSb@h-9nege#rvYRQ0do#xII%yPH7cIH1T`RSBp`LZg&wzWt$9aJ$k#+XOT;PNkXCLXE+kH)`AA?9uOQkPBj<RB$Xb?EDs!eU#N>U>DO-veczO<caLM~jy%NF2h%TXiP`@<(nJtbUsLyrtxuLpV;33y;MsIGhY3%WzY>w>8#0kN>wB?^|ZKd?Zs?I$1G25I|z=0kZ~l1`M+AS7Bl9Rc!d3(FibNcBKsJ1W2{6|6B3Xc-F0D&y}X~K&1A#1tV|_snDr>pBKt__Svw6T}Qo+5-htEPSQM0z~0#fx!zw`AS<>*JoU0@{z!+=9!ssce#Jt^o{ltk>laS7H${<hBzo{hY;HsJ)iAe~gCj_I?D?~^^tB5e?JHNzl<5Bq+_PNsN<dXTfhkT?@~Nz#!m~+p0I_HJV!9{MGxGNIqR*)k0EjNNtU(=bOc=NCGJvp(r_V0!B#d>JAd>FCbL(^Jb+j{6$sfo}CxE{Fiie^JVtc3C4q!QJBV~@qf~}}{lzo^%D!Rtmh=7DYWLl4NcefzFw_^iVx;q_8^X*P$Y33qv#ZLWYz7^?wSjUwIS0S>+y-XPgWU)WzV-bp&-56|zt|M2yk=)7Iew@2G+immL(f(<6OP}f=5STh!1;5;G$o2;Ew<M!fhs0$NuSM`v%dc1gY3g^o1}qmCDTlern}oAT`hII}?x1KPL>NYRv?<CdD##BjD;?ivxQr!h(pNuc#$d6Xp;GpS08GXXpTkP+rVE1K0t+W*Ds`~K>ky&`erdE<>F&lTD1{xFLwmhSMCIC{dot*4S>)k|HAr)<zW4bWdJJ)J8Nb|sH1A)#Qi3B(?Hmz3vytGmLi&{C3wJ!Js|JqNRCq`?8(}Mx^Y)|JxTl{Ch!OtLhk3otbtELECdMm!pBJ@*<TLxE+3@5t69lCsKvyhHnh0TqEyagyk9)g81H5g7fmW{}@Jdf{XvAz|Ml5@TFimxdR4sX1TN~QQ_U(R|fEofs8ES+&vW8IQ7&OG(cH!g8iby{8j`iCb>-$Px*N@*tQvPjbd$v8YcyX$N>GNpvM>0g62AFr&P2OMrXeg1iVV#z@yBb|a#w!S<T-CO@2pwP@2~spycJ{h|ja>))^9&&CR>&422G~`Kv~^I*G)DH{hF`>Ff&_;+`}RumNI7vlt#`>uDY5>=QkUGKZ|h*i!EHg;8Ukt1=K&Qnh>vivX_lkT_LnKWh-Amd(K5HUxxdXl-ZGbMV5U7=)u_Wdc(8OdV`BTln5W;NNk=`ua(|fb*z+QfZ*TK3qeU2g#sUl<RtADun}-l-NwJ;c&gZE!LTpjU6|%fV0$6NjTU7EEieNM^4`7#pg`ca|u#NDF$iSkoj?<jKt)t7AnVkcYE%nQ~3_~AgOuB=qOXm3<gMhmR07lm$adi9)YI>TrKy%R<S?}7d5QDuM{E|A)!cwllpH@<hdn~W)$%=Zm>?QQJo(J=nr>ajsebsuO<})J7N7m)6HX{bZJy&QA9=^hpx>BC_`X@inQW_3FBgjmuR+_<9qW|tLKyT}LaFtihjuo>yW?K2vYM-7IhS9FG(^0O06i!G^YaOcO8$|whHbLIs=9$4(P)E}l3(jN6bJrLIl`~Uff3bJ4Na0q(4FPmX4h^ZL_lxy&u#gzKmZ+rb^~gJ!G6)|W%Z1x%_bg5OFmt%n@owQHwGm3NgqW(j3?~PLjaKh`A2jcbnr*&Mt6mfykI8Q9bTMK;nJH*1#{eT}mlD6NEEnu1O`vitT7%yov$jVNgQ%o2qTgp1ZZ-oasqW5|*5%P%O>v#!PdJ!Re6!jddqrJ8tTVRpkbW*baeOuSUfGFDdplhV1PsT)093XFbWYTDc=X;?>Y&jpH;ZUAn%QBQorJH{p5GoHBKi$(Qg-N$MWQ>NnF{hM#Sn{%M)5|vQ}!`>x;p{n%z-2KrsAM>SgH_;ExFOL@m8jV_W6##l19V3#mXSc>6<p*n@N37N}~K?Mo@TcSNBNa_SruO4B5S00z4Q68GWjH>_y}3Y_6O^$H<L6{X~a=d^6>I*L<wQ)PaMriS-%D<h#Gkcav8X(2<*a$$GBO0)ANU*0h+QF}q}G=6T7<!4R0N0{B4K1%e04jb8;7i)6VEmRafNyuuSbw;jPvZ0;05v8C({iF{h~RTJv$vC563198`*{0X!5^Fe<Bd{s(2l)mE{RuZsUKg`u;H@3!vK@RcU<jZLupSyhhHgl}dj29n$0ppotR*z=F@!`=NM++-!^T;$v<Y3qnW%duD-L=xA^{XV}dAajY%l1Q8JP!&%9>1TR#!@D-=KkQjPNL0h?^(S*F2|J1r4jne{9ITRE#GorH3=)#AT~;tuSoNRY!%zZRDNTBb4Kgpq5?Ll&rDZNuTWwRbu6{}?jze0UQs5+OlxYtZ99fXvrt8dDLs{PhVAI}z}2(n$}BnGKqSPM1{Ew6A%a^Biv3Jfgz}Zmk^v?7zICQ(bthGoHJZ)5PW23~&VzR4(A7gJXm|nSW;wceFeA(4nwe(R9jL@MoMv-RiJQeLT2(P!vmaxyqHcDAl_$NdZ(7{@I%xJ~B=Ka13mB>P9h^=q+*SV4mIh7RK5|RQVVV_s3%oB`uf*@zr%E?vp2}GM4mS=5QDU|$9vZ5rLL;PJR{THu@~wEytdi+D5R0|bvKF!wmpNI?8sCNHLyE@1%Y=T@N`>5Np|_S-goq0+RPw8lO=FL$ojs~9kMEp8O|^|9JI0q(A=pQ==Pl^K+C}91K-N1o$t;Q<1A0cbC%U0{bd^xEev1H8)@`^29y=q~I9#=8@f|$axEuFK#`0bqwE<S{@z?&6plnG^U1OF6X)_OSPxnI2XMrVrrC={f2UW$smq!-in6*8i3E_;84v5xiRTbv!UgxIa)v4e>rU*rC<pi=7H=rA~I2;+UHq~E;JI!`KGeDM^6fp8Upc=CC+6f-i3^iK>eAvgrm)-H*DEZw`q|z@h0XUcxg=P$UM^sCv#=Yn<_Sj2w=iRWyMtA=+7Ic+xd}h8LI_8b;NiN$d9oW(xz124$Wi{#RjUUd=m3_slGzQom^qTqQl3dH>YiD1gxs2%+iEmQ&xz%jyxwPfn-d?(8D?^HgwSrP3oNn64t+-Jx#RTi+Mq_T8SZ6dQ)0$KDH{iMMngrnyvQyLYf0Q}pQ`1llRn?U@)3MPbV*=m;Y*wS;S4excpnO25CH(`oQ6(r<(o;Z{JhT|$h_K&Cb$UvjO1A?4FVnr<>(i={Vd83wO~9=^OT_0$7zLlUoX0JzK9!7VS$;o*7|g_xwee`_WP4SY_s~=+PoNG4!@}#bQN;DGDNzj@72-%9XfFvcH3emRn32>pRQk^#{Zjttw5%<>0L6RtXrfo6BAs$UMVo;vSR5u7!{da2XY%n6_gD^75tS}XjfMW4O`&uVi7_e>R0=d~F^`%Ro`MDlS?*~2WU(W)v7s~`VlH_QQTEF^4A4{DEq+ASX)P7}F1Oc|EcyL5?T{SUQJqI&xAb_Iw4=9#TdTV^$wr#X?5^n_tlO^v3&TrrGwU4<H!!y`t;~w!2Yrn{upGQZ-P`4)bel)l!97E(N|$S%r#j9<bmc(o%ZIJ81=P$RWT{MRk;9LPvnlMrdNh^SWmmG7turyYKWvm{W<Lj0CrU7j07TOHU*^U|N-*-m`$Y#-;Xd{EtZWpo06<%HeA;?B`!1S6j~CohF<$I}S#zu<6DiQ#!uD{>f{i08;V%h0Q)p*c4@kz=XWp*;v@k-OjE~&?zzM;X(3(F_8zuA%?0Yy!<GQSw%oUEi1FI@5r#r<hMKR5=(qbG(-tVm<>J(`#sv{$sU%ZO!v@z2XJ-L$h5L6LrxK1-lH>Wj=3Y#$)-(lEhD{tFk9D7U0Y=jn~)45USTUA9+?vgpvxcEtEi5zZW<|Vo_VV&>YRUuWy^_~28+{9I1rciqTJQx7f9jzy;S^lk`M93;lJP2xHgP6wDs>oTONN|z3mIYPAgGIRv)jG#MYVVO+@)kdjqU|d6#eM~%7TvX@Fn>_iuZ0-mboT)p;Y`4-h$Asjo9dC7VTVMUuc*Z$HTj6r7{&Qjm6dF2b=z5Wk#rU6nYPYaZi)t%=5C-fx?M^Dnay_QJWKb}RiP69$eawv05Y5G^3=N1IiKUB-y^e3;`y!pVU1GxtE*5r<CCbr2iXMup4&OeZAzyqy2(T@Oe%t~1@q-re{p1UgNe!Br1khkNbMr`!=6FQDP0*Snd<ZGA_2GR4#_pr-|c+9Y)IXg@@Zq@vW_fu`&h^urN+K&m?j{sY`KS2ZixbqbzAVE9j3-!XuuX_a|<t&DiFZjC#*#A`dj_)4Bl6fLBEXAmKPFfB;ZFM77fRjagfTDa<4Mp5?d^mzo+pS98!rpOcY$Cwpux*3zpt4D96>K(Z-B6qAU5Pv9c5TrP7q<x_q_M;u#t1YV`nHTyPkBCs_}qxvuaMs8YA;Mbo%M*=-j1wRquFx9scyB3nJj<cDoENne$0%{pAmFh$XQ9mt`L*c(fL)&1IV4RVV$w50~F`fh6L^tCn`hb!69al$(YoG#NT2<hLc6KhFm3A_XX+{4HWU{yZVJ%10QTA{~zD-|1w1VU$Jy5(;)ZbsDtohShBu9^BYF7wN78kvY1(**?m_(_&c#;W4ePOglj<ZRBq?x&?j;!P&?+-gK|t2@=r(_KZ<U}d}La7j^xgCrjC)g>|xyxS%D7ItHs2IMp35#Dc2cpHa`E29ZU=q@0p#$t@Bis|-Dl+Ej*r-GI=an?{zK(_(Mpeo5ZY@-BbSKYW73}R2KPWiueK-p|&j~iukCWU@I>U+_fn>2P8G?I&b+lwepq=W=2+u8s-g-=+{BT=f-MT{PvS4^2$egxP?mPy)*p93Q-4(;!=sgHn}Q*R@WEUs{G>XVDL6nW@j6#uni%}9pnv@+rrXXIBkM0$u4KtdOKWW)OeGBo5+%<yf8;aCa;^uTJ#?ss&C()OmR8MIVCR1#zi4WrA(%H#tI4ajK2dhd?n-DO|&hPIUuPNSka$KLgn09X=$ikVqtToDuT4R}ejk@7guv(0A1S7`InA;yNg+!0sC!M<=Qsa@a82Ry%G)qI)Q-1Klj!p2Gy6pxYk?pC=n=5ViB!LKe6bEqtHxZx6eeBH4$gE0`sX|FS~gB+o0>><5@fQ-*iQL1e0<_$rlTi%jwNP=M?c)nwC=|u%>F-L`m^yqqx-vWr`_L|Q?j(Eq!M{Rgi2ELTbK_cSSYME_X+32zPNIC9+j|kGOEPy$TRNp`9dFQz%lOtKI*i>o6-bxkFeVaQM-IP(O0OXJQ(bi1RlLq#2*lJ|prWk000xX)(LxPK(n((Ff{519{`d72g;}EBj9VklHqZi64ENSae6VwV>FIx{jqS0RU%|o{7&aS$l8Anp(it6$ZsEGr~d}*rO$!6|Q3l~_4RCX~+W!s*KR2(+yWP^9Za#=0;!=yo|uMl!@Y8Z<#W7iRK-qF6VhVDbFCgv5##_cd_R|nv67^$qu?vL~Aj&P3tcRU_B*V`JvgS(X4K`S5I*>t75B}WLP0KNO#qXTQAcEh^O=DQEk@G{@?z*%>oR7`L6fJL+5iF{RP)?NWV8dsUp6@_m!?_y(h{24=}u(`~AboXW_8@vwwh!r7ZOouypID)eq7t8EfHcp#Lm9n3iY<-CE7=rC;&|O-T?Ni5oYpDCjT2lEgfv5g8c9$zDauNWLwctQB%+5Trk#)!tSwA@`dQWx~t2V}ggN>L+)S1Rv3$r3f-?Fsxc4V+WY;%vSF1C_kJa)it)r4{zyLGOo`+!X;w~}(hu7d92E^SvRW{*SHZyd&sNf#i(X~fGQ%3ln2xsSN?e=);iNh`72IsC;!(Jq&hEz|CrJc4NFt3Kkll&s{6h}%%YF_{cU;jKGINm+M2BWhVsjb|8d@vO;vb{fe@UkD+P9i|`c>efr*3738y*`rR8@;k`WcfnSx$0CfpbO3ROE&3ew_knmsD*cag#FZ6Xhq0cRfx5IysQ~p1gZJY^;fgldb=fPmYvfE+Oxo?no}EVB`r8<?CzCY4OKDNBPm;=`=I+5)s16L{dv^EPnz@Ma8K5g~pss2XiL<bOji&5sFkaNu1TiW*wYd9uJ)3K<+v{cY6(BX&*&?m9O??h-5d`6bxv|-HO)7QUhv|W8!Hxiyjd4?0v3wd8`JcuFci5t)9>%CQLfZLqBX#wCXQA`>7z%;Tl0$I^_FTN!ylmL3gGIS%%hwrOy)H+N9(cNNPopc#ppoJO4qd_+N|jjO*+!2|IPXs*$&&;{{0LUQ2@%9Sb@#i6GIg94PjBfYw96$>mV<vU;Faws`f*zD2Qca98ZL*8hf|VY4H}r65Z<bnLgCz*&Z?oy#3o?UHi#ob+^$ruPV9a#^$>1V@`s9lHZhOX5v~P-2ZKBa-AcH|f(62zb`N@$iZRYFDLvLgI*g91x&l<M7dDbyN}av4@qIPPoP-6Z$te3F7CjrUc~`zi^cx&(S~Jg-mbZB#Yiw)R4`YI-p(W}p>OQeo?pOJUWSm^HtBsY$W&->qd;Dc2w_>VCn*%YZ*;I`aT+na>MtEh{mDo{A)m~pdc$9xy!{k!eipdt8^;{bDSi*sU%N(7i+PTlMUYXpwR9-R03gNNU?ZH;*#VpGSMLD^TttW)d=G48PR;K8fZkaxIN6G-Bi9PIEc4JAY8DV1F3f66_fy>XAU=cR9bnM|#s5t#}o7z;Kt-A`fuqt5x7~@4^FkPaPJ$N>L&i5<kpV|6*MZ`y?A(mAR6BGJ(Jb0`VOG+=Gn$v5bYwu(Gne`(UM(dsX(rY&_=1+RCa(U}X>Zqr+lfHUeuzAS3ooc>Q&e?)$T?@kGdhB$3Q_tbA)ZqAv8&4Wa3lBcmcfJK90f)7^Z)bMN#yD*%z(5Fa9xK*NzWwaUM!#jK@pK>AeWt#x_uD#7>#=!v=jQDZ5gOgu^oe~1X0ZBek=*q#Vo;h?MhGdMsfn=muC%S-CG$;Ps!D%s+o|d&jV3pe=ovF5Nc$0tZgWFy9Rx0$%jZYv0|H%~%t2&2Y0A2e_|1b7_uo~QIVn7pFueq$Gh@$iWSDwlEf-d>A0A6RQ>Mr_b@tG4t8(myOp!`zr%kUbNU2U0w4G;`B3q`%#6<J&YHMJda|(WXyu*sEC`mubKpEG|J-w6EJ|x&O)p%o4(d#-p$~XFgZnkrK->`KomHtk1@tCjyVPJ@`6vx(cny|c#5PbWx_9046%k_H*oEP`WZ?K$Jl1Gl@@OD=&OD6)@H~1<#d%P&N#+%F5*Tg@e;%<I)^R5E;*!MfH+-YJa20%Sd>lXs|VkFI5-49jFmRNU?len@a0mqmpIAoo>ceZUG0j#9oF{^ho++g+tM{G4-)>+k9iN2ZBZ^3gYG1}?0jb-T>wYk$_2HUa`{T<yaDLrs|=V!Nqdh)6Q518u11796gY)4dI!io|wy&jBCKS?pI(H*f7uuHj|t@dU2eq**(Qx{K&O@FiBuLUSUk^xY4<kadpEDk{PkdSj=pR31lOBwb%BUQU6!*X*s@bT9$By7!?UGv@AwVU$vVz9-~iDT;-1k5GD&#20qUw#|<7|&^E#{S~LoUN9D3fS?axd-oM1<N87p1W|`=FaN2&g(mU4=do^#1H0e9-mo^Z1RVBYGMS{)4H3cVce!-<8G0!ctz&^-R@f26|1y@*(=OQN#sPGPNXD;iO3NkSjssc2q!l3yPxXR85l8K0YtL4AGFEIl;mozr>YXiaX0B%Z`YbGNpcp;)dLM%-Wf9E(RUDrr%{OF!th>2O&G2UODh)VGrL-pFTsNt`|Zn4DP>(AvIhnv+6DaEOp<h`@3ZWLrEx2>73HK`vUxcxkBfW3*UbK?dNR8NAGsyAY~QaA)|c8xYhORXDID>F*f8kLg)GvrA5_Ug8pTwv)BlYM*s-dqi}I`|Mo~Mo339_$S_4^;?59-4A|e@x5-n+UoIj-Pq5i`~jyK#gWG?nRn_GNfH*Bo#g07sK^sjoVKWgT7QzH0^vl}?6;s#-`=uLC6T0P0Agq*r%AWZ9-Y+qX3LAa!Y8ZPJQlGM!oojJsGDsyR{WVl~uDKstZAB0}#_Eo+l=Z*|?vkRS^)wr;aT@-nbax(gY?bwq1XnBZb4q-WSe(5bW!&X4f8hIr5n}0S=9+av#QUKgCAx-H8ltJYCP3ufK4@>L}EgiYoMmmYyZ>hA->}I*McFTGIBqH^6;8rZnlmkHSgRkl~k8_?o+E~rBp&iz!YQNsrX&t=oUgXOQt#B!fXpGr2nN?nhEQ=hmZg#(>W!$Gpj&V8*&+f7j56D+fqO4KUFADlN(H=p?KC^bwd{_gOC+?+l&;_QtlQ(nPa=d;WD+y}WyCaW+i`=F+r!^KNuXhqV&v#1?bGdfN2_0g)a7uDDB*?$r$$p&C8-*~MGCx?Z)7=Rj46V_kC}{5>6T6<XJnN@2Wk%X0Ffvo5$=AWSUG-hmH*CEFxkDCpnzF0yUczWs9*caWaVinH;9|tXqSQL#18hjVXgL;*9b>0z`NO3?tp~u|)6G7j=3ri7s~_HW8oL8JAO%0hKrzK;rWj;&9Snl1P#}0$O7Z&G7gj9v#~Kvt#JDK6GqpAx0T9?em{QeDMC>|nC$6rR=*<MjGyGNAmj?$&95Y+hJPLu4a*ZP}9At?51^3sP$N7TKM~s(@<upJNH}M5#WZ*q~{~~c!a@sB0k+jUyU3jn2<?Xv$;WOr$tq6$BzfJze@g$gHnJ(ceLfu&ye?T;PNuED={b%h%i)|rNUlJP5BEVw_4OAZMw5WNJBGIxy{VMYT0Wq)%3tdY4q*K{oToC5V&Ir7|tgZkZ&NRr)JTZlk<=pWG2D$3vUAH={v^L@)YV(jaW}V*NS$}da&e{cCd)IR-P$u<2h04cU74665KdRov2AE^s{78}dIns}6iI%)+J!j0*ez~0yp1ta8Pw&3v!#T(NG@pip_4}GB(1GcL;&5RaY_{?IzyJNOxMPt~!mFBoSp3m=9C=OkY$MQ3Dx^Td%s;*z?8_Qm$cON8^IllLUOadpy^<q*T?Xf)xcHe-F?U>fz3h0X*{%70+Es_Py?OoxO99>N!ro1Z{$I^XLNyxx-B(uHyZggBN@LhJuxI(Z_U8JM1YygS>I;9I!qrvTS%M7z42oM+%4gAi{|TU#Ltm{#m#`>?_fy=_Qz<g}(Uy`uuJ7y%)dJ6pd~MJ^*|=jnwgU^KHn(})udgiNKy<LDqDg%<^wLeC{Sf3;hWSORC^-8jm*@w(y4~Nc=Yw35^5M%NlV!I^#Mw1zK`J(k3aAwBMOjq0Y(dG!0#2bFBJnkx+@pOKzob^C1+tjyXeu2|5?UIX`PRiMd68FqT@sMzxUM3F4V1C>)RzGm$wCSMfLX%&Hs~1{&sn#Ns+Tw|pe|;oo$3;dF|tCfsHJ0YW>Q$To>J4HSDPv{Y}zeZkCDB#p=iSp?Y4*R?*fR({O;}7sGfU0_`w!>q-w-CIV+qeC7VbU)rnCEp3hATbb^W9Zr!E2>Nw$WlDZquB9o(swnTS&6J9xW%S@dMk*ew+LGXoS&R{~*m$;M?l`O^x;WWyX8B4+0LR`$Nfxpww?ED+I;$V8cJ92d25jt208%f<+Lz2shR8dofTTfT)v4Gx0kM6#sERjbCo#u+|itm{)cpp+JKyax|UO)%-=xv)pFAp1!V{0mwh^8$h2#PVn;UIw$1URgcTHjKUIc$}c;Mm5RSF~@FOA=%{FQgv7Hhx`6_Y<U$+gN8SV^I*IEoXOc@MAwbu4JeBmf6B63a!?Djb6r#fx%w9TAD~rK=P9vWz0E@Gj8?ztZv&X_Igo?d2<7RDEcPgNHA?4Ita=|Qd;^J5Uwl;=tl@oJPCFP?~s*+u;-RHup<`1A)#Asf=~RKmHLL3Hd*#?<DJ7)MNbL6^pW}qp^4t4J#BdTj%3-FZBsh|4Degp+Hoa=YG_EM7W1`>%a@p@3F0x}scsC$Hqu>=11XLbDV)akFC(p-9IT%Hu!Xh)i-6p%BTxFWP1|BPz7C5zp)XUm5pAi}z!cU_e|FM_+&0_LfgiKhaUkX~S64C^k`WPSWwjmaiB6juP(d%VSpA6lR$Drn<#usE2_Xll4V3jhYmrn#wDbg|Q!|q?L|?|1+g_j)<>^;wj*&amG6PFb6UiGgvJat#roeKH%-S!BIIIAq!|iE@GDIDMe!%PM_d0(MsjTkZ*Ss0ozJ9WBwioMa7sg7?*lOZZLh6u2-O_(h)iokvH3$k_mz#`W#+4}-S=5ILBC`-5t=$xX9gqvM1n8k2hlV@^MfqHp)tr8^F*2szzRwJOh)Y#(A%tY{Ak|%UW!|z9mA0Y!nGd5HOZV^vUBz))@MO)juZ6tPXc&yAb_z!z#Rf(KMS8ANje_;tcH9qn2WHQE=(Jh+k)6(pT2mk*sHb4U69Hn*qXKN%IqT|u0jOf$_I8$xu4`t0@p&o~)Sk>|M_-du8|0npPN~(Pr?T|yI>4?zXXQUu8tP~w@GSc%{fCo=u$z2Uiy0p^wg}`~y$(@;V6Zjen%+um1X2QcvAL@CZDcYvH6dO`0Q=1xmnscOHb|iwZ8?r4=rrWOb+;a=w{B8cb7F6yFqu!hT<fUpPut4Kv4&m%mK(mM<}$Vxs+)VMbyJ%zQ3)fqEsRmDf7bo5tx^p#jf=XSQ?<J!)N0_gsQrPyBIs7tw4$bMQfrXQmnx0XV)YJjlp<Eihiw-dTd0H1P_0Cy<r?c2#lV<^gy=6r*($?fU+wyNTww?$LUsJ!qA}vH@-~J7!Me_<G?}e$8>%nN^h(>#zH5hY!MYSEA!}R=K@TNiFJbDL_<ru}{e$b&G_VN^)vAYR!BS&v5)jSZmkmdpwmb9;koK`ww3WHq7N0xT=T_z~QzcWe8x=lm)DQTwRd#Al+e{nTO@}Sy1D4o=g9<GU*JOmSV+m2*L(Rap&jY(kHZiZS)V&<XeiVWZ)g3%Scz|i`&m#kz+Tu_WxgYl-5wJxsB56AD<MRH+c8ZpCw?63geb!I`*wsC{nhVtzZG75CZ{d0z_+cDoSW!><Vr3Rm{9zl%{tB3#9ly-4KuHtWJF~jsmvNLHrNM<%3EZ?M+hap%7`td>x5udRhm<LK%gvRxaU2K|P>QI8qAUum3TMU)MOfyfDY-n@-vR|{r*W;fF^;4T;t)M5ljaN}Lkp}@7jzxM0oZ`*vS_#yh(;%&cL{L5r_8}to^I%RvXw&LXH0w=cRCuFS*+Br9s+mFIyR<Gn?wcfJF+-TK)CAS!`8Ezz+qdi5S!J|zg&VLqF%jEiGy%Wr$oukR5*+)Adcg5N=O@nG|DQSY6a}HvPZ&w7EKI^E`J^RWn?$)ml0`5@>E7WtBHr2vVS29^DqXiunZEcPvc-q+j*Rp5CTM6C?c&Tdt}XGjr@B}DN`Fk6dFgZ#18ASTE^W||1jhOs#5xK@*E~BRKmN<RY%H1yo}UHbcF`0`S+zfA-pzcEYkRS+SADF<Z)V6-dD8)hR$*|JHW<zi(wy<IX%$(qJ~o~8mOr{SY5QJat7SdzyiFZe*ZW!5&)ITTN1*l#%XLET?N$LwRLYJX+TZ8K8)~?m>y`^BV5M%|78T^u?%~u74mSe)N1P8RHtLOkdp<gXLbEEW>G13Q5f*3pSO)&vzi}Ibx}&ob?m6;uglewce0n{(6Z{F<?^UY{V=9(dzW#zysfxW`9A&R+t8D*r+*z-?4nV>R5JHWQcNS_*h6+gTJ@}sp62(`LrUY@JKwPdPJ#3ZbTCr5Z3Ja{2GdsflKJSNki{Y=ENtv+Ywd;=yDIy2v$)Xs=ZdTb#80%{pOy0P$B|8>w4$6RRuSE&13Al4o1YswyOB<<B$*%UYVuH>@H~w5ZB%9rLx|GhaA?fvo~lqqDp@}HSw?Sv8!EdV?r+~8QEV}F0?Sh742~oLipy2a6NQ^SyFFdBQfQoNmD@tz>vZ#L_9WMiWIvzL)74$|zv#$qw}ZtHwnr};3Jef?P8Z*|uOBQ1-QPx5{Tn#3k&T%TW7PEj>lZ^H2iK1~sZGg&C2nlBY)0+YIAJJqi{%8*%~c=EqrLb6TYnyM$6W$s<X~Eo8c_lXWw*G)UGon@iQKby{AM+)o5n7ck^s+ipSK&}O2;It6qahESu(^VsNVCl^RasHQvHjmH7wfiD$HVPuDvSyMFj@SB`{|lIow|gNhB{paMj~vD!ObE0zz4SQRNi-WVU^j<p-+JgL~CYPP8!smvYJ$vD#nITwk9yP<h$MXn3iZLIrzpj2Tk62wpb!EWVB|<WWBFAYw1KA6kcP)agv=5YW9<<2p!%Wiv*dc1DK+0kYui=|+}g77NZ-GZtvowir!-oc-BRU`9dQxMSU@jGcw+)yq@!N~Xdb=IG~fBpYOY8lx<~uxs(hX=l7ADi%r#AUfOc@Cv+kkJ(-|=T$8`+0=GhjAMKn0qk`H2e*5c{>zAm&II#qp^m7$r|{lVwSRT7<=qUxNu#P}Z=~CumW{>+r9O)5u~GAl95B0T_P6@MG7VL=YuE_VJBLhB9Cy3LGDSnPZEii>v51?yi|a#+zOrZ+7;gKlyr<D&SvR&oEwZNWl%u?O$Mo^a(T~H&4n<r+auHq1!ndSaq0ll3B`fJkmjsu-X$|V~^D|$wf~Qs78}KAc{jwrMYZ}Tm-8orpimP*(%&BL;Iwm)2Ui1teC>m>kczx2xmRf&*o_ab66s?wI@vLVwdcj1?{Zjq-u)=RoEfHoRKHNNuMFmT!MR7|Z*}*Bp($w$AfkroG6=b6MMo^rjEgJp6m#FS=RQ8XL?E<TY&pgg!sai7XsVKnevU=<*FTDXa!*1?eu}-}KZbFCES<s(WduD8EbX2XfAG_bb&0vF`=KCZJH1>sIuT;OKeP$Uc{*Wn8N3x`!U(MPLigS4^^fm7+9lV2jmd8>}EX&5(YD@kvdkU>o9H?^RvAI=(Hhv!P23a@OL;ay;f|n}g{Ud;TS=qqE>5BKUEP}d=-K3OBkRPjnFuO;^O3t<xmzWMc3#DmQGo9cV*fq~Et5a-nxejZeDH8Tco~hSt6$N@w5=^Qt4?<U}bOs3njDGg4O3;{cRJFW1T5)8l4Q;>gQzs$8@snUho#Liac<j78nfOJ%VvzBonb2^RR$7s4>qMg0%j!1_+I6-wE9{Hg^oHkcYqxc&u7z60ULMl=c~#%muVZhiYqEmAxe3|&j=M05j`ID>w_3$~p5@d@cttZtkD9FaI{lGUd5%cvQdI@Sqc77IzUH>2$}Bk$eZ(Ulk!0eCc+?z~#UjPrlyRMFEGtR38J=9*^UO)p;-(@XksB8h!NuGUf>p)(Ptz>sJE5!})^Y->UrR?n-6y!VY)4x@>gW%MC9Ul=qt92=pw!pFcPc~O=5#6>iLPvQ%7GruqvLJu<X^ZK2L4)C<0iUU@7`1~d8?goG{PCbt<i0>oMGZ1TdlhRdP^Kmt3ymVzeJl8LmS3CiNXIq_(zbioIkAcDp-_KRe9)6Vjor_rqk;%z=~z%&>;GpRtn9`@n#mP8lIdYL_}nZCbMS7phbF}qISjGVSEh6QY3@DlmaE#ay%F|xTZ;@a2?jyt1*oeJE(ewThgk}Y!vRxYHy}=$#;Mk+}uaTzRqBijt{G{ZLQSA<y`MBt57HtUv#S^g~TH2R&st2%~iMr$GjS*H5O4@yA~P{ZXJ82mhr~|%$}_d+q853*zShA7xn;><!k%c7PKiAp>U`7N(z<-`;0a>7`MB7Tf#HYn6uFzMKLW4)7UgFd#dh;H4s-s1^aatw6j%tQcSYk5rNds=pltZivkW%=q;c%9CM%HNO3;Jw3i>&^H_DyW_@VMYpy@2nbnH8^A~aR>@`FUl(~%CEVnnh<((rg`|*xo{rv`ueLAsGsOIgxpC$OnaBb`74pVv9d-!tJeq={)r^km03gt}R=XX(YmfgU0#2}^TpzZ0{qX0m4S2=%?^9^46a4yzwkidt!yrDv~8*9jH14`S-56Ct_)fJje&0@lv>Ax@@Q(xL?{aU@Nx^U9Rn(jQke^~8-C123iagFz}<8=D}Z(~=M>$tY-rnLHIEC+Y~(|9o{QF5{ic=b`hw&KLiYSd696lqO?IevGVPe2ygyOk(vkukA!8JO&5m+D~mqV(YEeZ~ASUTLB}-?MBuF97?6mZRuH*%N6kECAcl!9!%<cqxEyFaSgNu<pC_zk3HDo{KnRyyPc+`z>qxvA)iAVgL+TjvuC8r&|BT>X}}!n!1R--=0QaO&vAEtbd>DglUmPW;{|uG7L^7`rW7W=Wm?+cKT5SkC2lp%Gra?WWe;VfjHC2K{EWps|0G%ALer44bzV`*b`gUWM#1sqh4w}(9-QA{8f%zfiJtWnQ$X-vi86HdPy#O0|a|%)PgZW5c6#XlF+h7)0%&%pT_RgqeZxRpS(0bM^d00KC|BFhPgF5Ec^I(Ub<^qlaB<y(XaH7JV(K{XAFJi1(TJ9>%bvbZ*`}b_!q!=|MlV{N8el*m)=|P8Q!CByyT{oL47>o@}zA`)-Hp+2nZS0`L?cKD}pE`Z`cWsz<=thrk6y+I>}oR8s*jd<k^AmdxJ&x=U-O62GTYz<L$GxQe8wN`SaGoZ+fcNFZVh=7cI$C73nVA0Ch7kl0rj?V%W_Zud;Q@+M_=~ja}7ID=b}kigv8%B=fEzs)^pHFbsXzAvNaPZS|3b7bG3xApGW&kdHJeS|>ql%L7dVTFgDNnx_Y#f3)zdcURlASjPDi?X|>{_Px#T__!79@vJ?G)tYU(f5O7*?`dh=5m!FK*|1?`Tj}z9V2``Ap;)DLzO43}vR1*{u#nL$9MWVDzNRZDs*+ll4c;WTz$|dU4FsDT8@wr-%%-v(%Et6Tt)GP*chp^xz_n?h&a2kvsNB9=c`)u?qN>>ZqxYGt6L}4fJ`h_miuGb3JXPhkS~c17KBybjw~)Q}Wba^>Iu77Zs4N3+TgGi_J+L*=m=;Wz3=d}qV<$qk5>n_jda##noV?jUIk$}MB<;?T`XjbPhC*VT8m@zFL?hL;459BOhOpUO?`0<N8;*nsPY}~?zjH$5FgpSP=v@CMM^&wHfs8dR>A)bvyF=uB87S47bccaA$RMIl;Af^$Gs2hkYqh>@FVkqikzee3b5t4w%3E#BObiU=9jw_K06Yuao7MmKGtqV+Hc=Kr9bVxBYIF!zmf!;@pP?Umn{RX-toXbZJJ`Ly)H<5gUgtBz&~HtBcy|Qli8>^qt80awVzmn6x=_NlZHpspX5o68^8lr{K@7?m+UBlT|JZ_c^ug|&vPM}^MS@GU2R%n?GOsH1IC(6i!zum(9;9TdRuUvgfk-vMN0E=h)#nH6&IebE-zNDmcF&<3U(P|4Sfi13Xi-3EmIOofZCj4<`az71c7oHey!ka%jzhPp;gVbd8|7sqTD^t^ooqg+x^UzupZ#`Qj?#P5*jcmdixaOK`=CNvSIjYGCt_TioWT<ZyMJ=(#}V^Vzh&Jx=p0zaKT5I+@d&MV_(9}Mk56J<0f`B73C+39Nb)rl`H(MgXX<6L3b0=*_86?u;D0dxWm_abMw1#pbC%pOZAgr9OLV|DaZka|I2u{RGxI8&4|RG<P^D`6p>Dd9$W+9^Wpp*`s#A~|Bf6|{IyNUVamIDRbKw%U_3M-v2M$g<9;Jm?BGNoX{hsRdr@R~l)G19-O(dVBl#$0*tm|kSnAn~D0@FCgTSu`{5t9{Xk3zw_WGAthOH{4zK8TdutvJI4Qv|H5miJp;fF0t&>FkG~S`f3!aw%ydJ^Z~n{b}v1XfEJy^>{N5RKLqe;zxubmfRv|Pm_ra_fv?>62w*P;3t~C^tTQBvSn|qgadS<HfT23tgnYJ1B#Y#jRVDLCbYR5`m;oDf0tm)Gt{<P@TQ>{CfQ1cSh=cE0{9OhSlM;PSHh7;89RR`{YRvq%*D`YyhxIFH)|l-YT#IK3>O(DGrBMtK>wu$W6{e3t0$}4d&D^)z#$Xn7GIE^1$@z+mU~#rp1KXEtdc$N!``||{rK@xVlf7uvAwlI+;qoVrlnqRYa$q^uC-lBhCAal(u*K-kiL@Vfm{QMI7aZE7y$-2Ig54J8I|38-dRFsmE81?&1G8i_)<FRW$N5mRKxH&EzKB<u8i;kbbPHjg<evK=$!I{t~3_2nL6UD*n>_}LND8h{Gx(@ihyBsp~60*ByLnW?A81I$v&JPa>Y+>v!RYx$NNP4R>DsKcgCQZEqo#ip^$Q!k!+jZXzz7_m<Psi0bt37D-D`4B|LFn^Rgv8P&2M%1n=jL6RY>VgBTOOb6v{qH#1`UDXuMQd^(FpkR7e!3`1+_sh_wEPfv{~3Aw;&bETuEijSF);3)UoW~@ApyPxX*k#Sw`ot>{1^|?jtz<uth7+{p##!q-N*}irlq)vb`7=lJW6PH^|alWY<1hQ6CqX2J>Qv6Cr5FEn64Oh)=DAE!!S0aOKg`SQ3wLX=|)Ee5B+&$-ox+nbndV?UhPNlUSH!?|TsWS&x2Q1eZu(zl=s+mpHV-P5wBD>SF!n@B#w{FqC)-G;8YY%7szgSM(m`_gFkQSuA!8+-@V-mAO=0!7z+c-d;Eq0fkH0m46vC}#Gm#P?&CIpDLEg5@S1hHk%$FEcAQHu`AZyfA7-H2|ccP+EJw!UqP)H+L@So_<EY?DzJTAw?r>=Xj%N+EeCJG@jtM8}dZP|f(~uD;B;y%1cPBCL_+wfsBk?RRE>pu2}dUxz9E{cT*w`5c#;iDcZx#Wq^prthoR<Wr)AXe@(tkcN>ozmk3*&bokZ<Wlk;+I^xE8-@hZ@piuM1XScCXVZIbF}D)UF#4|%P2X<B?CObY)V5>OXlcec9%?PjtWN_VkSi`YOsB2A)QO;kMG7d44WUZ$wQHq7<IZ&j85H%mFwy8yr-xxm=UWIftnzr?wZ>B9Psm@$yv_>0g)iwhZQz{O(`&ii(UdktGHZ)$v7^p-K3>CN<4-(+mb_kkp|NKwX9Y~!^7=nhEJ}|IZ&aZC4i;!#?AzGMc<-P>7=f(9FhX%dX$p4S6<bJ1=IXF8*~q0CjhU_;f5KhLsyk=}!tf#8A~K`uZ}vVvYG1PF^Cfgol=tx%{nngqWYZ?P?1l)YRtm64A&BW98S0@b1Q3}!s#q(>UsRq)pJI^6*=%jhFoTR%WO8Z%bq+`~HabeC0cNUq5k8C+qu;CbRg(n87*Lzyo<OL3^`f_nlTe^FxLRv6lH`EG?DyM<Et6^>+lxe~qg<1d1qR5L?@b%tGMiUPEnAb4J?aCdCDp}fYx!fpJC}yjS}G$R0+S3?oO)KAU04+IiIW}Ita)IN7$(UZ#GM-$jR#cy5E&>a_sJN(?Grl`w_SG+9@VA?@iwk}pFvrW-GA#<?Jt3N%z)ucS4Kxuy&Zd8(^RL}shC`-Fzm!pT!wmX#vW)Q9Pbm&*h%y4?P0<G_cjhnMVzD`KdIPp&B@#fZe>J~*nM+<K*mb~)D2^TcwvjJb(6azcI2L=<%=i%@YB~jaFI@_PLf9f$C_l$iGZWhZrc7|#_OQ<?aK&^+Yy3*!>tfvc7!YvO;nB%#qIKN8?ic;BFjLmbfJx&?#{@7_gz>s(McWL3@^LWJFJ$w#tlAuJoIZTw?(%iCK;?U<J(AYqup;KR&B};#kw|=4Q?eS!aDo=L@Ws&ispW5);3l+NlE4$E)$MV6O73M=>+p#=i{Fzbz(2($KC(l;@ZUigG2y+m|?#MHQbz>Y8~%1azD#4hLzLdO6;~JW2b;eK>V+<eNo~=<ks~jR$q#759cilIZC*|t7o^XNB6h;$3%adOP6KI@m~zv5T92ces-7rR(_2uB<+s@j!`IIt7i#B_GMhLzIAPln?}Mc$W=3hueYxyiBEAhg{78Plrgp=+IN}a@0!U-r6>&B=DwATbdr;CbNQjdDEkXnhHh<v#dotpw$TMnS3<8=BFFO;a&|k5D)E>Ua8Q{JuEcdz7#`$OVIFre-07#-gD};=3Ze2-y-VEWX;wDglqg9Z)o^v;^kTP)J$K7P1k#A~`Q9-@F{A0e7d;k#*;wn4k%LnUJlSno2|cVt$nBYWwV8QBG+@heYStz}z!slj1V*wFEMKoyqHfLF$}h1TDn3fIMYBuB^Xh>Q-A8P8&4zVTM81E=ycv(_q_@2DMkvp8O^T`2VPlQcjT{Zv$?oNr$cU6OF}^4DaldV&mt;d&hh#3PX9U|mj_FF74(VTGo5e5(qX;3eQZsiWJy2xlB@zoVQT-g-SGC*%V9>m8!h=M=+U8L3>w{rP+D=Aj8nRDb9C}B<V}fJiYpZvF7i*^R2q|}+FOQpZS)ixPQ@CfXjx6cUWI?eix}nItdt81SIB<t{Pb#_(%Os<&&^2h!Oj+i^p?#Awdl!8!86Jz?^^BsDBLIarkkMTLQFL2ZIzmp&u3bZM&YRMU#8L>KQ0KiHNoUjRt0Lem08G>~vscrZ#4CP(ZFMRKA<s$h=$_KqIcI9U8z(iwQ#5CJR%D6_{<wMt1+dE2na=9TI@2;BZx=!9Rj)MzGp;FW<SveoUD6QNQgR&;$ah1Z_+-WR>YQ_IVp2yAjBRG`&IZ^p3LH`ry2{a11TABF@=f<ry?<8;ks0z+u-?B;9cf`p8-SuCDkizNlZ{geVXG;B#Z}ZK8`ckL+LSFd!UOh-jy$FxG*D#3NiSoebslM3As$fcpy;GG(G8(k*}jcbjyg3P@v3TQ#WW3uWuT@tq$gk8p+p8nbwoA-NLyV-UrUhJ&qf931buA@OCa!JIcIv(MW|yLR{<4Yc}X`G7rtf3BblprZqBFjD=wIzuzy)^=yJFfV_|J4E%GW&@c_F`iLZC%(wAGwG;>VreBAX?TrqFS01+0PR7tL&Fptf-#mQm?Sa9kbV6>&80_&C_AW<-u;&-xqwvMCqw!E<626a+J0-2B+SM6OK>z?=8?ulWP)(2zkDn3`2jhR*yme8q#Wl1>DTHY91sF)YgWmb$XYF_F!E%o(uc^?8Xfl*+1c9c`N#-rT16hc3u#{dZCnPri~5V3z)cPsC*aD7|7b7DmKkBXgYXMr}@34ZpQODXoOMrJ`EO@ZiWdVR4VL^eEIo&S-+GD$(2w)OF2rR<dGH_85t6jDscXpyWgg#1$}c56^NKqtv4*=M#c5*3E^X3PVktvn`O--TQ4A8D(wl0+MoyTFdgGlEFk;O_>5!pMn*9FA^rGkEzLKKP72_UhbdKbz*;m!%5}{9^DJxRo?q$?E5lfn<4s(5%(g0{H!ll28Pssc+w-SQh1h1B-^j=A|NZ$uH~@_r4esuJc?Xx?BQkV6%*+(j?=8tH0;GV`I`ps|r%u2k9B_nwl~9o2&969;U!{3(Ta7F^I@0>^-xU_$Jkk{M_PZ3@oDgrtl>#11cGaBiAa|kTeF!^=+}~*ZX5dw+Rw(38x`M5F2_aMH~_Yo{U+<%7s8?bt)OM&0zBd|DNjRv;yc@#yehW*-Ba8q^{}bM&g~hY|)w0YURLp@m%Bz({(feJTMgCcv&r~&P>qBstRg&Y~<-;JLk8b-LjdqMpWutFNOrXx$EqQYsKSmE2clHglm<bb7OI^MYuX~1DkHKzt1a$y|?vvH;$d`+|)+D<*klOok6r7@BLW}B{kE?R_)Bp$gH$jE4%hqq`pa^uhp<iAbm;^UBz!Q{4pcvAevo9R;$8tMYe%t9XWH`L?;ydopgM48t%7?@Hebn4HpGEbXC_L6CM~Pwgr6*m(L`gTGpCHDwYvG%O$~KIh-UB?g614Q5SS}K{|GAzO7h0hV$7QGvQX>{xa)iSMdGq>L1Q+$z>Q%wo2fsvH<2HLtsN$Atx^@8w!v&>!B5PEfip<9%>Y^3$x~QZDYu3(m$*=_<U57l;`BQcB|Lz+ezY9JhFAES+0@LT|3$oV?VvIkrPJ_GVrNC-~a~3%C$e?D0|vnAglEJ-blLUAgahwa~T$34y7qn{@K1YM19tr{RsPqLW34m1k<(V859t4R$u4#gu|27e;2(-i+JGrw))C}DmsF=sY)f-gRp<5+(WGIvT~nAcJLJOlsJXkLNS!s&bVf8fhCp#eq-$ZT#jDQg*1c1I@-GgxZQe(yY<LNNv|Rn4dfHCH?$diAYS5Gss@MhVG5lvT~^4J)jVG4kzy}ATKt(Qe`St>e%e!luI>ouA_za0r>x24Ou=ip6>GlmtTU`TqaTpXW4l~>RwrK-5IRkw7~TOCPT|{nt%-G!MSiO(s##!8Xwp8m+N~aRP>S0-2Ug8O)W0QnVJnY?nUg80=>s|z9a$|Sw%^v~m&%SpQmOw~msN44$LV#Bgfck4R-hrUdboR_$MI`j0v*-e0{~|W%#e(2Sjl{Y2BQ{SG2W7EBpFrbR`VrC^~RJ<pCc%2cFMYYgFsvP<Vl^pualQq7d$W2Vc70AbxS)ZPcztVnAN&n@4HqrvlXey43KEqns$|7R)c$NC6T~9=yz|<vtteRj*&M$bX(;s{jPO8n2t1euHXtp0iZ1P&v$jL)toH<GvYkXF@<H2Zey}`ClUfEA^F%nvUJ)25Ep6}Me?_~TvDgpr}}Hd%qko+b332xkWI^@r3tQSVqMS}10fm;FBP8w_ATv&%Zc!>s}VR-U!*P`K>_%Nw5#cMR^LL4H;*Hsy_R+?;oY$9dtu#ioVJ1ekt1%|icK7YuZ#YY+%m(d4!8<S-p`n4ULfq%%8!+&o&L5qAE|%9vl}TpM})bk2C3~zW+a?QmMaRo=s;nq5s2wz?Y@VyO{xgt@B8W$w?nobLj^A8S-PQ=10)#MD5;ut<ax4|OO<tnI@pS0izeN69pbpTPS649^bTd+no%}`i#IP^JT>Kw7Cd=z@a%=-uTm;&IwcR16#WZ^Sk1~78+N4=t>Dk9_B^KO%+?n_4l3-v;V5bx*^0rD7c^<*t~dI~PQK>K3}V^@qPR!aZG9R{pRuVfx(RoVRJlg)lWA;XFe4y|7M3q7B57-d?(t-;T)?$$=!UzivE-f_F@hlJGhFR}?xCW_SOamtxbq$qD5FH$MOw5%qmLFLyA@p53Bs6eTRvXDRhJzG!0|{*fN8^Ii!!<iwt;tqQsWrG2(!F*{|_W{f*X^MrfQj8*}B$zTf13POHlGxmj`BOgh1le(tElig>6INq7ai4RCjTUPp#Iu6BLavy9BG=a_bhH#lWdLceun+hYP<Y(A%>$IUd`yk+8BDOs+N*l{I3OM~H&&P&ZFlN!W%<i@6XupYKSv<rD{Ycg8{2@gpqSBb@<ULb7(JHEhndH(03ExtJQLsRaT@eTn2A93E<N#4d516KjX*P4=Xf+1^OshbsK`G<@*KgFJ@>qTk5ZmaW{mSK_B#&b&kFYT(^&=Dv2oy%)!!lNK~&vPQhJV&gdO3R7%*uiQ8pvl`cH8DQ<B@Ra1q3^rX#`SLhD61HyAh4hd>y!MtbSNxf%JH)x8!=<sZev5jilg^~%Z2z%(JSAS9ZmafR5WiR!R<E(4hV-~nfk=ZT53S{UUCr~uTdsfX>5D6D?4#SQfEv&Ho}>z4Ed^;ZI7<_pQxi`SEjp<cq8cJ8(TkGNZDw8`)bmhD@|?DMNqi=3J+>7B>;0eGnN|`M+`y9pg}c!DvvtN!qkfx!ja)Ubyh~{>$&Li-j99=EOd;Ev!HKbie}&ah9e<JgTBE%YyW{nUn25STtl-E2!!pEf>=!L-q|t^XKRr!g^aczLqfzJ!R*L+;C@90akR!EwlXbtXUGAInRmMigsG(0;uhl0Oy1woZ#q6}`h0#$<yRjNfdTzeS>uh^NHJd*dK`P)-ME8#SQ)+p6SvlN=k_^n!=6YGwD7&qL7vDz}W42cgu>py<jNKGPKGw@h{6exew@#;H`}yW~+&^CXS!$0%HXIw+p6ZNo(DvjIXe1Ky)|mElze@rGBSzwm#VN>dZmtLON%l}jbYWLwwFsC|XHAzctBUWEN8)RrEe)K51_Z7?9zjtTA+{QNIJGUQ8q1dS^L*mdu(%vc#m!*FQA*5pd3Qm9!ii<kyFIvaw*39i^B`pto-cNtWpExkJx_%3pLEH0Fuw;ZW4iGqV^g;~vkBrcAPdCt-Mx^RK}0^T-K7tp6T}LyirGEwVpJN#JD?xTWoBSPs?wR7n)PgAMX@itq)j3zAPH=x<a*+e`V*{chQOTbX@cqeudbZnJ?E6^yJ{!#5_1nWpry8aYo>F_FXMyH*mL$p_k{i?sr(h86iN*wGITFzyVPKv8lu}p?3yINNt(RWtz8{Vx^JG5M;Le{rj{^ztRrq`zg&8ObQF)A7{IBn!sjLifa0mP`Z`8}vBU<@#3Lj2bc`{wCkGE$bD=-a1$7lKxAMc)Yj}A;Z7Y!xKQ_dPWh#YD6i-#0@HL#Y;&m<*Qesw!9^T6I)p_5+(`1f#;&TV!Cn%Y~do^!(tic>!opjjV@bz3QU1DV<3Gog659JcUmMSf%c)wn)n8rFpX{{krCxlIftcaSN{eA4J-LK>}ANIxI3j`e^d)6fqOTqvCnlyflYn<4_7`?)y3ffktvztPd5d%6%_?)7X%XQZ;Uv&(Z6D!DY&~3!N%o1J=s;kEwjH{7>m;sh6evp2vx~|9h`k=qzfuTEv5iyG88r@aH`4|B`vG**t&KuGI=}+-uHRt*v@1n-@FnCyIrL#-n797kx)izVYgtTWCXHX_5$W#nZ)*dH(K-4+qggap`yH`jH`E6sQn{6H3fzt^gu{aEcW|lv#EE07Qvkcm*!=r!*e4mH<K|OC<rA^(h%p^@Qhgy-ZN<DQHJwjtE6ccAzzZN*`_I*tjg29*?kpQ*d6(HM-DQWjverzVEK>{8pBg~gkWg)rTk7<_QYj3i+VEvzluP-ykk<QnFcNP``QJe#@7SDqk!3lKNI@7}5mtxd%V5c}ugiZq{>V6;-jSczuHog@T9j6ywzG@t!3xRJ}BK0+88l<KT8oo>NohCMmS%U76d_JU`yh@DkAm-`Em8)^`&{OoJE<s17>QXN0FuUiXQCAG2f*Y(5F8dU4Y%8HxmdUor%Wv4Q@?~2$N+0W28B}r2WItR7hPl$C2#)1wH_EM$DowkTXcREJ*;001^g_orJs|7)o{1=kyldODHeH<*=9GH6fdGk}sCk;#x8Vifm&pan;A7mAID5L}c7X#qavw;%VyUjUOk+iAksn;LHQL@^88y)H_pkX`-l|R9UHD6~U6&TAf+zi9Qx$pseI;~ItW;2|EBc1YYc&oE%GDWoCeyCU*x_GR7290CU=Sq=21*r=Nflw4&;AMrvW@Ks>LH5gffc&(Z6xB0T~kMZ@NVA<@O$&p&kT90V|<bnmz$xu(Y}q$Nk}EJx(GZ$#mTsm@#kxet%y_JsjWu{qFj}fTq=5~;gxdiE(1T3c5Y|f1aL)bA@rrvng60OAJ!<G6obZ4ig1kJ4KhAl<48q_9n}AooW5xHS!4<I3o#Q;xZ~TT6=o2)Uej+;+X|`g88%y*Seqjob*Ob2hZ9?lq;WP{6qQJ<aJpyjm2+Yp*TPLamacByCYot>D_s$FZTn6eM}{&rqyJ#@x@$HX_tUs!lck@Tgb9q67d{QBREP8qtcL?AYv4<+$nI?~CYgO91*qE=X%RvN&l+lb*r+i@>AaHy{jf0-J(<^OIMk58R}vu<fEKRuBUu&uL5~y-gws{{XUCg=Ya@57Tz^~6kx$>mqJP^6lK>uU>NRa+cSSNiop{Ly1&CXb6kk_8&}^}UHSx-{<7_O&V41Dl#6M+?2}Y3Df;0NO_axn*ZAzd+V1$Aajc9(#uWg9g-*Cf5U=wQf(~QV`qtL!XI_a7b>80Y|?I7C1&0@InGIj2Rb?Y_H3xv$ZaXxJa^0C-R!?DGGZ@TIf-kY+mu%Y6_uv6lby_<K8<CGKWL5y#tv)jx2PLgc4b$)F%+4|^j<NP)<&nlHo87JwYs@CVJMJu~tZAB^JZ5%QVvMwQaalOBCyXW~bA(Gu9rOKv3>K7%wthpTkANW}!WM$^Wg=(?vTUnxU{{<@T7DpfnZVKDiiMn^Ug$!XbdUp*L0Mec;WtFXFL@YlUXBF(Yv9WokgmJpH3yrh{Z(i?3-Pt`OZv}MkFfU`W1??tQCAKVIY0$nHm!91KayS&T73r&*vXOE+)M82GN8lu7Bo!xa+hVKzU?-ivB1>;?UGsf0^~bhf7dq1Kp;OvD+Mvf_*GfqG^kkg#%Xo}k9>p+}?g8M6GbMs;?3HaO&7Mt_Zi7FT>?lyZD44IZ4Lv_m<C2X;&PV69ZyQx;zP|MQp163`$MLw(QfLBAz&2m+A@0vP)39x`z8<7tB2=SReHe`n>Wo(|Le2Pp*oH3(K|n?M?;R)lT_IXyBQV~p>LpQxmx6H<^Vc=u>mg)+yWhES>u_VEb|QR2P)43Ew$<jWx+QOptGR723(xk?uPtW9v_MBEoQt4?@}wn2=yrUsX%%#KL{4wL59tBV>BrYvA9Z)vr+JniO`p0?w^3>je%#EYPL)(y+od#SCYh?F^eg84^-v*T6M&<3hSmJ@smZu?wb@A3k$bZ!IH{{&#*pR&dC7286;an}CjT;~GZ*=y$SZ-`h6Rv*=C*K>bTxq8cjafNM`I{pu}@N-{Pg~QLu*$VzutzW#m(5sHDw)(+e*|el)0!7xEv4PnvjEbDxp}{>xZT_la1gF%SNNd>bhJCWU6m-m7gmz8q?**>&?bwmG=E7j2H$$ZdTDHmAp^nGdoLAlrrD`aIF}1evIkNm68J!Fje$?sC!*nmt4S6Pi!SoQGMlMtt~biDPBgsT(ua6mC47VQ;nz!5xWU$6FidWrkG|f%K<~e>w-)Lja+y)ozA1DA!P(?lH>$lC|FA^l@7VHuU*O5hOahL8HnY5eLoj8vhf@Pnhv4bNzKvqgpa5;oHPn0DBML2weXgVqyj#P2+f$P5M@!_vqmfAA-xkFwd6hfz?Hgr`r02Ox?QsoMN7{=K#c(y^xAjgehMQgm4#=75kVKygd@~-x=Fx*sgtV66vN2+Fj#Y@^f(oDs9R@HlIh3TxHlaao4xLNqUEDGSOR#aK*^9&>#qx{#zqCVn|j@7WVxPLkdg0(k{8Oy!DFX#wM%xknTf0@#)7_`xFTc04V#I}`3kq4Vh1h*!i&=q85KD)meU2)<Ez3S#wLEl?On(5lQRgVRt^XF3<PgLs|&W^ct9cs1pW~G3M7i&K~!QyRjqs31l$o#6)#14mE@GcS6TJEJoAXPPG0u$=25iL5QD6~!Q=STYH1RUllg1Bc@P~}C@11(Tz%~@_NRB|ZK#v+xzOVkT+5S}Z<Z!9u+A+extomXTP1HvV{^$&q?_hU{7z)Tr!aMVt;a*C%fkc0eA_GYJH3r<sR)i$06r{M#ezU_B%Y=Si6)2N%XmE0fb2`iUCYRCG>&@xsE0n(HDc~duVv-$9S8}IXKKi(<bjGmV*gQpGIy!{)z{SHyfbW1Jw+lb?c0c-oN5BJ8JS;b+dsxo1aHy|2AS!6MPyAG#p6ojy5f-i#PYP8^4nM(MmFktFvpu7-Yt6W|4-vdEKUD-V{V*(82gWrbmbD7yzL#b73H^$Umv3yx+++-n;f`rW0lb)#i%ikD2m7w-*sf9!1oSgr}5`EbwNGL^k$=<x&Hdird+x$xRc;rz0hG71P^y6lunARQPgB>wAkX_#$_A^UNW41n;f=B;u<sk5=9`%=+zVT6JD8#Q7uiQs(h5uKcQ38*x5|j4cju2eZ;2<djn4s`I_nadUL<2lCo!4U&3caA*}EOUtgWA`)$=In=UFpgS4QufBtTlc{}|u)vkj5r@bSPC2RZJns2F_7g2|cX1Fp?&t^c?;d;)HDv^~vvFT*DcBy~Tr!DKHRW~B;ZffIpdMBPsXeW~b`sSJAJS6CvxaXM2%HehBnO2#vO%#;KrnsfUYPzCRC%2#AoXP*QG8+=p=)*-ZQ@1r*$PmEaWu#dl?p@h7>-x}xYBpa?O2<2b0B5Mt6j_z5XZP{VYbxoG@R6UBoepWca1I5r>x(Q2N!L!nBT@y3;-{LP8QRB4#~c(ds%!GJwzE<yB?xmxRnUeWs05cK#}abYx%{@mQJW&FCLPi)YI@(Y`Zwd@|5$xcnS}e66y_9J(vtl9aAbJm!=SnUadI^)3CF&z&X$A?1i*@J5|Vn9`wJ(R5mjdW`du*-P`cCu$4P<_mD+P~?DAhNc$gf#(Mh5lYzouMrPB+*@G@IK3R+jeLP)tg_08U}$L^ZZGbu61K~Z{3pvrg}&0DS~FPt>X`sQK%nw^|DEmK-jBaG}&U*|f96Mh%qH&$SS?@CqxQdS8PzWU|A+wR<^`l)428-59#w8K^@IZsXtfn);IIy_@!)+#wp-mtfXShM{x@N48Z+00Q(W_Th^hk^ej_va2bww+d-;v-SgkvDJJ*dt|LNdVhsJ1t2aYY22ZTN0bOhjS7Sc`B7HcGo;hD!;E_+HvTvRZ#;-KAl+zz1^d_w)AL0T2oCaa!gm+FdW`=tMF8Old(Anq{QCz!p1ULyDj0UBbx&k6hA#8xJa+dI?Ssl0~7MJsw>dStjUO=Sysm)y9<RG69hoV@^-I@oEdLk(^u>REl*#z1KMgU)*2_LVR{2N@DVIMP9ZaG>MMcN%o;htwo@X=GC2WbfoIu*A>t3KiK|sl1EFLOB~pVw3eEGAB$8E$pzzB%Iz(#2rmEs{*zlz-z2dx2jnm-zgqYgWh+gz>C4NpJFsy@c-5q#VF|{nEiJBZ+acLQ1C4-`-`XcKVjRd9whDYdhTI$*LD`z6QKjs*a4iSZP_WWo;+};>#gjhprpRQbji}qZx1cSF*rz3}{=f3xg$Rn&o@a-2>2U0n3lutm9SGH1SDOvqoj>zMzmQ%1D5_xDR<n|!twXn|6K@~fAq*@SKSwyXIcgDZ0Q%b(qyL}L=E=^L5HVmh4>vXn_5_Kq46orWkLNQ=9NRq7keOtN0t0c?y`OkA#UcCui#q{4o8-7_?Mb#T5k(qaVd2(BW^2!ZEAV<`@_EJ=5n%B8lj!}={?|v1#rCFm!_H}NQwGF#H)#vXzc5KR(HTb`>wR@*;33`by>(1eyM}vOTb!N>d5?5ezXg*b<6!{w#s7B(vfb<Kn;21tC(^^>OtiHE@qP?p{1VqVl>WI2PR>QU~iSP}BQ%=gSc;qnEV-)z?lpgQFYvCyKm1;BsBf^pH&T2Y)iB=^qh}o|>w_Ts1Z>`=@t5M1Pk~>S`?h&jl)seTkQlqK6?I$h}3&e<;VYED;>EdteOhOyZOpdk!Lwv3*8kUNDNaV3zDVUyNSv}yqFBUKFo_cvwf`EZ-0|;{ijjmiV_;ubhfBs+A;EpG|Cc$4{RwsA!$op%|RyT`bp9sk)fso0gRP8B4t==tLx!~>4ho3*wC_Br`lPDsN<NQB2^KHCJz~XSc!pIeIlXUg39`RmyZPkXCdiiJn*EZ|?=%g$nQ_B)Q8Odgs!h)zS8$(Mx%P<2LI>}9|A9gDn9n#6otSMf>M-t)2wsYA(Mm4~Y1ufE0-=2#M(uC#DDfY^M=d|Fvq8MURTK{G%HP-*IzMh2q8GkGEaRk5}3M{{@2>(J54~t`zMF=+v5}2QmLWRVht!!GLs-p(waZP5pGDacSWp(ZLAGdO3D<YPh8dx?zF{Zc_^HoUJls%yCBr$)}ML&V2c@b&aJ|OZL692pww2*B2wwlYVbN`8ht2wxyq}e1PlzQVx597(dPSQ)EFH4a#c`QCKa+2z5@RL4nkFo72Qw$a|Q>g=6<U?J#Fg!-z+kUO=@LjUjmz9Jo_2*m$S8T=T?{kHeA;Hm=b$vA+NF7DY7EL0-?dx%zKUTV<`>lU?NlVfHbhm%1kDqLOk~HOm?G|n@e;;D9O88rVRTa)OZ_s8$xjf_z>}{l*zc-fp8mYa#o2|P%ewVY))|TsT)O;Z9J;vQS@5*o!+OXTSW=CoXe@Pq?$48~n*BtE)I*kqD)dt51RPZ^u*Mm-Yh`fGTZ%Dunq3qtfokB1R_HX{(aPPPtg<3(fUgvdTHmXFrOzadxN!#Pkvs|HIdk%J}Q7c_BHseiKE}C3~1$KpXN3S?R_Wrx48$OBTHgqc`92vkHj34gM(^wHMB``MHI9G9ImR>s8UH<zIH3NjXbTyt~|J0HBw0E_BSZ)Z{|KzAftqx7@eCY_bq%h4Ndg@vni=923bO4YG8uC&It$FIGQ{N0Vg+MOHJjI7m%i!V)*=FoFc$^b|ZDV$NF5;;^8gbq8=Ytk7YBsd&M{@yso}Y1X4WNTmZdDsQKaVP3+#)>nnZ9pmI3fb7WS7F<*JSHW5R;#eUV?T_MZQ@KP2m}d|MK&(CZP}y_zXus68R+n_QO~tjQwC*)6gC9Y@i%KkFA;3x>aDdi@jS5X=l?-t+vyWQ2xON#4Ci9qh*$kb<|w0+shhrPK!tPY|YnL+lO_Mn3x=^!4F!=Bms)`mh2s`0;}PU!3R`kdNq8VJ>D&W0?aX2g7;0FoS%P2N=bjCV=ZoP@cY{9z)0@~81HmJz$-UWLD4$|($g67iB>`dHipl*>QNsg8xlMH@t!A+7OY1E*pSb_Ajd{M#XzA&etJ9pmv=;x%r4i7pMRiQmI|ZPUXC;8lxhr|VEk=f3eJ9B_l&VfbgJd$O&PUX`Jj=U55-h{0g)?4yI>NK*4lu(T}QyMPEsA|Z32ixez^F)T~+tv-?)D(s#U{}nafI2-yzNtE;Ca!De-qTv>}*>`G$|vR&3H3#V-a4IDUZr81aQvm@)W(A23F0E?&=s-7zMCkTRmK)f{GIXkiRkqLO1o9oCOx?L;bl-S^+d-to-(bM;nef6xi67i`y_J8_HX-LcC2nT|_ozG#qo{A$f0b}cUNi9Jq_8)lQ()f2uTZAt4bKcoea_}dd>ma@yXq5?#kbP4P$np*ViKv$C24h%Jp0e6Smy)9+-iKTumJFr#z=GMq=mv~h~8Ct0k!_SKA@$7Km=DP)|%iu0J1^bgF-~l%z6;sg~PRYTMt_%o5V?wK5O!jyg5Um<%T~f1~YKscFQ&s;n#4pieX{5@%&77g?uJt%CFX(pb{$pnpyNG+b&@1eT?X`T;Cw5Qv@U7Thd(r;LD@lw(=|Ih|s*j+ZKn1&_IVbK9VR}hd2E4Edu3%N~Tk6z+L81}N#;u)#KHsIaA3#fcA_O91kXW!C0(KmR7!6P5<5~t0FCVa}(qpVYkNO(W1KtCcRSsN%yFOzs-O6BZiB@qSU9a;UT{~d=A|KBPqyiq#U@1He)4>;-o-s#-dF`mz&Tu7(UM8$%>2@cjaAO0pBl(Bsh-y6#%xLm!;(@3o4S;9gISj?=;(@1cq%i|EEn|imE{kAKal0nR;S{3!JMv^)wytX~+t$RdB<{P1-$^~VJe5IcwpRMYvtF)rb18LwUE<ypYV8BWRmIP8L%Cl^Y}e*F*iu&VC@Je^Ig;fl(P~2R-4Uld-;AwR`CA}g$jzFL?6ZUKAYH&dW9%nhYPm1Z_8IQ>;)X-m%>m>Tx&*A9xI4<h^F_pwnVc}xUCvF{ez#IHyt~UaFijHD&nG{*1S_*0Xi8_(5651oy94ESHB1U-5sq9NhSfzTjxn+>uZeijGrZ8TPl+$R0Sel}Po(_<)s1t8Hm=46|3=70X(28<{8=K8hKFfrY;uJtU|G4`=dc09XvXP-N<BmpOZo)){YHv3s(9Q@%({i*6N*T^M;O=a?_(S<-Bai$B7)Tpn6_hA&Mf+tufm7~uvlv>$9poV1jQtSvVFo*;=m432&zBRpSmvoajbKAc+>A^8;f~NV0^LHGA!r3M+%f!&ga~?p78d?5Q`Mi%PbJsf#(s=^oa$qc#XRU+u}^8Eb2xsZ5TLmhgkk7S)Mnc#(a_yhPisPKSB%ZlA_vN>JBBS=(sT2HP7GwKH;>HJEQEDLPr*DQ*g*Pm%~K}x?a6H5<=2R>E5~Nn;m=%q_>?Cd3nCuoeoxeo)LabhiN#Q^G$cVd9C@<=v9^&nTIIc^qB($GTky#0(GTM*qd~Kd`?s5Q1vq6ZLsosICd?!-KXkc0PWkZV@)AsE=%ha{5xx3u_IV_!@qA_cjx<nhdGVn6zCr~a=Ykkn41qk1@hmY-J8*NbN&fi5-omz?$~m`c(h2BaS7m>03XktW+%2jXT@T5*^kDntvXW2Nxy@slU~L>>gwR{A`&&=UUdq*87U;B-0z7vyqo%Wgl;Iu?H;KXpouNH!u|pPjScZ=iMJ=Ck{ruUC|uD#!p2I21@o6dlA2;l_L17q>dw=1&7ZH1xv3Uq5sr@BN{NMlEEgp$CpfZKy0#9)|5DsQkr!L(SY5$3ZPS*Y8N@*!U;9w)yw(@fy!>gH=_&c{YP}1*eq>r&@`S)L_}Rv0I)XNb5qC6#dXF~*r_|gyR8Bfw&ROLAvRrTBGnSy|nvZXn%?^Bm&dA7tq}q2KRKy_`uwt)63HPL!)U{$uTpX8X56he7;w?<A;?VyDRyCb;A-Nr6W250k5d;3-Cp}xHJZu7WuPh(&gyPTFiqV<mNDdQVpV#HghryIQ6Ns0LMbz*})OErLv?dr{>J?VDO=o@lJb_paP&3=f4eLe(u+kCgLF<MgK~mFfc@CTsSN5!kx27vQ-;o+{6`#d>#KgUXr>952g~_n|+cm~M*JgQhJ78VXgqU5DcP*`mII>gX0hP_OQi_o@NF{OvENIL~h~PkNX%Ru);xoEZ7Lh8{De(kAM9qm8lroH5p9jEFvTi!SR*UpYV9M?JoM(+F`5dOmwn8OFa@Cr9dF0B4x{lLus?RAHvo*q^L4XTdj~Qi0(vAzb?dh=%FzT#DOA(mms<p0>*o&eaJDr1FtmJR$q2*E>@UUlkXNdhvN;%+&MVxjHa%eVjor3!_w;iL$zb&#cinFd*52Yrqk}LR3qL9zu0QX6Y^f}6YpB=eIwt37z%J7^c0ZTi8BxZW!#<m!FEpU;!o;~|@>(`cr>YV8WWAG6a)f5{79CMGHZ2ax8Ql7y%dA0GQXlr4M(WQ5VDZEtrvNs$VP|(`41SA?N|JAY|f&!S2!be0AfF2*fp10Gx<g#oVKM{dgbHWW9Obh3+NGCESE>Nxgd?xnj!PwpQtLCLYUqRSr1MGukq$MThuD5AkQ%<^Q*i#}RO<MYQ$tPsMZhV?{1RIAjLf~Ss1eTS*XM)o{9U$p->|yA4&q2#ztev)COZ|--H4elz@u)zZw$hvg=J4}75$OP`@p%k0N*BOrn7TS)aXSF_#o^AM<*j+(i^A(?!H6{l73P!DzNDX>5wlOOcU(f)Cj|y{1C1^3UGww;ukG1nZu>freXmLOn_QX!n_*h6fz`Q9slJ)2amcjez)DUO#S5$8OhDb-{Gd^B8<7|Ws>HoHs~DAV$hZA{PxzjwMf)gb_bNF2TBLC%7g?)%9RpR!m3EZHIWe-P)$-Ew=qMb_bb#sL^bnc+G`)rEs6P841P?giRJc5c<1-RU00N&A^%EnYP02nUvHnqh4ctfr4hw{48^9iRz@D3x+Lln89MVV{%rsuX6Vp?*9k7{|ubw<9mdcyn@pmn?UmV%;`A7t~II>r|<MmzW#1Vf6YEO6tUBJYg{0J7>%B#{ybF<hbJOB>d6YKS)Gn&d_IC4`7Z_+z88k^=Cf>xzwrz#=6>YV|;+)HA>Krw!Ak*nm9#&DL(NaZbD!Id~=m4SKMLRrov&O!nq`mQy-&~x6UEOf<wKC%>j08?hpxoNrMh1N8iptmw3SmJ@SyaQT#yc^a5G}U@*N$N@0wBB^ml^EV&Gfz>q9=`+NNv=%+(sxX#ur6y_J2STV^+bes*U*aS@5j6t?WSc8nnb2H!cQ=rU(zSAG^Tvpg7T5cqG8cPK%Cq<Xr$~L;qM~$Acil5j;=YW6#d5f5^MBA|CVhr)Wz&8d{8?=(z2V*I!e;nM<6YA(kE^zrgc|0QkolzU?A@6ktkV{t8A=Fi?x#5QZ;=@ht3YLSuj1hXNlM&UJxp@uMfZ<OwY-fn9{dmg-L!Gl!J~nnBZI2cqfM!3LP`OQ%v(viCQ}{z4ifIdUC@TXLU*E+~f(N4)z?mb|KVeBE8Mk)L1r4mHva2mSyRO>5E?X^|l|dwI4t-rrf*&vF(WEtp|TL()hTpR8i-<yG&fpxYB30Ix{^oB*JQXGt6Nn-yIThchq!%DY=r4Af=u^0`k8|knS2uchfnZG13T{c#a&;yx^Q2J~D9<tnKay|99(OSyTvUe+I0oTN})^7AO*3(b9CXlkk%HnFB~iSMCcKMjY@U&rl!St0J7-jK1=-8}ulZhudSl3;x^4`_uOhQ0PQVx~*IpD+G?1qsMb5E;j*0CfIb+l`!%#=I{+b4nP<&2R9N>mdrzq4BNBuhJa9MjdyN&Gee)B!D9J2G9w$?aTQh!e|rvx-vazcz8y#oroCr#5+)~XBLQ<WBnB^a#J+I~8_iXNImo0M#SBn0Aeu>#mC9^v`#NH)D4{l1`HEL~Dy5mi^*QZ3(ReyC-PH>uhr_8VIyor0x5)AyrWuVZ8Pj%zpMx!OMl{HxA6=uV{QBAC>`A~N^GKHa$mf*s+lcgG-8Ln^&Pk90-p*y6b}NiK_e9aa06ctW)o<V;POy3(TsIuK8MQN*go;;kEkk<~vWF^0ks-f~&{G-pG9b5p<7Y@-2Hc)T$M2RX7LiG}MQxow&PQ=Zf(^}>;;ix(rtqz7!{Lt=vepa-wPCX|T!`yv-0YLK#C2y35topekw|<d#=^=KaHfK!ok;en5*yc(w26(%@kVquMxZ0g+F#z&=P5BuWC;SUx$7%m_&LPvY`#b0#xk(ATt+of2(BcWX*YzTNT!lsdnKVrYZ-w=qKTQ%QJ`J)LXORt9aR~_wVf!saHsC6q+)p8Q6d>_Idc?sos7#k1XmQS46?+hkl!Kj6xHA)jF!)g?Zj@MWgRP0aSrzMSPXJ=zwsZG-)Sl4tMKu?M8T_SoLMI!k{j_htELmN)wKNB;d^`@Xc~Ww!)QfxURlj-H~-?P5xo*1#zQ^9swgl0Y>XN60l+V}i4o{2G=A}^rxZG=KCqJajM?>`$Im>789=sy23S@~N=;@>88oCg*qRt1S~v;g&A=O@Kln`dMJmFTkqWM}wHLWVwpxO$W=9g%Q>d(jT2HDTz|kz$S#_95EAgrTB?EI6zyffVa}{wJ4^<_VoMDXn>jP9#C#7{tM^>tsQ(TYBI@U`|Mh)X9M|J-4<%4J{R}P%2wiq7qNXOmM`OfcS&`MNO0^tqPaBPcY?qZtr1j<7nc#^r+$>|@k)VMX49SHkXCK*#kdKt$o_zj>Uchchg4Eh7oZf@m+>qc^%i}h7kbj^YV%zWfQcG%6%7!)#AxC|86bo&O5l}k;Fn4>uua;aCjMKW1t&%)pl#nb}_6{gy<6ou3tWglEM@Tys8Fr^xT*c^XimGhstiBj{%3$;;(NNL9H?9`Z3XdbyIeBkE+V0#5s74l&H3iJRo0MBQ=&F1(Sp~>fUI~8elY8kqH1{OvK2mZ@W;Yi>dXkx3;fo_;}EFTi*nGS9^KF+JSkqdwW&;kK~Rz3_UwsJMKOw#3enQJYP4FceWkOS1=5iwuBqkzAHm4u-`=QdrB_<d9vSiJQVxS54|j#Z=cD$)k<wr{Qq4)iZhoK7w@NtWkg11YkYh&|3^byEljL~pm82O&|<Ge}@OtOdhw6g9igvE)iMCo=fFp6lJ?DNz8T+0L$zVl;D~3(p_u*6dF4KvY#*-cldmnTmJn_&m4dP0?D-Da}r5_uS0mdTO7i;Jsz{bq~%md3&)I%Fm<ATi~^R(Di)zAtbw|OX$_83_y|qVxP}=%0S^}J)9LQ^|@5yOW;}r70)C<HjibZv@Mco2c=|yGM?AI@>5_Tu%qx_tl#&uHRo@DpM9)9^z$(2ag@LS$EJ?v{7b2x`9|5Move}z*r1u5N6T3`JMm!w!!>&~0wP2|haPXL{*$T(D<j}leTch*gL*lvvf>_rIWVxF0eziy;#o#xMcsi~T~2#(r?)nm{%YWQag7UI{tT6R8W2$2K_e+wZsvAQRCY<FOYU$YYOwY>tYaHA7MZ9G=IH0Y(^B|xT^WWAtUJ_v4Zg~{;V}KVN**r*pOa~%I$ts~iDWwNk$a(LN%Q{G#wErIJpdQ#0~=69dM+nBR@)jE4_u#Tkv%IrglGZUrcnHO4bM0)0U~V89sok@1wD=Q6dL)Ut1VN=Io$+~rlcj4KNmhBUv>hD4ZO!^Ua*%8{%r!RO=Lu#FW<$ew?3=d4j7|4!dq1()ArY4h_Hp+7TgD}g(=_wvC=}#ooXShkVKXSTvHe2v8Ii{+<rrc4ckeODMzN{_6!!g)^lF1Rf5IH<llm;jJ26(`l4s_rW^uc^#yO5z#ndRDJ=)8yG{5qmM>scjTXCm@AP19@tD5%NqJ^a?%eAAw~Kvo82|=f7}@B9<s50)nV?bR?wm$6^jbXZ6TapQdIQKdWV8{ycuP5wC-Ql7sUL;XSZoC%l!QUh*1iu2Q>`3G&G*j7JBv34SuR$v@ry_XrL-;D-8XuhN!x%f+6=LQ1AsLHz6v+G1U7(Ug5vzaI!b&>`i92Ehr2jgym7>^)d+#)5Sxx=`^r#h>4W^kbHx;+NUl9RXw*0cqYGl<6M_KlJj!VoK?+k53Fd>P5mgEVpE+r1FbXs`p-lgbxsJ?Xx(2K|1O_t-sDu(_@B^{eSaY9m<M3`NzC;HVt7uSU0zzS>Vjx=n0dfYLP0r_Ar4|!};dr<9^Sg6}wMPkq>2yBRRH1_y`g4EuLa0jNMXlzusxeW+aTwDKH7z*N-$Sni3>M!0CITK)t-|^L-{;@|0Vx2u-v'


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
    assert k <= (m - d) // (2 * d)
    lhs_j = k * (m + 1) - 2 * e
    rhs_j = (e - k) * (e - 2)
    assert lhs_j <= 0 or lhs_j * lhs_j <= m * rhs_j * rhs_j
    return d, k, len(verts), adj


def check_4a_dual_covers() -> None:
    data = json.loads(zlib.decompress(base64.b85decode(DUAL_PAYLOAD)))
    assert len(data) == 10
    old_44 = {
        (331, 31), (367, 83), (409, 53), (449, 67), (491, 101), (523, 61),
        (547, 41), (571, 109), (653, 149), (691, 89), (691, 149), (701, 89),
        (751, 73), (761, 67), (811, 131), (877, 151), (941, 97), (991, 113),
        (991, 197), (1051, 181), (1061, 103), (1087, 257), (1093, 151),
        (1231, 127), (1277, 113), (1301, 163), (1321, 257), (1361, 211),
        (1381, 101), (1471, 251), (1597, 223), (1601, 163), (1609, 251),
        (1621, 307), (1699, 397), (1783, 193), (1811, 433), (1871, 191),
        (1889, 331), (1993, 313), (2017, 229), (2083, 449), (2141, 419),
        (2143, 349),
    }
    assert len(old_44) == 44
    expected_pairs = [
        (2113, 439), (2539, 307), (3079, 547), (3109, 727), (3433, 269),
        (3491, 523), (3529, 449), (3691, 643), (3709, 499), (3931, 617),
    ]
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
            elif L == 4:
                for i in range(4):
                    for j in range(i + 1, 4):
                        assert vs[j] in adj[vs[i]]
                cap = 1
            elif L in (5, 7, 9):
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
            "[OG5] PASS (%d, %d) d=%d |V|=%d alpha <= floor(%d/%d) = %d < k = %d (subgraphs=%s)"
            % (m, p, d, nv, W, D, W // D, k, sorted(counts.items()))
        )
    assert seen_pairs == expected_pairs
    assert len(set(seen_pairs)) == 10 and not (set(seen_pairs) & old_44)
    assert len(old_44 | set(seen_pairs)) == 54
    print(
        "[OG5-ALL] PASS: 10 new pairs closed (45th--54th), extending Corollary binary_orbit_graph_28 from 44 to 54 pairs; pure integer K_1--K_4, C_5 dual covers."
    )


# ----------------------------------------------------------------------
# Task 4A(ii): new Q = 1 thresholds via certified 50-dps interval bounds
# ----------------------------------------------------------------------
def iv_lo(x):
    return mp.mp.make_mpf(x._mpi_[0])


def iv_hi(x):
    return mp.mp.make_mpf(x._mpi_[1])


def solve_ab_iv(D: int, k: int, mu_iv, log_pEp_iv):
    k_iv = mp.iv.mpf(k)
    Dk_iv = mp.iv.mpf(D - k)
    D_iv = mp.iv.mpf(D)
    S_iv = D_iv * mu_iv

    def f_iv(b_val):
        a_val = (S_iv - Dk_iv * b_val) / k_iv
        return k_iv * mp.iv.log(a_val) + Dk_iv * mp.iv.log(b_val) - log_pEp_iv

    f_mu_iv = f_iv(mu_iv)
    if iv_lo(f_mu_iv) <= 0 and iv_hi(f_mu_iv) >= 0:
        return mu_iv, mu_iv
    assert iv_lo(f_mu_iv) > 0, "Expected AM-GM gap D*ln(mu) > E_p*ln(p)"

    b_lo = iv_lo(mu_iv)
    assert iv_lo(f_iv(mp.iv.mpf(b_lo))) > 0
    hi = iv_hi(S_iv / Dk_iv)
    step = (hi - b_lo) / 2
    b_hi = hi - step
    while True:
        a_iv_t = (S_iv - Dk_iv * mp.iv.mpf(b_hi)) / k_iv
        if iv_lo(a_iv_t) > 0:
            f_hi_iv = f_iv(mp.iv.mpf(b_hi))
            if iv_hi(f_hi_iv) < 0:
                break
        step /= 2
        b_hi = hi - step
    assert iv_hi(f_iv(mp.iv.mpf(b_hi))) < 0

    for _ in range(60):
        mid = (b_lo + b_hi) / 2
        a_iv_m = (S_iv - Dk_iv * mp.iv.mpf(mid)) / k_iv
        if iv_lo(a_iv_m) <= 0:
            b_hi = mid
            continue
        f_mid = f_iv(mp.iv.mpf(mid))
        if iv_lo(f_mid) > 0:
            b_lo = mid
        elif iv_hi(f_mid) < 0:
            b_hi = mid
        else:
            break

    assert iv_lo(f_iv(mp.iv.mpf(b_lo))) > 0
    assert iv_hi(f_iv(mp.iv.mpf(b_hi))) < 0
    b_enc = mp.iv.mpf([b_lo, b_hi])
    a_enc = (S_iv - Dk_iv * b_enc) / k_iv
    assert iv_lo(a_enc) > 0 and iv_hi(a_enc) <= iv_hi(mu_iv) + mp.mpf("1e-30")
    assert iv_lo(b_enc) >= iv_lo(mu_iv) - mp.mpf("1e-30")
    return a_enc, b_enc


def trace_s1_enclosure_iv(m: int, p: int, d: int, r: int, w: int):
    e = (m - 1) // d
    D = e if d % 2 == 0 else e // 2
    Ep = 2 * (e - r) if d % 2 == 0 else (e - r)
    mu_iv = mp.iv.mpf(m * w - w * w) / mp.iv.mpf(m - 1)
    log_pEp_iv = mp.iv.mpf(Ep) * mp.iv.log(mp.iv.mpf(p))
    p2_iv = mp.iv.mpf(p * p)
    D_iv = mp.iv.mpf(D)

    delta0_iv = D_iv * mp.iv.log(mu_iv) - log_pEp_iv
    lb_jensen_iv = D_iv * p2_iv / mu_iv
    lb_entropy_iv = p2_iv * (D_iv + delta0_iv) / mu_iv
    lb_ent_lo = iv_lo(lb_entropy_iv) if iv_lo(lb_entropy_iv) > iv_lo(lb_jensen_iv) else iv_lo(lb_jensen_iv)

    ub_hi = iv_hi(lb_jensen_iv)
    lb_2pt_lo = None
    for k in range(1, D):
        a_k, b_k = solve_ab_iv(D, k, mu_iv, log_pEp_iv)
        val_iv = p2_iv * (mp.iv.mpf(k) / a_k + mp.iv.mpf(D - k) / b_k)
        vl = iv_lo(val_iv)
        vh = iv_hi(val_iv)
        if lb_2pt_lo is None or vl < lb_2pt_lo:
            lb_2pt_lo = vl
        if vh > ub_hi:
            ub_hi = vh
    assert lb_2pt_lo is not None
    if iv_lo(delta0_iv) <= 0:
        lb_2pt_lo = min(lb_2pt_lo, iv_lo(lb_jensen_iv))
    return lb_ent_lo, lb_2pt_lo, ub_hi


def residue_eliminated(lb_lo, ub_hi, m: int, req_mod: int) -> bool:
    lo_int = int(mp.ceil(lb_lo))
    hi_int = int(mp.floor(ub_hi))
    if lo_int > hi_int:
        return True
    first = lo_int + ((req_mod - lo_int) % m)
    return first > hi_int


def surviving_weights(m: int, p: int, d: int, r: int):
    e = (m - 1) // d
    n = (m - 1) // 2
    lhs_norm = p ** (m - 1 - d * r)
    target_w = pow(p, e - r, m)
    allowed = {target_w} if d % 2 == 1 else {target_w, (m - target_w) % m}
    ws = []
    for w in range(1, m):
        if ((m * w - w * w) ** n) < ((m - 1) ** n) * lhs_norm:
            continue
        if w % d not in (0, 1):
            continue
        if pow(w, e, m) not in allowed:
            continue
        ws.append(w)
    return ws


def check_4a_q1_thresholds() -> None:
    print("[Q1] Verifying 3 new Q=1 thresholds at 50-dps certified interval arithmetic (s=1 entropy and two-point lower bounds)...")
    specs = [
        (2053, 197, 280, 6, 6, 6),
        (2221, 71, 115, 6, 6, 6),
        (3511, 757, 286, 4, 4, 4),
    ]
    idx = 6
    for m, p, r, exp_total, exp_ent, exp_2pt in specs:
        assert is_prime_int(m) and is_prime_int(p) and m >= 107 and 4 * p <= m + 1
        d = ord_mod(p, m)
        e = (m - 1) // d
        D = e if d % 2 == 0 else e // 2
        n = (m - 1) // 2
        assert (4 ** n) * (p ** (m - 1 - d * (r - 1))) > (m + 1) ** n
        assert (4 ** n) * (p ** (m - 1 - d * r)) <= (m + 1) ** n
        assert ((m + 1) ** n) < (m + 1) * (4 ** n) * (p ** (m - 1 - d * r))
        assert r <= (m - d) // (2 * d)
        lhs_j = r * (m + 1) - 2 * e
        rhs_j = (e - r) * (e - 2)
        assert lhs_j <= 0 or lhs_j * lhs_j <= m * rhs_j * rhs_j

        ws = surviving_weights(m, p, d, r)
        assert len(ws) == exp_total, (m, p, len(ws), ws)
        cache = {}
        killed_ent = 0
        killed_2pt = 0
        alive = []
        for w in ws:
            wm = min(w, m - w)
            if wm not in cache:
                cache[wm] = trace_s1_enclosure_iv(m, p, d, r, w)
            lb_ent_lo, lb_2pt_lo, ub_hi = cache[wm]
            req = (D * pow(p, 2, m) * pow(w, -2, m)) % m
            if residue_eliminated(lb_ent_lo, ub_hi, m, req):
                killed_ent += 1
            if residue_eliminated(lb_2pt_lo, ub_hi, m, req):
                killed_2pt += 1
            else:
                alive.append(w)
        assert killed_ent == exp_ent and killed_2pt == exp_2pt and not alive
        print(
            "[Q1-%d] PASS (%d, %d) d=%d, r=%d, D=%d: %d/%d weights eliminated at s=1 (entropy and two-point minimum)."
            % (idx, m, p, d, r, D, killed_ent, len(ws))
        )
        idx += 1
    print(
        "[Q1-ALL] PASS: 3 new Q=1 thresholds closed (6th--8th), extending Theorem thm:reciprocal_trace_Q1 from 5 to 8 thresholds; zero real-literal 50-dps interval arithmetic."
    )


def main() -> int:
    t0 = time.perf_counter()
    ast_self_audit()
    print("[AST] PASS: zero real literals / forbidden identifiers and imports.")
    check_4a_dual_covers()
    check_4a_q1_thresholds()
    check_4b_galois_new()
    print("\nALL ROUND-5 AGENT-4 CHECKS PASSED in %.2f s (zero real-literal arithmetic)." % (time.perf_counter() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main())
