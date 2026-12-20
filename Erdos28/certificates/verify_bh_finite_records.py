#!/usr/bin/env python3
"""
Standalone Zero-Float64 Verification Suite for:
  "Exact Autoconvolution Bounds and New Finite Records for B_3[g] and B_4[g] Sets"
  (Erdos28/papers/bh_finite_records/)

Certifies:
  [BH1] Exact Hall / Max-Flow Min-Cut duality on proper interval graphs (pure Fraction
        Edmonds-Karp primal feasibility at L = Phi_{h,M}(p) and strict infeasibility
        below it) + B-spline finite B_h[g] reduction sanity.
  [BH2] Static int64_t / __int128 overflow audit + adversarial exact-integer soundness
        check of the coupled 2nd-order fractional-knapsack pruning inequality.
  [BH3] Full C11 OpenMP exact-integer branch-and-bound certification (-O3
        -fopenmp -Wall -Wextra -Werror, zero floating-point in proof path):
          - h=3, M=8, TARGET=432/1000 (D_BITS=15, FDEPTH=18) -> PROVEN (M_3 >= 54/125)
          - h=4, M=8, TARGET=347/1000 (D_BITS=13, FDEPTH=18) -> PROVEN (M_4 >= 347/1000)
  [BH4] Exact rational optimality witnesses in Delta_7 showing that M=8 cannot reach
        433/1000 (h=3) or 348/1000 (h=4).
  [BH5] 50-dps mpmath.iv interval certification of C_3 = 125/9, C_4 = 24000/347,
        their h-th roots, and strict improvement over CRT (2002), Timmons (2016),
        and Huang et al. / Epi (2026).

All temporary build artifacts are placed inside a temporary directory and cleaned up on exit.
"""

import math
import os
import random
import shutil
import subprocess
import tempfile
import time
from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, product

import mpmath as mp

# ---------------------------------------------------------------------------
# Embedded C11 Zero-Float64 Certification Engine (compiled in temp directory)
# ---------------------------------------------------------------------------
C_ENGINE_SOURCE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>
#include <omp.h>

#ifndef H
#define H 3
#endif
#ifndef M
#define M 8
#endif
#ifndef D_BITS
#define D_BITS 15
#endif
#ifndef P_NUM
#define P_NUM 432
#endif
#ifndef Q_DEN
#define Q_DEN 1000
#endif
#ifndef FDEPTH
#define FDEPTH 18
#endif

#define D_VAL (1LL << D_BITS)
#define HALF_D (1LL << (D_BITS - 1))
#define HALF_M (M / 2)
#define HM (H * M)
#define LEN_H (H * (M - 1) + 1)
#define LEN_HM1 ((H - 1) * (M - 1) + 1)
#define LEN_HM2 ((H - 2) * (M - 1) + 1)
#define N_INTERVALS (((H * M - H + 1) * (H * M - H + 2)) / 2)

/* Static compile-time overflow assertions (zero-float64 proof path) */
_Static_assert(H >= 2 && H <= 5, "H must be in [2, 5]");
_Static_assert(M >= 2 && M <= 16 && (M % 2 == 0), "M must be even in [2, 16]");
_Static_assert(D_BITS >= 2 && (H * D_BITS) <= 58, "D^H must fit with headroom");
_Static_assert(((__uint128_t)(1 + (H * (H + 1)) / 2) * ((__uint128_t)1 << (H * D_BITS))) <= (__uint128_t)INT64_MAX,
               "LB_AB worst case overflows int64_t!");
_Static_assert(((__uint128_t)M * (__uint128_t)Q_DEN * (__uint128_t)(1 + (H * (H + 1)) / 2) * ((__uint128_t)1 << (H * D_BITS))) <= (((__uint128_t)1 << 127) - 1),
               "LHS overflows __int128!");
_Static_assert(((__uint128_t)HM * (__uint128_t)P_NUM * ((__uint128_t)1 << (H * D_BITS))) <= (((__uint128_t)1 << 127) - 1),
               "RHS overflows __int128!");

typedef struct {
    int a;
    int bh;
    int len;
    int64_t need;
} Interval;

static Interval IVS[N_INTERVALS];

static void init_intervals(void) {
    __uint128_t d_pow_h = ((__uint128_t)1 << (H * D_BITS));
    __uint128_t denom = (__uint128_t)M * (__uint128_t)Q_DEN;
    int64_t need_by_len[HM + 1];
    for (int len = H; len <= HM; len++) {
        __uint128_t num = (__uint128_t)len * (__uint128_t)P_NUM * d_pow_h;
        __uint128_t q = (num + denom - 1) / denom;
        if (q > (__uint128_t)INT64_MAX) {
            fprintf(stderr, "FATAL: NEED overflows int64_t\n");
            exit(2);
        }
        need_by_len[len] = (int64_t)q;
    }
    int idx = 0;
    for (int a = 0; a <= HM - H; a++) {
        for (int b = a + H; b <= HM; b++) {
            IVS[idx].a = a;
            IVS[idx].bh = b - H;
            IVS[idx].len = b - a;
            IVS[idx].need = need_by_len[b - a];
            idx++;
        }
    }
}

typedef struct {
    int32_t l[M];
    int32_t u[M];
    int watch;
} Box;

/* Exact simplex + reflection symmetry propagation in integers */
static inline int propagate(Box *bx) {
    int changed = 1;
    while (changed) {
        changed = 0;
        int32_t sumL = 0, sumU = 0, leftL = 0, rightU = 0;
        for (int i = 0; i < M; i++) {
            if (bx->l[i] > bx->u[i]) return 0;
            sumL += bx->l[i];
            sumU += bx->u[i];
            if (i < HALF_M) leftL += bx->l[i];
            else rightU += bx->u[i];
        }
        if (sumL > D_VAL || sumU < D_VAL || leftL > HALF_D || rightU < HALF_D)
            return 0;

        for (int i = 0; i < M; i++) {
            int32_t li = bx->l[i];
            int32_t ui = bx->u[i];
            int32_t nl = (int32_t)D_VAL - (sumU - ui);
            int32_t nu = (int32_t)D_VAL - (sumL - li);
            if (i < HALF_M) {
                int32_t nu2 = (int32_t)HALF_D - (leftL - li);
                if (nu2 < nu) nu = nu2;
            } else {
                int32_t nl2 = (int32_t)HALF_D - (rightU - ui);
                if (nl2 > nl) nl = nl2;
            }
            if (nl > li) { bx->l[i] = nl; changed = 1; }
            if (nu < ui) { bx->u[i] = nu; changed = 1; }
            if (bx->l[i] > bx->u[i]) return 0;
        }
    }
    return 1;
}

static inline int64_t range_sum(const int64_t *pref, int len, int lo, int hi) {
    if (hi < 0 || lo >= len) return 0;
    if (lo < 0) lo = 0;
    if (hi >= len) hi = len - 1;
    if (lo > hi) return 0;
    return pref[hi + 1] - pref[lo];
}

/* Exact fractional knapsack min over 0 <= x_t <= da[t], sum x_t = rem */
static inline int64_t min_knapsack_compact(const int64_t *wa, const int32_t *da, int32_t rem, int n_act) {
    if (rem <= 0) return 0;
    int64_t vw[M];
    int32_t vd[M];
    for (int t = 0; t < n_act; t++) {
        int64_t wv = wa[t];
        int32_t dv = da[t];
        int pos = t;
        while (pos > 0 && vw[pos - 1] > wv) {
            vw[pos] = vw[pos - 1];
            vd[pos] = vd[pos - 1];
            pos--;
        }
        vw[pos] = wv;
        vd[pos] = dv;
    }
    int64_t acc = 0;
    int32_t r = rem;
    for (int t = 0; t < n_act && r > 0; t++) {
        int32_t take = vd[t] < r ? vd[t] : r;
        acc += vw[t] * (int64_t)take;
        r -= take;
    }
    return acc;
}

typedef struct {
    int64_t prefH[LEN_H + 1];
    int64_t prefHm1[LEN_HM1 + 1];
    int64_t prefHm2[LEN_HM2 + 1];
    int64_t totalHm2;
    int32_t da[M];
    int act[M];
    int n_act;
    int32_t rem;
    int64_t rem2_C2;
} ConvData;

static void compute_convs(const Box *bx, ConvData *cd) {
    int64_t c1[M];
    int32_t sumL = 0;
    int n_act = 0;
    for (int i = 0; i < M; i++) {
        c1[i] = (int64_t)bx->l[i];
        sumL += bx->l[i];
        int32_t di = bx->u[i] - bx->l[i];
        if (di > 0) {
            cd->act[n_act] = i;
            cd->da[n_act] = di;
            n_act++;
        }
    }
    cd->n_act = n_act;
    cd->rem = (int32_t)D_VAL - sumL;
    cd->rem2_C2 = ((int64_t)(H * (H - 1)) / 2) * (int64_t)cd->rem * (int64_t)cd->rem;

    int64_t buf[H + 1][LEN_H];
    for (int i = 0; i < M; i++) buf[1][i] = c1[i];
    int cur_len = M;
    for (int k = 2; k <= H; k++) {
        int next_len = cur_len + M - 1;
        memset(buf[k], 0, (size_t)next_len * sizeof(int64_t));
        for (int i = 0; i < cur_len; i++) {
            int64_t v = buf[k - 1][i];
            if (v == 0) continue;
            for (int j = 0; j < M; j++) {
                buf[k][i + j] += v * c1[j];
            }
        }
        cur_len = next_len;
    }

    cd->prefH[0] = 0;
    for (int i = 0; i < LEN_H; i++) cd->prefH[i + 1] = cd->prefH[i] + buf[H][i];

    cd->prefHm1[0] = 0;
    for (int i = 0; i < LEN_HM1; i++) cd->prefHm1[i + 1] = cd->prefHm1[i] + buf[H - 1][i];

    cd->prefHm2[0] = 0;
    if (H == 2) {
        cd->prefHm2[1] = 1;
    } else {
        for (int i = 0; i < LEN_HM2; i++) cd->prefHm2[i + 1] = cd->prefHm2[i] + buf[H - 2][i];
    }
    cd->totalHm2 = cd->prefHm2[LEN_HM2];
}

/* Exact coupled 2nd-order pruning inequality given s0, ca, and exact s1_real */
static inline int test_order2_given_c(const ConvData *cd, int a, int bh, int64_t need, int64_t s0, const int64_t *ca, int64_t s1_real) {
    int64_t qsum[2 * M - 1];
    int64_t max_q = 0;
    int min_act = cd->act[0];
    int max_act = cd->act[cd->n_act - 1];
    for (int s = 2 * min_act; s <= 2 * max_act; s++) {
        int64_t qv = range_sum(cd->prefHm2, LEN_HM2, a - s, bh - s);
        qsum[s] = qv;
        if (qv > max_q) max_q = qv;
    }
    if (max_q == 0) return 0;
    if (s1_real + max_q * cd->rem2_C2 < need) return 0;

    const int64_t C2 = (int64_t)(H * (H - 1)) / 2;
    int64_t Wa[M];
    int64_t row[M];
    int n_act = cd->n_act;
    for (int t = 0; t < n_act; t++) {
        int i = cd->act[t];
        for (int t2 = 0; t2 < n_act; t2++) {
            row[t2] = qsum[i + cd->act[t2]];
        }
        int64_t ai = min_knapsack_compact(row, cd->da, cd->rem, n_act);
        Wa[t] = (int64_t)H * ca[t] + C2 * ai;
    }
    int64_t lb2 = s0 + min_knapsack_compact(Wa, cd->da, cd->rem, n_act);
    return lb2 >= need;
}

static inline int test_interval_full(const ConvData *cd, int idx) {
    const Interval *iv = &IVS[idx];
    const int a = iv->a, bh = iv->bh;
    const int64_t need = iv->need;
    int64_t s0 = cd->prefH[bh + 1] - cd->prefH[a];
    if (s0 >= need) return 1;
    if (cd->rem == 0) return 0;

    int64_t ca[M];
    int64_t max_c = 0;
    int n_act = cd->n_act;
    for (int t = 0; t < n_act; t++) {
        int i = cd->act[t];
        int64_t ci = range_sum(cd->prefHm1, LEN_HM1, a - i, bh - i);
        ca[t] = ci;
        if (ci > max_c) max_c = ci;
    }
    int64_t s1_ub = s0 + (int64_t)H * max_c * (int64_t)cd->rem;
    if (s1_ub + cd->totalHm2 * cd->rem2_C2 < need) return 0;
    int64_t lin = min_knapsack_compact(ca, cd->da, cd->rem, n_act);
    int64_t s1_real = s0 + (int64_t)H * lin;
    if (s1_real >= need) return 1;
    if (s1_real + cd->totalHm2 * cd->rem2_C2 < need) return 0;
    return test_order2_given_c(cd, a, bh, need, s0, ca, s1_real);
}

static int prune_box(const Box *bx, int *watch_ptr, uint64_t *watch_hits) {
    ConvData cd;
    compute_convs(bx, &cd);

    /* 1. Try watched interval first */
    int w = *watch_ptr;
    if (w >= 0 && w < N_INTERVALS) {
        if (test_interval_full(&cd, w)) {
            (*watch_hits)++;
            return 1;
        }
    }

    /* 2. Pass 0: order-0 scan */
    for (int idx = 0; idx < N_INTERVALS; idx++) {
        if (idx == w) continue;
        const Interval *iv = &IVS[idx];
        if (cd.prefH[iv->bh + 1] - cd.prefH[iv->a] >= iv->need) {
            *watch_ptr = idx;
            return 1;
        }
    }
    if (cd.rem == 0) return 0;

    /* 3. Pass 1: order-1 scan, collecting tight order-2 candidates */
    int cand[N_INTERVALS];
    int64_t cand_s1[N_INTERVALS];
    int n_cand = 0;
    int64_t global_quad_ub = cd.totalHm2 * cd.rem2_C2;
    int n_act = cd.n_act;
    int64_t H_rem = (int64_t)H * (int64_t)cd.rem;

    for (int idx = 0; idx < N_INTERVALS; idx++) {
        if (idx == w) continue;
        const Interval *iv = &IVS[idx];
        const int a = iv->a, bh = iv->bh;
        const int64_t need = iv->need;
        int64_t s0 = cd.prefH[bh + 1] - cd.prefH[a];

        int64_t ca[M];
        int64_t max_c = 0;
        for (int t = 0; t < n_act; t++) {
            int i = cd.act[t];
            int64_t ci = range_sum(cd.prefHm1, LEN_HM1, a - i, bh - i);
            ca[t] = ci;
            if (ci > max_c) max_c = ci;
        }
        int64_t s1_ub = s0 + H_rem * max_c;
        if (s1_ub + global_quad_ub < need) continue;

        int64_t lin = min_knapsack_compact(ca, cd.da, cd.rem, n_act);
        int64_t s1_real = s0 + (int64_t)H * lin;
        if (s1_real >= need) {
            *watch_ptr = idx;
            return 1;
        }
        if (s1_real + global_quad_ub >= need) {
            cand[n_cand] = idx;
            cand_s1[n_cand] = s1_real;
            n_cand++;
        }
    }

    /* 4. Pass 2: order-2 only on tight candidates */
    for (int k = 0; k < n_cand; k++) {
        int idx = cand[k];
        const Interval *iv = &IVS[idx];
        const int a = iv->a, bh = iv->bh;
        const int64_t need = iv->need;
        int64_t s0 = cd.prefH[bh + 1] - cd.prefH[a];
        int64_t ca[M];
        for (int t = 0; t < n_act; t++) {
            int i = cd.act[t];
            ca[t] = range_sum(cd.prefHm1, LEN_HM1, a - i, bh - i);
        }
        if (test_order2_given_c(&cd, a, bh, need, s0, ca, cand_s1[k])) {
            *watch_ptr = idx;
            return 1;
        }
    }
    return 0;
}

static int pick_split_dim(const Box *bx) {
    int best_i = -1;
    int32_t best_w = 1;
    for (int i = 0; i < M; i++) {
        int32_t wi = bx->u[i] - bx->l[i];
        if (wi > best_w) {
            best_w = wi;
            best_i = i;
        }
    }
    return best_i;
}

static int dfs_solve(Box bx, int *watch_ptr, uint64_t *nodes, uint64_t *watch_hits) {
    (*nodes)++;
    if (!propagate(&bx)) return 1;
    if (prune_box(&bx, watch_ptr, watch_hits)) return 1;

    int dim = pick_split_dim(&bx);
    if (dim < 0) return 0; /* Inconclusive leaf: abort certification! */

    int32_t mid = bx.l[dim] + ((bx.u[dim] - bx.l[dim]) >> 1);
    Box left = bx, right = bx;
    left.u[dim] = mid;
    right.l[dim] = mid;

    if (!dfs_solve(left, watch_ptr, nodes, watch_hits)) return 0;
    if (!dfs_solve(right, watch_ptr, nodes, watch_hits)) return 0;
    return 1;
}

typedef struct {
    Box *arr;
    size_t len;
    size_t cap;
} BoxVec;

static void vec_push(BoxVec *v, Box bx) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 1024;
        v->arr = (Box *)realloc(v->arr, v->cap * sizeof(Box));
        if (!v->arr) { fprintf(stderr, "FATAL: OOM\n"); exit(3); }
    }
    v->arr[v->len++] = bx;
}

static int build_frontier(Box bx, int depth, int *watch_ptr, BoxVec *front, uint64_t *nodes, uint64_t *watch_hits) {
    (*nodes)++;
    if (!propagate(&bx)) return 1;
    if (prune_box(&bx, watch_ptr, watch_hits)) return 1;
    if (depth >= FDEPTH) {
        bx.watch = *watch_ptr;
        vec_push(front, bx);
        return 1;
    }
    int dim = pick_split_dim(&bx);
    if (dim < 0) return 0;
    int32_t mid = bx.l[dim] + ((bx.u[dim] - bx.l[dim]) >> 1);
    Box left = bx, right = bx;
    left.u[dim] = mid;
    right.l[dim] = mid;
    if (!build_frontier(left, depth + 1, watch_ptr, front, nodes, watch_hits)) return 0;
    if (!build_frontier(right, depth + 1, watch_ptr, front, nodes, watch_hits)) return 0;
    return 1;
}

int main(void) {
    init_intervals();
    double t0 = omp_get_wtime(); /* wall-clock reporting only; not in proof path */

    Box root;
    for (int i = 0; i < M; i++) { root.l[i] = 0; root.u[i] = (int32_t)D_VAL; }
    root.watch = 0;

    BoxVec front = {NULL, 0, 0};
    uint64_t front_nodes = 0, front_watch = 0;
    int w_root = 0;
    int ok_front = build_frontier(root, 0, &w_root, &front, &front_nodes, &front_watch);
    if (!ok_front) {
        printf("STATUS=FAILED\n");
        free(front.arr);
        return 1;
    }

    uint64_t total_nodes = front_nodes;
    uint64_t total_watch = front_watch;
    int failed = 0;

    #pragma omp parallel reduction(+:total_nodes, total_watch)
    {
        #pragma omp for schedule(dynamic, 1)
        for (size_t i = 0; i < front.len; i++) {
            int local_failed;
            #pragma omp atomic read
            local_failed = failed;
            if (local_failed) continue;

            uint64_t n = 0, wh = 0;
            int w = front.arr[i].watch;
            if (!dfs_solve(front.arr[i], &w, &n, &wh)) {
                #pragma omp atomic write
                failed = 1;
            }
            total_nodes += n;
            total_watch += wh;
        }
    }

    double elapsed = omp_get_wtime() - t0;
    printf("H=%d M=%d TARGET=%d/%d D_BITS=%d FDEPTH=%d STATUS=%s TIME=%.2fs FRONT=%llu NODES=%llu WATCH_HITS=%llu\n",
           H, M, P_NUM, Q_DEN, D_BITS, FDEPTH,
           failed ? "FAILED" : "PROVEN",
           elapsed, (unsigned long long)front.len,
           (unsigned long long)total_nodes,
           (unsigned long long)total_watch);
    free(front.arr);
    return failed ? 1 : 0;
}
"""

# ---------------------------------------------------------------------------
# Pure Exact-Arithmetic Helpers (int / Fraction only; zero float64)
# ---------------------------------------------------------------------------
def convolve_exact(a, b):
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] += x * y
    return res


def pow_conv_exact(p, h):
    res = list(p)
    for _ in range(h - 1):
        res = convolve_exact(res, p)
    return res


def phi_disc_exact(p, h):
    """Exact evaluation of Phi_{h,M}(p) in Fraction arithmetic."""
    M = len(p)
    q = pow_conv_exact(p, h)
    pref = [Fraction(0)] * (len(q) + 1)
    for idx, val in enumerate(q):
        pref[idx + 1] = pref[idx] + val
    best = Fraction(0)
    best_ab = None
    for A in range(h * M - h + 1):
        for B in range(A + h, h * M + 1):
            s = pref[B - h + 1] - pref[A]
            val = Fraction(M) * s / Fraction(B - A)
            if val > best:
                best = val
                best_ab = (A, B)
    return best, best_ab


def max_flow_feasible_exact(p, h, L_rat):
    """Exact Edmonds-Karp max-flow in Fraction arithmetic on the block-interval network."""
    M = len(p)
    q = pow_conv_exact(p, h)
    nU = h * M - h + 1
    nV = h * M
    SRC = 0
    SNK = nU + nV + 1
    Nnodes = SNK + 1
    adj = [[] for _ in range(Nnodes)]

    def add_edge(u, v, cap):
        adj[u].append([v, cap, len(adj[v])])
        adj[v].append([u, Fraction(0), len(adj[u]) - 1])

    total_supply = Fraction(0)
    for j in range(nU):
        add_edge(SRC, 1 + j, q[j])
        total_supply += q[j]
        for d in range(h):
            add_edge(1 + j, 1 + nU + j + d, q[j])
    cap_v = L_rat / Fraction(M)
    for k in range(nV):
        add_edge(1 + nU + k, SNK, cap_v)

    flow = Fraction(0)
    while True:
        parent = [None] * Nnodes
        parent[SRC] = (-1, -1)
        queue = [SRC]
        qi = 0
        while qi < len(queue) and parent[SNK] is None:
            u = queue[qi]
            qi += 1
            for ei, e in enumerate(adj[u]):
                v, cap, _rev = e
                if parent[v] is None and cap > 0:
                    parent[v] = (u, ei)
                    queue.append(v)
        if parent[SNK] is None:
            break
        push = None
        v = SNK
        while v != SRC:
            u, ei = parent[v]
            c = adj[u][ei][1]
            push = c if push is None or c < push else push
            v = u
        v = SNK
        while v != SRC:
            u, ei = parent[v]
            adj[u][ei][1] -= push
            rev = adj[u][ei][2]
            adj[v][rev][1] += push
            v = u
        flow += push
    return flow == total_supply


def fmt_iv(x, digits=15):
    mp.mp.dps = 50
    lo = mp.nstr(mp.mpf(x._mpi_[0]), digits)
    hi = mp.nstr(mp.mpf(x._mpi_[1]), digits)
    return f"[{lo}, {hi}]"


# ---------------------------------------------------------------------------
# [BH1] Exact Hall / Max-Flow Duality + B-Spline Finite Reduction Sanity
# ---------------------------------------------------------------------------
def check_BH1():
    print("[BH1] Exact Hall / Max-Flow Min-Cut duality (pure Fraction Edmonds-Karp) + B-spline sanity...")
    rng = random.Random(202612)
    n_checked = 0
    for h, M in [(2, 6), (3, 8), (4, 8)]:
        for trial in range(8):
            if trial == 0:
                raw = [1] * M
            elif trial == 1:
                raw = [1 if i in (0, M - 1) else 0 for i in range(M)]
            else:
                raw = [rng.randint(0, 40) for _ in range(M)]
                if sum(raw) == 0:
                    raw[0] = 1
            S = sum(raw)
            p = [Fraction(x, S) for x in raw]
            val, _ab = phi_disc_exact(p, h)
            assert max_flow_feasible_exact(p, h, val), f"Primal flow failed at L={val}"
            assert not max_flow_feasible_exact(p, h, val - Fraction(1, 10**12)), (
                f"Primal flow unexpectedly feasible below L={val}"
            )
            n_checked += 1

    # Finite B_h[g] reduction sanity check (exact integer counting)
    for h, A, C_rat in [
        (3, [1, 2, 4, 8, 13, 21, 31], Fraction(125, 9)),
        (4, [1, 2, 4, 9, 16, 28], Fraction(24000, 347)),
    ]:
        N = max(A)
        unord = Counter(sum(c) for c in combinations_with_replacement(A, h))
        ord_c = Counter(sum(c) for c in product(A, repeat=h))
        g = max(unord.values())
        assert max(ord_c.values()) <= math.factorial(h) * g
        assert Fraction(len(A) ** h, 1) <= C_rat * g * N
    print(f"      PASS ({n_checked} exact Fraction max-flow dual pairs + finite B_h[g] checks)")


# ---------------------------------------------------------------------------
# [BH2] Static Overflow Audit + Adversarial Soundness of Order-2 Pruning
# ---------------------------------------------------------------------------
def check_BH2():
    print("[BH2] Static int64_t / __int128 overflow audit + adversarial Order-2 soundness...")
    INT64_MAX = (1 << 63) - 1
    INT128_MAX = (1 << 127) - 1

    configs = [
        (3, 8, 15, 432, 1000),
        (4, 8, 13, 347, 1000),
    ]
    for H, M, D_BITS, P, Q in configs:
        D = 1 << D_BITS
        DH = D ** H
        factor = 1 + (H * (H + 1)) // 2
        max_lb = factor * DH
        assert max_lb <= INT64_MAX, f"int64 overflow for H={H}, D_BITS={D_BITS}"
        max_need = (H * M * P * DH + M * Q - 1) // (M * Q)
        assert max_need <= INT64_MAX, f"NEED overflow for H={H}, D_BITS={D_BITS}"
        lhs_max = M * Q * max_lb
        rhs_max = H * M * P * DH
        assert lhs_max <= INT128_MAX and rhs_max <= INT128_MAX
        pct_bp = (max_lb * 1000000) // INT64_MAX
        print(
            f"      H={H}, M={M}, D=2^{D_BITS}: max_LB = {factor}*2^{H*D_BITS} = {max_lb} "
            f"<= INT64_MAX (uses {pct_bp // 10000}.{pct_bp % 10000:04d}% of int64_t)"
        )

    def min_knap(w, d, rem):
        ord_idx = sorted(range(len(w)), key=lambda i: w[i])
        acc = 0
        r = rem
        for i in ord_idx:
            if r <= 0:
                break
            take = min(d[i], r)
            acc += w[i] * take
            r -= take
        return acc

    def rsum(arr, lo, hi):
        lo_c = max(0, lo)
        hi_c = min(len(arr) - 1, hi)
        return sum(arr[lo_c : hi_c + 1]) if lo_c <= hi_c else 0

    rng = random.Random(20261202)
    checks = 0
    for H in (3, 4):
        M = 8
        D = 100
        C2 = (H * (H - 1)) // 2
        for _ in range(50):
            p = [0] * M
            rem_p = D
            for i in range(M - 1):
                v = rng.randint(0, rem_p)
                p[i] = v
                rem_p -= v
            p[M - 1] = rem_p
            rng.shuffle(p)
            l = [max(0, p[i] - rng.randint(0, 15)) for i in range(M)]
            u = [min(D, p[i] + rng.randint(0, 15)) for i in range(M)]
            d = [u[i] - l[i] for i in range(M)]
            rem = D - sum(l)
            lH = pow_conv_exact(l, H)
            lHm1 = pow_conv_exact(l, H - 1)
            lHm2 = pow_conv_exact(l, H - 2)
            pH = pow_conv_exact(p, H)
            for _iv in range(12):
                a = rng.randint(0, H * M - H)
                b = rng.randint(a + H, H * M)
                bh = b - H
                actual = rsum(pH, a, bh)
                s0 = rsum(lH, a, bh)
                c = [rsum(lHm1, a - i, bh - i) for i in range(M)]
                qsum = [rsum(lHm2, a - s, bh - s) for s in range(2 * M - 1)]
                W = [
                    H * c[i] + C2 * min_knap([qsum[i + k] for k in range(M)], d, rem)
                    for i in range(M)
                ]
                lb2 = s0 + min_knap(W, d, rem)
                assert lb2 <= actual, f"Order-2 soundness violation! {lb2} > {actual}"
                checks += 1
    print(f"      PASS (all static overflow bounds verified; {checks} adversarial exact-integer checks, 0 violations)")


# ---------------------------------------------------------------------------
# [BH3] Full C11 OpenMP Zero-Float64 Proof Engine Execution
# ---------------------------------------------------------------------------
def check_BH3():
    print("[BH3] Full C11 OpenMP exact-integer branch-and-bound certification...")
    tmpdir = tempfile.mkdtemp(prefix="bh_cert_")
    try:
        src_path = os.path.join(tmpdir, "bh_cert.c")
        with open(src_path, "w", encoding="utf-8") as f:
            f.write(C_ENGINE_SOURCE)

        jobs = [
            ("h3_M8_432", ["-DH=3", "-DM=8", "-DD_BITS=15", "-DP_NUM=432", "-DQ_DEN=1000", "-DFDEPTH=18"], 120),
            ("h4_M8_347", ["-DH=4", "-DM=8", "-DD_BITS=13", "-DP_NUM=347", "-DQ_DEN=1000", "-DFDEPTH=18"], 180),
        ]
        exe_ext = ".exe" if os.name == "nt" else ""
        for name, defs, t_lim in jobs:
            bin_path = os.path.join(tmpdir, name + exe_ext)
            cmd_cc = [
                "gcc", "-std=c11", "-O3", "-fopenmp",
                "-Wall", "-Wextra", "-Werror",
            ] + defs + [src_path, "-o", bin_path]
            subprocess.run(cmd_cc, check=True)
            res = subprocess.run([bin_path], capture_output=True, text=True, timeout=t_lim)
            out = res.stdout.strip()
            print(f"      {out}")
            assert res.returncode == 0 and "STATUS=PROVEN" in out, f"Certification failed for {name}: {out}"
    finally:
        shutil.rmtree(tmpdir, ignore_errors=True)
    print("      PASS (both h=3 M_3>=432/1000 and h=4 M_4>=347/1000 PROVEN zero-float64)")


# ---------------------------------------------------------------------------
# [BH4] Exact Rational Optimality Witnesses at M = 8 (10^{-3} ceiling)
# ---------------------------------------------------------------------------
def check_BH4():
    print("[BH4] Exact rational optimality witnesses in Delta_7 (M=8 ceiling at 10^-3)...")
    p3_num = [2076, 472, 550, 636, 579, 535, 501, 4651]
    assert sum(p3_num) == 10000
    v3, ab3 = phi_disc_exact([Fraction(x, 10000) for x in p3_num], 3)
    assert v3 < Fraction(433, 1000), f"Expected v3 < 433/1000, got {v3}"

    p4_num = [2752, 1168, 933, 146, 599, 37, 4, 4361]
    assert sum(p4_num) == 10000
    v4, ab4 = phi_disc_exact([Fraction(x, 10000) for x in p4_num], 4)
    assert v4 < Fraction(348, 1000), f"Expected v4 < 348/1000, got {v4}"

    mp.iv.dps = 50
    v3_iv = mp.iv.mpf(v3.numerator) / mp.iv.mpf(v3.denominator)
    v4_iv = mp.iv.mpf(v4.numerator) / mp.iv.mpf(v4.denominator)
    print(f"      h=3 witness Phi_3,8(p^(3)) in {fmt_iv(v3_iv, 12)} < 0.433 at {ab3}")
    print(f"      h=4 witness Phi_4,8(p^(4)) in {fmt_iv(v4_iv, 12)} < 0.348 at {ab4}")
    print("      PASS (432/1000 and 347/1000 are sharp 3-digit ceilings for M=8)")


# ---------------------------------------------------------------------------
# [BH5] 50-dps mpmath.iv Interval Certification of Final Constants
# ---------------------------------------------------------------------------
def check_BH5():
    print("[BH5] 50-dps mpmath.iv interval certification of C_3, C_4 and literature comparison...")
    mp.iv.dps = 50

    M3 = mp.iv.mpf(432) / mp.iv.mpf(1000)
    C3 = mp.iv.mpf(6) / M3
    C3_root = C3 ** (mp.iv.mpf(1) / mp.iv.mpf(3))

    M4 = mp.iv.mpf(347) / mp.iv.mpf(1000)
    C4 = mp.iv.mpf(24) / M4
    C4_root = C4 ** (mp.iv.mpf(1) / mp.iv.mpf(4))

    assert Fraction(6, 1) / Fraction(432, 1000) == Fraction(125, 9)
    assert Fraction(24, 1) / Fraction(347, 1000) == Fraction(24000, 347)

    crt_C3 = mp.iv.mpf(16)
    tim_C3 = mp.iv.mpf("14.30")
    epi_C3 = mp.iv.mpf("14.28739")
    assert C3.b < mp.iv.mpf(14).a
    assert C3.b < epi_C3.a < tim_C3.a < crt_C3.a

    crt_C4 = mp.iv.mpf(384) / mp.iv.mpf(5)
    tim_C4 = mp.iv.mpf("71.49")
    epi_C4 = mp.iv.mpf("70.289552594834")
    assert C4.b < mp.iv.mpf(70).a
    assert C4.b < epi_C4.a < tim_C4.a < crt_C4.a

    print(f"      C_3 = 125/9     in {fmt_iv(C3, 15)} < 14 (beats Epi 14.28739)")
    print(f"      C_3^(1/3)       in {fmt_iv(C3_root, 15)}")
    print(f"      C_4 = 24000/347 in {fmt_iv(C4, 15)} < 70 (beats Epi 70.28955)")
    print(f"      C_4^(1/4)       in {fmt_iv(C4_root, 15)}")
    print("      PASS (all 50-dps interval inequalities certified)")


def main():
    t0 = time.time()
    check_BH1()
    check_BH2()
    check_BH3()
    check_BH4()
    check_BH5()
    dt = time.time() - t0
    print(f"\nALL [BH1]--[BH5] CERTIFIED PASS in {dt:.2f}s (zero float64 in proof path)")
    print("EXIT CODE: 0")


if __name__ == "__main__":
    main()
