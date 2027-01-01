/*
 * Exact-integer C11/OpenMP branch-and-bound certifier for
 *   M_h >= P_NUM / Q_DEN   (h-fold autoconvolution block discretization).
 *
 * ZERO floating-point operations anywhere in the decision/certification path.
 * All convolutions, fractional-knapsack lower bounds, full-order coupled
 * bounds, tail-deletion tests, and comparisons use int64_t / __int128 only.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>
#include <time.h>
#include <omp.h>

#ifndef H
#define H 3
#endif
#ifndef M
#define M 10
#endif
#ifndef D_BITS
#define D_BITS 10
#endif
#ifndef P_NUM
#define P_NUM 448
#endif
#ifndef Q_DEN
#define Q_DEN 1000
#endif
#ifndef FDEPTH
#define FDEPTH 10
#endif
#ifndef BASE_NUM
#define BASE_NUM 0
#endif
#ifndef BASE_DEN
#define BASE_DEN 1
#endif

#define D_VAL (1LL << D_BITS)
#define HALF_D (1LL << (D_BITS - 1))
#define HALF_M (M / 2)
#define HM (H * M)
#define LEN_H (H * (M - 1) + 1)
#define N_INTERVALS (((H * M - H + 1) * (H * M - H + 2)) / 2)

typedef __int128 i128;

_Static_assert(H >= 3 && H <= 6, "H must be 3..6");
_Static_assert(M >= 4 && M <= 16, "M must be 4..16");
_Static_assert(D_BITS >= 2 && (H * D_BITS) <= 61, "D^H must fit int64 with headroom");
_Static_assert((unsigned long long)(1ULL << (H * D_BITS)) < (unsigned long long)INT64_MAX, "D^H must fit int64");
_Static_assert(N_INTERVALS <= 4096, "interval buffer");
_Static_assert((__int128)(1ULL << H) * ((__int128)1 << ((H - 1) * D_BITS)) < (__int128)INT64_MAX,
               "coupled-order T_r coefficient bound 2^H D^{H-1} must fit int64");
_Static_assert(((__int128)M * (__int128)Q_DEN) * ((__int128)1 << (H * D_BITS)) < ((__int128)1 << 126),
               "SCALE * D^H must fit __int128");
_Static_assert(((__int128)HM * (__int128)P_NUM) * ((__int128)1 << (H * D_BITS)) < ((__int128)1 << 126),
               "NEED must fit __int128");

typedef struct { int a, bh, len; i128 need; } Interval;
static Interval IVS[N_INTERVALS];
static i128 D_POW_H, SCALE_M_QDEN;
static uint64_t PRUNE_TAIL = 0, PRUNE_0 = 0, PRUNE_1 = 0, PRUNE_2 = 0, PRUNE_MID = 0;

typedef struct { int64_t L[M], U[M]; } Box;

static void init_intervals(void) {
    D_POW_H = 1;
    for (int k = 0; k < H; k++) D_POW_H *= (i128)D_VAL;
    SCALE_M_QDEN = (i128)M * (i128)Q_DEN;
    (void)SCALE_M_QDEN;
    int idx = 0;
    for (int a = 0; a <= HM - H; a++) {
        for (int b = a + H; b <= HM; b++) {
            IVS[idx].a = a;
            IVS[idx].bh = b - H;
            IVS[idx].len = b - a;
            IVS[idx].need = (i128)(b - a) * (i128)P_NUM * D_POW_H;
            idx++;
        }
    }
}

static int propagate(Box *bx) {
    for (;;) {
        int changed = 0;
        int64_t sumL = 0, sumU = 0;
        int64_t leftL = 0, rightU = 0;
        for (int i = 0; i < M; i++) {
            if (bx->L[i] > bx->U[i]) return 0;
            if (bx->L[i] < 0 || bx->U[i] > D_VAL) return 0;
            sumL += bx->L[i];
            sumU += bx->U[i];
            if (i < HALF_M) leftL += bx->L[i];
            else rightU += bx->U[i];
        }
        if (sumL > D_VAL || sumU < D_VAL) return 0;
#if (M % 2) == 0
        if (leftL > HALF_D || rightU < HALF_D) return 0;
#else
        /* reflection symmetry for odd M: sum_left <= sum_right (center fixed) */
        int64_t lL = 0, lc = 0, lR = 0, uL = 0, uc = 0, uR = 0;
        for (int i = 0; i < HALF_M; i++) { lL += bx->L[i]; uL += bx->U[i]; }
        lc = bx->L[HALF_M]; uc = bx->U[HALF_M];
        for (int i = HALF_M + 1; i < M; i++) { lR += bx->L[i]; uR += bx->U[i]; }
        if (2 * lL + lc > D_VAL || 2 * uR + uc < D_VAL) return 0;
        for (int i = 0; i < HALF_M; i++) {
            int64_t num = D_VAL - 2 * (lL - bx->L[i]) - lc;
            int64_t nu = (num >= 0) ? num / 2 : -((-num + 1) / 2);
            if (nu < bx->U[i]) { bx->U[i] = nu; changed = 1; }
        }
        {
            int64_t nu = D_VAL - 2 * lL;
            if (nu < bx->U[HALF_M]) { bx->U[HALF_M] = nu; changed = 1; }
        }
        for (int i = HALF_M + 1; i < M; i++) {
            int64_t num = D_VAL - 2 * (uR - bx->U[i]) - uc;
            int64_t nl = (num >= 0) ? (num + 1) / 2 : -((-num) / 2);
            if (nl > bx->L[i]) { bx->L[i] = nl; changed = 1; }
        }
        {
            int64_t nl = D_VAL - 2 * uR;
            if (nl > bx->L[HALF_M]) { bx->L[HALF_M] = nl; changed = 1; }
        }
        /* recompute sums after symmetry tightening */
        sumL = 0; sumU = 0;
        for (int i = 0; i < M; i++) { sumL += bx->L[i]; sumU += bx->U[i]; }
        if (sumL > D_VAL || sumU < D_VAL) return 0;
        if (lL > uR) return 0; /* impossible left sum <= right sum */
#endif
        for (int i = 0; i < M; i++) {
            int64_t li = bx->L[i], ui = bx->U[i];
            int64_t nl = D_VAL - (sumU - ui);
            int64_t nu = D_VAL - (sumL - li);
#if (M % 2) == 0
            if (i < HALF_M) {
                int64_t nu2 = HALF_D - (leftL - li);
                if (nu2 < nu) nu = nu2;
            } else {
                int64_t nl2 = HALF_D - (rightU - ui);
                if (nl2 > nl) nl = nl2;
            }
#endif
            if (nl > li) { bx->L[i] = nl; sumL += nl - li; changed = 1; }
            if (nu < ui) { bx->U[i] = nu; sumU -= ui - nu; changed = 1; }
            if (bx->L[i] > bx->U[i]) return 0;
        }
        if (!changed) break;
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

static inline int64_t knap_min(const int64_t *coeff, const int64_t *w, int64_t R, int n_act, const int *act) {
    if (R <= 0 || n_act <= 0) return 0;
    int ord[16];
    for (int t = 0; t < n_act; t++) ord[t] = act[t];
    for (int a = 1; a < n_act; a++) {
        int key = ord[a];
        int64_t cv = coeff[key];
        int b = a - 1;
        while (b >= 0 && coeff[ord[b]] > cv) { ord[b+1] = ord[b]; b--; }
        ord[b+1] = key;
    }
    int64_t tot = 0, rem = R;
    for (int a = 0; a < n_act && rem > 0; a++) {
        int i = ord[a];
        int64_t take = w[i] < rem ? w[i] : rem;
        tot += coeff[i] * take;
        rem -= take;
    }
    return tot;
}

typedef struct {
    int64_t pref[7][LEN_H + 1];
    int64_t w[M];
    int act[M];
    int n_act;
    int64_t R;
    int64_t sumL;
} Conv;

static void compute_convs(const int64_t *Lv, const int64_t *Uv, Conv *cv) {
    int64_t buf[7][LEN_H];
    int cur_len = M;
    for (int i = 0; i < M; i++) buf[1][i] = Lv[i];
    for (int k = 2; k <= H; k++) {
        int next_len = cur_len + M - 1;
        for (int i = 0; i < next_len; i++) buf[k][i] = 0;
        for (int i = 0; i < cur_len; i++) {
            int64_t v = buf[k - 1][i];
            if (v == 0) continue;
            for (int j = 0; j < M; j++) buf[k][i + j] += v * Lv[j];
        }
        cur_len = next_len;
    }
    cv->sumL = 0;
    cv->n_act = 0;
    for (int i = 0; i < M; i++) {
        cv->sumL += Lv[i];
        cv->w[i] = Uv[i] - Lv[i];
        if (cv->w[i] > 0) cv->act[cv->n_act++] = i;
    }
    cv->R = D_VAL - cv->sumL;
    for (int k = 1; k <= H; k++) {
        int len = k * (M - 1) + 1;
        cv->pref[k][0] = 0;
        for (int i = 0; i < len; i++) cv->pref[k][i + 1] = cv->pref[k][i] + buf[k][i];
    }
}

static inline int64_t top_sum(const Conv *cv, int a, int bh) {
    return range_sum(cv->pref[H], H * (M - 1) + 1, a, bh);
}

static int check_window(const Conv *cv, int idx, int64_t R, int maxorder) {
    const Interval *iv = &IVS[idx];
    int lo = iv->a, hi = iv->bh;
    i128 need = iv->need;
    int64_t c0 = top_sum(cv, lo, hi);
    if (SCALE_M_QDEN * (i128)c0 >= need) { PRUNE_0++; return 1; }
    if (R == 0 || maxorder < 1) return 0;
    int n_act = cv->n_act;
    const int *act = cv->act;
    int64_t g[16], maxc = 0;
    const int len_h1 = (H - 1) * (M - 1) + 1;
    for (int i = 0; i < M; i++) {
        g[i] = range_sum(cv->pref[H-1], len_h1, lo - i, hi - i);
        if (g[i] > maxc) maxc = g[i];
    }
    int64_t lin1 = knap_min(g, cv->w, R, n_act, act);
    i128 lb1 = (i128)c0 + (i128)H * (i128)lin1;
    if (SCALE_M_QDEN * lb1 >= need) { PRUNE_1++; return 1; }
    if (maxorder < 2) return 0;
    const int len_h2 = (H - 2) * (M - 1) + 1;
    int64_t q_s[33], maxq = 0;
    for (int s = 0; s < 2*M-1; s++) {
        q_s[s] = range_sum(cv->pref[H-2], len_h2, lo - s, hi - s);
        if (q_s[s] > maxq) maxq = q_s[s];
    }
    int64_t C2 = (int64_t)(H * (H - 1)) / 2;
    i128 screen = lb1 + (i128)C2 * (i128)maxq * (i128)R * (i128)R;
    if (SCALE_M_QDEN * screen < need) return 0;
    int64_t Wfull[16];
    for (int i = 0; i < M; i++) Wfull[i] = 0;
    for (int t = 0; t < n_act; t++) {
        int i = act[t];
        int64_t rowfull[16];
        for (int i2 = 0; i2 < M; i2++) rowfull[i2] = 0;
        for (int t2 = 0; t2 < n_act; t2++) {
            int k = i + act[t2];
            rowfull[act[t2]] = (k >= 0 && k < 2*M-1) ? q_s[k] : 0;
        }
        int64_t ai = knap_min(rowfull, cv->w, R, n_act, act);
        Wfull[i] = (int64_t)H * g[i] + C2 * ai;
    }
    int64_t lk = knap_min(Wfull, cv->w, R, n_act, act);
    i128 lb2 = (i128)c0 + (i128)lk;
    if (SCALE_M_QDEN * lb2 >= need) { PRUNE_2++; return 1; }
    return 0;
}

#ifdef USE_FULL
static int check_window_full(const Conv *cv, int idx, int64_t R, int64_t *out_lb) {
    const Interval *iv = &IVS[idx];
    int lo = iv->a, hi = iv->bh;
    i128 need = iv->need;
    int64_t c0 = top_sum(cv, lo, hi);
    *out_lb = c0;
    if (SCALE_M_QDEN * (i128)c0 >= need) { PRUNE_0++; return 1; }
    if (R == 0) return 0;
    int n_act = cv->n_act;
    const int *act = cv->act;
    int64_t T[8][LEN_H + 1];
    int lenH = H * (M - 1) + 1;
    for (int s = 0; s < lenH; s++) T[H][s] = (s >= lo && s <= hi) ? 1 : 0;
    for (int r = H - 1; r >= 1; r--) {
        int lenr = r * (M - 1) + 1;
        int len_conv = (H - r) * (M - 1) + 1;
        int64_t Cr = 1;
        for (int z = 0; z < r; z++) Cr = Cr * (H - z) / (z + 1); /* binom(H,r) */
        for (int s = 0; s < lenr; s++) {
            int64_t wr = range_sum(cv->pref[H - r], len_conv, lo - s, hi - s);
            int64_t row[16];
            for (int i = 0; i < M; i++) row[i] = 0;
            for (int t = 0; t < n_act; t++) {
                int k = act[t];
                row[k] = T[r + 1][s + k];
            }
            int64_t u = knap_min(row, cv->w, R, n_act, act);
            T[r][s] = Cr * wr + u;
        }
    }
    int len1 = (M - 1) + 1;
    int64_t row1[16];
    for (int i = 0; i < M; i++) row1[i] = (i < len1) ? T[1][i] : 0;
    int64_t lb = c0 + knap_min(row1, cv->w, R, n_act, act);
    *out_lb = lb;
    if (SCALE_M_QDEN * (i128)lb >= need) { PRUNE_2++; return 1; }
    return 0;
}
#endif

static int tail_prune(const Box *bx) {
#if BASE_NUM == 0
    (void)bx;
    return 0;
#else
    for (int r1 = 0; r1 < M; r1++) {
        int64_t tailL = 0;
        for (int i = 0; i < r1; i++) tailL += bx->U[i];
        for (int r2 = 0; r2 < M - r1; r2++) {
            int64_t tail = tailL;
            for (int i = M - r2; i < M; i++) tail += bx->U[i];
            if (tail >= D_VAL) continue;
            int64_t avail = D_VAL - tail;
            int r = r1 + r2;
            if (r >= M) continue;
            i128 lhs = 1;
            for (int k = 0; k < H; k++) lhs *= (i128)avail;
            lhs *= (i128)M * (i128)BASE_NUM * (i128)Q_DEN;
            i128 rhs = D_POW_H * (i128)(M - r) * (i128)P_NUM * (i128)BASE_DEN;
            if (lhs >= rhs) { PRUNE_TAIL++; return 1; }
        }
    }
    return 0;
#endif
}

static int prune_box(const Box *bx, int *watch) {
    if (tail_prune(bx)) return 1;
    Conv cv;
    compute_convs(bx->L, bx->U, &cv);
    /*
    int64_t sumL = 0;
    cv.n_act = 0;
    int64_t w[M];
    for (int i = 0; i < M; i++) {
        sumL += bx->L[i];
        w[i] = bx->U[i] - bx->L[i];
        if (w[i] > 0) { cv.act[cv.n_act++] = i; }
    }
    cv.R = D_VAL - sumL;
    */
    int64_t xmid[16];
    int64_t R = cv.R, rem = R;
    int64_t sumW = 0;
    for (int i = 0; i < M; i++) sumW += cv.w[i];
    if (sumW < R) return 0;
    for (int i = 0; i < M; i++) {
        int64_t di = 0;
        if (sumW > 0) di = (int64_t)(((i128)R * (i128)cv.w[i]) / (i128)sumW);
        if (di > cv.w[i]) di = cv.w[i];
        xmid[i] = bx->L[i] + di;
        rem -= di;
    }
    for (int i = 0; i < M && rem > 0; i++) {
        int64_t room = bx->U[i] - xmid[i];
        int64_t add = room < rem ? room : rem;
        xmid[i] += add;
        rem -= add;
    }
    if (rem != 0) return 0;

    Conv cm;
    compute_convs(xmid, xmid, &cm);
    int cands[N_INTERVALS];
    i128 margins[N_INTERVALS];
    int n_cands = 0;
    for (int wi = 0; wi < N_INTERVALS; wi++) {
        const Interval *iv = &IVS[wi];
        i128 val = SCALE_M_QDEN * (i128)top_sum(&cm, iv->a, iv->bh);
        if (val >= iv->need) {
            cands[n_cands] = wi;
            margins[n_cands] = (val - iv->need) / (i128)iv->len;
            n_cands++;
        }
    }
    if (n_cands == 0) { PRUNE_MID++; return 0; }
    int top = n_cands < 12 ? n_cands : 12;
    for (int a = 0; a < top; a++) {
        int best = a;
        for (int b = a + 1; b < n_cands; b++) if (margins[b] > margins[best]) best = b;
        if (best != a) {
            int tc = cands[a]; cands[a] = cands[best]; cands[best] = tc;
            i128 tm = margins[a]; margins[a] = margins[best]; margins[best] = tm;
        }
    }
    if (*watch >= 0 && *watch < N_INTERVALS) {
#ifdef USE_FULL
        int64_t lbd;
        if (check_window_full(&cv, *watch, R, &lbd)) return 1;
#else
        if (check_window(&cv, *watch, R, 2)) return 1;
#endif
    }
    for (int c = 0; c < top; c++) {
        int wi = cands[c];
        if (wi == *watch) continue;
#ifdef USE_FULL
        int64_t lbd;
        if (check_window_full(&cv, wi, R, &lbd)) { *watch = wi; return 1; }
#else
        if (check_window(&cv, wi, R, 2)) { *watch = wi; return 1; }
#endif
    }
    if (top < n_cands) {
        for (int c = top; c < n_cands; c++) {
            int wi = cands[c];
            if (wi == *watch) continue;
            if (check_window(&cv, wi, R, 1)) { *watch = wi; return 1; }
        }
    }
    return 0;
}

static int pick_dim(const Box *bx) {
    int bi = -1;
    int64_t bw = 0;
    for (int i = 0; i < M; i++) {
        int64_t wi = bx->U[i] - bx->L[i];
        if (wi > bw) { bw = wi; bi = i; }
    }
    return bi;
}

static int dfs(Box bx, int *watch, uint64_t *nodes) {
    (*nodes)++;
    if (!propagate(&bx)) return 1;
    if (prune_box(&bx, watch)) return 1;
    int dim = pick_dim(&bx);
    if (dim < 0 || bx.U[dim] - bx.L[dim] <= 1) return 0;
    int64_t mid = bx.L[dim] + ((bx.U[dim] - bx.L[dim]) >> 1);
    Box left = bx, right = bx;
    left.U[dim] = mid;
    right.L[dim] = mid;
    if (!dfs(left, watch, nodes)) return 0;
    if (!dfs(right, watch, nodes)) return 0;
    return 1;
}

typedef struct { Box *arr; size_t len, cap; } Vec;
static void vpush(Vec *v, Box b) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 1024;
        v->arr = (Box*)realloc(v->arr, v->cap * sizeof(Box));
        if (!v->arr) { fprintf(stderr, "OOM\n"); exit(3); }
    }
    v->arr[v->len++] = b;
}

#ifndef FRONT_TARGET
#define FRONT_TARGET 512
#endif

static int build_front_bfs(int *watch, Vec *out, uint64_t *nodes) {
    Vec cur = {NULL,0,0};
    Box root;
    for (int i = 0; i < M; i++) { root.L[i] = 0; root.U[i] = D_VAL; }
    vpush(&cur, root);
    while (cur.len > 0 && cur.len < FRONT_TARGET) {
        Vec nxt = {NULL,0,0};
        for (size_t bi = 0; bi < cur.len; bi++) {
            Box bx = cur.arr[bi];
            (*nodes)++;
            if (!propagate(&bx)) continue;
            if (prune_box(&bx, watch)) continue;
            int dim = pick_dim(&bx);
            if (dim < 0 || bx.U[dim] - bx.L[dim] <= 1) {
                free(nxt.arr);
                free(cur.arr);
                return 0;
            }
            int64_t mid = bx.L[dim] + ((bx.U[dim] - bx.L[dim]) >> 1);
            Box left = bx, right = bx;
            left.U[dim] = mid; right.L[dim] = mid;
            vpush(&nxt, left);
            vpush(&nxt, right);
        }
        free(cur.arr);
        cur = nxt;
    }
    *out = cur;
    return 1;
}

int main(void) {
    init_intervals();
    clock_t t0 = clock();
    Vec fr = {NULL,0,0};
    uint64_t fn = 0;
    int wroot = 0;
    int ok = build_front_bfs(&wroot, &fr, &fn);
    uint64_t nodes = fn;
    int failed = ok ? 0 : 1;
    if (ok) {
        #pragma omp parallel
        {
            uint64_t tn = 0;
            int lf = 0;
            #pragma omp for schedule(dynamic,1)
            for (size_t i = 0; i < fr.len; i++) {
                if (lf) continue;
                int w = wroot;
                if (!dfs(fr.arr[i], &w, &tn)) lf = 1;
            }
            #pragma omp critical
            { nodes += tn; if (lf) failed = 1; }
        }
    }
    long long ticks = (long long)(clock() - t0);
    printf("H=%d M=%d TARGET=%d/%d D_BITS=%d STATUS=%s CLOCKS=%lld FRONT=%llu NODES=%llu TAIL=%llu P0=%llu P1=%llu P2=%llu MID=%llu\n",
        H, M, P_NUM, Q_DEN, D_BITS, failed ? "FAILED" : "PROVEN",
        ticks, (unsigned long long)fr.len, (unsigned long long)nodes,
        (unsigned long long)PRUNE_TAIL, (unsigned long long)PRUNE_0,
        (unsigned long long)PRUNE_1, (unsigned long long)PRUNE_2, (unsigned long long)PRUNE_MID);
    free(fr.arr);
    return failed ? 1 : 0;
}
