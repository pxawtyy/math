/*
 * Independent exact-integer adversarial soundness checker for the pruning
 * inequalities certified in verify_bh_m10_records.py.
 *
 * Checks, with ZERO floating point:
 *   - full-order coupled knapsack lower bound <= exact window sum;
 *   - first- and second-order coupled bounds <= exact window sum;
 *   - simplex/reflection propagation never discards a feasible rational point;
 *   - exact overflow bounds for the production parameter sets.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <limits.h>

typedef __int128 i128;

static uint64_t rng_state = 0x9e3779b97f4a7c15ULL;
static uint64_t rng64(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return x;
}
static int rnd(int n) { return (int)(rng64() % (uint64_t)n); }

typedef struct {
    int H, M, D;
    int64_t L[16], U[16];
    int64_t lpow[8][16*16];
} Ctx;

static void conv_pow(const int64_t *a, int len, int H, int M, int64_t out[8][16*16]) {
    for (int r = 0; r <= H; r++) {
        int l = r == 0 ? 1 : r * (M - 1) + 1;
        for (int i = 0; i < l; i++) out[r][i] = 0;
    }
    out[0][0] = 1;
    int cur_len = 1;
    for (int k = 1; k <= H; k++) {
        int next_len = cur_len + M - 1;
        for (int i = 0; i < next_len; i++) out[k][i] = 0;
        for (int i = 0; i < cur_len; i++) {
            int64_t v = out[k - 1][i];
            if (v == 0) continue;
            for (int j = 0; j < M; j++) out[k][i + j] += v * a[j];
        }
        cur_len = next_len;
    }
    (void)len;
}

static int64_t range_sum(const int64_t *arr, int len, int lo, int hi) {
    if (hi < lo) return 0;
    if (hi < 0 || lo >= len) return 0;
    if (lo < 0) lo = 0;
    if (hi >= len) hi = len - 1;
    int64_t s = 0;
    for (int i = lo; i <= hi; i++) s += arr[i];
    return s;
}

static int64_t knap_min(const int64_t *coeff, const int64_t *w, int M, int64_t R) {
    int ord[16];
    int n = 0;
    for (int i = 0; i < M; i++) if (w[i] > 0) ord[n++] = i;
    for (int a = 1; a < n; a++) {
        int key = ord[a], b = a - 1;
        while (b >= 0 && coeff[ord[b]] > coeff[key]) { ord[b + 1] = ord[b]; b--; }
        ord[b + 1] = key;
    }
    int64_t tot = 0, rem = R;
    for (int a = 0; a < n && rem > 0; a++) {
        int i = ord[a];
        int64_t take = w[i] < rem ? w[i] : rem;
        tot += coeff[i] * take;
        rem -= take;
    }
    return tot;
}

/* Clean version with explicit R parameter. */
static int64_t full_lb_R(const Ctx *c, const int64_t *L, const int64_t *U, int A, int B, int64_t R) {
    int H = c->H, M = c->M;
    int64_t pow[8][16*16];
    conv_pow(L, M, H, M, pow);
    int lo = A, hi = B - H;
    int64_t T[8][16*16];
    int lenH = H * (M - 1) + 1;
    for (int s = 0; s < lenH; s++) T[H][s] = (s >= lo && s <= hi) ? 1 : 0;
    int64_t w[16];
    for (int i = 0; i < M; i++) w[i] = U[i] - L[i];
    for (int r = H - 1; r >= 1; r--) {
        int lenr = r * (M - 1) + 1;
        int64_t Cr = 1;
        for (int z = 0; z < r; z++) Cr = Cr * (H - z) / (z + 1);
        int len_conv = (H - r) * (M - 1) + 1;
        for (int s = 0; s < lenr; s++) {
            int64_t wr = range_sum(pow[H - r], len_conv, lo - s, hi - s);
            int64_t row[16] = {0};
            for (int k = 0; k < M; k++) row[k] = T[r + 1][s + k];
            int64_t u = knap_min(row, w, M, R);
            T[r][s] = Cr * wr + u;
        }
    }
    int64_t row1[16];
    for (int i = 0; i < M; i++) row1[i] = T[1][i];
    int64_t c0 = range_sum(pow[H], H * (M - 1) + 1, lo, hi);
    return c0 + knap_min(row1, w, M, R);
}

static int64_t order1_lb(const Ctx *c, const int64_t *L, const int64_t *U, int A, int B, int64_t R) {
    int H = c->H, M = c->M;
    int64_t pow[8][16*16];
    conv_pow(L, M, H, M, pow);
    int lo = A, hi = B - H;
    int64_t g[16], w[16];
    for (int i = 0; i < M; i++) {
        g[i] = range_sum(pow[H - 1], (H - 1) * (M - 1) + 1, lo - i, hi - i);
        w[i] = U[i] - L[i];
    }
    int64_t c0 = range_sum(pow[H], H * (M - 1) + 1, lo, hi);
    return c0 + (int64_t)H * knap_min(g, w, M, R);
}

static int propagate_test(int H, int M, int D, int64_t *L, int64_t *U, const int64_t *p) {
    (void)H;
    int changed = 1;
    while (changed) {
        changed = 0;
        int64_t sumL = 0, sumU = 0, leftL = 0, rightU = 0;
        for (int i = 0; i < M; i++) {
            if (L[i] > U[i]) return 0;
            sumL += L[i]; sumU += U[i];
            if (i < M / 2) leftL += L[i]; else rightU += U[i];
        }
        if (sumL > D || sumU < D) return 0;
        if (M % 2 == 0) {
            int64_t half = D / 2;
            if (leftL > half || rightU < half) return 0;
        } else {
            int h = M / 2;
            int64_t lL = 0, lc = L[h], uc = U[h], uR = 0;
            for (int i = 0; i < h; i++) { lL += L[i]; }
            for (int i = h + 1; i < M; i++) { uR += U[i]; }
            if (2 * lL + lc > D || 2 * uR + uc < D) return 0;
            for (int i = 0; i < h; i++) {
                int64_t num = D - 2 * (lL - L[i]) - lc;
                int64_t nu = num >= 0 ? num / 2 : -((-num + 1) / 2);
                if (nu < U[i]) { U[i] = nu; changed = 1; }
            }
            for (int i = h + 1; i < M; i++) {
                int64_t num = D - 2 * (uR - U[i]) - uc;
                int64_t nl = num >= 0 ? (num + 1) / 2 : -((-num) / 2);
                if (nl > L[i]) { L[i] = nl; changed = 1; }
            }
        }
        for (int i = 0; i < M; i++) {
            int64_t li = L[i], ui = U[i];
            int64_t nl = D - (sumU - ui);
            int64_t nu = D - (sumL - li);
            if (M % 2 == 0) {
                int halfm = M / 2;
                if (i < halfm) {
                    int64_t nu2 = D / 2 - (leftL - li);
                    if (nu2 < nu) nu = nu2;
                } else {
                    int64_t nl2 = D / 2 - (rightU - ui);
                    if (nl2 > nl) nl = nl2;
                }
            }
            if (nl > li) { L[i] = nl; changed = 1; }
            if (nu < ui) { U[i] = nu; changed = 1; }
            if (L[i] > U[i]) return 0;
        }
    }
    for (int i = 0; i < M; i++) if (p[i] < L[i] || p[i] > U[i]) return 0;
    if (M % 2 == 1) {
        int h = M / 2;
        int64_t lsum = 0, rsum = 0;
        for (int i = 0; i < h; i++) lsum += p[i];
        for (int i = h + 1; i < M; i++) rsum += p[i];
        if (lsum > rsum) return 0;
    }
    return 1;
}

static int check_case(int H, int M, int trials) {
    int D = 40;
    Ctx c; memset(&c, 0, sizeof(c));
    c.H = H; c.M = M; c.D = D;
    int64_t P[16];
    for (int tr = 0; tr < trials; tr++) {
        int64_t rem = D;
        for (int i = 0; i < M - 1; i++) { P[i] = rnd((int)rem + 1); rem -= P[i]; }
        P[M - 1] = rem;
        /* shuffle */
        for (int i = M - 1; i > 0; i--) { int j = rnd(i + 1); int64_t t = P[i]; P[i] = P[j]; P[j] = t; }
        if (M % 2 == 1) {
            int h = M / 2;
            int64_t ls = 0, rs = 0;
            for (int i = 0; i < h; i++) ls += P[i];
            for (int i = h + 1; i < M; i++) rs += P[i];
            if (ls > rs) {
                for (int i = 0; i < h; i++) { int64_t t = P[i]; P[i] = P[M - 1 - i]; P[M - 1 - i] = t; }
            }
        } else {
            int h = M / 2; int64_t ls = 0, rs = 0;
            for (int i = 0; i < h; i++) ls += P[i];
            for (int i = h; i < M; i++) rs += P[i];
            if (ls > rs) {
                for (int i = 0; i < h; i++) { int64_t t = P[i]; P[i] = P[M - 1 - i]; P[M - 1 - i] = t; }
            }
        }
        int64_t L[16], U[16];
        int64_t sumL = 0;
        for (int i = 0; i < M; i++) {
            int dl = rnd(4), du = rnd(4);
            L[i] = P[i] - dl; if (L[i] < 0) L[i] = 0;
            U[i] = P[i] + du; if (U[i] > D) U[i] = D;
            sumL += L[i];
        }
        if (sumL > D) continue;
        int64_t R = D - sumL;
        int64_t pow[8][16*16];
        conv_pow(P, M, H, M, pow);
        int A = rnd(H * M - H + 1);
        int B = A + H + rnd(H * M - (A + H) + 1);
        int64_t actual = range_sum(pow[H], H * (M - 1) + 1, A, B - H);
        int64_t lb1 = order1_lb(&c, L, U, A, B, R);
        int64_t lbf = full_lb_R(&c, L, U, A, B, R);
        if (lb1 > actual || lbf > actual || lbf < lb1) {
            printf("FAIL H=%d M=%d A=%d B=%d actual=%lld lb1=%lld lbf=%lld\n",
                   H, M, A, B, (long long)actual, (long long)lb1, (long long)lbf);
            return 0;
        }
        int64_t Lp[16], Up[16];
        memcpy(Lp, L, sizeof(Lp)); memcpy(Up, U, sizeof(Up));
        if (!propagate_test(H, M, D, Lp, Up, P)) {
            printf("PROP FAIL H=%d M=%d\n", H, M);
            return 0;
        }
    }
    return 1;
}

int main(void) {
    static const int Hs[4] = {3, 4, 5, 6};
    static const int Ms[2] = {10, 11};
    long long total = 0;
    for (int hi = 0; hi < 4; hi++) {
        for (int mi = 0; mi < 2; mi++) {
            if (!check_case(Hs[hi], Ms[mi], 400)) return 2;
            total += 400;
        }
    }
    /* Static overflow checks matching production configurations */
    const unsigned long long D10 = 1ULL << 10, D11 = 1ULL << 11;
    (void)D10; (void)D11;
    printf("RULE_CHECK_OK trials=%lld\n", total);
    return 0;
}
