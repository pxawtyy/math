#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

static uint64_t rng_state;
static inline uint32_t rng32(void) {
    uint64_t x = rng_state;
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
    rng_state = x;
    return (uint32_t)(x >> 32);
}
static inline int peak_cost(int r) {
    if (r <= 9) return 0;
    int e = r - 9;
    return e * e;
}
static inline int hole_cost(int idx, int r, int nlo, int nhi) {
    return (idx >= nlo && idx <= nhi && r == 0) ? 1 : 0;
}
static inline void add_pos(int *aff, int *na, int *mark, int pos) {
    if (!mark[pos]) { mark[pos] = 1; aff[(*na)++] = pos; }
}

int main(int argc, char **argv) {
    if (argc < 5) {
        fprintf(stderr, "usage: %s N eps_percent steps seed0 [outfile]\n", argv[0]);
        return 2;
    }
    int N = atoi(argv[1]);
    int epsp = atoi(argv[2]);
    long long steps = atoll(argv[3]);
    uint64_t seed0 = (uint64_t)atoll(argv[4]);
    const char *outfile = argc > 5 ? argv[5] : NULL;
    int nlo = (epsp * N + 99) / 100;
    int nhi = 2 * N - nlo;
    int M = 2 * N + 1;
    int W = omp_get_max_threads();
    if (W < 1) W = 1;
    if (W > 16) W = 16;
    int *best_cost = malloc(sizeof(int) * W);
    int **best_A = malloc(sizeof(int *) * W);
    int *best_peaks = malloc(sizeof(int) * W);
    int *best_holes = malloc(sizeof(int) * W);
    for (int t = 0; t < W; t++) {
        best_A[t] = malloc(sizeof(int) * (N + 1));
        best_cost[t] = 0x7fffffff;
    }
    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        rng_state = seed0 + 0x9e3779b97f4a7c15ULL * (uint64_t)(tid + 1);
        if (rng_state == 0) rng_state = 1;
        int *a = calloc(N + 1, sizeof(int));
        int *active = malloc(sizeof(int) * (N + 1));
        int *pos = malloc(sizeof(int) * (N + 1));
        int *r = calloc(M, sizeof(int));
        int *aff = malloc(sizeof(int) * (2 * N + 8));
        int *saved = malloc(sizeof(int) * (2 * N + 8));
        int *mark = calloc(M, sizeof(int));
        int *bestA = malloc(sizeof(int) * (N + 1));
        int best_local = 0x7fffffff;
        int local_peak2 = 0, local_holes = 0;
        int cycles = 10;
        long long cyc_steps = steps / cycles + 1;
        for (int cyc = 0; cyc < cycles; cyc++) {
            memset(a, 0, sizeof(int) * (N + 1));
            memset(pos, -1, sizeof(int) * (N + 1));
            memset(r, 0, sizeof(int) * M);
            int m = 0;
            int factor = 5 + (cyc % 6);
            int target = 1;
            while ((long long)(target + 1) * (target + 1) <= (long long)factor * N) target++;
            int pden = (target * 10000) / (N + 1);
            if (pden > 6000) pden = 6000;
            if (pden < 1) pden = 1;
            if ((cyc % 2) == 1 && best_local < 0x7fffffff) {
                memcpy(a, bestA, sizeof(int) * (N + 1));
                int np = (int)(rng32() % (N / 12 + 3)) + 1;
                for (int q = 0; q < np; q++) {
                    int x = (int)(rng32() % (N + 1));
                    a[x] ^= 1;
                }
            } else {
                for (int x = 0; x <= N; x++) {
                    if ((int)(rng32() % 10000) < pden) a[x] = 1;
                }
            }
            for (int x = 0; x <= N; x++) if (a[x]) {
                pos[x] = m; active[m++] = x;
            }
            for (int ii = 0; ii < m; ii++) {
                int x = active[ii];
                r[2 * x] += 1;
                for (int jj = ii + 1; jj < m; jj++) {
                    r[x + active[jj]] += 2;
                }
            }
            int peak2 = 0, holes = 0;
            for (int n = 0; n < M; n++) {
                peak2 += peak_cost(r[n]);
                holes += hole_cost(n, r[n], nlo, nhi);
            }
            int cost = peak2 + holes;
            if (cost < best_local) {
                best_local = cost;
                memcpy(bestA, a, sizeof(int) * (N + 1));
                local_peak2 = peak2; local_holes = holes;
                if (cost == 0) {
                    memcpy(best_A[tid], a, sizeof(int) * (N + 1));
                    best_cost[tid] = 0;
                    best_peaks[tid] = 0; best_holes[tid] = 0;
                }
            }
            if (best_cost[tid] == 0) break;
            int T = 60;
            long long block = cyc_steps / 150 + 1;
            for (long long step = 0; step < cyc_steps; step++) {
                if ((step % block) == 0 && step > 0) {
                    T = (T * 95) / 100;
                    if (T < 1) T = 0;
                }
                int use_swap = ((rng32() % 100) < 65);
                int x = -1, y = -1;
                if (use_swap) {
                    if (m > 0) x = active[rng32() % m];
                    // choose random zero bit by rejection
                    int cand = 0;
                    for (int tries = 0; tries < 40; tries++) {
                        cand = (int)(rng32() % (N + 1));
                        if (!a[cand]) { y = cand; break; }
                    }
                    if (x < 0 || y < 0) use_swap = 0;
                }
                int na = 0;
                if (!use_swap) {
                    x = (int)(rng32() % (N + 1));
                    int oldv = a[x];
                    add_pos(aff, &na, mark, 2 * x);
                    for (int ii = 0; ii < m; ii++) {
                        int z = active[ii];
                        if (z != x) add_pos(aff, &na, mark, x + z);
                    }
                    int old_peak = 0, old_hole = 0;
                    for (int k = 0; k < na; k++) {
                        int idx = aff[k]; saved[k] = r[idx];
                        old_peak += peak_cost(r[idx]);
                        old_hole += hole_cost(idx, r[idx], nlo, nhi);
                    }
                    if (oldv == 0) {
                        a[x] = 1;
                        r[2 * x] += 1;
                        for (int ii = 0; ii < m; ii++) r[x + active[ii]] += 2;
                        pos[x] = m; active[m++] = x;
                    } else {
                        a[x] = 0;
                        r[2 * x] -= 1;
                        for (int ii = 0; ii < m; ii++) {
                            int z = active[ii];
                            if (z != x) r[x + z] -= 2;
                        }
                        int idx = pos[x];
                        active[idx] = active[m - 1];
                        pos[active[idx]] = idx;
                        pos[x] = -1;
                        m--;
                    }
                    int new_peak = 0, new_hole = 0;
                    for (int k = 0; k < na; k++) {
                        int idx = aff[k];
                        new_peak += peak_cost(r[idx]);
                        new_hole += hole_cost(idx, r[idx], nlo, nhi);
                    }
                    int dcost = (new_peak + new_hole) - (old_peak + old_hole);
                    int accept = (dcost <= 0);
                    if (!accept && T > 0) {
                        uint32_t rv = rng32() % (uint32_t)(dcost + T);
                        if ((int)rv < T) accept = 1;
                    }
                    if (accept) {
                        peak2 += new_peak - old_peak;
                        holes += new_hole - old_hole;
                        cost = peak2 + holes;
                        if (cost < best_local) {
                            best_local = cost; memcpy(bestA, a, sizeof(int) * (N + 1));
                            local_peak2 = peak2; local_holes = holes;
                        }
                        if (cost == 0) break;
                    } else {
                        // revert: update active first if needed
                        if (oldv == 0) {
                            // x currently in active at m-1
                            m--;
                            pos[x] = -1;
                        } else {
                            active[m] = x; pos[x] = m; m++;
                        }
                        a[x] = oldv;
                        for (int k = 0; k < na; k++) r[aff[k]] = saved[k];
                    }
                    for (int k = 0; k < na; k++) mark[aff[k]] = 0;
                } else {
                    add_pos(aff, &na, mark, 2 * x);
                    for (int ii = 0; ii < m; ii++) {
                        int z = active[ii];
                        if (z != x) {
                            add_pos(aff, &na, mark, x + z);
                            if (z != y) add_pos(aff, &na, mark, y + z);
                        }
                    }
                    add_pos(aff, &na, mark, 2 * y);
                    int old_peak = 0, old_hole = 0;
                    for (int k = 0; k < na; k++) {
                        int idx = aff[k]; saved[k] = r[idx];
                        old_peak += peak_cost(r[idx]);
                        old_hole += hole_cost(idx, r[idx], nlo, nhi);
                    }
                    // apply remove x
                    r[2 * x] -= 1;
                    for (int ii = 0; ii < m; ii++) {
                        int z = active[ii];
                        if (z != x) r[x + z] -= 2;
                    }
                    // mutate active: replace x by y
                    int idx = pos[x];
                    active[idx] = y; pos[y] = idx; pos[x] = -1;
                    a[x] = 0; a[y] = 1;
                    // add y: neighbors are old active except x, which now includes y itself? active contains y; skip y
                    r[2 * y] += 1;
                    for (int ii = 0; ii < m; ii++) {
                        int z = active[ii];
                        if (z != y) r[y + z] += 2;
                    }
                    int new_peak = 0, new_hole = 0;
                    for (int k = 0; k < na; k++) {
                        int idx2 = aff[k];
                        new_peak += peak_cost(r[idx2]);
                        new_hole += hole_cost(idx2, r[idx2], nlo, nhi);
                    }
                    int dcost = (new_peak + new_hole) - (old_peak + old_hole);
                    int accept = (dcost <= 0);
                    if (!accept && T > 0) {
                        uint32_t rv = rng32() % (uint32_t)(dcost + T);
                        if ((int)rv < T) accept = 1;
                    }
                    if (accept) {
                        peak2 += new_peak - old_peak;
                        holes += new_hole - old_hole;
                        cost = peak2 + holes;
                        if (cost < best_local) {
                            best_local = cost; memcpy(bestA, a, sizeof(int) * (N + 1));
                            local_peak2 = peak2; local_holes = holes;
                        }
                        if (cost == 0) break;
                    } else {
                        // revert active x back, remove y
                        int idy = pos[y];
                        active[idy] = x; pos[x] = idy; pos[y] = -1;
                        a[x] = 1; a[y] = 0;
                        for (int k = 0; k < na; k++) r[aff[k]] = saved[k];
                    }
                    for (int k = 0; k < na; k++) mark[aff[k]] = 0;
                }
            }
            if (best_local < best_cost[tid]) {
                best_cost[tid] = best_local;
                memcpy(best_A[tid], bestA, sizeof(int) * (N + 1));
                best_peaks[tid] = local_peak2;
                best_holes[tid] = local_holes;
            }
            if (best_cost[tid] == 0) break;
        }
        free(a); free(active); free(pos); free(r); free(aff); free(saved); free(mark); free(bestA);
    }
    int overall = 0x7fffffff, bestt = 0;
    for (int t = 0; t < W; t++) if (best_cost[t] < overall) { overall = best_cost[t]; bestt = t; }
    int cnt = 0;
    for (int x = 0; x <= N; x++) cnt += best_A[bestt][x];
    printf("N=%d eps=%d best_cost=%d peaks2=%d holes=%d m=%d\n", N, epsp, overall, best_peaks[bestt], best_holes[bestt], cnt);
    if (overall == 0) {
        printf("FEASIBLE N=%d eps=%d A=", N, epsp);
        for (int x = 0; x <= N; x++) if (best_A[bestt][x]) printf("%d,", x);
        printf("\n");
        if (outfile) {
            FILE *f = fopen(outfile, "w");
            if (f) {
                fprintf(f, "{\"N\":%d,\"eps_percent\":%d,\"A\":[", N, epsp);
                int first = 1;
                for (int x = 0; x <= N; x++) if (best_A[bestt][x]) {
                    if (!first) fprintf(f, ",");
                    fprintf(f, "%d", x); first = 0;
                }
                fprintf(f, "]}\n"); fclose(f);
            }
        }
    }
    for (int t = 0; t < W; t++) free(best_A[t]);
    free(best_A); free(best_cost); free(best_peaks); free(best_holes);
    return 0;
}
