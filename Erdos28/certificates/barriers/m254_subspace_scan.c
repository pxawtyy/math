/*
 * Exact integer scanner for all ordered pairs of 4-dimensional F_2-subspaces
 * of F_{2^7}, in the m = 254 = 2*127 subspace construction.
 *
 * Input: binary file of 11811 records (uint64_t low, uint64_t high), each a
 * 127-bit bitset of the discrete-log support B_U (15 exponents).
 * All arithmetic is uint64_t / unsigned __int128 / int; zero binary floats.
 *
 * Translation normalization: we fix 0 in B_U (1395 choices of U out of 11811)
 * and scan all 11811 choices of V.  Every translation orbit of ordered pairs
 * has exactly 15 normalized representatives (since |B_U| = 15) and size 127.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <omp.h>

typedef unsigned __int128 u128;
#define P 127
#define MAXSUB 12000

static u128 SUBS[MAXSUB];
static u128 NEG[MAXSUB];
static uint8_t R00[MAXSUB][P];
static int N;

static inline u128 rot127(u128 v, int s) {
    if (s == 0) return v;
    u128 mask = (((u128)1) << 127) - 1;
    return ((v << s) | (v >> (127 - s))) & mask;
}

static inline u128 negbits(u128 b) {
    u128 out = 0;
    for (int k = 0; k < P; k++)
        if ((b >> k) & 1) out |= ((u128)1) << ((P - k) % P);
    return out;
}

static void load(const char *path) {
    FILE *f = fopen(path, "rb");
    if (!f) { perror("open"); exit(1); }
    uint64_t lo, hi;
    N = 0;
    while (fread(&lo, 8, 1, f) == 1 && fread(&hi, 8, 1, f) == 1) {
        if (N >= MAXSUB) { fprintf(stderr, "too many subspaces\n"); exit(2); }
        SUBS[N] = ((u128)hi << 64) | lo;
        N++;
    }
    fclose(f);
    for (int idx = 0; idx < N; idx++) {
        u128 b = SUBS[idx];
        NEG[idx] = negbits(b);
        int elems[16], ne = 0;
        for (int k = 0; k < P; k++) if ((b >> k) & 1) elems[ne++] = k;
        memset(R00[idx], 0, P);
        for (int i = 0; i < ne; i++)
            for (int j = 0; j < ne; j++)
                R00[idx][(elems[i] + elems[j]) % P]++;
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { fprintf(stderr, "usage: %s subspaces.bin\n", argv[0]); return 2; }
    load(argv[1]);
    int *Ulist = malloc((size_t)N * sizeof(int));
    int NU = 0;
    for (int i = 0; i < N; i++) if ((SUBS[i] & 1) != 0) Ulist[NU++] = i;

    long long total_pairs = 0, parity_fail = 0;
    long long valid_odd_cap = 0;
    long long min_full_energy = 1000000000LL, cnt_min_full_energy = 0;
    int bestU = -1, bestV = -1;
    long long min_even_zeros = 1000000000LL, cnt_min_even_zeros = 0;
    long long count_z5_all = 0;
    long long min_even_zeros_valid = 1000000000LL, cnt_min_even_zeros_valid = 0;
    long long count_z5_valid = 0;
    long long min_even_exc_z5_valid = 1000000000LL;
    long long hist_full[50]; memset(hist_full, 0, sizeof(hist_full));
    long long hist_z_all[40]; memset(hist_z_all, 0, sizeof(hist_z_all));
    long long hist_z_valid[40]; memset(hist_z_valid, 0, sizeof(hist_z_valid));
    u128 mask127 = (((u128)1) << 127) - 1;

    #pragma omp parallel
    {
        long long lt_pairs = 0, lt_parityfail = 0, lt_valid = 0;
        long long lminE = 1000000000LL, lcntE = 0;
        int lBU = -1, lBV = -1;
        long long lminZ = 1000000000LL, lcntZ = 0, lcntZ5 = 0;
        long long lminZv = 1000000000LL, lcntZv = 0, lcntZ5v = 0, lminExcZ5v = 1000000000LL;
        long long lhist_full[50]; memset(lhist_full, 0, sizeof(lhist_full));
        long long lhist_z_all[40]; memset(lhist_z_all, 0, sizeof(lhist_z_all));
        long long lhist_z_valid[40]; memset(lhist_z_valid, 0, sizeof(lhist_z_valid));

        #pragma omp for schedule(dynamic, 1)
        for (int ui = 0; ui < NU; ui++) {
            int uidx = Ulist[ui];
            int Uelem[20], ue = 0;
            u128 ub = SUBS[uidx];
            for (int k = 0; k < P; k++) if ((ub >> k) & 1) Uelem[ue++] = k;
            for (int vidx = 0; vidx < N; vidx++) {
                u128 v = NEG[vidx];
                u128 b0 = 0, b1 = 0, b2 = 0, b3 = 0;
                for (int t = 0; t < ue; t++) {
                    u128 x = rot127(v, Uelem[t]);
                    u128 c = b0 & x; b0 ^= x;
                    u128 d = b1 & c; b1 ^= c;
                    u128 e = b2 & d; b2 ^= d;
                    b3 ^= e;
                }
                lt_pairs++;
                if (b0 != mask127) lt_parityfail++;

                int z = 0, exc = 0;
                const uint8_t *rU = R00[uidx], *rV = R00[vidx];
                for (int j = 0; j < P; j++) {
                    int idxV = (1 - j + P) % P;
                    int s = rU[j] + rV[idxV];
                    if (s == 0) z++;
                    else if (s > 7) exc += s - 7;
                }
                if (z < 40) lhist_z_all[z]++;
                if (z < lminZ || (z == lminZ)) {
                    if (z < lminZ) { lminZ = z; lcntZ = 1; }
                    else lcntZ++;
                }
                if (z == 5) lcntZ5++;

                int odd_cap_valid = ((b2 | b3) == 0);
                if (odd_cap_valid) {
                    lt_valid++;
                    if (z < 40) lhist_z_valid[z]++;
                    if (z < lminZv) { lminZv = z; lcntZv = 1; }
                    else if (z == lminZv) lcntZv++;
                    if (z == 5) {
                        lcntZ5v++;
                        if (exc < lminExcZ5v) lminExcZ5v = exc;
                    }
                }
                int Ee = z + exc;
                int Eodd = 0;
                if (Ee <= 14) {
                    for (int k = 0; k < P; k++) {
                        int r = 1;
                        if ((b1 >> k) & 1) r += 2;
                        if ((b2 >> k) & 1) r += 4;
                        if ((b3 >> k) & 1) r += 8;
                        int vv = 2 * r - 7;
                        if (vv > 0) Eodd += vv;
                    }
                }
                int Efull = Ee + Eodd;
                if (Ee <= 14 && Efull < 50) lhist_full[Efull]++;
                if (Efull < lminE) { lminE = Efull; lcntE = 1; lBU = uidx; lBV = vidx; }
                else if (Efull == lminE) {
                    lcntE++;
                    if (Efull < lminE) { lBU = uidx; lBV = vidx; }
                }
            }
        }
        #pragma omp critical
        {
            total_pairs += lt_pairs; parity_fail += lt_parityfail; valid_odd_cap += lt_valid;
            if (lminE < min_full_energy) {
                min_full_energy = lminE; cnt_min_full_energy = lcntE; bestU = lBU; bestV = lBV;
            } else if (lminE == min_full_energy) {
                cnt_min_full_energy += lcntE;
            }
            if (lminZ < min_even_zeros) { min_even_zeros = lminZ; cnt_min_even_zeros = lcntZ; }
            else if (lminZ == min_even_zeros) cnt_min_even_zeros += lcntZ;
            count_z5_all += lcntZ5;
            if (lminZv < min_even_zeros_valid) { min_even_zeros_valid = lminZv; cnt_min_even_zeros_valid = lcntZv; }
            else if (lminZv == min_even_zeros_valid) cnt_min_even_zeros_valid += lcntZv;
            count_z5_valid += lcntZ5v;
            if (lminExcZ5v < min_even_exc_z5_valid) min_even_exc_z5_valid = lminExcZ5v;
            for (int k = 0; k < 50; k++) hist_full[k] += lhist_full[k];
            for (int k = 0; k < 40; k++) { hist_z_all[k] += lhist_z_all[k]; hist_z_valid[k] += lhist_z_valid[k]; }
        }
    }
    printf("N=%d NU=%d pairs=%lld parity_fail=%lld valid_odd_cap=%lld\n",
           N, NU, total_pairs, parity_fail, valid_odd_cap);
    printf("min_full_energy=%lld count_min_full_energy=%lld\n",
           min_full_energy, cnt_min_full_energy);
    printf("min_even_zeros_all=%lld count_min_even_zeros_all=%lld count_z5_all=%lld\n",
           min_even_zeros, cnt_min_even_zeros, count_z5_all);
    printf("min_even_zeros_valid=%lld count_min_even_zeros_valid=%lld count_z5_valid=%lld min_exc_z5_valid=%lld\n",
           min_even_zeros_valid, cnt_min_even_zeros_valid, count_z5_valid, min_even_exc_z5_valid);
    printf("hist_full_min:");
    for (int k = 0; k < 30; k++) if (hist_full[k]) printf(" %d:%lld", k, hist_full[k]);
    printf("\nhist_z_all:");
    for (int k = 0; k <= 8; k++) printf(" %d:%lld", k, hist_z_all[k]);
    printf("\nhist_z_valid:");
    for (int k = 0; k <= 8; k++) printf(" %d:%lld", k, hist_z_valid[k]);
    printf("\n");
    if (bestU >= 0) {
        printf("best_B0:"); for (int k = 0; k < P; k++) if ((SUBS[bestU] >> k) & 1) printf(" %d", k); printf("\n");
        printf("best_B1:"); for (int k = 0; k < P; k++) if ((NEG[bestV] >> k) & 1) printf(" %d", k); printf("\n");
    }
    free(Ulist);
    return 0;
}
