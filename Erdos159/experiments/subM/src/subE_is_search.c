/* subE_is_search.c -- heuristic maximum independent set search (ARW-style).
 *
 * Usage: subE_is_search <edges.txt> <seconds> <seed> <out_best.txt>
 *   edges.txt format: first line "n m", then m lines "u v" (0..n-1).
 * Method: iterated local search with (1,2)-swaps, (1,1)-swap plateau search
 * (tabu tenure), random perturbations (remove-k / force-k) and restarts.
 * Maintains cnt[v] = #neighbours of v in current independent set I.
 * Logs every new best with elapsed wall (CPU-clock) time.  At the end it
 * verifies the best set in-program (0 internal edges) and writes it out
 * (first line: size; second line: local indices, space separated).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>

static int n, m;
static int *deg_;
static int **adj;
static unsigned char *adjmat;
static int *inI, *cnt, *best;
static int curSize = 0, bestSize = 0;
static uint64_t rng_state;
static double t_start, t_limit;
static long long step_no = 0;
static long long *last_added, *last_removed;

static uint64_t rng_next(void) {
    uint64_t z = (rng_state += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static int rng_int(int bound) { /* 0..bound-1, bound>=1 */
    return (int)(rng_next() % (uint64_t)bound);
}
static clock_t clk_start;
static double elapsed2(void) { return (double)(clock() - clk_start) / CLOCKS_PER_SEC; }

static void shuffle(int *a, int k) {
    for (int i = k - 1; i > 0; i--) {
        int j = rng_int(i + 1);
        int tmp = a[i]; a[i] = a[j]; a[j] = tmp;
    }
}
static void add_vertex(int v) {
    inI[v] = 1; curSize++;
    for (int i = 0; i < deg_[v]; i++) cnt[adj[v][i]]++;
    last_added[v] = step_no;
}
static void remove_vertex(int v) {
    inI[v] = 0; curSize--;
    for (int i = 0; i < deg_[v]; i++) cnt[adj[v][i]]--;
    last_removed[v] = step_no;
}
static void rebuild_cnt(void) {
    memset(cnt, 0, sizeof(int) * n);
    curSize = 0;
    for (int v = 0; v < n; v++) if (inI[v]) {
        curSize++;
        for (int i = 0; i < deg_[v]; i++) cnt[adj[v][i]]++;
    }
}
static void greedy_repair(int *buf) {
    for (;;) {
        int k = 0;
        for (int v = 0; v < n; v++) if (!inI[v] && cnt[v] == 0) buf[k++] = v;
        if (!k) break;
        add_vertex(buf[rng_int(k)]);
    }
}
static void random_greedy(int *buf) {
    memset(inI, 0, sizeof(int) * n);
    memset(cnt, 0, sizeof(int) * n);
    curSize = 0;
    for (int v = 0; v < n; v++) buf[v] = v;
    shuffle(buf, n);
    for (int i = 0; i < n; i++) if (cnt[buf[i]] == 0) add_vertex(buf[i]);
    /* already maximal by construction */
}
static void record_best(void) {
    if (curSize > bestSize) {
        bestSize = curSize;
        int k = 0;
        for (int v = 0; v < n; v++) if (inI[v]) best[k++] = v;
        printf("[t=%.2fs] new best %d\n", elapsed2(), bestSize);
        fflush(stdout);
    }
}
/* find a (1,2) swap: remove u in I, add nonadjacent v,w whose only I-neighbour is u */
static int find_12(int *u_out, int *v_out, int *w_out, int *buf, int *cand) {
    int k = 0;
    for (int v = 0; v < n; v++) if (inI[v]) buf[k++] = v;
    shuffle(buf, k);
    for (int ii = 0; ii < k; ii++) {
        int u = buf[ii], c = 0;
        for (int i = 0; i < deg_[u]; i++) {
            int v = adj[u][i];
            if (!inI[v] && cnt[v] == 1) cand[c++] = v;
        }
        if (c < 2) continue;
        shuffle(cand, c);
        for (int i = 0; i < c; i++)
            for (int j = i + 1; j < c; j++)
                if (!adjmat[cand[i] * n + cand[j]]) {
                    *u_out = u; *v_out = cand[i]; *w_out = cand[j];
                    return 1;
                }
    }
    return 0;
}
/* find a (2,3) swap at a (1,2)-optimal maximal set.
 * Added vertices must have all I-neighbours inside the removed pair {a,b}:
 * they are lone-a vertices, lone-b vertices, or a common neighbour of a,b.
 * By C4-freeness the common neighbour is unique; by (1,2)-optimality each
 * lone set is a clique, so a nonadjacent triple must be {x in lone(a),
 * y in lone(b), v common neighbour of a,b} with all pairs nonadjacent. */
static int find_23(int *a_out, int *b_out, int *x_out, int *y_out, int *v_out,
                   int *buf, int *candA, int *candB) {
    int k = 0;
    for (int v = 0; v < n; v++) if (!inI[v] && cnt[v] == 2) buf[k++] = v;
    shuffle(buf, k);
    for (int t = 0; t < k; t++) {
        int v = buf[t], a = -1, b = -1;
        for (int i = 0; i < deg_[v]; i++) if (inI[adj[v][i]]) { if (a < 0) a = adj[v][i]; else b = adj[v][i]; }
        if (a < 0 || b < 0) continue;
        int ca = 0, cb = 0;
        for (int i = 0; i < deg_[a]; i++) { int x = adj[a][i]; if (!inI[x] && cnt[x] == 1) candA[ca++] = x; }
        for (int i = 0; i < deg_[b]; i++) { int y = adj[b][i]; if (!inI[y] && cnt[y] == 1) candB[cb++] = y; }
        shuffle(candA, ca); shuffle(candB, cb);
        for (int i = 0; i < ca; i++) {
            int x = candA[i];
            if (adjmat[x * n + v]) continue;
            for (int j = 0; j < cb; j++) {
                int y = candB[j];
                if (adjmat[y * n + v] || adjmat[x * n + y]) continue;
                *a_out = a; *b_out = b; *x_out = x; *y_out = y; *v_out = v;
                return 1;
            }
        }
    }
    return 0;
}
/* find a (1,1) swap (plateau): remove u, add v (only I-neighbour u), tabu filtered */
static int find_11(int *u_out, int *v_out, int *buf, int *cand) {
    const long long TENURE = 25;
    int k = 0;
    for (int v = 0; v < n; v++) if (inI[v]) buf[k++] = v;
    shuffle(buf, k);
    int tries = k < 60 ? k : 60;
    for (int t = 0; t < tries; t++) {
        int u = buf[t];
        if (step_no - last_added[u] < TENURE) continue; /* recently added: don't remove yet */
        int c = 0;
        for (int i = 0; i < deg_[u]; i++) {
            int v = adj[u][i];
            if (!inI[v] && cnt[v] == 1 && step_no - last_removed[v] >= TENURE)
                cand[c++] = v;
        }
        if (!c) continue;
        *u_out = u; *v_out = cand[rng_int(c)];
        return 1;
    }
    return 0;
}
static void perturb(int kick, int mode, int *buf) {
    if (mode == 0) { /* remove kick random I vertices */
        int k = 0;
        for (int v = 0; v < n; v++) if (inI[v]) buf[k++] = v;
        shuffle(buf, k);
        int r = kick < k ? kick : k;
        for (int i = 0; i < r; i++) remove_vertex(buf[i]);
    } else { /* force kick random outside vertices in */
        for (int t = 0; t < kick; t++) {
            int v = rng_int(n);
            if (inI[v]) continue;
            /* collect I-neighbours */
            int c = 0, nb[1024];
            for (int i = 0; i < deg_[v] && c < 1024; i++)
                if (inI[adj[v][i]]) nb[c++] = adj[v][i];
            for (int i = 0; i < c; i++) remove_vertex(nb[i]);
            if (cnt[v] == 0 && !inI[v]) add_vertex(v);
        }
    }
    greedy_repair(buf);
}
static void load_best_into_current(void) {
    memset(inI, 0, sizeof(int) * n);
    for (int i = 0; i < bestSize; i++) inI[best[i]] = 1;
    rebuild_cnt();
}

int main(int argc, char **argv) {
    if (argc != 5) {
        fprintf(stderr, "usage: %s edges.txt seconds seed out_best.txt\n", argv[0]);
        return 2;
    }
    const char *edge_path = argv[1];
    t_limit = atof(argv[2]);
    uint64_t seed = strtoull(argv[3], NULL, 10);
    const char *out_path = argv[4];
    rng_state = seed ? seed : 88172645463325252ULL;
    clk_start = clock();
    t_start = (double)clk_start / CLOCKS_PER_SEC;

    FILE *f = fopen(edge_path, "r");
    if (!f) { fprintf(stderr, "cannot open %s\n", edge_path); return 1; }
    if (fscanf(f, "%d %d", &n, &m) != 2) { fprintf(stderr, "bad header\n"); return 1; }
    deg_ = calloc(n, sizeof(int));
    int *eu = malloc(sizeof(int) * m), *ev = malloc(sizeof(int) * m);
    adjmat = calloc((size_t)n * n, 1);
    for (int i = 0; i < m; i++) {
        int u, v;
        if (fscanf(f, "%d %d", &u, &v) != 2) { fprintf(stderr, "bad edge %d\n", i); return 1; }
        eu[i] = u; ev[i] = v; deg_[u]++; deg_[v]++;
        adjmat[u * n + v] = 1; adjmat[v * n + u] = 1;
    }
    fclose(f);
    adj = malloc(sizeof(int *) * n);
    int *pos = calloc(n, sizeof(int));
    for (int v = 0; v < n; v++) adj[v] = malloc(sizeof(int) * (deg_[v] > 0 ? deg_[v] : 1));
    for (int i = 0; i < m; i++) {
        adj[eu[i]][pos[eu[i]]++] = ev[i];
        adj[ev[i]][pos[ev[i]]++] = eu[i];
    }
    inI = calloc(n, sizeof(int)); cnt = calloc(n, sizeof(int));
    best = malloc(sizeof(int) * n);
    last_added = malloc(sizeof(long long) * n); last_removed = malloc(sizeof(long long) * n);
    for (int v = 0; v < n; v++) { last_added[v] = -1000000; last_removed[v] = -1000000; }
    int *buf = malloc(sizeof(int) * n);
    int *cand = malloc(sizeof(int) * n);
    int *cand2 = malloc(sizeof(int) * n);

    printf("start n=%d m=%d seconds=%.1f seed=%llu\n", n, m, t_limit, (unsigned long long)seed);
    fflush(stdout);

    random_greedy(buf);
    record_best();
    long long perturb_count = 0, stagnation = 0;
    int restart_toggle = 0;
    while (elapsed2() < t_limit) {
        /* improvement loop: repair free vertices, then (1,2), then (2,3) swaps */
        int u, v, w, a23, b23, x23, y23, vc23;
        while (elapsed2() < t_limit) {
            greedy_repair(buf); /* add any cnt==0 free vertices (maximality) */
            if (curSize > bestSize) { record_best(); stagnation = 0; }
            if (find_12(&u, &v, &w, buf, cand)) {
                remove_vertex(u); add_vertex(v); add_vertex(w); step_no++;
                continue;
            }
            if (find_23(&a23, &b23, &x23, &y23, &vc23, buf, cand, cand2)) {
                remove_vertex(a23); remove_vertex(b23);
                add_vertex(x23); add_vertex(y23); add_vertex(vc23); step_no++;
                continue;
            }
            break;
        }
        if (curSize > bestSize) record_best();
        /* plateau search with (1,1) swaps */
        int plateau_limit = 4 * n;
        int escaped = 0;
        for (int p = 0; p < plateau_limit && elapsed2() < t_limit; p++) {
            greedy_repair(buf);
            if (curSize > bestSize) { record_best(); stagnation = 0; escaped = 1; break; }
            if (find_12(&u, &v, &w, buf, cand)) {
                remove_vertex(u); add_vertex(v); add_vertex(w); step_no++;
                if (curSize > bestSize) { record_best(); stagnation = 0; }
                escaped = 1; break;
            }
            if (find_23(&a23, &b23, &x23, &y23, &vc23, buf, cand, cand2)) {
                remove_vertex(a23); remove_vertex(b23);
                add_vertex(x23); add_vertex(y23); add_vertex(vc23); step_no++;
                if (curSize > bestSize) { record_best(); stagnation = 0; }
                escaped = 1; break;
            }
            int u1, v1;
            if (!find_11(&u1, &v1, buf, cand)) break;
            remove_vertex(u1); add_vertex(v1); step_no++;
        }
        if (escaped) continue;
        if (elapsed2() >= t_limit) break;
        /* perturbation */
        perturb_count++; stagnation++;
        int kick;
        if (stagnation > 400) { /* restart */
            if ((restart_toggle++ & 1) == 0 && bestSize > 0) load_best_into_current();
            else random_greedy(buf);
            kick = 15 + rng_int(25);
            stagnation = 0;
            perturb(kick, rng_int(2), cand);
        } else {
            kick = 2 + rng_int(6) + (int)(stagnation / 120);
            if (kick > 30) kick = 30;
            perturb(kick, rng_int(2), cand);
        }
        if (curSize > bestSize) record_best();
    }

    /* in-program verification of best */
    int internal = 0;
    for (int i = 0; i < bestSize; i++)
        for (int j = i + 1; j < bestSize; j++)
            if (adjmat[best[i] * n + best[j]]) internal++;
    printf("FINAL best=%d internal_edges=%d verified=%d perturbations=%lld steps=%lld time=%.2fs\n",
           bestSize, internal, internal == 0, perturb_count, step_no, elapsed2());
    printf("BEST_LOCAL size=%d :", bestSize);
    for (int i = 0; i < bestSize; i++) printf(" %d", best[i]);
    printf("\n");
    FILE *o = fopen(out_path, "w");
    if (!o) { fprintf(stderr, "cannot write %s\n", out_path); return 1; }
    fprintf(o, "%d\n", bestSize);
    for (int i = 0; i < bestSize; i++) fprintf(o, "%d%c", best[i], i + 1 == bestSize ? '\n' : ' ');
    fclose(o);
    return internal == 0 ? 0 : 3;
}
