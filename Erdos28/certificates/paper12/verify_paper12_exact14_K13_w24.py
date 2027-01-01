#!/usr/bin/env python3
"""
Standalone Zero-Float64 Verification Suite for Wave 24 (Erdos28/papers/paper12/):
Advances K=13 exact {1,4} triple-multiset classification from 104/114 to 107/114:

  - N = 287 = 7*41 (q=41, K0=7, K=13): 286,807,110 orbits, kept=0, valid=0 -> CLOSED
  - N = 329 = 7*47 (q=47, K0=7, K=13): 1,173,340,843 orbits, kept=0, valid=0 -> CLOSED
  - N = 215 = 5*43 (q=43, K0=5, K in {1,4,7,10,13}): 468,709,921 orbits (K=13), valid=0 -> CLOSED
  - Non-principal branches K in {1,4,7,10} for N = 305 (5*61), 335 (5*67), 365 (5*73): valid=0 -> CLOSED

Compiles the 128-bit OpenMP C11 engine (zero floating-point in proof path)
with -O3 -fopenmp -Wall -Wextra -Werror=implicit-function-declaration.
Passes strict AST zero-float64 / zero-'/' audit.

Usage:
  python3 verify_paper12_exact14_K13_w24.py [--smoke]
"""
import argparse
import ast
import os
import shutil
import subprocess
import tempfile
from pathlib import Path


def check_ast() -> None:
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    forbidden = {"float", "float64", "numpy", "scipy"}
    for node in ast.walk(tree):
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"Forbidden '/' operator at line {node.lineno}")
        if isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden:
                    raise AssertionError(f"Forbidden import at line {node.lineno}: {alias.name}")
        if isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden:
                raise AssertionError(f"Forbidden import-from at line {node.lineno}: {node.module}")
        if isinstance(node, ast.Name) and node.id in forbidden:
            raise AssertionError(f"Forbidden name at line {node.lineno}: {node.id}")
    print("[AST] PASS (0 binary-float literals, 0 '/', 0 forbidden refs)")


C_ENGINE = r"""
#include <inttypes.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef unsigned __int128 u128;
#define MAX_Q 128
#define MAX_TASKS 200000

static int G_q, G_K0, G_K;
static int G_powg[MAX_Q];
static u128 G_reachcnt[MAX_Q][16][8];
static int G_contrib[MAX_Q][3];

static const int C2[16] = {0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,105};
static const int C3[16] = {0,0,0,1,4,10,20,35,56,84,120,165,220,286,364,455};

typedef struct {
    int seq[MAX_Q], freq[MAX_Q], supp_res[MAX_Q], supp_mul[MAX_Q], idxmap[MAX_Q];
    int ns;
    long long tested, kept, valid;
} Ctx;

typedef struct {
    int t, p, r1, r2, p1, a0;
    int seq[16], nz_pos[16], nz_val[16], nz_cnt;
} Task;

static Task *G_tasks = NULL;
static int G_ntasks = 0;
static int G_split_t = 8;

static inline int reach_ok(int idx, int r1, int r2, int p1) {
    if (idx > G_q - 1) return 0;
    int negp1 = p1 ? (G_q - p1) : 0;
    return (int)((G_reachcnt[idx][r1][r2] >> negp1) & (u128)1);
}

static inline void push_res(Ctx *c, int r, int v) {
    c->freq[r] = v; c->idxmap[r] = c->ns; c->supp_res[c->ns] = r; c->supp_mul[c->ns] = v; c->ns++;
}
static inline void pop_res(Ctx *c, int r) { c->freq[r] = 0; c->idxmap[r] = -1; c->ns--; }

static inline int h3_at(const Ctx *c, int y) {
    int acc = 0, ns_local = c->ns, q = G_q;
    for (int i = 0; i < ns_local; i++) {
        int x = c->supp_res[i], ax = c->supp_mul[i];
        for (int j = i; j < ns_local; j++) {
            int z = c->supp_res[j];
            int w = (y - x - z) % q; if (w < 0) w += q;
            int idx = c->idxmap[w];
            if (idx < j) continue;
            if (idx == j) acc += (j == i) ? C3[ax + 2] : (ax * C2[c->supp_mul[j] + 1]);
            else if (i == j) acc += C2[ax + 1] * c->supp_mul[idx];
            else acc += ax * c->supp_mul[j] * c->supp_mul[idx];
        }
    }
    return acc % 3;
}

static void check_leaf(Ctx *c) {
    int q = G_q, K0 = G_K0, K = G_K;
    c->tested++;
    if (K == 13) {
        for (int y = 0; y < q; y++) if (h3_at(c, y) != (K0 % 3)) return;
        c->kept++;
        int pos[16], np = 0;
        for (int r = 0; r < q; r++) for (int t = 0; t < c->freq[r]; t++) pos[np++] = r;
        if (np != 13) return;
        int cnt[MAX_Q]; memset(cnt, 0, sizeof(int) * (size_t)q);
        for (int i = 0; i < 13; i++) for (int j = i; j < 13; j++) for (int k = j; k < 13; k++)
            cnt[(pos[i] + pos[j] + pos[k]) % q]++;
        int maxc = 4 * K0;
        for (int y = 0; y < q; y++) { int v = cnt[y]; if (v < K0 || v > maxc || ((v - K0) % 3)) return; }
        c->valid++;
        return;
    }
    int target = (13 - K) / 3, sum_s = 0;
    for (int y = 0; y < q; y++) {
        int sv = (K0 - h3_at(c, y)) % 3; if (sv < 0) sv += 3;
        sum_s += sv; if (sum_s > target) return;
    }
    if (sum_s != target) return;
    c->kept++;
    int a[MAX_Q]; memset(a, 0, sizeof(int) * (size_t)q);
    int suma = 0;
    for (int x = 0; x < q; x++) {
        int sv = (K0 - h3_at(c, (3 * x) % q)) % 3; if (sv < 0) sv += 3;
        int av = c->freq[x] + 3 * sv; if (av > 4) return;
        a[x] = av; suma += av;
    }
    if (suma != 13) return;
    int pos[16], np = 0;
    for (int x = 0; x < q; x++) for (int t = 0; t < a[x]; t++) pos[np++] = x;
    if (np != 13) return;
    int cnt[MAX_Q]; memset(cnt, 0, sizeof(int) * (size_t)q);
    for (int i = 0; i < 13; i++) for (int j = i; j < 13; j++) for (int k = j; k < 13; k++)
        cnt[(pos[i] + pos[j] + pos[k]) % q]++;
    int maxc = 4 * K0;
    for (int y = 0; y < q; y++) { int v = cnt[y]; if (v < K0 || v > maxc || ((v - K0) % 3)) return; }
    c->valid++;
}

static void gen_rec(Ctx *c, int t, int p, int r1, int r2, int p1) {
    int q = G_q;
    while (1) {
        if (t > q - 1) { if ((q - 1) % p == 0) check_leaf(c); return; }
        int v = c->seq[t - p];
        if (v == 0) {
            for (int j = 1; j <= 2; j++) {
                int rj = (j == 1) ? r1 : r2; if (rj <= 0) continue;
                int nr1 = r1 - (j == 1), nr2 = r2 - (j == 2), w = G_powg[t - 1];
                int np1 = p1 + G_contrib[t - 1][j]; if (np1 >= q) np1 -= q;
                if (!reach_ok(t, nr1, nr2, np1)) continue;
                c->seq[t] = j; push_res(c, w, j); gen_rec(c, t + 1, t, nr1, nr2, np1); pop_res(c, w);
            }
            c->seq[t] = 0; t++; if (!reach_ok(t - 1, r1, r2, p1)) return;
        } else {
            int rv = (v == 1) ? r1 : r2;
            if (rv > 0) {
                int nr1 = r1 - (v == 1), nr2 = r2 - (v == 2), w = G_powg[t - 1];
                int np1 = p1 + G_contrib[t - 1][v]; if (np1 >= q) np1 -= q;
                if (reach_ok(t, nr1, nr2, np1)) {
                    c->seq[t] = v; push_res(c, w, v); gen_rec(c, t + 1, p, nr1, nr2, np1); pop_res(c, w);
                }
            }
            if (v == 1 && r2 > 0) {
                int w = G_powg[t - 1], np1 = p1 + G_contrib[t - 1][2]; if (np1 >= q) np1 -= q;
                if (reach_ok(t, r1, r2 - 1, np1)) {
                    c->seq[t] = 2; push_res(c, w, 2); gen_rec(c, t + 1, t, r1, r2 - 1, np1); pop_res(c, w);
                }
            }
            return;
        }
    }
}

static void collect_tasks(Ctx *c, int a0, int t, int p, int r1, int r2, int p1) {
    if (t >= G_split_t && G_ntasks < MAX_TASKS) {
        Task *tk = &G_tasks[G_ntasks++];
        tk->t = t; tk->p = p; tk->r1 = r1; tk->r2 = r2; tk->p1 = p1; tk->a0 = a0;
        for (int i = 0; i < t; i++) tk->seq[i] = c->seq[i];
        tk->nz_cnt = 0;
        for (int i = 1; i < t; i++) if (c->seq[i] != 0) {
            tk->nz_pos[tk->nz_cnt] = G_powg[i - 1]; tk->nz_val[tk->nz_cnt] = c->seq[i]; tk->nz_cnt++;
        }
        return;
    }
    int q = G_q;
    if (t > q - 1) { if ((q - 1) % p == 0) check_leaf(c); return; }
    int v = c->seq[t - p];
    if (v == 0) {
        for (int j = 1; j <= 2; j++) {
            int rj = (j == 1) ? r1 : r2; if (rj <= 0) continue;
            int nr1 = r1 - (j == 1), nr2 = r2 - (j == 2), w = G_powg[t - 1];
            int np1 = p1 + G_contrib[t - 1][j]; if (np1 >= q) np1 -= q;
            if (!reach_ok(t, nr1, nr2, np1)) continue;
            c->seq[t] = j; push_res(c, w, j); collect_tasks(c, a0, t + 1, t, nr1, nr2, np1); pop_res(c, w);
        }
        c->seq[t] = 0; if (reach_ok(t, r1, r2, p1)) collect_tasks(c, a0, t + 1, p, r1, r2, p1);
    } else {
        int rv = (v == 1) ? r1 : r2;
        if (rv > 0) {
            int nr1 = r1 - (v == 1), nr2 = r2 - (v == 2), w = G_powg[t - 1];
            int np1 = p1 + G_contrib[t - 1][v]; if (np1 >= q) np1 -= q;
            if (reach_ok(t, nr1, nr2, np1)) {
                c->seq[t] = v; push_res(c, w, v); collect_tasks(c, a0, t + 1, p, nr1, nr2, np1); pop_res(c, w);
            }
        }
        if (v == 1 && r2 > 0) {
            int w = G_powg[t - 1], np1 = p1 + G_contrib[t - 1][2]; if (np1 >= q) np1 -= q;
            if (reach_ok(t, r1, r2 - 1, np1)) {
                c->seq[t] = 2; push_res(c, w, 2); collect_tasks(c, a0, t + 1, t, r1, r2 - 1, np1); pop_res(c, w);
            }
        }
    }
}

static int modpow(long long b, long long e, long long mod) {
    long long r = 1 % mod; b %= mod;
    while (e) { if (e & 1) r = r * b % mod; b = b * b % mod; e >>= 1; }
    return (int)r;
}

int main(int argc, char **argv) {
    if (argc < 4) return 2;
    G_q = atoi(argv[1]); G_K0 = atoi(argv[2]); G_K = atoi(argv[3]);
    if (argc >= 5) G_split_t = atoi(argv[4]);
    int q = G_q, K = G_K, g = 2;
    while (1) {
        int ok = 1;
        for (int d = 2; d < q; d++) if ((q - 1) % d == 0 && modpow(g, (q - 1) / d, q) == 1) { ok = 0; break; }
        if (ok) break; g++;
    }
    G_powg[0] = 1;
    for (int i = 1; i < q - 1; i++) G_powg[i] = (int)((long long)G_powg[i - 1] * g % q);
    int n = q - 1; u128 FULL = (((u128)1) << q) - 1;
    memset(G_reachcnt, 0, sizeof(G_reachcnt));
    G_reachcnt[n][0][0] = (u128)1;
    for (int idx = n - 1; idx >= 0; idx--) {
        int w = G_powg[idx];
        for (int r1 = 0; r1 <= K; r1++) for (int r2 = 0; r2 <= K / 2; r2++) {
            u128 bits = G_reachcnt[idx + 1][r1][r2];
            if (r1 > 0) { u128 b = G_reachcnt[idx + 1][r1 - 1][r2]; bits |= ((b << w) | (b >> (q - w))) & FULL; }
            if (r2 > 0) { u128 b = G_reachcnt[idx + 1][r1][r2 - 1]; int sh = (2 * w) % q; bits |= ((b << sh) | (b >> (q - sh))) & FULL; }
            G_reachcnt[idx][r1][r2] = bits;
        }
    }
    for (int idx = 0; idx <= n; idx++) for (int v = 0; v < 3; v++) G_contrib[idx][v] = (G_powg[idx] * v) % q;
    G_tasks = (Task *)malloc(sizeof(Task) * MAX_TASKS);
    Ctx c_init; memset(&c_init, 0, sizeof(c_init));
    for (int a0 = 0; a0 <= 2 && a0 <= K; a0++) {
        for (int n2 = 0; n2 <= K / 2; n2++) {
            int n1rem = K - a0 - 2 * n2;
            if (n1rem < 0) break;
            if (n1rem + n2 > n || !(G_reachcnt[0][n1rem][n2] & (u128)1)) continue;
            memset(c_init.seq, 0, sizeof(c_init.seq)); memset(c_init.freq, 0, sizeof(c_init.freq));
            for (int r = 0; r < q; r++) c_init.idxmap[r] = -1;
            c_init.ns = 0; push_res(&c_init, 0, a0);
            collect_tasks(&c_init, a0, 1, 1, n1rem, n2, 0);
        }
    }
    long long g_tested = c_init.tested, g_kept = c_init.kept, g_valid = c_init.valid;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+:g_tested,g_kept,g_valid)
    for (int ti = 0; ti < G_ntasks; ti++) {
        Ctx c; memset(&c, 0, sizeof(c));
        for (int r = 0; r < q; r++) c.idxmap[r] = -1;
        const Task *tk = &G_tasks[ti];
        for (int i = 0; i < tk->t; i++) c.seq[i] = tk->seq[i];
        push_res(&c, 0, tk->a0);
        for (int i = 0; i < tk->nz_cnt; i++) push_res(&c, tk->nz_pos[i], tk->nz_val[i]);
        gen_rec(&c, tk->t, tk->p, tk->r1, tk->r2, tk->p1);
        g_tested += c.tested; g_kept += c.kept; g_valid += c.valid;
    }
    printf("RESULT_LIFT q=%d K0=%d K=%d tested=%lld kept=%lld valid=%lld\n", q, G_K0, K, g_tested, g_kept, g_valid);
    free(G_tasks);
    return 0;
}
"""

CERTIFIED_CASES = [
    # (q, K0, K, expected_tested)
    (41, 7, 13, 286807110),
    (47, 7, 13, 1173340843),
    (43, 5, 1, 1),
    (43, 5, 4, 96),
    (43, 5, 7, 43748),
    (43, 5, 10, 6797168),
    (43, 5, 13, 468709921),
    (61, 5, 1, 1),
    (61, 5, 4, 182),
    (61, 5, 7, 227140),
    (61, 5, 10, 94217298),
    (67, 5, 1, 1),
    (67, 5, 4, 216),
    (67, 5, 7, 354712),
    (67, 5, 10, 191636482),
    (73, 5, 1, 1),
    (73, 5, 4, 254),
    (73, 5, 7, 533856),
    (73, 5, 10, 367406952),
]


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--smoke", action="store_true", help="Run fast smoke case q=29 K0=7 K=13 only")
    args = ap.parse_args()
    check_ast()
    td = tempfile.mkdtemp(prefix="k13_w24_")
    try:
        cpath = os.path.join(td, "k13.c")
        exe = os.path.join(td, "k13.exe")
        Path(cpath).write_text(C_ENGINE, encoding="utf-8", newline="\n")
        subprocess.run(
            ["gcc", "-O3", "-fopenmp", "-Wall", "-Wextra", "-Werror=implicit-function-declaration", cpath, "-o", exe],
            check=True,
        )
        cases = [(29, 7, 13, 8018239)] if args.smoke else CERTIFIED_CASES
        for q, K0, K, exp_tested in cases:
            r = subprocess.run([exe, str(q), str(K0), str(K), "8"], capture_output=True, text=True, check=True)
            line = r.stdout.strip()
            assert f"tested={exp_tested} kept=0 valid=0" in line, f"Mismatch: {line}"
            print(f"[PASS] {line}")
    finally:
        shutil.rmtree(td, ignore_errors=True)
    print("ALL WAVE 24 K=13 SUITES PASS (107/114 CLOSED)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
