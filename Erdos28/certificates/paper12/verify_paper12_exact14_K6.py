#!/usr/bin/env python3
"""
verify_paper12_exact14_K6.py

Exact zero-float64 certification of the classification of finite abelian
groups G and subsets A with 2 <= |A| = K <= 6 satisfying
R_{3,A}^{mult}(n) in {1,4} for every n in G.

The finite search is exact: for each admissible group order N (forced by
N <= C(K+2,3) <= 4N and C(K+2,3) = N mod 3), all finite abelian groups of
order N are enumerated via invariant-factor chains, and all K-subsets A
containing 0 are tested using an embedded C engine.

Suites:
  [AST] strict zero-float64 AST audit of this file;
  [E14-1] exhaustive K <= 6 classification and solution counts;
  [E14-2] direct verification of the four representative solution orbits.
"""

import ast
import math
import os
import subprocess
import tempfile
import time

FORBIDDEN = {"float", "float64", "numpy", "scipy"}


def assert_zero_float64_ast():
    print("[AST] Running strict zero-float64 AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value).__name__ != "float"
        if isinstance(node, ast.Name):
            assert node.id not in FORBIDDEN, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in FORBIDDEN, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = ([a.name for a in node.names]
                     if isinstance(node, ast.Import) else [node.module or ""])
            for name in names:
                assert not (set(name.split(".")) & FORBIDDEN), name
    print("  PASS [AST]: zero float literals and zero forbidden references.")


C_ENGINE = r"""
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int N,K;
static int *addtab;
static int A[16], R[512];
static long long checked=0, count=0;

static void test(void){
    memset(R,0,sizeof(int)*N);
    for(int i=0;i<K;i++){
        int ai=A[i];
        for(int j=i;j<K;j++){
            int aij=addtab[ai*N+A[j]];
            for(int l=j;l<K;l++) R[addtab[aij*N+A[l]]]++;
        }
    }
    for(int n=0;n<N;n++) if(R[n]!=1 && R[n]!=4) return;
    count++;
    if(count<=200){ printf("SOL"); for(int i=0;i<K;i++) printf(" %d",A[i]); printf("\n"); }
}
static void rec(int depth,int start){
    if(depth==K){ test(); checked++; return; }
    int need=K-depth;
    for(int x=start;x<=N-need;x++){ A[depth]=x; rec(depth+1,x+1); }
}
int main(int argc,char**argv){
    N=atoi(argv[1]); K=atoi(argv[2]);
    int nf=argc-3, fac[10];
    for(int i=0;i<nf;i++) fac[i]=atoi(argv[3+i]);
    int lo[10]; lo[0]=1; for(int i=1;i<nf;i++) lo[i]=lo[i-1]*fac[i-1];
    addtab=malloc(sizeof(int)*N*N);
    for(int x=0;x<N;x++)for(int y=0;y<N;y++){
        int z=0;
        for(int i=0;i<nf;i++){
            int xi=(x/lo[i])%fac[i], yi=(y/lo[i])%fac[i];
            z+=((xi+yi)%fac[i])*lo[i];
        }
        addtab[x*N+y]=z;
    }
    A[0]=0; rec(1,1);
    printf("COUNT %lld CHECKED %lld\n",count,checked);
    free(addtab);
    return 0;
}
"""


def abelian_invariant_chains(n):
    out = []

    def rec(rem, minf, cur):
        if rem == 1:
            out.append(tuple(cur))
            return
        for f in range(minf, rem + 1):
            if rem % f == 0:
                rec(rem // f, f, cur + [f])

    rec(n, 2, [])
    return [f for f in out if all(f[i + 1] % f[i] == 0 for i in range(len(f) - 1))]


def candidates_for_K(K):
    T = math.comb(K + 2, 3)
    Ns = [N for N in range((T + 3) // 4, T + 1)
          if N >= 1 and (T - N) % 3 == 0]
    pairs = []
    for N in Ns:
        for fac in abelian_invariant_chains(N):
            pairs.append((N, fac))
    return pairs


def suite_e14_1():
    print("[E14-1] Exhaustive exact classification for 2 <= |A| <= 6...")
    expected_counts = {
        (2, 4, (4,)): 2,
        (4, 5, (5,)): 4,
        (4, 8, (2, 2, 2)): 28,
        (5, 20, (2, 10)): 10,
    }
    results = {}
    total_checked = 0
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "scan.c")
        exe = os.path.join(td, "scan.exe")
        with open(cpath, "w", encoding="utf-8") as fh:
            fh.write(C_ENGINE)
        subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe], check=True)
        for K in range(2, 7):
            for N, fac in candidates_for_K(K):
                res = subprocess.run([exe, str(N), str(K)] + [str(x) for x in fac],
                                     capture_output=True, text=True)
                assert res.returncode == 0, (N, K, fac, res.stderr)
                lines = res.stdout.strip().splitlines()
                tail = lines[-1].split()
                assert tail[0] == "COUNT" and tail[2] == "CHECKED"
                cnt = int(tail[1])
                checked = int(tail[3])
                total_checked += checked
                results[(K, N, fac)] = cnt
                if cnt:
                    sols = [ln for ln in lines if ln.startswith("SOL")]
                    assert len(sols) <= 200
                    # Store first representative as tuple.
                    first = tuple(int(x) for x in sols[0].split()[1:])
                    results[(K, N, fac, "first")] = first
    nonzero = {key[:3]: val for key, val in results.items() if len(key) == 3 and val}
    assert nonzero == expected_counts, (nonzero, expected_counts)
    assert all(val == 0 for key, val in results.items()
               if len(key) == 3 and key not in expected_counts)
    print(f"  PASS [E14-1]: {total_checked} normalized subsets checked; "
          f"exactly four solution types, with raw counts {expected_counts}.")


def group_add(x, y, factors):
    out = []
    for xi, yi, q in zip(x, y, factors):
        out.append((xi + yi) % q)
    return tuple(out)


def element_tuples(N, factors):
    # Matches the mixed-radix encoding in C_ENGINE.
    elems = []
    for x in range(N):
        t = []
        for q in factors:
            t.append(x % q)
            x //= q
        elems.append(tuple(t))
    return elems


def multiset_reps(A, factors, N):
    elems = element_tuples(N, factors)
    pts = [elems[i] for i in A]
    counts = {}
    k = len(pts)
    for i in range(k):
        for j in range(i, k):
            for l in range(j, k):
                s = group_add(group_add(pts[i], pts[j], factors),
                              pts[l], factors)
                counts[s] = counts.get(s, 0) + 1
    assert len(counts) == N
    return sorted(counts.values())


def suite_e14_2():
    print("[E14-2] Direct verification of the four representative solutions...")
    reps = [
        ((4,), [0, 1], 1),
        ((5,), [0, 1, 2, 3], 4),
        ((2, 2, 2), [0, 1, 2, 4], None),
        ((2, 10), [0, 2, 3, 4, 13], None),
    ]
    for factors, A, const in reps:
        N = 1
        for q in factors:
            N *= q
        vals = multiset_reps(A, factors, N)
        assert all(v in (1, 4) for v in vals)
        if const is not None:
            assert all(v == const for v in vals)
        if factors == (2, 2, 2):
            assert vals.count(1) == 4 and vals.count(4) == 4
        if factors == (2, 10):
            assert vals.count(1) == 15 and vals.count(4) == 5
    print("  PASS [E14-2]: all four orbit representatives directly verified.")


def main():
    t0 = time.time()
    assert_zero_float64_ast()
    suite_e14_1()
    suite_e14_2()
    print(f"\nALL [AST], [E14-1]--[E14-2] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
