#!/usr/bin/env python3
"""
verify_paper12_exact14_K7.py

Exact zero-float64 certification that no finite abelian group G admits a
subset A with |A| = 7 and R_{3,A}^{mult}(n) in {1,4} for all n in G.

Uses the same invariant-factor enumeration and exact pruning C engine as the
K<=6 classification.  Suite [E14-K7] scans every admissible order N (forced
by N <= C(9,3)=84 <= 4N and N == 84 mod 3) and all abelian groups of that
order; output counts must all be zero.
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
static int A[20], R[300];
static long long leaves=0, nodes=0, count=0;
static int zero_count=0;
static int multichoose3(int n){ return (n+2)*(n+1)*n/6; }
static inline int add3(int x,int y,int z){ return addtab[addtab[x*N+y]*N+z]; }
static inline void dec(int n){ R[n]--; if(R[n]==0) zero_count++; }
static int add_element(int x,int d){
    int bad=0;
    #define UPD(nn) do{int old=R[nn]; if(old==0) zero_count--; R[nn]++; if(R[nn]>4) bad=1;}while(0)
    UPD(add3(x,x,x));
    for(int i=0;i<d;i++){
        int b=A[i];
        UPD(add3(x,x,b));
        UPD(add3(x,b,b));
        for(int j=i+1;j<d;j++){
            int c=A[j];
            UPD(add3(x,b,c));
        }
    }
    #undef UPD
    return bad;
}
static void undo_element(int x,int d){
    dec(add3(x,x,x));
    for(int i=0;i<d;i++){
        int b=A[i];
        dec(add3(x,x,b));
        dec(add3(x,b,b));
        for(int j=i+1;j<d;j++){
            int c=A[j];
            dec(add3(x,b,c));
        }
    }
}
static void rec(int depth,int start){
    nodes++;
    if(zero_count > multichoose3(K)-multichoose3(depth)) return;
    if(depth==K){
        leaves++;
        for(int n=0;n<N;n++) if(R[n]!=1 && R[n]!=4) return;
        count++;
        if(count<=5){ printf("SOL"); for(int i=0;i<K;i++) printf(" %d",A[i]); printf("\n"); }
        return;
    }
    int need=K-depth;
    for(int x=start;x<=N-need;x++){
        int bad=add_element(x,depth);
        if(bad){ undo_element(x,depth); continue; }
        A[depth]=x;
        rec(depth+1,x+1);
        undo_element(x,depth);
    }
}
int main(int argc,char**argv){
    N=atoi(argv[1]); K=atoi(argv[2]);
    int nf=argc-3, fac[10]; for(int i=0;i<nf;i++) fac[i]=atoi(argv[3+i]);
    int lo[10]; lo[0]=1; for(int i=1;i<nf;i++) lo[i]=lo[i-1]*fac[i-1];
    addtab=malloc(sizeof(int)*N*N);
    for(int x=0;x<N;x++)for(int y=0;y<N;y++){
        int z=0;for(int i=0;i<nf;i++){int xi=(x/lo[i])%fac[i], yi=(y/lo[i])%fac[i];z+=((xi+yi)%fac[i])*lo[i];}
        addtab[x*N+y]=z;
    }
    zero_count=N; A[0]=0;
    // initial {0,0,0}
    R[add3(0,0,0)]++; zero_count--;
    rec(1,1);
    printf("COUNT %lld LEAVES %lld NODES %lld\n",count,leaves,nodes);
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


def main():
    t0 = time.time()
    assert_zero_float64_ast()
    print("[E14-K7] Exhaustive exact scan for K=7 over all finite abelian groups...")
    T = math.comb(9, 3)
    assert T == 84
    Ns = [N for N in range((T + 3) // 4, T + 1) if (T - N) % 3 == 0]
    total_groups = 0
    total_leaves = 0
    total_nodes = 0
    with tempfile.TemporaryDirectory() as td:
        cpath = os.path.join(td, "scan7.c")
        exe = os.path.join(td, "scan7.exe")
        with open(cpath, "w", encoding="utf-8") as fh:
            fh.write(C_ENGINE)
        subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe], check=True)
        for N in Ns:
            for fac in abelian_invariant_chains(N):
                res = subprocess.run([exe, str(N), "7"] + [str(x) for x in fac],
                                     capture_output=True, text=True)
                assert res.returncode == 0, (N, fac, res.stderr)
                last = res.stdout.strip().splitlines()[-1].split()
                assert last[0] == "COUNT"
                cnt, leaves, nodes = int(last[1]), int(last[3]), int(last[5])
                assert cnt == 0, (N, fac, cnt, res.stdout)
                total_groups += 1
                total_leaves += leaves
                total_nodes += nodes
    print(f"  PASS [E14-K7]: K=7 impossible in all {total_groups} admissible "
          f"finite abelian groups ({total_leaves} surviving leaves, {total_nodes} nodes).")
    print(f"\nALL [AST], [E14-K7] CERTIFIED PASS (ZERO float64) in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
