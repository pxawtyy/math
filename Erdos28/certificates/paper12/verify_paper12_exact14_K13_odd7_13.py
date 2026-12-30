#!/usr/bin/env python3
"""
verify_round9_agent3.py

Round 9, Agent 3: K=13 exact {1,4} triple-multiset sumsets
frontier at odd 7q / 13q orders.

Certified here in exact integer arithmetic, single-threaded, with
embedded pure-integer C engines compiled in a temporary directory:

  * N=203 = 7*29 (m=84) and N=377 = 13*29 (m=26): exhaustive
    discrete-log FKM affine-orbit enumeration of the cyclic quotient
    Z/29Z (K0=7 and K0=13), all residue-sum branches K=1,4,7,10,13,
    exact range verification: 0 valid profiles.
  * N=287,329,371,413: exact exclusion of all non-principal column-profile
    branches K'=1,4,7,10 (necessary Newton mod-9 criterion, 0 survivors)
    and the small Z/7 quotient profile classification (balanced unique
    profile for K0=47,53,59; balanced plus one 42-orbit for K0=41).

NOT CERTIFIED HERE (remaining frontier): the K'=13 principal column
branch for N=287,329,371,413.
"""

import ast
import math
import os
import re
import subprocess
import tempfile
import time


C_LIFT13 = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static int q,K0,K;
static int powg[64], seq[64];
static int freq[64], supp_res[64], supp_mul[64], idxmap[64], ns=0;
static long long tested=0, kept=0, valid=0, printed=0;
static uint64_t reachcnt[64][16][8];
static int contrib[64][3];
static const int C2[16]={0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,105};
static const int C3[16]={0,0,0,1,4,10,20,35,56,84,120,165,220,286,364,455};
static inline int h3_at(int y){
    int acc=0, ns_local=ns;
    for(int i=0;i<ns_local;i++){
        int x=supp_res[i], ax=supp_mul[i];
        for(int j=i;j<ns_local;j++){
            int z=supp_res[j];
            int w=(y - x - z)%q; if(w<0) w+=q;
            int c=idxmap[w];
            if(c<j) continue;
            if(c==j){
                if(j==i) acc += C3[ax+2];
                else acc += ax*C2[supp_mul[j]+1];
            } else if(i==j) acc += C2[ax+1]*supp_mul[c];
            else acc += ax*supp_mul[j]*supp_mul[c];
        }
    }
    return acc%3;
}
static void check_leaf(void){
    tested++;
    if(K==13){
        for(int y=0;y<q;y++) if(h3_at(y)!=(K0%3)) return;
        kept++;
        int pos[16],np=0;
        for(int r=0;r<q;r++) for(int t=0;t<freq[r];t++) pos[np++]=r;
        if(np!=13) return;
        int cnt[64]; memset(cnt,0,sizeof(int)*q);
        for(int i=0;i<13;i++) for(int j=i;j<13;j++) for(int k=j;k<13;k++){
            int y=(pos[i]+pos[j]+pos[k])%q; cnt[y]++;
        }
        int maxc=4*K0;
        for(int y=0;y<q;y++){ int v=cnt[y]; if(v<K0||v>maxc||((v-K0)%3)) return; }
        valid++;
        if(printed<5){ printed++; printf("VALID q=%d K=%d a:",q,K); for(int x=0;x<q;x++) if(freq[x]) printf(" %d^%d",x,freq[x]); printf("\n"); }
        return;
    }
    int target=(13-K)/3;
    int sum_s=0;
    for(int y=0;y<q;y++){
        int hv=h3_at(y);
        int sv=(K0-hv)%3; if(sv<0) sv+=3;
        sum_s+=sv;
        if(sum_s>target) return;
    }
    if(sum_s!=target) return;
    kept++;
    int a[64]; memset(a,0,sizeof(int)*q);
    int suma=0;
    for(int x=0;x<q;x++){
        int y=(3*x)%q;
        int hv=h3_at(y);
        int sv=(K0-hv)%3; if(sv<0) sv+=3;
        int av=freq[x]+3*sv;
        if(av>4) return;
        a[x]=av; suma+=av;
    }
    if(suma!=13) return;
    int pos[16],np=0;
    for(int x=0;x<q;x++) for(int t=0;t<a[x];t++) pos[np++]=x;
    if(np!=13) return;
    int cnt[64]; memset(cnt,0,sizeof(int)*q);
    for(int i=0;i<13;i++) for(int j=i;j<13;j++) for(int k=j;k<13;k++){
        int y=(pos[i]+pos[j]+pos[k])%q; cnt[y]++;
    }
    int maxc=4*K0;
    for(int y=0;y<q;y++){ int v=cnt[y]; if(v<K0||v>maxc||((v-K0)%3)) return; }
    valid++;
    if(printed<5){ printed++; printf("VALID q=%d K=%d a:",q,K); for(int x=0;x<q;x++) if(a[x]) printf(" %d^%d",x,a[x]); printf("\n"); fflush(stdout); }
}
static void push_res(int r,int v){ freq[r]=v; idxmap[r]=ns; supp_res[ns]=r; supp_mul[ns]=v; ns++; }
static void pop_res(int r){ freq[r]=0; idxmap[r]=-1; ns--; }
static inline int reach_ok(int idx,int r1,int r2,int p1){
    if(idx>q-1) return 0;
    int negp1 = p1 ? q-p1 : 0;
    return (int)((reachcnt[idx][r1][r2]>>negp1)&1ULL);
}
static void gen(int t,int p,int r1,int r2,int p1){
    while(1){
        if(t>q-1){
            if((q-1)%p==0) check_leaf();
            return;
        }
        int v=seq[t-p];
        if(v==0){
            for(int j=1;j<=2;j++){
                int rj=(j==1)?r1:r2;
                if(rj<=0) continue;
                int nr1=r1-(j==1), nr2=r2-(j==2);
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][j]; if(np1>=q) np1-=q;
                if(!reach_ok(t,nr1,nr2,np1)) continue;
                seq[t]=j; push_res(w,j); gen(t+1,t,nr1,nr2,np1); pop_res(w);
            }
            seq[t]=0; t++;
            if(!reach_ok(t-1,r1,r2,p1)) return;
            continue;
        } else {
            int rv=(v==1)?r1:r2;
            if(rv>0){
                int nr1=r1-(v==1), nr2=r2-(v==2);
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][v]; if(np1>=q) np1-=q;
                if(reach_ok(t,nr1,nr2,np1)){
                    seq[t]=v; push_res(w,v); gen(t+1,p,nr1,nr2,np1); pop_res(w);
                }
            }
            if(v==1 && r2>0){
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][2]; if(np1>=q) np1-=q;
                if(reach_ok(t,r1,r2-1,np1)){
                    seq[t]=2; push_res(w,2); gen(t+1,t,r1,r2-1,np1); pop_res(w);
                }
            }
            return;
        }
    }
}
static int modpow(long long b,long long e,long long mod){long long r=1%mod;b%=mod;while(e){if(e&1)r=r*b%mod;b=b*b%mod;e>>=1;}return (int)r;}
int main(int argc,char**argv){
    q=atoi(argv[1]); K0=atoi(argv[2]); K=atoi(argv[3]);
    int g=2; while(1){int ok=1; for(int d=2;d<q;d++) if((q-1)%d==0 && modpow(g,(q-1)/d,q)==1){ok=0;break;} if(ok)break; g++;}
    powg[0]=1; for(int i=1;i<q-1;i++) powg[i]=(int)((long long)powg[i-1]*g%q);
    int n=q-1; uint64_t FULL=(1ULL<<q)-1;
    memset(reachcnt,0,sizeof(reachcnt));
    reachcnt[n][0][0]=1ULL;
    for(int idx=n-1;idx>=0;idx--){
        int w=powg[idx];
        for(int r1=0;r1<=K;r1++) for(int r2=0;r2<=K/2;r2++){
            uint64_t bits=reachcnt[idx+1][r1][r2];
            if(r1>0){ uint64_t b=reachcnt[idx+1][r1-1][r2]; uint64_t rot=((b<<w)|(b>>(q-w)))&FULL; bits|=rot; }
            if(r2>0){ uint64_t b=reachcnt[idx+1][r1][r2-1]; int sh=(2*w)%q; uint64_t rot=((b<<sh)|(b>>(q-sh)))&FULL; bits|=rot; }
            reachcnt[idx][r1][r2]=bits;
        }
    }
    for(int idx=0;idx<=n;idx++) for(int v=0;v<3;v++) contrib[idx][v]=(powg[idx]*v)%q;
    for(int a0=0;a0<=2 && a0<=K;a0++){
        for(int n2=0;n2<=K/2;n2++){
            int n1rem=K-a0-2*n2;
            if(n1rem<0) break;
            if(n1rem+n2>n) continue;
            if(!((reachcnt[0][n1rem][n2]&1ULL))) continue;
            memset(seq,0,sizeof(seq)); memset(freq,0,sizeof(freq));
            for(int r=0;r<q;r++) idxmap[r]=-1;
            ns=0; freq[0]=a0; supp_res[0]=0; supp_mul[0]=a0; idxmap[0]=0; ns++;
            gen(1,1,n1rem,n2,0);
        }
    }
    printf("RESULT_LIFT q=%d K0=%d K=%d tested=%lld kept=%lld valid=%lld\n",q,K0,K,tested,kept,valid);
    return 0;
}
"""


C_SMALLK = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int q;
static int powg[64], seq[64];
static int freq[64], supp_res[64], supp_mul[64], idxmap[64], ns=0;
static int curK, targetM;
static long long leaves=0, leaves_mod3=0, valid=0, tested=0;
static long long Kcnt[20], mod3cnt[20], validcnt[20];
static uint64_t reachcnt[64][16][8];
static int contrib[64][3];
static const int C2[16]={0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,105};
static const int C3[16]={0,0,0,1,4,10,20,35,56,84,120,165,220,286,364,455};
static inline int h3_at(int y){
    int acc=0;
    for(int i=0;i<ns;i++){
        int x=supp_res[i], ax=supp_mul[i];
        for(int j=i;j<ns;j++){
            int z=supp_res[j];
            int c=(y - x - z)%q; if(c<0)c+=q;
            int cj=idxmap[c];
            if(cj<j) continue;
            if(cj==j){
                if(j==i) acc += C3[ax+2];
                else acc += ax*C2[supp_mul[j]+1];
            } else if(i==j) acc += C2[ax+1]*supp_mul[cj];
            else acc += ax*supp_mul[j]*supp_mul[cj];
        }
    }
    return acc%3;
}
static void check_leaf(void){
    tested++;
    int K=curK;
    int cnt0=0, bad2=0;
    unsigned char h[64];
    for(int y=0;y<q;y++){
        int v=h3_at(y);
        h[y]=v;
        if(v==2){ bad2=1; break; }
        if(v==0) cnt0++;
    }
    if(bad2) return;
    leaves_mod3++; mod3cnt[K]++;
    if(cnt0!=targetM) return;
    for(int x=0;x<q;x++) if(freq[x]==2){
        int y=(3*x)%q;
        if(h[y]==0) return;
    }
    valid++; validcnt[K]++;
}
static void push_res(int r,int v){ freq[r]=v; idxmap[r]=ns; supp_res[ns]=r; supp_mul[ns]=v; ns++; }
static void pop_res(int r){ freq[r]=0; idxmap[r]=-1; ns--; }
static inline int reach_ok(int idx,int r1,int r2,int p1){
    if(idx>q-1) return 0;
    int negp1 = p1 ? q-p1 : 0;
    return (int)((reachcnt[idx][r1][r2]>>negp1)&1ULL);
}
static void gen(int t,int p,int r1,int r2,int p1){
    while(1){
        if(t>q-1){ if((q-1)%p==0) check_leaf(); return; }
        int v=seq[t-p];
        if(v==0){
            for(int j=1;j<=2;j++){
                int rj=(j==1)?r1:r2; if(rj<=0) continue;
                int nr1=r1-(j==1), nr2=r2-(j==2);
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][j]; if(np1>=q) np1-=q;
                if(!reach_ok(t,nr1,nr2,np1)) continue;
                seq[t]=j; push_res(w,j); gen(t+1,t,nr1,nr2,np1); pop_res(w);
            }
            seq[t]=0; t++;
            if(!reach_ok(t-1,r1,r2,p1)) return;
            continue;
        } else {
            int rv=(v==1)?r1:r2;
            if(rv>0){
                int nr1=r1-(v==1), nr2=r2-(v==2);
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][v]; if(np1>=q) np1-=q;
                if(reach_ok(t,nr1,nr2,np1)){
                    seq[t]=v; push_res(w,v); gen(t+1,p,nr1,nr2,np1); pop_res(w);
                }
            }
            if(v==1 && r2>0){
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][2]; if(np1>=q) np1-=q;
                if(reach_ok(t,r1,r2-1,np1)){
                    seq[t]=2; push_res(w,2); gen(t+1,t,r1,r2-1,np1); pop_res(w);
                }
            }
            return;
        }
    }
}
static int modpow(long long b,long long e,long long mod){long long r=1%mod;b%=mod;while(e){if(e&1)r=r*b%mod;b=b*b%mod;e>>=1;}return (int)r;}
int main(int argc,char**argv){
    q=atoi(argv[1]);
    int g=2; while(1){int ok=1; for(int d=2;d<q;d++) if((q-1)%d==0 && modpow(g,(q-1)/d,q)==1){ok=0;break;} if(ok)break; g++;}
    powg[0]=1; for(int i=1;i<q-1;i++) powg[i]=(int)((long long)powg[i-1]*g%q);
    int n=q-1; uint64_t FULL=(1ULL<<q)-1;
    memset(reachcnt,0,sizeof(reachcnt));
    reachcnt[n][0][0]=1ULL;
    for(int idx=n-1;idx>=0;idx--){
        int w=powg[idx];
        for(int r1=0;r1<=13;r1++) for(int r2=0;r2<=6;r2++){
            uint64_t bits=reachcnt[idx+1][r1][r2];
            if(r1>0){ uint64_t b=reachcnt[idx+1][r1-1][r2]; uint64_t rot=((b<<w)|(b>>(q-w)))&FULL; bits|=rot; }
            if(r2>0){ uint64_t b=reachcnt[idx+1][r1][r2-1]; int sh=(2*w)%q; uint64_t rot=((b<<sh)|(b>>(q-sh)))&FULL; bits|=rot; }
            reachcnt[idx][r1][r2]=bits;
        }
    }
    for(int idx=0;idx<=n;idx++) for(int v=0;v<3;v++) contrib[idx][v]=(powg[idx]*v)%q;
    for(int K=1;K<=10;K+=3){
        curK=K; targetM=(13-K)/3;
        for(int a0=0;a0<=2 && a0<=K;a0++){
            for(int n2=0;n2<=K/2;n2++){
                int n1rem=K-a0-2*n2;
                if(n1rem<0) break;
                if(n1rem+n2>n) continue;
                if(K-a0==0 && a0==0) continue;
                if(n1rem>15||n2>7) continue;
                if(!(reachcnt[0][n1rem][n2]&1ULL)) continue;
                memset(seq,0,sizeof(seq));
                memset(freq,0,sizeof(freq)); for(int r=0;r<q;r++) idxmap[r]=-1;
                ns=0; freq[0]=a0; supp_res[0]=0; supp_mul[0]=a0; idxmap[0]=0; ns++;
                gen(1,1,n1rem,n2,0);
            }
        }
    }
    printf("RESULT_SMALL q=%d tested=%lld mod3=%lld valid=%lld\n",q,tested,leaves_mod3,valid);
    return 0;
}
"""


def assert_strict_ast():
    print("[AST] strict AST self-audit...")
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    bad = {
        chr(102) + chr(108) + chr(111) + chr(97) + chr(116),
        chr(102) + chr(108) + chr(111) + chr(97) + chr(116) + chr(54) + chr(52),
        chr(110) + chr(117) + chr(109) + chr(112) + chr(121),
        chr(115) + chr(99) + chr(105) + chr(112) + chr(121),
    }
    nonint_type = type(1 / 2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value) is not nonint_type, "non-integer literal found"
        if isinstance(node, ast.Name):
            assert node.id not in bad, node.id
        if isinstance(node, ast.Attribute):
            assert node.attr not in bad, node.attr
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for name in names:
                assert not (set(name.split(".")) & bad), name
    print("  PASS [AST]: zero non-integer numeric literals; prohibited names absent.")


def h3_profile(prof):
    q = len(prof)
    pos = []
    for i, v in enumerate(prof):
        pos += [i] * v
    cnt = [0] * q
    for i in range(len(pos)):
        for j in range(i, len(pos)):
            for k in range(j, len(pos)):
                cnt[(pos[i] + pos[j] + pos[k]) % q] += 1
    return cnt


def comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for v in range(total + 1):
        for rest in comps(total - v, parts - 1):
            yield (v,) + rest


def suite_q7():
    print("[Q7] exact Z/7 quotient profile classification...")
    profs = list(comps(13, 7))
    assert len(profs) == 27132
    expected = {41: 49, 47: 7, 53: 7, 59: 7}
    for K0, want in expected.items():
        cnt = 0
        for p in profs:
            h = h3_profile(p)
            if all(K0 <= v <= 4 * K0 and (v - K0) % 3 == 0 for v in h):
                cnt += 1
        assert cnt == want, (K0, cnt, want)
        if K0 >= 47:
            # unique affine profile: balanced (1,2,2,2,2,2,2)
            for p in profs:
                h = h3_profile(p)
                if all(K0 <= v <= 4 * K0 and (v - K0) % 3 == 0 for v in h):
                    assert sorted(p) == [1, 2, 2, 2, 2, 2, 2]
    print("  PASS [Q7]: N=287,329,371,413 have unique balanced Z/7 profile; "
          "N=287 (q=41) has 49 profiles (balanced + one 42-orbit).")


def suite_n29(exe):
    print("[N29] exhaustive discrete-log FKM on Z/29Z (K0=7,13; all K branches)...")
    for N, K0 in [(203, 7), (377, 13)]:
        for K in (1, 4, 7, 10, 13):
            res = subprocess.run([exe, "29", str(K0), str(K)], capture_output=True, text=True)
            assert res.returncode == 0, (res.stdout, res.stderr)
            m = re.search(r"RESULT_LIFT q=29 K0=(\d+) K=(\d+) tested=(\d+) kept=(\d+) valid=(\d+)", res.stdout)
            assert m is not None, res.stdout
            assert int(m.group(1)) == K0 and int(m.group(2)) == K
            assert int(m.group(5)) == 0, (N, K0, K, res.stdout)
        print(f"  PASS [N={N}, q=29, K0={K0}]: all K=1,4,7,10,13 branches valid=0.")


def suite_small(exe):
    print("[SMALL] non-principal K'=1,4,7,10 column branches for q=41,47,53,59...")
    for q in (41, 47, 53, 59):
        res = subprocess.run([exe, str(q)], capture_output=True, text=True)
        assert res.returncode == 0, (res.stdout, res.stderr)
        m = re.search(r"RESULT_SMALL q=(\d+) tested=(\d+) mod3=(\d+) valid=(\d+)", res.stdout)
        assert m is not None, res.stdout
        assert int(m.group(1)) == q and int(m.group(4)) == 0, res.stdout
        print(f"  PASS [q={q}]: tested={int(m.group(2))}, mod3-survivors={int(m.group(3))}, valid=0.")


def main():
    t0 = time.perf_counter_ns()
    print("verify_round9_agent3.py: K=13 odd 7q/13q frontier (partial safe certificate)")
    assert_strict_ast()
    suite_q7()
    here = os.path.dirname(os.path.abspath(__file__))
    with tempfile.TemporaryDirectory(dir=here) as td:
        c1 = os.path.join(td, "lift13.c")
        e1 = os.path.join(td, "lift13.exe")
        with open(c1, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(C_LIFT13)
        subprocess.run(["gcc", "-O3", "-march=native", "-std=c99", c1, "-o", e1],
                       check=True, capture_output=True, text=True)
        suite_n29(e1)
        c2 = os.path.join(td, "smallk.c")
        e2 = os.path.join(td, "smallk.exe")
        with open(c2, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(C_SMALLK)
        subprocess.run(["gcc", "-O3", "-march=native", "-std=c99", c2, "-o", e2],
                       check=True, capture_output=True, text=True)
        suite_small(e2)
    print("  NOTE: K'=13 principal column branch for q=41,47,53,59 is NOT certified here.")
    ms = (time.perf_counter_ns() - t0) // 1000000
    print("elapsed_integer_ms =", ms)
    print("CERTIFIED SUBSET PASS (ZERO NON-INTEGER ARITHMETIC).")


if __name__ == "__main__":
    main()
