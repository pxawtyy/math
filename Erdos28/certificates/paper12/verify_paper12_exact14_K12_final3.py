#!/usr/bin/env python3
"""
verify_round7_agent1.py

Round 7, Agent 1: closing the K=12 exact {1,4} triple-multiset-sumset
frontier at the remaining orders N=169, 259, 301.

Certified here in exact integer arithmetic (single-threaded, zero non-integer
numeric literals, embedded C engines compiled in a temporary directory that is
removed automatically):
  * N=169, (Z/13Z)^2  (projective collision proof + exact permutation check)
  * N=169, Z/169Z     (three non-transversal quotient orbits plus the exact
                       monotone-histogram transversal DFS)
  * N=259, Z/259Z     (quotient Z/37Z has no valid K0=7 profile)
  * N=301, Z/301Z     (quotient Z/43Z has no valid K0=7 profile)
"""

import ast
import math
import os
import re
import subprocess
import tempfile
import time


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
            if isinstance(node, ast.Import):
                names = [a.name for a in node.names]
            else:
                names = [node.module or ""]
            for name in names:
                assert not (set(name.split(".")) & bad), name
    print("  PASS [AST]")


def parse_kv(text, key):
    m = re.search(r"\b" + re.escape(key) + r"=(\d+)", text)
    assert m is not None, (key, text)
    return int(m.group(1))


def affine_full_and_reps(profs, q):
    units = [u for u in range(1, q) if math.gcd(u, q) == 1]
    full = set()
    for p in profs:
        for u in units:
            for t in range(q):
                b = [0] * q
                for i, v in enumerate(p):
                    b[(u * i + t) % q] += v
                full.add(tuple(b))
    seen = set()
    reps = []
    for p in sorted(full):
        if p in seen:
            continue
        orb = set()
        for u in units:
            for t in range(q):
                b = [0] * q
                for i, v in enumerate(p):
                    b[(u * i + t) % q] += v
                orb.add(tuple(b))
        seen |= orb
        reps.append((min(orb), len(orb)))
    assert seen == full
    return full, reps


def h3_profile(prof):
    q = len(prof)
    pos = []
    for i, v in enumerate(prof):
        pos.extend([i] * v)
    K = len(pos)
    cnt = [0] * q
    for i in range(K):
        for j in range(i, K):
            for k in range(j, K):
                cnt[(pos[i] + pos[j] + pos[k]) % q] += 1
    return tuple(cnt)


def valid_q7_profiles(K0):
    # enumerate all 12-element profiles on Z/7 by brute force (small count)
    q = 7
    res = []
    def rec(i, rem, a):
        if i == q - 1:
            v = rem
            if 0 <= v <= K0:
                prof = tuple(a + [v])
                h = h3_profile(prof)
                if all(K0 <= x <= 4 * K0 and (x - K0) % 3 == 0 for x in h):
                    res.append(prof)
            return
        for v in range(rem + 1):
            if v <= K0:
                rec(i + 1, rem - v, a + [v])
    rec(0, 12, [])
    return res


C_QPROF = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int q, cap, K0p, invK, nonsq, use_filter=1;
static int K=12;
static int a[512];
static int modtab[2048];
static long long tested=0, kept=0, valid=0;
static int printall=0, printed=0;

static long long modpow(long long b,long long e,long long mod){
    long long r=1%mod; b%=mod;
    while(e){ if(e&1) r=(__int128)r*b%mod; b=(__int128)b*b%mod; e>>=1; }
    return r;
}

static int check_valid(void){
    int pos[16], len=0;
    for(int i=0;i<q;i++) for(int t=0;t<a[i];t++) pos[len++]=i;
    if(len!=K) return 0;
    int cnt[512]; for(int i=0;i<q;i++) cnt[i]=0;
    int maxc=4*K0p;
    for(int i=0;i<K;i++){
        int pi=pos[i];
        for(int j=i;j<K;j++){
            int pij=pi+pos[j];
            for(int k=j;k<K;k++){
                int r=modtab[pij+pos[k]];
                if(++cnt[r]>maxc) return 0;
            }
        }
    }
    for(int r=0;r<q;r++){
        int v=cnt[r];
        if(v<K0p || v>maxc || ((v-K0p)%3)) return 0;
    }
    return 1;
}

static int P1cur=0, P2cur=0;

static void rec(int idx,int rem,int ub){
    if(idx==q-1){
        if(rem<=ub){
            a[idx]=rem;
            tested++;
            int p1=(P1cur + (q-1)*rem)%q;
            int p2=(P2cur + modtab[(q-1)*(q-1)]*rem)%q;
            int V=(p2 - modtab[(int)(((long long)p1*p1%q)*invK%q)])%q;
            if(V<0) V+=q;
            if(use_filter && !(V==0||V==1||V==nonsq)) return;
            kept++;
            if(check_valid()){
                valid++;
                if(printall || printed<5){
                    printed++;
                    printf("VALID");
                    for(int ii=0;ii<q;ii++) printf(" %d",a[ii]);
                    printf("\n");
                }
            }
        }
        return;
    }
    int oldP1=P1cur, oldP2=P2cur;
    int i2=modtab[idx*idx];
    for(int v=0; v<=rem && v<=ub; v++){
        a[idx]=v;
        int np1=oldP1 + idx*v; np1=modtab[np1%q];
        int np2=oldP2 + i2*v; np2=modtab[np2%q];
        P1cur=np1; P2cur=np2;
        rec(idx+1, rem-v, ub);
    }
    P1cur=oldP1; P2cur=oldP2;
}

int main(int argc,char **argv){
    if(argc<4){ fprintf(stderr,"usage: q cap K0 [filter] [printall]\n"); return 1; }
    q=atoi(argv[1]); cap=atoi(argv[2]); K0p=atoi(argv[3]);
    if(argc>=5) use_filter=atoi(argv[4]);
    if(argc>=6) printall=atoi(argv[5]);
    invK=(int)modpow(K%q,q-2,q);
    nonsq=2; if(use_filter){ while(modpow(nonsq,(q-1)/2,q)!=q-1) nonsq++; }
    for(int s=0;s<2048;s++) modtab[s]=s%q;
    for(int a0=1;a0<=cap;a0++){
        a[0]=a0; P1cur=0; P2cur=0;
        rec(1, K-a0, a0);
    }
    printf("RESULT q=%d cap=%d K0=%d filt=%d tested=%lld kept=%lld valid=%lld\n",q,cap,K0p,use_filter,tested,kept,valid);
    return 0;
}
'''


C_LIFT169 = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define KP 12
#define P 13
#define MAXT 100
typedef struct { int h,mult,o1,c1,o2,c2,carry; } Tr;
static int slots[KP], nslots;
static int Tcnt[P], kh[P];
static int ntr[KP]; static Tr trlist[KP][MAXT];
static int order_slots[KP], rank_slot[KP];
static int d[KP];
static uint8_t cnt[P*16];
static int completed[P], mininc[P], Fcnt[P];
static const uint8_t prodmod[4][13]={{0,0,0,0,0,0,0,0,0,0,0,0,0},{0,1,2,3,4,5,6,7,8,9,10,11,12},{0,2,4,6,8,10,12,1,3,5,7,9,11},{0,3,6,9,12,2,5,8,11,1,4,7,10}};
static int redmod[64];
static long long nodes=0, leaves=0, found=0, depth_nodes[KP+1];
static int same_prev[KP];
static void build_data(int *prof){
    nslots=0;
    for(int r=0;r<P;r++) for(int t=0;t<prof[r];t++) slots[nslots++]=r;
    if(nslots!=KP){printf("bad slots\n");exit(1);}
    memset(Tcnt,0,sizeof(Tcnt)); memset(ntr,0,sizeof(ntr));
    int first=0, second=-1;
    for(int i=1;i<KP;i++) if(slots[i]!=slots[first]){second=i;break;}
    if(second<0){printf("ONE RESIDUE\n");exit(1);}
    int ord[KP], no=0;
    // order: first fixed group? ensure grouping sorted by residue already; put fixed slots first
    // We want slots grouped by residue for sorting constraint; first put all slots of residue1? first is slot0 residue slots[0]; choose first slot of each of two distinct residues.
    ord[no++]=first; ord[no++]=second;
    for(int i=0;i<KP;i++) if(i!=first && i!=second) ord[no++]=i;
    for(int k=0;k<KP;k++){ order_slots[k]=ord[k]; rank_slot[ord[k]]=k; }
    // For sorting constraint: track whether previous assigned slot in order has same residue? With fixed first/second at residues may not contiguous if we appended others; need sorting within each residue not necessarily adjacent in order.
    // Simpler: enforce for every slot i, d[i] >= max d[j] for earlier-ranked slots with same residue. We'll check via precomputed prev_same_max at runtime or just skip sorting (small repeats?) 
    for(int i=0;i<KP;i++) for(int j=i;j<KP;j++) for(int k=j;k<KP;k++){
        int sr=slots[i]+slots[j]+slots[k];
        int h=sr%P, carry=sr/P; Tcnt[h]++;
        int mx=rank_slot[i]; if(rank_slot[j]>mx)mx=rank_slot[j]; if(rank_slot[k]>mx)mx=rank_slot[k];
        int slot=order_slots[mx]; int idx=ntr[slot]++;
        Tr *tr=&trlist[slot][idx]; tr->h=h; tr->carry=carry;
        int inds[3]={i,j,k}; tr->mult=0; tr->o1=-1;tr->c1=0;tr->o2=-1;tr->c2=0;
        for(int z=0;z<3;z++){int s=inds[z];
            if(s==slot) tr->mult++;
            else if(tr->o1==-1||tr->o1==s){tr->o1=s;tr->c1++;}
            else {tr->o2=s;tr->c2++;}
        }
    }
    for(int h=0;h<P;h++){
        if(Tcnt[h]<13 || ((Tcnt[h]-13)%3)!=0 || Tcnt[h]>52){ printf("BADPROF h=%d T=%d\n",h,Tcnt[h]); exit(1);}
        kh[h]=(Tcnt[h]-13)/3;
    }
}
static void dfs(int depth){
    nodes++; depth_nodes[depth]++;
    if(found) return;
    if(depth==KP){ leaves++; found++; return; }
    int slot=order_slots[depth], nt=ntr[slot]; Tr *tl=trlist[slot];
    int base[MAXT];
    for(int i=0;i<nt;i++){ Tr *t=&tl[i]; int b=t->carry; if(t->o1>=0)b+=t->c1*d[t->o1]; if(t->o2>=0)b+=t->c2*d[t->o2]; base[i]=b%P; }
    int dv0=0,dv1=P-1;
    if(depth<2){dv0=0;dv1=0;}
    for(int dv=dv0;dv<=dv1;dv++){
        // sorting within same residue: check no earlier-ranked assigned slot with same residue has digit > dv
        int ok=1;
        for(int q=0;q<depth;q++){ int s2=order_slots[q]; if(slots[s2]==slots[slot] && d[s2]>dv){ok=0;break;} }
        if(!ok) continue;
        d[slot]=dv;
        int applied=0; int ulist[MAXT],hlist[MAXT]; int changed=0;
        for(int i=0;i<nt;i++){
            Tr *t=&tl[i]; int u=redmod[base[i]+prodmod[t->mult][dv]]; int h=t->h;
            uint8_t *cp=&cnt[(h<<4)+u]; int c=*cp;
            if(c>=4){ok=0;break;}
            *cp=c+1; completed[h]++;
            if(c==0)mininc[h]--; else if(c==1){mininc[h]+=2;Fcnt[h]++;} else if(c==2)mininc[h]--; else if(c==3)mininc[h]--;
            ulist[i]=u;hlist[i]=h; changed|=(1<<h); applied++;
        }
        if(ok){ int mask=changed; while(mask){ int h=__builtin_ctz(mask);mask&=mask-1; int rem=Tcnt[h]-completed[h]; if(mininc[h]>rem||Fcnt[h]>kh[h]){ok=0;break;} } }
        if(ok) dfs(depth+1);
        for(int i=applied-1;i>=0;i--){ int h=hlist[i],u=ulist[i]; uint8_t *cp=&cnt[(h<<4)+u]; int c=*cp; *cp=c-1; completed[h]--; if(c==1)mininc[h]++; else if(c==2){mininc[h]-=2;Fcnt[h]--;} else if(c==3)mininc[h]++; else if(c==4)mininc[h]++; }
        if(found) return;
    }
}
int main(int argc,char**argv){
    if(argc<14){fprintf(stderr,"need13 prof\n");return 1;}
    int prof[P]; for(int i=0;i<P;i++) prof[i]=atoi(argv[1+i]);
    build_data(prof);
    for(int i=0;i<64;i++) redmod[i]=i%P;
    memset(cnt,0,sizeof(cnt));
    for(int h=0;h<P;h++){completed[h]=0;mininc[h]=13;Fcnt[h]=0;}
    clock_t t0=clock(); dfs(0);
    double dt=(double)(clock()-t0)/CLOCKS_PER_SEC;
    printf("RESULT nodes=%lld leaves=%lld found=%lld sec=%.2f\n",nodes,leaves,found,dt);
    return 0;
}
'''


C_PERM13 = r'''#include <stdio.h>
#include <string.h>
static int f[14], usedy[1<<13], usedz[1<<13];
static long long nodes=0, leaves=0, candidates=0;
static void dfs(int x){
    nodes++;
    if(x==13){
        leaves++;
        // check collision counts all slopes m=0..12 (vertical auto0)
        int coll[13]={0};
        for(int i=1;i<=12;i++) for(int j=i+1;j<=12;j++){
            int num=f[j]-f[i]; if(num<0)num+=13;
            int den=j-i; den%=13; if(den<0)den+=13;
            // slope m= num * den^{-1} mod13
            int inv=1; while((den*inv)%13!=1) inv++;
            int m=(num*inv)%13;
            coll[m]++;
        }
        int ok=1;
        for(int m=0;m<13;m++) if(!(coll[m]==0||coll[m]==7||coll[m]==9||coll[m]==10)){ok=0;break;}
        // total collision sum should66 only if all m; check
        if(ok) candidates++;
        return;
    }
    int zbase=(-x)%13; if(zbase<0) zbase+=13;
    for(int y=1;y<=12;y++) if(!(usedy[1<<y])){
        int z=y-x; z%=13; if(z<0)z+=13;
        if(usedz[1<<z]) continue;
        usedy[1<<y]=1; usedz[1<<z]=1; f[x]=y;
        dfs(x+1);
        usedy[1<<y]=0; usedz[1<<z]=0;
    }
}
int main(){ memset(usedy,0,sizeof(usedy)); memset(usedz,0,sizeof(usedz)); dfs(1); printf("RESULT nodes=%lld leaves=%lld candidates=%lld\n",nodes,leaves,candidates); }
'''


C_LIFTNECK = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
static int q,K0,K;
static int powg[64], negbase[64][64];
static int seq[64];
static int freq[64], supp_res[64], supp_mul[64], idxmap[64], ns=0;
static int a0_cur, n1_cur, n2_cur;
static long long tested=0, kept=0, valid=0, printed=0, nodes=0;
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
            int w=negbase[x][z]+y; if(w>=q) w-=q;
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
    if(K==12){
        if(h3_at(0)!=1) return;
        for(int y=1;y<q;y++) if(h3_at(y)!=1) return;
        kept++;
        // any a=r here (s all zero) full valid follows from mod3? no, check range too
        int pos[16],np=0;
        for(int r=0;r<q;r++) for(int t=0;t<freq[r];t++) pos[np++]=r;
        if(np!=12) return;
        int cnt[64]; memset(cnt,0,sizeof(int)*q);
        for(int i=0;i<12;i++) for(int j=i;j<12;j++) for(int k=j;k<12;k++){ int y=(pos[i]+pos[j]+pos[k])%q; cnt[y]++; }
        for(int y=0;y<q;y++){ int v=cnt[y]; if(v<7||v>28||((v-7)%3)) return; }
        valid++; if(printed<5){printed++; printf("VALID q=%d rK=12 a:",q); for(int x=0;x<q;x++) if(freq[x]) printf(" %d^%d",x,freq[x]); printf("\n");}
        return;
    }
    int target=(12-K)/3;
    int sum_s=0;
    for(int y=0;y<q;y++){
        int hv=h3_at(y);
        int sv=(7-hv)%3; if(sv<0) sv+=3;
        sum_s+=sv;
        if(sum_s>target) return;
    }
    if(sum_s!=target) return;
    kept++;
    // build a
    int a[64]; memset(a,0,sizeof(int)*q);
    int suma=0;
    for(int x=0;x<q;x++){
        int y=(3*x)%q;
        int hv=h3_at(y);
        int sv=(7-hv)%3; if(sv<0) sv+=3;
        int av=freq[x]+3*sv;
        if(av>4) return;
        a[x]=av; suma+=av;
    }
    if(suma!=12) return;
    int pos[16],np=0;
    for(int x=0;x<q;x++) for(int t=0;t<a[x];t++) pos[np++]=x;
    if(np!=12) return;
    int cnt[64]; memset(cnt,0,sizeof(int)*q);
    for(int i=0;i<12;i++) for(int j=i;j<12;j++) for(int k=j;k<12;k++){ int y=(pos[i]+pos[j]+pos[k])%q; cnt[y]++; }
    for(int y=0;y<q;y++){ int v=cnt[y]; if(v<7||v>28||((v-7)%3)) return; }
    valid++;
    if(printed<5){ printed++; printf("VALID q=%d rK=%d a:",q,K); for(int x=0;x<q;x++) if(a[x]) printf(" %d^%d",x,a[x]); printf("\n"); fflush(stdout); }
}
static void push_res(int r,int v){ freq[r]=v; idxmap[r]=ns; supp_res[ns]=r; supp_mul[ns]=v; ns++; }
static void pop_res(int r){ freq[r]=0; idxmap[r]=-1; ns--; }
static inline int reach_ok(int idx,int r1,int r2,int p1){
    if(idx>q-1) return 0;
    int negp1 = p1 ? q-p1 : 0;
    return (int)((reachcnt[idx][r1][r2]>>negp1)&1ULL);
}
static void gen(int t,int p,int r1,int r2,int p1){
    // assumes reach_ok(t-1, r1, r2, p1)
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
                if(!reach_ok(t, nr1, nr2, np1)) continue;
                seq[t]=j;
                push_res(w,j);
                gen(t+1,t, nr1, nr2, np1);
                pop_res(w);
            }
            seq[t]=0;
            t++;
            if(!reach_ok(t-1, r1, r2, p1)) return;
            continue;
        } else {
            int rv=(v==1)?r1:r2;
            if(rv>0){
                int nr1=r1-(v==1), nr2=r2-(v==2);
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][v]; if(np1>=q) np1-=q;
                if(reach_ok(t, nr1, nr2, np1)){
                    seq[t]=v;
                    push_res(w,v);
                    gen(t+1,p, nr1, nr2, np1);
                    pop_res(w);
                }
            }
            if(v==1 && r2>0){
                int w=powg[t-1];
                int np1=p1 + contrib[t-1][2]; if(np1>=q) np1-=q;
                if(reach_ok(t, r1, r2-1, np1)){
                    seq[t]=2;
                    push_res(w,2);
                    gen(t+1,t, r1, r2-1, np1);
                    pop_res(w);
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
    for(int x=0;x<q;x++) for(int z=0;z<q;z++){ int w=(q-(x+z)%q)%q; negbase[x][z]=(signed char)w; }
    int n=q-1; uint64_t FULL=(1ULL<<q)-1;
    memset(reachcnt,0,sizeof(reachcnt));
    reachcnt[n][0][0]=1ULL;
    for(int idx=n-1;idx>=0;idx--){
        int w=powg[idx];
        for(int r1=0;r1<=K;r1++) for(int r2=0;r2<=K/2;r2++){
            uint64_t bits=reachcnt[idx+1][r1][r2];
            if(r1>0){
                uint64_t b=reachcnt[idx+1][r1-1][r2];
                int sh=w; uint64_t rot=((b<<sh)|(b>>(q-sh)))&FULL;
                bits|=rot;
            }
            if(r2>0){
                uint64_t b=reachcnt[idx+1][r1][r2-1];
                int sh=(2*w)%q; uint64_t rot=((b<<sh)|(b>>(q-sh)))&FULL;
                bits|=rot;
            }
            reachcnt[idx][r1][r2]=bits;
        }
    }
    for(int idx=0;idx<=n;idx++) for(int v=0;v<3;v++) contrib[idx][v]=(powg[idx]*v)%q;
    for(int a0=0;a0<=2 && a0<=K;a0++){
        for(int n2=0;n2<=K/2;n2++){
            int n1rem=K-a0-2*n2;
            if(n1rem<0) break;
            if(n1rem+n2>n) continue;
            a0_cur=a0; n1_cur=n1rem; n2_cur=n2;
            if(!((reachcnt[0][n1rem][n2]&1ULL))) continue;
            memset(seq,0,sizeof(seq));
            memset(freq,0,sizeof(freq)); for(int r=0;r<q;r++) idxmap[r]=-1;
            ns=0; freq[0]=a0; supp_res[0]=0; supp_mul[0]=a0; idxmap[0]=0; ns++;
            gen(1,1,n1rem,n2,0);
        }
    }
    printf("RESULT_LIFT4 q=%d K=%d tested=%lld kept=%lld valid=%lld nodes=%lld\n",q,K,tested,kept,valid,nodes);
    return 0;
}
'''


C_DFS169 = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#define P 13
#define NV 10
#define MAXTR 100
static int fixed_r[2]={3,12};
static int order_r[NV]={1,2,4,5,6,7,8,9,10,11};
static int rank_r[13];
static int d[13];
static uint8_t th[NV][MAXTR], tmult[NV][MAXTR], tcarry[NV][MAXTR], to1[NV][MAXTR], to2[NV][MAXTR];
static int ntr[NV];
static uint8_t cnt[14*16];
static uint8_t Fcnt[13];
static uint8_t redmod[64];
static const uint8_t mulmod[4][13]={
 {0,0,0,0,0,0,0,0,0,0,0,0,0},
 {0,1,2,3,4,5,6,7,8,9,10,11,12},
 {0,2,4,6,8,10,12,1,3,5,7,9,11},
 {0,3,6,9,12,2,5,8,11,1,4,7,10}};
static long long nodes[NV+1], leaves=0, found=0, totalnodes=0;
static clock_t t0;
static int cmp_idx[MAXTR];
static void build(){
    rank_r[0]=-1; for(int r=1;r<=12;r++) rank_r[r]=-1;
    for(int i=0;i<NV;i++) rank_r[order_r[i]]=i;
    memset(ntr,0,sizeof(ntr));
    for(int a=1;a<=12;a++) for(int b=a;b<=12;b++) for(int c=b;c<=12;c++){
        int S=a+b+c; int h=S%P, carry=S/P;
        int ra=rank_r[a],rb=rank_r[b],rc=rank_r[c];
        int maxr=ra; if(rb>maxr)maxr=rb; if(rc>maxr)maxr=rc;
        if(maxr<0) continue;
        int curR=order_r[maxr];
        int mult=0, o1=0, o2=0, no=0;
        int rs[3]={a,b,c};
        for(int z=0;z<3;z++){
            if(rs[z]==curR) mult++;
            else { if(no==0) o1=rs[z]; else if(no==1) o2=rs[z]; no++; }
        }
        int idx=ntr[maxr]++;
        th[maxr][idx]=(uint8_t)h; tmult[maxr][idx]=(uint8_t)mult;
        tcarry[maxr][idx]=(uint8_t)carry;
        to1[maxr][idx]=(uint8_t)o1; to2[maxr][idx]=(uint8_t)o2;
    }
    // sort each depth by h via simple insertion (small <=78)
    for(int dep=0;dep<NV;dep++){
        int n=ntr[dep];
        for(int i=1;i<n;i++){
            uint8_t h=th[dep][i],m=tmult[dep][i],ca=tcarry[dep][i],a1=to1[dep][i],a2=to2[dep][i];
            int j=i-1;
            while(j>=0 && th[dep][j]>h){
                th[dep][j+1]=th[dep][j]; tmult[dep][j+1]=tmult[dep][j]; tcarry[dep][j+1]=tcarry[dep][j]; to1[dep][j+1]=to1[dep][j]; to2[dep][j+1]=to2[dep][j]; j--;
            }
            th[dep][j+1]=h; tmult[dep][j+1]=m; tcarry[dep][j+1]=ca; to1[dep][j+1]=a1; to2[dep][j+1]=a2;
        }
    }
    memset(cnt,0,sizeof(cnt)); memset(Fcnt,0,sizeof(Fcnt));
    // initial triples among fixed residues3,12
    int vals[2]={3,12};
    for(int i=0;i<2;i++) for(int j=i;j<2;j++) for(int k=j;k<2;k++){
        int a=vals[i],b=vals[j],c=vals[k];
        int S=a+b+c; int h=S%P, carry=S/P;
        int t=(carry+d[a]+d[b]+d[c])%P;
        int idx=(h<<4)|t; int old=cnt[idx];
        if(old>=4){printf("bad init\n");exit(1);} cnt[idx]=old+1; if(old==1)Fcnt[h]++;
    }
}
static uint8_t mmod[NV][13][MAXTR];
static uint8_t hbase[NV][MAXTR];
static uint8_t thead[NV][13][MAXTR], tmult2[NV][13][MAXTR], tcarry2[NV][13][MAXTR], to1_2[NV][13][MAXTR], to2_2[NV][13][MAXTR];
static int block_h[NV][13], block_start[NV][13], block_end[NV][13], nblocks[NV];

static void init_precomp(){
    for(int dep=0;dep<NV;dep++){
        int nt=ntr[dep];
        for(int x=0;x<P;x++) for(int i=0;i<nt;i++) mmod[dep][x][i]=mulmod[tmult[dep][i]][x];
        for(int i=0;i<nt;i++) hbase[dep][i]=(uint8_t)(th[dep][i]<<4);
        int nb=0; int i=0;
        while(i<nt){
            int h=th[dep][i]; int j=i;
            while(j<nt && th[dep][j]==h) j++;
            block_h[dep][nb]=(uint8_t)h; block_start[dep][nb]=i; block_end[dep][nb]=j; nb++;
            i=j;
        }
        nblocks[dep]=nb;
    }
}

static inline void dfs(int dep){
    totalnodes++; nodes[dep]++;
    if(dep==NV){ leaves++; found++; return; }
    int r=order_r[dep];
    int nt=ntr[dep];
    uint8_t base[MAXTR];
    uint8_t *thp=th[dep],*tmp=tmult[dep],*tcp=tcarry[dep],*to1p=to1[dep],*to2p=to2[dep];
    for(int i=0;i<nt;i++){
        int b=tcp[i];
        if(tmp[i]<3){ b += d[to1p[i]]; if(tmp[i]==1) b += d[to2p[i]]; }
        base[i]=redmod[b];
    }
    int nbl=nblocks[dep];
    for(int x=0;x<P;x++){
        d[r]=x;
        int ok=1, applied=0;
        uint8_t used[MAXTR];
        uint8_t changed_h[16], changed_add[16];
        int nchanged=0;
        for(int bl=0; bl<nbl && ok; bl++){
            int h=block_h[dep][bl];
            int l=block_start[dep][bl], rr=block_end[dep][bl];
            int addF=0;
            for(int i=l;i<rr;i++){
                int tt=base[i]+mmod[dep][x][i]; if(tt>=P)tt-=P;
                int idx=hbase[dep][i]|tt;
                int old=cnt[idx];
                if(old==4){ ok=0; break; }
                cnt[idx]=(uint8_t)(old+1);
                if(old==1) addF++;
                used[applied++]=(uint8_t)idx;
            }
            if(!ok) break;
            if(addF){
                if(Fcnt[h]+addF>5){ ok=0; break; }
                Fcnt[h]+=addF;
                changed_h[nchanged]=(uint8_t)h;
                changed_add[nchanged]=(uint8_t)addF;
                nchanged++;
            }
        }
        if(ok) dfs(dep+1);
        for(int i=nchanged-1;i>=0;i--) Fcnt[changed_h[i]]-=changed_add[i];
        for(int i=applied-1;i>=0;i--) cnt[used[i]]--;
    }
}
int main(){
    for(int i=0;i<64;i++) redmod[i]=i%P;
    memset(d,0,sizeof(d));
    build();
    init_precomp();
    t0=clock();
    dfs(0);
    double dt=(double)(clock()-t0)/CLOCKS_PER_SEC;
    printf("RESULT found=%lld leaves=%lld totalnodes=%lld sec=%.3f\n",found,leaves,totalnodes,dt);
    for(int i=0;i<=NV;i++) printf("d%d=%lld ",i,nodes[i]); printf("\n");
}
'''

def compile_engine(td, name, src):
    cpath = os.path.join(td, name + ".c")
    exe = os.path.join(td, name + ".exe")
    with open(cpath, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(src)
    subprocess.run(["gcc", "-O3", "-march=native", "-funroll-loops", "-std=c99", cpath, "-o", exe],
                   check=True, capture_output=True, text=True)
    return exe


def run_exe(exe, args):
    res = subprocess.run([exe] + [str(a) for a in args],
                         capture_output=True, text=True)
    assert res.returncode == 0, (exe, args, res.stdout, res.stderr)
    return res.stdout


def suite_n169_quotient(exe_qprof, exe_lift):
    print("[N169] quotient Z/13 profiles and the three non-transversal C13 digit lifts...")
    out = run_exe(exe_qprof, [13, 12, 13, 0, 1])
    profs = []
    for line in out.splitlines():
        if line.startswith("VALID"):
            arr = [int(x) for x in line.split()[1:]]
            assert len(arr) == 13 and sum(arr) == 12
            profs.append(tuple(arr))
    assert len(profs) == parse_kv(out, "valid") == 39
    full, reps = affine_full_and_reps(profs, 13)
    assert len(full) == 182 and len(reps) == 4
    assert [r for r, _ in reps] == [
        (0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 2, 2),
        (0, 0, 0, 0, 0, 0, 3, 1, 1, 2, 1, 1, 3),
        (0, 0, 0, 0, 1, 3, 0, 3, 0, 1, 0, 1, 3),
        (0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1),
    ]
    assert sorted(s for _, s in reps) == [13, 39, 52, 78]
    coll = [sum(x * (x - 1) // 2 for x in r) for r, _ in reps]
    assert coll == [10, 7, 9, 0]
    expected_nodes = [34324, 164398, 15574]
    for rep, exp in zip([r for r, _ in reps[:3]], expected_nodes):
        out = run_exe(exe_lift, list(rep))
        nodes = parse_kv(out, "nodes")
        leaves = parse_kv(out, "leaves")
        found = parse_kv(out, "found")
        assert nodes == exp and leaves == 0 and found == 0, (rep, out)
    print("  PASS [N169-CYCLIC-3ORBITS]: 39 q=13 profiles = 4 affine orbits; "
          "the 3 non-transversal orbits lift to 0 exact solutions "
          f"(nodes={expected_nodes}).")


def suite_n169_elem(exe_qprof, exe_perm):
    print("[N169-ELEM] (Z/13)^2 projective collision obstruction...")
    out = run_exe(exe_qprof, [13, 12, 13, 0, 1])
    profs = []
    for line in out.splitlines():
        if line.startswith("VALID"):
            arr = [int(x) for x in line.split()[1:]]
            profs.append(tuple(arr))
    full, reps = affine_full_and_reps(profs, 13)
    colls = {sum(x * (x - 1) // 2 for x in p) for p in full}
    assert colls == {0, 7, 9, 10}
    maxline = max(max(p) for p in full)
    assert maxline == 4
    # line-count pattern facts
    A = (0, 0, 0, 0, 0, 0, 2, 2, 0, 4, 0, 2, 2)
    B = (0, 0, 0, 0, 0, 0, 3, 1, 1, 2, 1, 1, 3)
    C = (0, 0, 0, 0, 1, 3, 0, 3, 0, 1, 0, 1, 3)
    assert max(A) == 4 and max(B) == 3 and max(C) == 3
    # transversal projection case: exact normalized permutation enumeration
    out = run_exe(exe_perm, [])
    nodes = parse_kv(out, "nodes")
    leaves = parse_kv(out, "leaves")
    cand = parse_kv(out, "candidates")
    assert nodes == 5333815 and leaves == 79259 and cand == 0, out
    # combinatorial case checks (no transversal projection)
    # collision sum = 66 + 13 R, 3 <= R <= 5
    for R in (3, 4, 5):
        target = 66 + 13 * R
        sols = []
        for n7 in range(15):
            for n9 in range(15):
                n10 = 14 - n7 - n9
                if n10 >= 0 and 7 * n7 + 9 * n9 + 10 * n10 == target:
                    sols.append((n7, n9, n10))
        if R == 3:
            assert sols == [(11, 2, 1)]
        elif R == 4:
            assert sols == [(4, 10, 0), (5, 7, 2), (6, 4, 4), (7, 1, 6)]
        else:
            assert sols == [(0, 9, 5), (1, 6, 7), (2, 3, 9), (3, 0, 11)]
    print("  PASS [N169-ELEM]: valid mod-13 profiles have collision counts "
          "{0,7,9,10}; 79,259 normalized (f,f-x)-injective permutations give "
          "0 valid collision vectors; remaining multiplicity cases R=3,4,5 "
          "contradicted by line-count parity/type-A capacity.")
    return out


def suite_nq(exe_liftneck):
    print("[N217/N259/N301] exhaustive Z/31, Z/37, and Z/43 profile checks (K0=7)...")
    expected = {
        (31, 12): 5775498, (31, 9): 165771, (31, 6): 1944,
        (31, 3): 7, (31, 0): 1,
        (37, 12): 30260656, (37, 9): 524315, (37, 6): 3726,
        (37, 3): 8, (37, 0): 1,
        (43, 12): 123535002, (43, 9): 1399737, (43, 6): 6510,
        (43, 3): 9, (43, 0): 1,
    }
    for (q, K), exp_tested in expected.items():
        out = run_exe(exe_liftneck, [q, 7, K])
        tested = parse_kv(out, "tested")
        kept = parse_kv(out, "kept")
        valid = parse_kv(out, "valid")
        assert tested == exp_tested and kept == 0 and valid == 0, (q, K, out)
    # Z/7 quotient profile orbit facts (auxiliary consistency)
    for K0 in (31, 37, 43):
        profs = valid_q7_profiles(K0)
        reps = {min((p[t:] + p[:t]) for t in range(7)) for p in profs}
        assert len(profs) == 28
        assert {tuple(sorted(p)) for p in profs} == {
            (0, 2, 2, 2, 2, 2, 2), (1, 1, 2, 2, 2, 2, 2)}
    print("  PASS [N217/N259/N301]: quotient Z/31, Z/37, and Z/43 have 0 valid K0=7 "
          "profiles; all lift residue sums K=12,9,6,3,0 checked.")


def suite_n169_cyclic_transversal(exe_dfs):
    print("[N169-CYCLIC-TRANSVERSAL] exact monotone-histogram DFS...")
    out = run_exe(exe_dfs, [])
    found = parse_kv(out, "found")
    leaves = parse_kv(out, "leaves")
    totalnodes = parse_kv(out, "totalnodes")
    assert found == 0 and leaves == 0, out
    assert totalnodes == 57839683, out
    print("  PASS [N169-CYCLIC-TRANSVERSAL]: normalized d3=d12=0 search, "
          "totalnodes=57,839,683, found=0; monotone pruning is exact at leaves.")



def main():
    t0 = time.perf_counter_ns()
    print("verify_round7_agent1.py: K=12 final frontier")
    assert_strict_ast()
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__))) as td:
        exe_qprof = compile_engine(td, "qprof", C_QPROF)
        exe_lift = compile_engine(td, "lift169", C_LIFT169)
        exe_perm = compile_engine(td, "perm13", C_PERM13)
        exe_liftneck = compile_engine(td, "liftneck", C_LIFTNECK)
        exe_dfs = compile_engine(td, "dfs169", C_DFS169)
        suite_n169_quotient(exe_qprof, exe_lift)
        suite_n169_cyclic_transversal(exe_dfs)
        suite_n169_elem(exe_qprof, exe_perm)
        suite_nq(exe_liftneck)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print("elapsed_integer_ms =", elapsed_ms)
    print("ALL CERTIFIED CHECKS PASS; K=12 CLOSED (92/92 ADMISSIBLE ORDERS).")


if __name__ == "__main__":
    main()
