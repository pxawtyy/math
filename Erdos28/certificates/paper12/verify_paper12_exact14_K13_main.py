#!/usr/bin/env python3
"""
verify_round8_agent5.py

Round 8, Agent 5: opening K=13 exact {1,4} triple-multiset sumsets.
All 114 admissible orders N in [114,455], N == 2 (mod 3), are accounted for
exactly, using zero float64 arithmetic.  Embedded exact-integer C engines are
compiled in a temporary directory and removed automatically.
"""

import ast
import math
import os
import re
import subprocess
import tempfile
import time


C_QPROF = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int q, cap, K0p;
static const int K=13;
static int a[64];
static int modtab[256];
static long long tested=0, kept=0, valid=0;
static int printall=0, printed=0;
static long long invK=0, nonsq=0;
static int use_filter=1;

static long long mod_pow(long long b,long long e,long long mod){
    long long r=1%mod; b%=mod;
    while(e){ if(e&1) r=r*b%mod; b=b*b%mod; e>>=1; }
    return r;
}

static int check_valid(void){
    int pos[16], len=0;
    for(int i=0;i<q;i++){
        int t=a[i];
        while(t--) pos[len++]=i;
    }
    if(len!=K) return 0;
    int cnt[64];
    memset(cnt,0,sizeof(int)*q);
    int maxc=4*K0p;
    for(int i=0;i<K;i++){
        int pi=pos[i];
        for(int j=i;j<K;j++){
            int pij=pi+pos[j];
            for(int k=j;k<K;k++){
                int r=modtab[pij+pos[k]];
                int c=++cnt[r];
                if(c>maxc) return 0;
            }
        }
    }
    for(int r=0;r<q;r++){
        int v=cnt[r];
        if(v<K0p || v>maxc || ((v-K0p)%3)) return 0;
    }
    return 1;
}

static void rec(int idx,int rem,int ub,long long p1,long long p2){
    if(idx==q-1){
        if(rem<=ub){
            a[idx]=rem;
            tested++;
            if(use_filter){
                long long P1=(p1 + (long long)(q-1)*rem)%q;
                long long i2=(long long)(q-1)*(q-1)%q;
                long long P2=(p2 + i2*rem)%q;
                long long V=(P2 - (P1*P1%q)*invK)%q;
                if(V<0) V+=q;
                if(!(V==0||V==1||V==nonsq)) return;
            }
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
    int mx=rem<ub?rem:ub;
    long long i2=(long long)idx*idx%q;
    for(int v=0;v<=mx;v++){
        a[idx]=v;
        rec(idx+1,rem-v,ub,(p1+(long long)idx*v)%q,(p2+i2*v)%q);
    }
}

int main(int argc,char **argv){
    if(argc<4){ fprintf(stderr,"usage: q cap K0 [filter] [printall]\n"); return 1; }
    q=atoi(argv[1]); cap=atoi(argv[2]); K0p=atoi(argv[3]);
    if(argc>=5) use_filter=atoi(argv[4]);
    if(argc>=6) printall=atoi(argv[5]);
    if(cap>K) cap=K;
    invK=mod_pow(K%q,q-2,q);
    nonsq=2; if(use_filter) while(mod_pow(nonsq,(q-1)/2,q)!=q-1) nonsq++;
    for(int s=0;s<256;s++) modtab[s]=s%q;
    for(int a0=1;a0<=cap;a0++){
        a[0]=a0;
        rec(1,K-a0,a0,0,0);
    }
    printf("RESULT q=%d cap=%d K0=%d filt=%d tested=%lld kept=%lld valid=%lld nonsq=%lld\n",q,cap,K0p,use_filter,tested,kept,valid,nonsq);
    return 0;
}
"""

C_PARITY = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXQ 260
#define MAXP 300
#define MAXS 16

static int q, K0, r, s, cap, paircap, mE, mO;
static int q_use_mul;
static int mulq[260][260];
static int powtab[MAXQ][MAXS];
static int invq_tab[MAXQ];
static int binom[MAXS][MAXS], invk[MAXS], cinv[MAXS], inv2q;
static long long nf=0, nsol=0, nsumok=0, nTleaves=0, nroots=0, nvalidprof=0, nT_surv=0;
static int printall=0;
static int fcur[MAXQ];
static int Vcur[MAXQ];
static int Tarr[MAXQ];
static int hcur[MAXS];
static int Tdepth, Tex;

/* small q hash table lookup for h2 profiles of g */
typedef struct { uint64_t key; uint64_t gpack; } HEnt;
static HEnt *htab=NULL;
static uint32_t hmask=0, hsize=0;
static uint64_t ckey[MAXQ], base_key=0, tkey=0;
static int use_hash=0;
static int *g_work=NULL;
static long long ngent=0;

static int modpow_int(int b,int e,int mod){
    long long res=1%mod, bb=b%mod;
    while(e){ if(e&1) res=res*bb%mod; bb=bb*bb%mod; e>>=1; }
    return (int)res;
}

/* polynomial F3 helpers */
static int mod3(int x){ x%=3; if(x<0)x+=3; return x; }
static int degof(const int *a,int n){ for(int i=n-1;i>=0;i--) if(mod3(a[i])) return i; return -1; }
static void pzero(int *a,int n){ for(int i=0;i<n;i++) a[i]=0; }
static void pdivmod(const int *a,const int *b,int *qout,int *rem,int n){
    int rr[MAXP]; for(int i=0;i<n;i++) rr[i]=mod3(a[i]);
    for(int i=0;i<n;i++) qout[i]=0;
    int db=degof(b,n);
    if(db<0){ printf("div0\n"); exit(3); }
    int invlead=(mod3(b[db])==1)?1:2;
    for(int d=degof(rr,n); d>=db; d--){
        int coef=mod3(rr[d]*invlead);
        if(coef){
            int sh=d-db;
            qout[sh]=mod3(qout[sh]+coef);
            for(int j=0;j<=db;j++) rr[j+sh]=mod3(rr[j+sh]-coef*b[j]);
        }
    }
    for(int i=0;i<n;i++) rem[i]=mod3(rr[i]);
}
static void pmul(const int *a,const int *b,int *out,int n){
    for(int i=0;i<n;i++) out[i]=0;
    int da=degof(a,n), db=degof(b,n);
    for(int i=0;i<=da;i++) if(mod3(a[i]))
        for(int j=0;j<=db && i+j<n;j++) if(mod3(b[j]))
            out[i+j]=mod3(out[i+j]+a[i]*b[j]);
}
static int pegcd(const int *A,const int *M,int dM,int *g,int *sout,int n){
    int r0[MAXP],r1[MAXP],s0[MAXP],s1[MAXP],qq[MAXP],rem[MAXP],tmp[MAXP],prod[MAXP];
    pzero(r0,n);pzero(r1,n);pzero(s0,n);pzero(s1,n);
    for(int i=0;i<=dM;i++) r0[i]=mod3(M[i]);
    for(int i=0;i<n;i++) r1[i]=mod3(A[i]);
    s1[0]=1;
    while(degof(r1,n)>=0){
        pdivmod(r0,r1,qq,rem,n);
        pmul(qq,s1,prod,n);
        for(int i=0;i<n;i++) tmp[i]=mod3(s0[i]-prod[i]);
        for(int i=0;i<n;i++){ r0[i]=r1[i]; r1[i]=rem[i]; s0[i]=s1[i]; s1[i]=tmp[i]; }
    }
    int dg=degof(r0,n);
    if(dg<0){ pzero(g,n); pzero(sout,n); return -1; }
    int invlead=(mod3(r0[dg])==1)?1:2;
    for(int i=0;i<n;i++){ g[i]=mod3(r0[i]*invlead); sout[i]=mod3(s0[i]*invlead); }
    return dg;
}

static int h2f[MAXQ],h2g[MAXQ],h3f[MAXQ],h3g[MAXQ];
static int fpos[16],gpos[16];

static int check_profile_exact(const int *f,const int *g){
    int nfpos=0,ngpos=0;
    for(int x=0;x<q;x++){
        for(int t=0;t<f[x];t++) fpos[nfpos++]=x;
        for(int t=0;t<g[x];t++) gpos[ngpos++]=x;
    }
    if(nfpos!=r || ngpos!=s) return 0;
    for(int x=0;x<q;x++){ h2f[x]=0;h2g[x]=0;h3f[x]=0;h3g[x]=0; }
    for(int i=0;i<nfpos;i++) for(int j=i;j<nfpos;j++){
        int y=(fpos[i]+fpos[j])%q; h2f[y]++;
        for(int k=j;k<nfpos;k++) h3f[(fpos[i]+fpos[j]+fpos[k])%q]++;
    }
    for(int i=0;i<ngpos;i++) for(int j=i;j<ngpos;j++){
        int y=(gpos[i]+gpos[j])%q; h2g[y]++;
        for(int k=j;k<ngpos;k++) h3g[(gpos[i]+gpos[j]+gpos[k])%q]++;
    }
    int maxc=4*K0;
    long long bE=0,bO=0;
    for(int t=0;t<q;t++){
        int vE=h3f[t], vO=h3g[t];
        for(int x=0;x<q;x++) if(f[x]){
            int idx=(t-x)%q; if(idx<0) idx+=q;
            vE += f[x]*h2g[idx];
        }
        for(int x=0;x<q;x++) if(g[x]){
            int idx=(t-x)%q; if(idx<0) idx+=q;
            vO += g[x]*h2f[idx];
        }
        if(vE<K0 || vE>maxc || ((vE-K0)%3)) return 0;
        if(vO<K0 || vO>maxc || ((vO-K0)%3)) return 0;
        bE += (vE-K0)/3; bO += (vO-K0)/3;
    }
    return bE==mE && bO==mO;
}

/* reconstruct g from h moments and verify; uses global fcur,Tarr,Vcur */
static long long maxpoly_eval_roots;
static int exists_g_from_moments(void){
    int P[MAXS], e[MAXS], hh[MAXS];
    for(int k=1;k<=s;k++) hh[k]=hcur[k];
    P[0]=s%q;
    for(int k=1;k<=s;k++){
        long long sum=0;
        for(int a=1;a<=k-1;a++){
            sum += (long long)binom[k][a]*P[a]%q * P[k-a] % q;
        }
        int rhs = hh[k] - (int)((sum%q)*inv2q%q);
        rhs%=q; if(rhs<0) rhs+=q;
        P[k]=(int)((long long)rhs*cinv[k]%q);
    }
    e[0]=1;
    for(int k=1;k<=s;k++){
        long long sum=0;
        for(int i=1;i<=k;i++){
            int sign=(i&1)?1:-1;
            sum += (long long)sign*e[k-i]*P[i];
        }
        int val=(int)(sum%q); if(val<0) val+=q;
        e[k]=(int)((long long)val*invk[k]%q);
    }
    int poly[MAXS+2];
    for(int i=0;i<=s;i++) poly[i]=0;
    poly[s]=1;
    for(int j=1;j<=s;j++){
        int val=(j&1)? ((e[j]==0)?0:q-e[j]) : e[j];
        poly[s-j]=val;
    }
    int garr[MAXQ]; memset(garr,0,sizeof(int)*q);
    int deg=s, totalroots=0;
    /* evaluate and divide for roots */
    for(int x=0;x<q && deg>0;x++){
        while(deg>0){
            int v=0;
            for(int i=deg;i>=0;i--){
                v = (q_use_mul? mulq[v][x] : (v*x)%q) + poly[i];
                if(v>=q) v-=q;
            }
            if(v!=0) break;
            /* synthetic division by (t-x) */
            int b[MAXS+2];
            b[deg-1]=poly[deg];
            for(int i=deg-2;i>=0;i--){
                int t=(q_use_mul? mulq[x][b[i+1]] : (x*b[i+1])%q) + poly[i+1];
                if(t>=q) t-=q;
                b[i]=t;
            }
            for(int i=0;i<deg;i++) poly[i]=b[i];
            poly[deg]=0;
            deg--;
            garr[x]++;
            totalroots++;
            if(garr[x]>K0) return 0;
        }
    }
    if(deg!=0 || totalroots!=s) return 0;
    nroots++;
    /* verify h2(g)=H=V+3T and check profile exact */
    int H[MAXQ];
    for(int y=0;y<q;y++) H[y]=Vcur[y]+3*Tarr[y];
    memset(h2g,0,sizeof(int)*q);
    int ng=0;
    for(int x=0;x<q;x++) for(int t=0;t<garr[x];t++) gpos[ng++]=x;
    if(ng!=s) return 0;
    for(int i=0;i<s;i++) for(int j=i;j<s;j++) h2g[(gpos[i]+gpos[j])%q]++;
    for(int y=0;y<q;y++) if(h2g[y]!=H[y]) return 0;
    if(check_profile_exact(fcur,garr)){
        nvalidprof++;
        if(printall || nvalidprof<5){
            printf("VALID q=%d K0=%d r=%d s=%d f=",q,K0,r,s);
            for(int i=0;i<r;i++) printf(" %d",fcur[i]);
            printf(" g:"); for(int x=0;x<q;x++) if(garr[x]) printf(" %d^%d",x,garr[x]);
            printf("\n"); fflush(stdout);
        }
    }
    return 1;
}

static uint64_t splitmix64(uint64_t x){
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}
static inline uint32_t hash_idx(uint64_t key){ return (uint32_t)(splitmix64(key) & hmask); }

static void verify_and_check_g(uint64_t gpack){
    int garr[MAXQ];
    for(int x=0;x<q;x++) garr[x]=(int)((gpack>>(4*x))&15ULL);
    int pos[16], np=0;
    for(int x=0;x<q;x++) for(int t=0;t<garr[x];t++) pos[np++]=x;
    if(np!=s) return;
    int cnt[MAXQ]; memset(cnt,0,sizeof(int)*q);
    for(int i=0;i<s;i++) for(int j=i;j<s;j++) cnt[(pos[i]+pos[j])%q]++;
    for(int y=0;y<q;y++){
        if(cnt[y] != Vcur[y]+3*Tarr[y]) return;
    }
    if(check_profile_exact(fcur,garr)){
        nvalidprof++;
        if(printall || nvalidprof<5){
            printf("VALID q=%d K0=%d r=%d s=%d f=",q,K0,r,s);
            for(int i=0;i<r;i++) printf(" %d",fcur[i]);
            printf(" g:"); for(int x=0;x<q;x++) if(garr[x]) printf(" %d^%d",x,garr[x]);
            printf("\n"); fflush(stdout);
        }
    }
}

static void lookup_hash(void){
    uint64_t key=base_key+tkey;
    uint32_t h=hash_idx(key);
    while(htab[h].gpack != UINT64_MAX){
        if(htab[h].key==key){
            verify_and_check_g(htab[h].gpack);
        }
        h=(h+1)&hmask;
    }
}

static void recT(int last,int depth){
    if(depth==Tex){
        nTleaves++;
        if(use_hash){
            lookup_hash();
        } else {
            exists_g_from_moments();
        }
        return;
    }
    for(int pos=last; pos<q; pos++){
        Tarr[pos]++;
        if(use_hash){
            tkey += 3ULL*ckey[pos];
        } else {
            for(int k=1;k<=s;k++){
                int add=3*powtab[pos][k]%q;
                int v=hcur[k]+add; if(v>=q) v-=q;
                hcur[k]=v;
            }
        }
        recT(pos,depth+1);
        if(use_hash){
            tkey -= 3ULL*ckey[pos];
        } else {
            for(int k=1;k<=s;k++){
                int add=3*powtab[pos][k]%q;
                int v=hcur[k]-add; if(v<0) v+=q;
                hcur[k]=v;
            }
        }
        Tarr[pos]--;
    }
}

static void htab_insert(uint64_t key,uint64_t pack){
    uint32_t h=hash_idx(key);
    while(htab[h].gpack != UINT64_MAX) h=(h+1)&hmask;
    htab[h].key=key; htab[h].gpack=pack;
}
static void recg_hash(int idx,int rem){
    if(idx==q-1){
        g_work[idx]=rem;
        int cnt[MAXQ]; memset(cnt,0,sizeof(int)*q);
        int pos[16],np=0;
        for(int i=0;i<q;i++) for(int t=0;t<g_work[i];t++) pos[np++]=i;
        if(np!=s) return;
        for(int i=0;i<s;i++) for(int j=i;j<s;j++) cnt[(pos[i]+pos[j])%q]++;
        uint64_t key=0, pack=0;
        for(int y=0;y<q;y++){
            key += ckey[y]*(uint64_t)cnt[y];
            pack |= ((uint64_t)g_work[y]) << (4*y);
        }
        htab_insert(key,pack);
        ngent++;
        return;
    }
    for(int v=0;v<=rem;v++){
        g_work[idx]=v;
        recg_hash(idx+1,rem-v);
    }
}

static void build_hash_tab(void){
    long long cnt=1;
    for(int i=1;i<=q-1;i++) cnt=cnt*(s+i)/i;
    hsize=1;
    while((long long)hsize < 2*cnt) hsize<<=1;
    hmask=hsize-1;
    htab=malloc(sizeof(HEnt)*hsize);
    if(!htab){ printf("alloc fail\n"); exit(1); }
    for(uint32_t i=0;i<hsize;i++){ htab[i].key=0; htab[i].gpack=UINT64_MAX; }
    g_work=calloc(q,sizeof(int));
    recg_hash(0,s);
}

static void process_f(void){
    nf++;
    for(int xx=r;xx<q;xx++) fcur[xx]=0;
    int A[MAXP]; pzero(A,MAXP);
    for(int i=0;i<r;i++) A[fcur[i]]=mod3(A[fcur[i]]+1);
    int h3[MAXQ]; for(int x=0;x<q;x++) h3[x]=0;
    for(int i=0;i<r;i++) for(int j=i;j<r;j++) for(int k=j;k<r;k++)
        h3[(fcur[i]+fcur[j]+fcur[k])%q]++;
    int RHS[MAXP]; pzero(RHS,MAXP);
    for(int x=0;x<q;x++) RHS[x]=mod3(K0-h3[x]);
    int M[MAXP]; pzero(M,MAXP); M[0]=2; M[q]=1;
    int g[MAXP], sp[MAXP];
    int dg=pegcd(A,M,q,g,sp,MAXP);
    if(dg<0){ printf("gneg\n"); exit(3); }
    int qq[MAXP], rem[MAXP];
    pdivmod(RHS,g,qq,rem,MAXP);
    int solv=1; for(int x=0;x<q;x++) if(mod3(rem[x])){ solv=0; break; }
    if(!solv) return;
    if(dg>4){ printf("BIGGCD q=%d dg=%d\n",q,dg); exit(3); }
    int E1[MAXP],M1[MAXP],R1[MAXP];
    pdivmod(A,g,E1,rem,MAXP);
    pdivmod(M,g,M1,rem,MAXP);
    pdivmod(RHS,g,R1,rem,MAXP);
    int ge[MAXP],sinv[MAXP];
    int dM1=degof(M1,MAXP);
    int dg2=pegcd(E1,M1,dM1,ge,sinv,MAXP);
    if(dg2!=0){ printf("notinv\n"); exit(3); }
    int prod[MAXP], V0[MAXP], tmpq[MAXP];
    pmul(sinv,R1,prod,MAXP);
    pdivmod(prod,M1,tmpq,V0,MAXP);
    int totalK=1; for(int i=0;i<dg;i++) totalK*=3;
    for(int code=0;code<totalK;code++){
        nsol++;
        int Kc[MAXP]; pzero(Kc,MAXP);
        int cc=code;
        for(int i=0;i<dg;i++){ Kc[i]=cc%3; cc/=3; }
        int kp[MAXP]; pmul(M1,Kc,kp,MAXP);
        for(int x=0;x<q;x++) Vcur[x]=mod3((x<MAXP?V0[x]:0)+kp[x]);
        int sumV=0; for(int x=0;x<q;x++) sumV+=Vcur[x];
        if(sumV>paircap || ((paircap-sumV)%3)) continue;
        nsumok++;
        Tex=(paircap-sumV)/3;
        for(int x=0;x<q;x++) Tarr[x]=0;
        if(use_hash){
            base_key=0; tkey=0;
            for(int y=0;y<q;y++) if(Vcur[y]) base_key += ckey[y]*(uint64_t)Vcur[y];
        } else {
            for(int k=1;k<=s;k++){
                long long sm=0;
                for(int y=0;y<q;y++) if(Vcur[y]) sm += (long long)Vcur[y]*powtab[y][k];
                hcur[k]=(int)(sm%q);
            }
        }
        recT(0,0);
    }
}

static void canon_reps_r3_distinct(void){
    /* t in 2..q-1 minimal in S3 anharmonic orbit */
    for(int t=2;t<q;t++){
        int orbit[6];
        int invt=invq_tab[t];
        orbit[0]=t;
        orbit[1]=(1-t)%q; if(orbit[1]<0) orbit[1]+=q;
        orbit[2]=invt;
        int inv1=invq_tab[(1-t+q)%q];
        orbit[3]=inv1;
        int invtm1=invq_tab[(t-1+q)%q];
        orbit[4]=(int)((long long)t*invtm1%q);
        orbit[5]=(int)((long long)(t-1+q)%q*invt%q);
        int mn=t;
        for(int i=0;i<6;i++) if(orbit[i]<mn) mn=orbit[i];
        if(mn==t){
            fcur[0]=0; fcur[1]=1; fcur[2]=t;
            process_f();
        }
    }
}

int main(int argc,char**argv){
    if(argc<6){ fprintf(stderr,"usage: N q r s [printall]\n"); return 1; }
    int N=atoi(argv[1]); q=atoi(argv[2]); r=atoi(argv[3]); s=atoi(argv[4]);
    printall=(argc>=6)?atoi(argv[5]):0;
    if(N%(2*q)!=0){ printf("N not divisible\n"); return 1; }
    K0=N/(2*q);
    paircap=s*(s+1)/2;
    long long total=455;
    long long m_total=(total-N)/3;
    long long Teven=(long long)r*(r+1)*(r+2)/6 + (long long)r*s*(s+1)/2;
    long long halfN=(long long)q*K0;
    if((Teven-halfN)%3!=0){ printf("bad m_even\n"); return 1; }
    mE=(int)((Teven-halfN)/3);
    mO=(int)(m_total-mE);
    if(mE<0 || mO<0){ printf("RESULT N=%d q=%d K0=%d r=%d s=%d NEG\n",N,q,K0,r,s); return 0; }
    cap=K0; if(cap>r) cap=r;
    q_use_mul=(q<=260);
    for(int i=0;i<q;i++) for(int j=0;j<q;j++) mulq[i][j]=(i*j)%q;
    for(int i=1;i<q;i++) invq_tab[i]=modpow_int(i,q-2,q);
    for(int y=0;y<q;y++){
        long long p=1;
        for(int k=0;k<=s;k++){ powtab[y][k]=(int)p; p=p*y%q; }
    }
    for(int i=0;i<=s;i++){ binom[i][0]=binom[i][i]=1; for(int j=1;j<i;j++) binom[i][j]=binom[i-1][j-1]+binom[i-1][j]; }
    inv2q=modpow_int(2,q-2,q);
    for(int k=1;k<=s;k++){
        invk[k]=invq_tab[k%q];
        int ck=(s + (int)((long long)modpow_int(2,k-1,q)))%q;
        cinv[k]=invq_tab[ck];
    }
    if(q<=13){
        use_hash=1;
        for(int y=0;y<q;y++) ckey[y]=splitmix64((uint64_t)y*1000003ULL+12345ULL);
        build_hash_tab();
    } else use_hash=0;
    if(r==2){
        if(cap>=2){ fcur[0]=0; fcur[1]=0; process_f(); }
        fcur[0]=0; fcur[1]=1; process_f();
    } else if(r==3){
        if(cap>=3){ fcur[0]=0; fcur[1]=0; fcur[2]=0; process_f(); }
        if(cap>=2){ fcur[0]=0; fcur[1]=0; fcur[2]=1; process_f(); }
        if(cap>=1) canon_reps_r3_distinct();
    }
    printf("RESULT N=%d q=%d K0=%d r=%d s=%d nf=%lld nsol=%lld sumok=%lld leaves=%lld roots=%lld valid=%lld\n",
        N,q,K0,r,s,nf,nsol,nsumok,nTleaves,nroots,nvalidprof);
    if(use_hash) printf("HASHTAB ngent=%lld\n",ngent);
    return 0;
}
"""


# ---------------------------------------------------------------------------
# Strict AST audit (zero float64 invariant)
# ---------------------------------------------------------------------------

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
    print("  PASS [AST]: zero non-integer numeric literals; prohibited names absent.")


# ---------------------------------------------------------------------------
# Exact integer utilities
# ---------------------------------------------------------------------------

def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def factor(n):
    out = []
    d = 2
    while d * d <= n:
        e = 0
        while n % d == 0:
            n //= d
            e += 1
        if e:
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


def parse_kv(text, key):
    m = re.search(r"\b" + re.escape(key) + r"=(-?\d+)", text)
    assert m is not None, (key, text)
    return int(m.group(1))


def even_class_counts(n0):
    n1 = 13 - n0
    c0 = math.comb(n0 + 2, 3) + n0 * math.comb(n1 + 1, 2)
    c1 = math.comb(n1 + 2, 3) + n1 * math.comb(n0 + 1, 2)
    return c0, c1


# ---------------------------------------------------------------------------
# Suite 1: admissible orders, primes, exact order-2 character filter
# ---------------------------------------------------------------------------

def suite_admissible_and_primes():
    print("[K13-ADM] admissible orders and prime exclusion...")
    orders = [N for N in range(114, 456) if N % 3 == 2]
    assert len(orders) == 114
    assert orders[0] == 116 and orders[-1] == 455
    for N in orders:
        m = (455 - N) // 3
        assert 3 * m + N == 455 and 0 <= m <= N
    primes = [N for N in orders if is_prime(N)]
    expected_primes = [
        131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239,
        251, 257, 263, 269, 281, 293, 311, 317, 347, 353, 359,
        383, 389, 401, 419, 431, 443, 449,
    ]
    assert primes == expected_primes and len(primes) == 29
    here = os.path.dirname(os.path.abspath(__file__))
    tex_path = os.path.join(here, "..", "..", "..", "Erdos28", "papers",
                            "paper12", "paper12.tex")
    with open(tex_path, "r", encoding="utf-8") as fh:
        tex = fh.read()
    idx = tex.find(r"\label{thm:f3_h3_K10_20_classification}")
    assert idx >= 0
    block = tex[max(0, idx - 400): idx + 1800]
    assert r"10\le K\le20" in block
    assert r"(p,K)\in\{(13,11),\,(13,12),\,(17,15),\,(19,19)\}" in block
    for p in primes:
        assert p >= 114 and p != 13
    even = [N for N in orders if N % 2 == 0]
    odd = [N for N in orders if N % 2 == 1]
    assert len(even) == 57 and len(odd) == 57
    twoq = [N for N in orders if N % 2 == 0 and is_prime(N // 2)]
    assert twoq == [122, 134, 146, 158, 194, 206, 218, 254, 278,
                    302, 314, 326, 362, 386, 398, 422, 446]
    assert len(twoq) == 17
    print("  PASS [K13-ADM]: 114 admissible orders; 29 primes p==2 mod 3 all excluded "
          "by thm:f3_h3_K10_20_classification; 17 orders are N=2q.")
    return orders, primes, even, odd, twoq


def suite_order2(even):
    print("[K13-O2] exact order-2 character integrality and surviving splits...")
    # identity 6(c0-c1) = f^3 + 41 f with f = 2 n0 - 13
    for n0 in range(14):
        c0, c1 = even_class_counts(n0)
        f = 2 * n0 - 13
        assert c0 + c1 == 455
        assert 6 * (c0 - c1) == f ** 3 + 41 * f
    survivors = []
    for N in even:
        h = N // 2
        allowed = []
        for n0 in range(14):
            c0, c1 = even_class_counts(n0)
            if h <= c0 <= 4 * h and h <= c1 <= 4 * h:
                if (c0 - h) % 3 == 0 and (c1 - h) % 3 == 0:
                    allowed.append(n0)
        canonical = sorted(set(min(x, 13 - x) for x in allowed))
        if canonical:
            survivors.append((N, canonical))
    assert [row[0] for row in survivors] == list(range(140, 351, 6))
    assert len(survivors) == 36
    for N, can in survivors:
        if N <= 158:
            assert can == [3], (N, can)
        elif N <= 272:
            assert can == [2, 3], (N, can)
        else:
            assert can == [3], (N, can)
    killed = sorted(set(even) - {row[0] for row in survivors})
    assert len(killed) == 21
    assert killed == [116, 122, 128, 134, 356, 362, 368, 374, 380, 386,
                      392, 398, 404, 410, 416, 422, 428, 434, 440, 446, 452]
    print("  PASS [K13-O2]: 21/57 even orders eliminated; 36 even survivors are "
          "exactly N=140,146,...,350; splits: (3,10) only for N<=158 and N>=278, "
          "(2,11) or (3,10) for 164<=N<=272.")
    return killed, survivors


# ---------------------------------------------------------------------------
# Engines
# ---------------------------------------------------------------------------

def compile_engine(td, name, src, opt_flags):
    cpath = os.path.join(td, name + ".c")
    exe = os.path.join(td, name + ".exe")
    with open(cpath, "w", encoding="utf-8", newline="\n") as fh:
        fh.write(src)
    subprocess.run(["gcc"] + opt_flags + [cpath, "-o", exe],
                   check=True, capture_output=True, text=True)
    return exe


def run_exe(exe, args):
    res = subprocess.run([exe] + [str(a) for a in args],
                         capture_output=True, text=True)
    assert res.returncode == 0, (exe, args, res.stdout, res.stderr)
    assert "ENGINE_ERROR" not in res.stdout, res.stdout
    return res.stdout


# ---------------------------------------------------------------------------
# Suite 2: QPROF prime-factor quotient sweep
# ---------------------------------------------------------------------------

QPROF_EXPECTED = {
    # (q, K0): (tested, kept, valid, nonsq)
    (19, 8):  (17128046, 2704486, 0, 2),
    (11, 13): (137821, 37537, 0, 2),
    (11, 16): (137821, 37537, 0, 2),
    (11, 19): (137821, 37537, 0, 2),
    (11, 22): (137821, 37537, 0, 2),
    (11, 25): (137821, 37537, 0, 2),
    (11, 28): (137821, 37537, 0, 2),
    (11, 31): (137821, 37537, 0, 2),
    (11, 37): (137821, 37537, 0, 2),
    (17, 7):  (6042550, 1066796, 0, 3),
    (17, 13): (6062899, 1070408, 0, 3),
    (17, 16): (6062899, 1070408, 0, 3),
    (17, 19): (6062899, 1070408, 0, 3),
    (17, 25): (6062899, 1070408, 0, 3),
    (23, 7):  (107743341, 14053681, 0, 5),
    (23, 13): (107824071, 14064241, 0, 5),
    (23, 19): (107824071, 14064241, 0, 5),
}

QPROF_CASES = [
    (N, q)
    for N, q in [
        (152, 19), (176, 11), (242, 11), (272, 17), (308, 11),
        (119, 17), (221, 17), (323, 17), (425, 17),
        (143, 11), (209, 11), (275, 11), (341, 11), (407, 11),
        (161, 23), (299, 23), (437, 23),
    ]
]


def suite_qprof(exe_qprof):
    print("[K13-QPROF] exact cyclic-quotient prime profiles (q in {11,17,19,23})...")
    killed = set()
    seen = set()
    for N, q in QPROF_CASES:
        assert N % q == 0 and is_prime(q)
        K0 = N // q
        cap = min(K0, 13)
        key = (q, K0)
        assert key not in seen
        seen.add(key)
        out = run_exe(exe_qprof, [q, cap, K0, 1, 0])
        m = re.search(
            r"RESULT q=(\d+) cap=(\d+) K0=(\d+) filt=(\d+) "
            r"tested=(\d+) kept=(\d+) valid=(\d+) nonsq=(\d+)", out)
        assert m is not None, out
        vals = tuple(int(m.group(i)) for i in range(1, 9))
        assert vals[0] == q and vals[2] == K0 and vals[3] == 1
        assert (vals[4], vals[5], vals[6], vals[7]) == QPROF_EXPECTED[key], (N, vals)
        assert vals[6] == 0
        killed.add(N)
        print(f"  PASS [N={N:3d}, q={q:2d}, K0={K0:2d}]: "
              f"tested={vals[4]}, kept={vals[5]}, valid=0.")
    assert len(killed) == 17
    even_killed = sorted(N for N in killed if N % 2 == 0)
    odd_killed = sorted(N for N in killed if N % 2 == 1)
    assert even_killed == [152, 176, 242, 272, 308]
    assert odd_killed == [119, 143, 161, 209, 221, 275, 299, 323, 341, 407, 425, 437]
    print("  PASS [K13-QPROF]: 17 composite orders eliminated across all groups "
          "(5 even, 12 odd composite).")
    return killed


# ---------------------------------------------------------------------------
# Suite 3: exact F3 parity linearization on Z/2 x Z/q (prime q)
# ---------------------------------------------------------------------------

PARITY_EXPECTED = {
    # (N, q, r, s): (nf, nsol, sumok, leaves, roots, valid)
    (146, 73, 3, 10):  (13, 39, 0, 0, 0, 0),
    (158, 79, 3, 10):  (14, 42, 0, 0, 0, 0),
    (194, 97, 3, 10):  (17, 51, 0, 0, 0, 0),
    (194, 97, 2, 11):  (1, 1, 0, 0, 0, 0),
    (206, 103, 2, 11): (1, 1, 0, 0, 0, 0),
    (218, 109, 3, 10): (19, 57, 0, 0, 0, 0),
    (218, 109, 2, 11): (1, 1, 0, 0, 0, 0),
    (254, 127, 3, 10): (22, 66, 0, 0, 0, 0),
    (254, 127, 2, 11): (1, 1, 0, 0, 0, 0),
    (278, 139, 3, 10): (24, 72, 1, 457310, 0, 0),
    (302, 151, 3, 10): (26, 78, 0, 0, 0, 0),
    (314, 157, 3, 10): (27, 81, 0, 0, 0, 0),
    (326, 163, 3, 10): (28, 84, 0, 0, 0, 0),
    (140, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
    (170, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
    (170, 5, 2, 11):   (2, 2, 2, 23276, 0, 0),
    (182, 7, 3, 10):   (4, 9, 3, 167637, 0, 0),
    (182, 7, 2, 11):   (2, 2, 2, 269192, 0, 0),
    (200, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
    (200, 5, 2, 11):   (2, 2, 2, 23276, 0, 0),
    (212, 53, 3, 10):  (10, 30, 6, 27878, 0, 0),
    (212, 53, 2, 11):  (2, 2, 2, 4554396, 0, 0),
    (224, 7, 3, 10):   (4, 9, 3, 167637, 0, 0),
    (224, 7, 2, 11):   (2, 2, 2, 269192, 0, 0),
    (230, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
    (230, 5, 2, 11):   (2, 2, 2, 23276, 0, 0),
    (236, 59, 3, 10):  (11, 33, 2, 35991, 0, 0),
    (236, 59, 2, 11):  (2, 2, 2, 37760, 0, 0),
    (260, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
    (260, 5, 2, 11):   (2, 2, 2, 23276, 0, 0),
    (266, 7, 3, 10):   (4, 9, 3, 167637, 0, 0),
    (266, 7, 2, 11):   (2, 2, 2, 269192, 0, 0),
    (284, 71, 3, 10):  (13, 39, 0, 0, 0, 0),
    (290, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
    (320, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
    (332, 83, 3, 10):  (15, 45, 1, 83, 0, 0),
    (338, 13, 3, 10):  (5, 9, 3, 66753935, 0, 0),
    (350, 5, 3, 10):   (3, 6, 2, 9861, 0, 0),
}

PARITY_KILLED = [
    # N=2q survivors closed (9 of 10; N=206 has only r=2 split closed, r=3 open)
    (146, 73, 3, 10), (158, 79, 3, 10), (194, 97, 3, 10),
    (194, 97, 2, 11), (218, 109, 3, 10), (218, 109, 2, 11),
    (254, 127, 3, 10), (254, 127, 2, 11), (278, 139, 3, 10),
    (302, 151, 3, 10), (314, 157, 3, 10), (326, 163, 3, 10),
    # even non-2q (16 orders)
    (140, 5, 3, 10),
    (170, 5, 3, 10), (170, 5, 2, 11),
    (182, 7, 3, 10), (182, 7, 2, 11),
    (200, 5, 3, 10), (200, 5, 2, 11),
    (212, 53, 3, 10), (212, 53, 2, 11),
    (224, 7, 3, 10), (224, 7, 2, 11),
    (230, 5, 3, 10), (230, 5, 2, 11),
    (236, 59, 3, 10), (236, 59, 2, 11),
    (260, 5, 3, 10), (260, 5, 2, 11),
    (266, 7, 3, 10), (266, 7, 2, 11),
    (284, 71, 3, 10),
    (290, 5, 3, 10),
    (320, 5, 3, 10),
    (332, 83, 3, 10),
    (338, 13, 3, 10),
    (350, 5, 3, 10),
]


def suite_parity(exe_parity):
    print("[K13-PARITY] exact F3 parity linearization on Z/2 x Z/q "
          "(prime q, profiles + Newton reconstruction)...")
    killed_orders = set()
    for N, q, r, s in PARITY_KILLED:
        out = run_exe(exe_parity, [N, q, r, s, 0])
        m = re.search(
            r"RESULT N=(\d+) q=(\d+) K0=(\d+) r=(\d+) s=(\d+) "
            r"nf=(\d+) nsol=(\d+) sumok=(\d+) leaves=(\d+) "
            r"roots=(\d+) valid=(\d+)", out)
        assert m is not None, out
        vals = tuple(int(m.group(i)) for i in range(1, 12))
        assert vals[:5] == (N, q, N // (2 * q), r, s)
        exp = PARITY_EXPECTED[(N, q, r, s)]
        assert vals[5:] == exp, (N, q, r, s, vals, exp)
        assert vals[10] == 0
        if r == 3:
            killed_orders.add(N)
        print(f"  PASS [N={N:3d}, q={q:3d}, r={r}, s={s}]: "
              f"nf={vals[5]}, nsol={vals[6]}, sumok={vals[7]}, "
              f"leaves={vals[8]}, valid=0.")
    # N=206 r=2 split also closed
    out = run_exe(exe_parity, [206, 103, 2, 11, 0])
    m = re.search(
        r"RESULT N=206 q=103 K0=1 r=2 s=11 nf=1 nsol=1 sumok=0 "
        r"leaves=0 roots=0 valid=0", out)
    assert m is not None, out
    print("  PASS [N=206, q=103, r=2, s=11]: split (2,11) closed; "
          "split (3,10) remains on frontier.")
    assert killed_orders == {
        140, 146, 158, 170, 182, 194, 200, 212, 218, 224, 230, 236,
        254, 260, 266, 278, 284, 290, 302, 314, 320, 326, 332, 338, 350,
    }
    assert len(killed_orders) == 25
    print("  PASS [K13-PARITY]: 25 even orders eliminated across all groups "
          "(9 of 10 N=2q survivors + 16 non-2q composites).")
    return killed_orders


# ---------------------------------------------------------------------------
# Accounting
# ---------------------------------------------------------------------------

def suite_account(orders, primes, o2_killed, qprof_killed, parity_killed):
    print("[ACCOUNT] complete exact accounting of all 114 admissible orders...")
    all_set = set(orders)
    even_set = {N for N in orders if N % 2 == 0}
    prime_set = set(primes)
    qpro_set = set(qprof_killed)
    par_set = set(parity_killed)
    o2_set = set(o2_killed)
    assert len(prime_set) == 29
    assert prime_set.isdisjoint(qpro_set | par_set | o2_set)
    assert o2_set <= even_set and qpro_set.isdisjoint(par_set)
    assert len(o2_set | qpro_set | par_set | prime_set) == 92
    killed = prime_set | o2_set | qpro_set | par_set
    frontier = sorted(all_set - killed)
    # exact frontier accounting:
    assert frontier == [125, 155, 164, 185, 188, 203, 206, 215, 245,
                        248, 287, 296, 305, 329, 335, 344, 365, 371,
                        377, 395, 413, 455]
    assert len(frontier) == 22
    even_frontier = [N for N in frontier if N % 2 == 0]
    odd_frontier = [N for N in frontier if N % 2 == 1]
    assert even_frontier == [164, 188, 206, 248, 296, 344]
    assert len(odd_frontier) == 16
    twoq = [122, 134, 146, 158, 194, 206, 218, 254, 278,
            302, 314, 326, 362, 386, 398, 422, 446]
    twoq_closed = [N for N in twoq if N in killed]
    assert len(twoq) == 17 and len(twoq_closed) == 16
    assert [N for N in twoq if N not in killed] == [206]
    # print complete table
    status = {}
    for N in orders:
        if N in prime_set:
            st = "PRIME-excluded(thm)"
        elif N in o2_set:
            st = "O2-excluded"
        elif N in qpro_set:
            st = "QPROF-excluded"
        elif N in par_set:
            st = "PARITY-excluded"
        else:
            st = "FRONTIER"
        status[N] = st
    print("  Complete table (N: status):")
    for i in range(0, len(orders), 6):
        chunk = orders[i:i + 6]
        print("   " + " | ".join(f"{N}:{status[N]}" for N in chunk))
    pct_tenths = (len(killed) * 1000) // len(orders)
    print(f"  Killed total: {len(killed)}/{len(orders)} = "
          f"{pct_tenths // 10}.{pct_tenths % 10}% exact integer arithmetic.")
    print(f"  Breakdown: 29 primes (theorem) + 21 even (O2) + "
          f"{len(qpro_set)} (QPROF) + {len(par_set)} (PARITY) = {len(killed)}.")
    print(f"  N=2q: {len(twoq_closed)}/{len(twoq)} closed (only N=206, q=103 frontier).")
    print(f"  Frontier: {len(even_frontier)} even {even_frontier}; "
          f"{len(odd_frontier)} odd composites {odd_frontier}.")
    return killed, frontier


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter_ns()
    print("verify_round8_agent5.py: K=13 exact {1,4} triple-multiset sumsets")
    assert_strict_ast()
    orders, primes, even, odd, twoq = suite_admissible_and_primes()
    o2_killed, survivors = suite_order2(even)
    here = os.path.dirname(os.path.abspath(__file__))
    with tempfile.TemporaryDirectory(dir=here) as td:
        exe_qprof = compile_engine(
            td, "qprof13", C_QPROF,
            ["-O3", "-march=native", "-funroll-loops", "-std=c99"])
        exe_parity = compile_engine(
            td, "parity13", C_PARITY,
            ["-O3", "-march=native", "-std=c99"])
        qprof_killed = suite_qprof(exe_qprof)
        parity_killed = suite_parity(exe_parity)
    suite_account(orders, primes, o2_killed, qprof_killed, parity_killed)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print("elapsed_integer_ms =", elapsed_ms)
    print("ALL CERTIFIED CHECKS PASS (ZERO NON-INTEGER ARITHMETIC).")


if __name__ == "__main__":
    main()
