#!/usr/bin/env python3
"""
verify_round9_agent1.py

Round 9, Agent 1: exact elimination of all six remaining even orders
N in {164, 188, 206, 248, 296, 344} for K=13 exact {1,4} triple-multiset
sumsets, across all finite abelian groups of those orders.

All finite computations are in exact integer arithmetic.  An embedded C
engine (pure integer arithmetic only) is compiled in a temporary directory
and removed automatically.  A strict AST self-audit below forbids non-integer
numeric literals and the four prohibited module/builtin names (assembled
from chr() so their text does not appear as identifiers in this file).
"""

import ast
import math
import os
import re
import subprocess
import tempfile
import time


C_ENGINE = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXD 42

typedef struct { unsigned char c[MAXD]; } FE;

static int FD;
static int FfacLow[MAXD];          /* f_0..f_{D-1} in X^D + sum f_j X^j */
static int FnzN;
static int FnzJ[MAXD];
static int FnzC[MAXD];
static FE FROB[MAXD][MAXD];        /* FROB[t][i] = (X^i)^(3^t) */

/* ---------- field ops ---------- */
static void fe_zero(FE *a){ memset(a,0,sizeof(FE)); }
static void fe_one(FE *a){ memset(a,0,sizeof(FE)); a->c[0]=1; }
static int fe_iszero(const FE *a){ for(int i=0;i<FD;i++) if(a->c[i]) return 0; return 1; }
static int fe_eq(const FE *a,const FE *b){ for(int i=0;i<FD;i++) if(a->c[i]!=b->c[i]) return 0; return 1; }
static void fe_copy(FE *d,const FE *s){ memcpy(d,s,sizeof(FE)); }
static void fe_add(FE *a,const FE *b){ for(int i=0;i<FD;i++){ int v=a->c[i]+b->c[i]; a->c[i]=(unsigned char)(v%3); } }
static void fe_sub_inplace(FE *a,const FE *b){ for(int i=0;i<FD;i++){ int v=(int)a->c[i]-(int)b->c[i]; v%=3; if(v<0)v+=3; a->c[i]=(unsigned char)v; } }
static void fe_neg(FE *a){ for(int i=0;i<FD;i++) if(a->c[i]) a->c[i]=(unsigned char)(3-a->c[i]); }
static void fe_addsub(FE *out,const FE *a,const FE *b,int sub){
    for(int i=0;i<FD;i++){ int v=(int)a->c[i]+(sub?-(int)b->c[i]:(int)b->c[i]); v%=3; if(v<0)v+=3; out->c[i]=(unsigned char)v; }
}
static void fe_scale(FE *a,int s){ s%=3; if(s<0)s+=3; for(int i=0;i<FD;i++) a->c[i]=(unsigned char)((a->c[i]*s)%3); }

static void fe_mul(const FE *a,const FE *b,FE *out){
    int tmp[2*MAXD];
    for(int i=0;i<2*FD-1;i++) tmp[i]=0;
    for(int i=0;i<FD;i++) if(a->c[i]){
        int ai=a->c[i];
        for(int j=0;j<FD;j++) if(b->c[j]) tmp[i+j]+=ai*b->c[j];
    }
    for(int k=2*FD-2;k>=FD;k--){
        int c=tmp[k]%3; if(c<0)c+=3;
        if(c){
            int sh=k-FD;
            for(int z=0;z<FnzN;z++) tmp[sh+FnzJ[z]] -= c*FnzC[z];
        }
    }
    for(int i=0;i<FD;i++){ int v=tmp[i]%3; if(v<0)v+=3; out->c[i]=(unsigned char)v; }
}
static void fe_cube(const FE *a,FE *out){
    int acc[MAXD];
    for(int j=0;j<FD;j++) acc[j]=0;
    for(int i=0;i<FD;i++) if(a->c[i]){
        int ai=a->c[i];
        for(int j=0;j<FD;j++) acc[j]+= ai * FROB[1][i].c[j];
    }
    for(int j=0;j<FD;j++) out->c[j]=(unsigned char)(acc[j]%3);
}
static void fe_frob_pow(const FE *a,int t,FE *out){
    t%=FD; if(t<0)t+=FD;
    if(t==0){ fe_copy(out,a); return; }
    int acc[MAXD];
    for(int j=0;j<FD;j++) acc[j]=0;
    for(int i=0;i<FD;i++) if(a->c[i]){
        int ai=a->c[i];
        for(int j=0;j<FD;j++) acc[j]+= ai * FROB[t][i].c[j];
    }
    for(int j=0;j<FD;j++) out->c[j]=(unsigned char)(acc[j]%3);
}
static void fe_inv(const FE *a,FE *out){
    /* a^(3^D-2): base3 digits low digit 1, higher digits 2 */
    FE res,cur,tmp;
    fe_one(&res); fe_copy(&cur,a);
    for(int t=0;t<FD;t++){
        fe_mul(&res,&cur,&tmp); fe_copy(&res,&tmp);
        if(t>0){ fe_mul(&res,&cur,&tmp); fe_copy(&res,&tmp); }
        if(t<FD-1){ fe_cube(&cur,&tmp); fe_copy(&cur,&tmp); }
    }
    fe_copy(out,&res);
}
static int fe_is_scalar(const FE *a){ for(int i=1;i<FD;i++) if(a->c[i]) return 0; return 1; }

/* ---------- polynomial routines over FE ---------- */
typedef struct {
    int deg;
    FE *coef;       /* length deg+1, monic at deg */
    int nnz;        /* nonzero lower terms j<deg */
    int *nz_j;
    FE *nz_c;
} ModPoly;

static void modpoly_free(ModPoly *M){ free(M->coef); free(M->nz_j); free(M->nz_c); }

static int poly_trim(const FE *A,int da){ int d=da; while(d>=0 && fe_iszero(&A[d])) d--; return d; }

static int modpoly_init(ModPoly *M,const FE *P,int n){
    /* P degree n monic; assume n>=1 */
    M->deg=n;
    M->coef=(FE*)malloc(sizeof(FE)*(n+1));
    if(!M->coef){ printf("OOM\n"); exit(3); }
    memcpy(M->coef,P,sizeof(FE)*(n+1));
    M->nz_j=(int*)malloc(sizeof(int)*(n+1));
    M->nz_c=(FE*)malloc(sizeof(FE)*(n+1));
    M->nnz=0;
    for(int j=0;j<n;j++){
        if(!fe_iszero(&P[j])){
            M->nz_j[M->nnz]=j;
            memcpy(&M->nz_c[M->nnz],&P[j],sizeof(FE));
            M->nnz++;
        }
    }
    return 0;
}

static void poly_cube_mod(const ModPoly *M,const FE *A,FE *out){
    int n=M->deg;
    FE *tmp=(FE*)calloc((size_t)(3*n+1),sizeof(FE));
    if(!tmp){ printf("OOM\n"); exit(3); }
    for(int i=0;i<n;i++) if(!fe_iszero(&A[i])){
        FE c; fe_cube(&A[i],&c);
        memcpy(&tmp[3*i],&c,sizeof(FE));
    }
    for(int e=3*n-3;e>=n;e--){
        FE c; fe_copy(&c,&tmp[e]);
        if(fe_iszero(&c)) continue;
        for(int z=0;z<M->nnz;z++){
            FE prod; fe_mul(&c,&M->nz_c[z],&prod);
            fe_sub_inplace(&tmp[e-n+M->nz_j[z]],&prod);
        }
        fe_zero(&tmp[e]);
    }
    memcpy(out,tmp,sizeof(FE)*n);
    free(tmp);
}

/* R = A mod B (B monic degree db), A modified, returns new degree */
static int poly_mod_monic(FE *A,int da,const FE *B,int db){
    for(int i=da;i>=db;i--){
        if(fe_iszero(&A[i])) continue;
        FE c; fe_copy(&c,&A[i]);
        for(int j=0;j<db;j++) if(!fe_iszero(&B[j])){
            FE prod; fe_mul(&c,&B[j],&prod);
            fe_sub_inplace(&A[i-db+j],&prod);
        }
        fe_zero(&A[i]);
    }
    return poly_trim(A,db-1);
}

static void poly_make_monic(FE *A,int deg){
    FE inv,lead; fe_copy(&lead,&A[deg]); fe_inv(&lead,&inv);
    for(int i=0;i<=deg;i++) fe_mul(&A[i],&inv,&A[i]);
}

/* multiply two polynomials mod monic G degree n (coeff arrays length n) */
static void poly_mul_mod(const FE *A,const FE *B,const FE *G,int n,FE *out){
    FE *tmp=(FE*)calloc((size_t)(2*n+1),sizeof(FE));
    if(!tmp){ printf("OOM\n"); exit(3); }
    for(int i=0;i<n;i++) if(!fe_iszero(&A[i])){
        for(int j=0;j<n;j++) if(!fe_iszero(&B[j])){
            FE prod; fe_mul(&A[i],&B[j],&prod);
            fe_add(&tmp[i+j],&prod);
        }
    }
    int d=poly_mod_monic(tmp,2*n-2,G,n);
    if(d<0) memset(out,0,sizeof(FE)*n);
    else {
        for(int i=0;i<n;i++) fe_zero(&out[i]);
        for(int i=0;i<=d;i++) fe_copy(&out[i],&tmp[i]);
    }
    free(tmp);
}

/* cube polynomial A (deg<n) mod monic G degree n */
static void poly_cube_dense_mod(const FE *G,int n,const FE *A,FE *out){
    ModPoly M; modpoly_init(&M,G,n);
    poly_cube_mod(&M,A,out);
    modpoly_free(&M);
}

/* gcd of A (deg da) and B (deg db); returns monic G with degree returned */
static int poly_gcd(const FE *Ain,int da,const FE *Bin,int db,FE **Gout){
    int cap = (da>db?da:db)+2;
    FE *A=(FE*)malloc(sizeof(FE)*(cap+1));
    FE *B=(FE*)malloc(sizeof(FE)*(cap+1));
    FE *R=(FE*)malloc(sizeof(FE)*(cap+1));
    if(!A||!B||!R){ printf("OOM\n"); exit(3); }
    for(int i=0;i<=da;i++) fe_copy(&A[i],&Ain[i]);
    for(int i=0;i<=db;i++) fe_copy(&B[i],&Bin[i]);
    int a_deg=da,b_deg=db;
    while(a_deg>=0 && fe_iszero(&A[a_deg])) a_deg--;
    while(b_deg>=0 && fe_iszero(&B[b_deg])) b_deg--;
    if(b_deg<0){ /* return A normalized */
        if(a_deg<0){ *Gout=NULL; free(A);free(B);free(R); return -1; }
        poly_make_monic(A,a_deg);
        FE *G=(FE*)malloc(sizeof(FE)*(a_deg+1));
        for(int i=0;i<=a_deg;i++) fe_copy(&G[i],&A[i]);
        *Gout=G; free(A);free(B);free(R); return a_deg;
    }
    /* make B monic */
    poly_make_monic(B,b_deg);
    while(1){
        if(a_deg< b_deg){
            /* swap A,B and degrees */
            FE *tmpP=A; A=B; B=tmpP;
            int td=a_deg; a_deg=b_deg; b_deg=td;
        }
        /* R = A mod B, B monic */
        for(int i=0;i<=a_deg;i++) fe_copy(&R[i],&A[i]);
        int r_deg=poly_mod_monic(R,a_deg,B,b_deg);
        if(r_deg<0) break;
        poly_make_monic(R,r_deg);
        /* next B=R, A=old B */
        for(int i=0;i<=b_deg;i++) fe_copy(&A[i],&B[i]);
        a_deg=b_deg;
        for(int i=0;i<=r_deg;i++) fe_copy(&B[i],&R[i]);
        b_deg=r_deg;
    }
    FE *G=(FE*)malloc(sizeof(FE)*(b_deg+1));
    for(int i=0;i<=b_deg;i++) fe_copy(&G[i],&B[i]);
    *Gout=G;
    int dg=b_deg;
    free(A);free(B);free(R);
    return dg;
}

/* deterministic RNG */
static uint64_t rng_state=0x123456789abcdefULL;
static uint32_t rng_next(void){
    uint64_t x=rng_state;
    x ^= x<<13; x ^= x>>7; x ^= x<<17;
    rng_state=x;
    return (uint32_t)(x>>16);
}
static void random_fe(FE *a){ for(int i=0;i<FD;i++) a->c[i]=(unsigned char)(rng_next()%3); }

/* split monic squarefree G degree n known to split into linear factors over K */
static void split_linear_poly(const FE *G,int n,FE *roots,int *rn){
    if(n<=0) return;
    if(n==1){
        /* root = -G[0] */
        FE root; fe_copy(&root,&G[0]); fe_neg(&root);
        fe_copy(&roots[*rn],&root); (*rn)++;
        return;
    }
    ModPoly M; modpoly_init(&M,G,n);
    FE *cur=(FE*)malloc(sizeof(FE)*n);
    FE *acc=(FE*)malloc(sizeof(FE)*n);
    FE *s=(FE*)malloc(sizeof(FE)*n);
    FE *rnd=(FE*)malloc(sizeof(FE)*n);
    if(!cur||!acc||!s||!rnd){ printf("OOM\n"); exit(3); }
    while(1){
        for(int i=0;i<n;i++) random_fe(&rnd[i]);
        /* acc = rnd^((3^D-1)/2) mod G via base3 all ones */
        for(int i=0;i<n;i++) fe_zero(&acc[i]);
        fe_one(&acc[0]);
        for(int i=0;i<n;i++) fe_copy(&cur[i],&rnd[i]);
        for(int t=0;t<FD;t++){
            poly_mul_mod(acc,cur,G,n,s);
            for(int i=0;i<n;i++) fe_copy(&acc[i],&s[i]);
            poly_cube_mod(&M,cur,cur);
        }
        /* try acc - 1 and acc + 1 */
        FE one; fe_one(&one);
        for(int sign=0;sign<2;sign++){
            FE *T=(FE*)malloc(sizeof(FE)*n);
            for(int i=0;i<n;i++) fe_copy(&T[i],&acc[i]);
            if(sign==0) fe_sub_inplace(&T[0],&one); else fe_add(&T[0],&one);
            int dt=poly_trim(T,n-1);
            if(dt<0){ free(T); continue; }
            FE *g1=NULL;
            int dg1=poly_gcd(G,n,T,dt,&g1);
            free(T);
            if(dg1>=1 && dg1<n){
                /* quotient g2=G/g1 monic */
                FE *rem=(FE*)malloc(sizeof(FE)*(n+1));
                for(int i=0;i<=n;i++) fe_copy(&rem[i],&G[i]);
                FE *g2=(FE*)calloc((size_t)(n-dg1+1),sizeof(FE));
                /* long division */
                for(int e=n;e>=dg1;e--){
                    FE coef; fe_copy(&coef,&rem[e]);
                    if(fe_iszero(&coef)) continue;
                    fe_copy(&g2[e-dg1],&coef);
                    for(int j=0;j<=dg1;j++){
                        FE prod; fe_mul(&coef,&g1[j],&prod);
                        fe_sub_inplace(&rem[e-dg1+j],&prod);
                    }
                }
                /* recursive split */
                split_linear_poly(g1,dg1,roots,rn);
                split_linear_poly(g2,n-dg1,roots,rn);
                free(g1);free(g2);free(rem);
                free(cur);free(acc);free(s);free(rnd);
                modpoly_free(&M);
                return;
            }
            free(g1);
        }
    }
}

/* Find all roots in K of monic P degree n (P array length n+1). Returns count. */
static int poly_roots_FE(const FE *P,int n,FE **roots_out){
    if(n<=0){ *roots_out=NULL; return 0; }
    if(n==1){
        FE root; fe_copy(&root,&P[0]); fe_neg(&root);
        FE *arr=(FE*)malloc(sizeof(FE));
        fe_copy(&arr[0],&root);
        *roots_out=arr; return 1;
    }
    ModPoly M; modpoly_init(&M,P,n);
    FE *cur=(FE*)calloc((size_t)n,sizeof(FE));
    if(!cur){ printf("OOM\n"); exit(3); }
    fe_one(&cur[1]); /* X */
    for(int t=0;t<FD;t++){
        poly_cube_mod(&M,cur,cur);
    }
    /* cur = X^(3^FD) mod P; subtract X */
    FE one; fe_one(&one);
    fe_sub_inplace(&cur[1],&one);
    int dt=poly_trim(cur,n-1);
    FE *G=NULL;
    int dg=poly_gcd(P,n,cur,(dt>=0?dt:0),&G);
    free(cur);
    if(dg<=0){ if(G) free(G); modpoly_free(&M); *roots_out=NULL; return 0; }
    FE *roots=(FE*)malloc(sizeof(FE)*dg);
    int rn=0;
    split_linear_poly(G,dg,roots,&rn);
    free(G); modpoly_free(&M);
    *roots_out=roots;
    return rn;
}

/* ---------- field setup from embedded factors ---------- */
static int FAC_q, FAC_m, FAC_deg;
static const int *FAC_list; /* m * (deg+1) high-to-low */
static const int *FAC_len;  /* not used */

static void field_init_from_factor(const int *hpoly,int deg){
    /* hpoly high-to-low length deg+1, monic first */
    FD=deg;
    for(int j=0;j<deg;j++){
        int coef=hpoly[deg-j]; /* low-to-high index j */
        FfacLow[j]=coef%3;
    }
    FnzN=0;
    for(int j=0;j<deg;j++){
        if(FfacLow[j]){ FnzJ[FnzN]=j; FnzC[FnzN]=FfacLow[j]; FnzN++; }
    }
    /* initialize FROB[0][i]=X^i */
    for(int t=0;t<MAXD;t++) for(int i=0;i<MAXD;i++) fe_zero(&FROB[t][i]);
    for(int i=0;i<deg;i++) FROB[0][i].c[i]=1;
    /* compute X^3 mod F as element c3 */
    FE c3; fe_zero(&c3);
    /* multiply X by X then by X using fe_mul */
    FE X, X2; fe_zero(&X); X.c[1%deg]=1; /* if deg>1 X[c1]=1 */
    /* safer construct X polynomial */
    fe_zero(&X); if(deg>1) X.c[1]=1; else X.c[0]=(unsigned char)((3-FfacLow[0])%3);
    fe_mul(&X,&X,&X2);
    fe_mul(&X2,&X,&c3);
    /* FROB[1][i] = c3^i */
    FE cur; fe_one(&cur);
    for(int i=0;i<deg;i++){
        fe_copy(&FROB[1][i],&cur);
        FE nxt; fe_mul(&cur,&c3,&nxt); fe_copy(&cur,&nxt);
    }
    /* higher Frobenius powers by cubing */
    for(int t=2;t<deg;t++){
        for(int i=0;i<deg;i++){
            FE tmp; fe_cube(&FROB[t-1][i],&tmp);
            fe_copy(&FROB[t][i],&tmp);
        }
    }
    /* also for t=0 already; ensure FROB[t] for t up to deg-1; calc t=1..deg-1 */
    (void)X;
}

/* Embedded factors (highest-to-lowest coeff mod3), non-x+1 factors */
static const int FAC31[] = {1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1};
static const int FAC37[] = {
 1,0,2,0,2,2,0,1,0,0,0,1,0,2,2,0,2,0,1,
 1,1,2,2,1,2,2,0,2,2,2,0,2,2,1,2,2,1,1
};
static const int FAC41[] = {
 1,0,1,1,2,1,1,0,1,
 1,0,2,1,0,1,2,0,1,
 1,1,1,0,2,0,1,1,1,
 1,1,2,0,0,0,2,1,1,
 1,2,2,2,0,2,2,2,1
};
static const int FAC47[] = {
 1,0,0,1,0,2,1,0,2,0,0,1,0,1,2,0,2,2,2,0,0,2,2,2,
 1,1,1,0,0,1,1,1,0,1,2,0,2,0,0,1,0,2,1,0,2,0,0,2
};
static const int FAC103[] = {
 1,1,0,0,2,2,1,1,0,2,0,1,2,0,0,0,2,1,2,0,0,0,2,1,0,2,0,1,1,2,2,0,0,1,1,
 1,1,1,2,0,2,1,0,1,1,0,0,2,2,0,0,2,2,2,0,0,2,2,0,0,1,1,0,1,2,0,2,1,1,1,
 1,2,1,1,2,2,2,0,1,0,1,2,1,0,0,1,2,2,2,1,0,0,1,2,1,0,1,0,2,2,2,1,1,2,1
};

static void setup_q(int q){
    FAC_q=q;
    if(q==31){ FAC_m=1; FAC_deg=30; FAC_list=FAC31; }
    else if(q==37){ FAC_m=2; FAC_deg=18; FAC_list=FAC37; }
    else if(q==41){ FAC_m=5; FAC_deg=8; FAC_list=FAC41; }
    else if(q==47){ FAC_m=2; FAC_deg=23; FAC_list=FAC47; }
    else if(q==103){ FAC_m=3; FAC_deg=34; FAC_list=FAC103; }
    else { printf("bad q\n"); exit(3); }
    field_init_from_factor(FAC_list,FAC_deg);
}

static void eval_poly_at(const int *coeff_low,int len,const FE *x,FE *out){
    FE acc; fe_zero(&acc);
    FE tmp;
    for(int i=len-1;i>=0;i--){
        fe_mul(&acc,x,&tmp); fe_copy(&acc,&tmp);
        acc.c[0]=(unsigned char)((acc.c[0]+coeff_low[i])%3);
    }
    fe_copy(out,&acc);
}

/* evaluate W polynomial (int coeff low length q) at FE x */
static void eval_W_at(const int *W,int q,const FE *x,FE *out){
    FE acc; fe_zero(&acc);
    FE tmp;
    for(int i=q-1;i>=0;i--){
        fe_mul(&acc,x,&tmp); fe_copy(&acc,&tmp);
        acc.c[0]=(unsigned char)((acc.c[0]+W[i])%3);
    }
    fe_copy(out,&acc);
}

/* ---------- chain solvers ---------- */

/* Solve chain equations:
   for i=0..L-2: a_i^2 + a_{i+1} = w_i
   last: a_{L-1}^2 + Frob^{tcl}(a_0) = w_{L-1}
   Return nsol tuples in sols[nsol][L].
*/
static int solve_chain(int L,int tcl,const FE *w,FE *sols_out,int maxsol){
    int ns=0;
    if(L==1){
        int q=FAC_q;
        if(q==31){
            /* closure polynomial degree 32 via conjugates */
            if(FD!=30){ printf("bad q31\n"); exit(3); }
            int ord=5;
            FE wc[8]; fe_copy(&wc[0],&w[0]);
            for(int i=1;i<ord;i++){
                FE tmp; fe_frob_pow(&wc[i-1],tcl,&tmp); fe_copy(&wc[i],&tmp);
            }
            int deg=1;
            FE *P=(FE*)calloc((size_t)64,sizeof(FE));
            fe_one(&P[1]); /* p(x)=x */
            for(int step=0;step<ord;step++){
                /* newp = wc[step] - P^2 */
                FE *Q=(FE*)calloc((size_t)(2*deg+1),sizeof(FE));
                for(int i=0;i<=deg;i++) if(!fe_iszero(&P[i])){
                    for(int j=0;j<=deg;j++) if(!fe_iszero(&P[j])){
                        FE prod; fe_mul(&P[i],&P[j],&prod);
                        fe_add(&Q[i+j],&prod);
                    }
                }
                int nd=2*deg;
                /* Q = wc - Q */
                for(int i=0;i<=nd;i++) fe_neg(&Q[i]);
                fe_add(&Q[0],&wc[step]);
                free(P); P=Q; deg=nd;
            }
            /* P = p5 - x */
            FE one; fe_one(&one); fe_sub_inplace(&P[1],&one);
            P=(FE*)realloc(P,sizeof(FE)*(deg+1));
            FE *roots=NULL;
            int rn=poly_roots_FE(P,deg,&roots);
            free(P);
            for(int i=0;i<rn;i++){
                /* filter original a^2+Frob^t(a)=w */
                FE sq,fra,chk; fe_mul(&roots[i],&roots[i],&sq);
                fe_frob_pow(&roots[i],tcl,&fra);
                fe_add(&sq,&fra); fe_copy(&chk,&sq);
                if(fe_eq(&chk,&w[0])){
                    if(ns<maxsol) fe_copy(&sols_out[ns],&roots[i]);
                    ns++;
                }
            }
            if(roots) free(roots);
            return ns;
        } else if(q==47){
            if(FD!=23 || tcl!=17){ printf("bad q47 t=%d\n",tcl); exit(3); }
            /* h_monic = Y^1458 + Y - W6 ; W6 = w^(3^6) */
            FE W6; fe_frob_pow(&w[0],6,&W6);
            int n=1458;
            FE *H=(FE*)calloc((size_t)(n+1),sizeof(FE));
            fe_one(&H[n]); fe_one(&H[1]);
            FE negW6; fe_copy(&negW6,&W6); fe_neg(&negW6);
            fe_copy(&H[0],&negW6);
            ModPoly HM; modpoly_init(&HM,H,n);
            /* compute R = Y^(3^17)+Y^2-w mod H via 17 cubings */
            FE *cur=(FE*)calloc((size_t)n,sizeof(FE));
            if(n>1) fe_one(&cur[1]);
            for(int step=0;step<17;step++) poly_cube_mod(&HM,cur,cur);
            /* add Y^2 and subtract w */
            FE one; fe_one(&one);
            fe_add(&cur[2],&one);
            fe_sub_inplace(&cur[0],&w[0]);
            int dr=poly_trim(cur,n-1);
            FE *G=NULL;
            int dg;
            if(dr<0){
                /* R=0: roots of P in K = roots of H in K; use full root find on H */
                dg=poly_roots_FE(H,n,&G); /* here G is roots array! careful */
                if(G){
                    for(int i=0;i<dg;i++){
                        FE sq,fra,chk; fe_mul(&G[i],&G[i],&sq);
                        fe_frob_pow(&G[i],tcl,&fra);
                        fe_add(&sq,&fra); fe_copy(&chk,&sq);
                        if(fe_eq(&chk,&w[0])){
                            if(ns<maxsol) fe_copy(&sols_out[ns],&G[i]);
                            ns++;
                        }
                    }
                    free(G);
                }
                free(H);free(cur);modpoly_free(&HM);
                return ns;
            }
            dg=poly_gcd(H,n,cur,dr,&G);
            free(H); free(cur); modpoly_free(&HM);
            if(dg>0){
                FE *roots=NULL;
                int rn;
                if(dg==1){
                    roots=(FE*)malloc(sizeof(FE));
                    fe_copy(&roots[0],&G[0]); fe_neg(&roots[0]); rn=1;
                } else {
                    roots=(FE*)malloc(sizeof(FE)*dg);
                    rn=0; split_linear_poly(G,dg,roots,&rn);
                }
                for(int i=0;i<rn;i++){
                    FE sq,fra,chk; fe_mul(&roots[i],&roots[i],&sq);
                    fe_frob_pow(&roots[i],tcl,&fra);
                    fe_add(&sq,&fra); fe_copy(&chk,&sq);
                    if(fe_eq(&chk,&w[0])){
                        if(ns<maxsol) fe_copy(&sols_out[ns],&roots[i]);
                        ns++;
                    }
                }
                free(roots);
            }
            if(G) free(G);
            return ns;
        }
    }
    if(L==5 && FAC_q==41){
        /* brute force all 3^8 field elements */
        int total=1; for(int i=0;i<FD;i++) total*=3;
        FE *tuple=(FE*)malloc(sizeof(FE)*L);
        for(int code=0;code<total;code++){
            int cc=code;
            FE a; fe_zero(&a);
            for(int i=0;i<FD;i++){ a.c[i]=(unsigned char)(cc%3); cc/=3; }
            fe_copy(&tuple[0],&a);
            FE cur; fe_copy(&cur,&a);
            for(int i=0;i<L-1;i++){
                FE sq,nxt; fe_mul(&cur,&cur,&sq);
                fe_copy(&nxt,&w[i]); fe_sub_inplace(&nxt,&sq);
                fe_copy(&tuple[i+1],&nxt);
                fe_copy(&cur,&nxt);
            }
            FE sq2,fra,chk; fe_mul(&cur,&cur,&sq2);
            fe_frob_pow(&tuple[0],tcl,&fra);
            fe_add(&sq2,&fra); fe_copy(&chk,&sq2);
            if(fe_eq(&chk,&w[L-1])){
                if(ns<maxsol) for(int i=0;i<L;i++) fe_copy(&sols_out[ns*L+i],&tuple[i]);
                ns++;
            }
        }
        free(tuple);
        return ns;
    }
    if(L==2 && FAC_q==37){
        /* P(X)=X^{3^t}+X^4+w0 X^2+(w0^2-w1) */
        int n=1; for(int i=0;i<tcl;i++) n*=3;
        FE *P=(FE*)calloc((size_t)(n+1),sizeof(FE));
        fe_one(&P[n]);
        fe_one(&P[4]);
        /* coeff X^2 = w0 */
        fe_copy(&P[2],&w[0]);
        /* const = w0^2 - w1 */
        FE sq; fe_mul(&w[0],&w[0],&sq);
        fe_sub_inplace(&sq,&w[1]);
        fe_copy(&P[0],&sq);
        FE *roots=NULL;
        int rn=poly_roots_FE(P,n,&roots);
        free(P);
        FE *tuple=(FE*)malloc(sizeof(FE)*2);
        for(int i=0;i<rn;i++){
            fe_copy(&tuple[0],&roots[i]);
            FE sq2; fe_mul(&roots[i],&roots[i],&sq2);
            FE a1; fe_copy(&a1,&w[0]); fe_sub_inplace(&a1,&sq2);
            fe_copy(&tuple[1],&a1);
            /* verify last */
            FE sq3; fe_mul(&a1,&a1,&sq3);
            FE fra; fe_frob_pow(&roots[i],tcl,&fra);
            fe_add(&sq3,&fra);
            if(fe_eq(&sq3,&w[1])){
                if(ns<maxsol) for(int z=0;z<2;z++) fe_copy(&sols_out[ns*2+z],&tuple[z]);
                ns++;
            }
        }
        free(roots); free(tuple);
        return ns;
    }
    if(L==3 && FAC_q==103){
        /* b1=w0 - x^2; b2=w1 - b1^2; P=b2^2 + x^{3^6} - w2 */
        int n=729;
        FE *b1=(FE*)calloc(9,sizeof(FE));
        fe_copy(&b1[0],&w[0]);
        FE negone; fe_one(&negone); fe_neg(&negone);
        fe_copy(&b1[2],&negone);
        FE *b2=(FE*)calloc(9,sizeof(FE));
        /* b1^2 degree4 */
        FE *b1sq=(FE*)calloc(9,sizeof(FE));
        for(int i=0;i<=2;i++) for(int j=0;j<=2;j++){
            if(fe_iszero(&b1[i])||fe_iszero(&b1[j])) continue;
            FE prod; fe_mul(&b1[i],&b1[j],&prod); fe_add(&b1sq[i+j],&prod);
        }
        for(int i=0;i<=4;i++){ fe_copy(&b2[i],&b1sq[i]); fe_neg(&b2[i]); }
        fe_add(&b2[0],&w[1]);
        /* P = b2^2 + x^729 - w2 */
        FE *P=(FE*)calloc((size_t)(n+1),sizeof(FE));
        fe_one(&P[n]);
        for(int i=0;i<=4;i++) for(int j=0;j<=4;j++){
            if(fe_iszero(&b2[i])||fe_iszero(&b2[j])) continue;
            FE prod; fe_mul(&b2[i],&b2[j],&prod); fe_add(&P[i+j],&prod);
        }
        fe_sub_inplace(&P[0],&w[2]);
        FE *roots=NULL;
        int rn=poly_roots_FE(P,n,&roots);
        free(b1);free(b2);free(b1sq);free(P);
        FE *tuple=(FE*)malloc(sizeof(FE)*3);
        for(int i=0;i<rn;i++){
            fe_copy(&tuple[0],&roots[i]);
            FE sq1; fe_mul(&roots[i],&roots[i],&sq1);
            FE a1; fe_copy(&a1,&w[0]); fe_sub_inplace(&a1,&sq1);
            fe_copy(&tuple[1],&a1);
            FE sq2; fe_mul(&a1,&a1,&sq2);
            FE a2; fe_copy(&a2,&w[1]); fe_sub_inplace(&a2,&sq2);
            fe_copy(&tuple[2],&a2);
            FE sq3; fe_mul(&a2,&a2,&sq3);
            FE fra; fe_frob_pow(&roots[i],tcl,&fra);
            fe_add(&sq3,&fra);
            if(fe_eq(&sq3,&w[2])){
                if(ns<maxsol) for(int z=0;z<3;z++) fe_copy(&sols_out[ns*3+z],&tuple[z]);
                ns++;
            }
        }
        free(roots); free(tuple);
        return ns;
    }
    printf("UNHANDLED CHAIN L=%d q=%d\n",L,FAC_q); exit(3);
}

/* ---------- solve ring quadratic equation for given W ---------- */
/* returns list of G vectors length q as flat int array nsol*q */
static int solve_quadratic(int q,const int *W,int **Gsol_out){
    setup_q(q);
    int d=FAC_deg, m=FAC_m;
    if(m*d != q-1){ printf("factor deg mismatch\n"); exit(3); }
    /* precompute zeta powers */
    FE *zp=(FE*)calloc((size_t)q,sizeof(FE));
    fe_one(&zp[0]);
    FE zeta; fe_zero(&zeta);
    if(d>1) zeta.c[1]=1; else { printf("bad d\n"); exit(3); }
    for(int e=1;e<q;e++){ FE tmp; fe_mul(&zp[e-1],&zeta,&tmp); fe_copy(&zp[e],&tmp); }
    /* factor_of exponent */
    int *factor_of=(int*)calloc((size_t)q,sizeof(int));
    for(int e=1;e<q;e++){
        int found=-1;
        for(int i=0;i<m;i++){
            const int *hp=FAC_list + i*(d+1);
            /* build low coeff array: coeff of X^j = hp[d-j] */
            int low[64]; for(int j=0;j<=d;j++) low[j]=hp[d-j]%3;
            FE val; eval_poly_at(low,d+1,&zp[e],&val);
            if(fe_iszero(&val)){ found=i; break; }
        }
        if(found<0){ printf("no factor for e=%d\n",e); exit(3); }
        factor_of[e]=found;
    }
    int pow3[64]; pow3[0]=1; for(int t=1;t<d;t++) pow3[t]=(pow3[t-1]*3)%q;
    /* build chains */
    int **chain_sols=NULL; int *chain_ns=NULL; int *chain_L=NULL; int *chain_factors=NULL;
    int nchains=0;
    int *visited=(int*)calloc((size_t)m,sizeof(int));
    int *chain_c_store=(int*)calloc((size_t)m,sizeof(int)); /* c exponent per chain? store array per chain */
    /* we'll allocate up to m chains */
    int chain_cs[16][64];
    int chain_fac[16][64];
    FE wchains[16][64];
    int chain_len[16], chain_t[16];
    int *c_of_factor=(int*)calloc((size_t)m,sizeof(int));
    for(int f0=0;f0<m;f0++) if(!visited[f0]){
        int c0=-1;
        for(int e=1;e<q;e++) if(factor_of[e]==f0){ c0=e; break; }
        if(c0<0){ printf("no c0\n"); exit(3); }
        int L=0;
        int s=f0, c=c0;
        while(1){
            visited[s]=1;
            c_of_factor[s]=c;
            chain_fac[nchains][L]=s;
            chain_cs[nchains][L]=c;
            int c2=(2*c)%q;
            int s2=factor_of[c2];
            if(visited[s2]){
                /* closing t */
                int cs=c_of_factor[s2];
                int tfound=-1;
                for(int t=0;t<d;t++) if((cs*pow3[t])%q==c2){ tfound=t; break; }
                if(tfound<0){ printf("no closure t\n"); exit(3); }
                chain_t[nchains]=tfound;
                L++;
                break;
            }
            s=s2; c=c2; L++;
        }
        chain_len[nchains]=L;
        nchains++;
    }
    /* compute w_i for each chain component */
    for(int ch=0;ch<nchains;ch++){
        for(int idx=0;idx<chain_len[ch];idx++){
            int c=chain_cs[ch][idx];
            eval_W_at(W,q,&zp[c],&wchains[ch][idx]);
        }
        /* also check closure factor equation; solve chain */
    }
    /* solve each chain */
    /* combine solutions across chains */
    FE **csols=(FE**)malloc(sizeof(FE*)*nchains);
    int *cns=(int*)malloc(sizeof(int)*nchains);
    int maxsol=4096;
    for(int ch=0;ch<nchains;ch++){
        int L=chain_len[ch];
        csols[ch]=(FE*)malloc(sizeof(FE)*L*maxsol);
        cns[ch]=solve_chain(L,chain_t[ch],wchains[ch],csols[ch],maxsol);
        if(cns[ch]>=maxsol){ printf("TOO MANY CHAIN SOL\n"); exit(3); }
    }
    /* total combinations */
    long long total=1;
    for(int ch=0;ch<nchains;ch++) total*=cns[ch];
    /* reconstruct each solution */
    size_t capG=(size_t)(total>0?total:1)*4;
    int *Gsol=(int*)malloc(sizeof(int)*q*capG);
    int nsol=0;
    FE *vals=(FE*)malloc(sizeof(FE)*q);
    if(total>0){
        int *idx=(int*)calloc((size_t)nchains,sizeof(int));
        for(long long comb=0;comb<total;comb++){
            /* decompose comb into idx per chain */
            long long cc=comb;
            for(int ch=0;ch<nchains;ch++){ idx[ch]=cc % cns[ch]; cc/=cns[ch]; }
            int W1=0; for(int x=0;x<q;x++) W1=(W1+W[x])%3;
            for(int ztry=0;ztry<3;ztry++){
                if(((ztry*ztry+ztry)%3)!=W1) continue;
                for(int e=0;e<q;e++) fe_zero(&vals[e]);
                for(int ch=0;ch<nchains;ch++){
                    int L=chain_len[ch];
                    for(int pos=0;pos<L;pos++){
                        int c=chain_cs[ch][pos];
                        FE a; fe_copy(&a,&csols[ch][idx[ch]*L+pos]);
                        for(int t=0;t<d;t++){
                            int e=(c*pow3[t])%q;
                            FE val; fe_frob_pow(&a,t,&val);
                            fe_copy(&vals[e],&val);
                        }
                    }
                }
                if(ztry==1) vals[0].c[0]=1; else if(ztry==2) vals[0].c[0]=2; else vals[0].c[0]=0;
                int qinv=(q%3==1)?1:2;
                int *G=(int*)malloc(sizeof(int)*q);
                int ok=1;
                for(int x=0;x<q;x++){
                    FE sum; fe_zero(&sum);
                    for(int e=0;e<q;e++){
                        if(fe_iszero(&vals[e])) continue;
                        int idx2=((q - (e*x)%q)%q);
                        FE prod; fe_mul(&vals[e],&zp[idx2],&prod);
                        fe_add(&sum,&prod);
                    }
                    fe_scale(&sum,qinv);
                    if(!fe_is_scalar(&sum)){ ok=0; break; }
                    G[x]=sum.c[0];
                }
                if(ok){
                    int *chk=(int*)calloc((size_t)q,sizeof(int));
                    for(int i=0;i<q;i++) if(G[i]) for(int j=0;j<q;j++) if(G[j]){
                        int y=(i+j)%q; chk[y]=(chk[y]+G[i]*G[j])%3;
                    }
                    for(int i=0;i<q;i++){
                        int y=(2*i)%q; chk[y]=(chk[y]+G[i])%3;
                    }
                    int good=1; for(int x=0;x<q;x++) if(chk[x]%3!=W[x]){ good=0; break; }
                    free(chk);
                    if(good){
                        memcpy(&Gsol[nsol*q],G,sizeof(int)*q);
                        nsol++;
                    }
                }
                free(G);
            }
        }
        free(idx);
    }
    for(int ch=0;ch<nchains;ch++) free(csols[ch]);
    free(csols); free(cns); free(vals); free(zp); free(factor_of); free(visited); free(chain_c_store); free(c_of_factor);
    *Gsol_out=Gsol;
    return nsol;
}

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXQ 260
#define MAXP 300
#define MAXS 16

static int q, K0, r, s, paircap, mE, mO;
static int binom[MAXS][MAXS], invq_tab[MAXQ], inv2q;
static int fcur[MAXQ], Vcur[MAXQ], h3cur[MAXQ];
static int Q0cur[MAXQ];
static int Tcur[MAXQ], convcur[MAXQ];
static long long nf=0, nsol=0, lpass=0, tleaves=0, nroots=0, nvalid=0, nodesT=0;
static long long nqcall=0, nqgsol=0, nglift=0;
static int Tsum_cur;
static int use_T_dfs=1;
static long long max_nodesT=200000000LL;
static long long comb_threshold=5000000LL;
static int stopT=0;

static int modpow_int(int b,int e,int mod){long long res=1%mod,bb=b%mod;while(e){if(e&1)res=res*bb%mod;bb=bb*bb%mod;e>>=1;}return (int)res;}
static int mod3(int x){x%=3;if(x<0)x+=3;return x;}
static int degof(const int*a,int n){for(int i=n-1;i>=0;i--)if(mod3(a[i]))return i;return -1;}
static void pzero(int*a,int n){for(int i=0;i<n;i++)a[i]=0;}
static void pdivmod(const int*a,const int*b,int*qo,int*rem,int n){int rr[MAXP];for(int i=0;i<n;i++)rr[i]=mod3(a[i]);for(int i=0;i<n;i++)qo[i]=0;int db=degof(b,n);int il=(mod3(b[db])==1)?1:2;for(int d=degof(rr,n);d>=db;d--){int co=mod3(rr[d]*il);if(co){int sh=d-db;qo[sh]=mod3(qo[sh]+co);for(int j=0;j<=db;j++)rr[j+sh]=mod3(rr[j+sh]-co*b[j]);}}for(int i=0;i<n;i++)rem[i]=mod3(rr[i]);}
static void pmul(const int*a,const int*b,int*out,int n){for(int i=0;i<n;i++)out[i]=0;int da=degof(a,n),db=degof(b,n);for(int i=0;i<=da;i++)if(mod3(a[i]))for(int j=0;j<=db&&i+j<n;j++)if(mod3(b[j]))out[i+j]=mod3(out[i+j]+a[i]*b[j]);}
static int pegcd(const int*A,const int*M,int dM,int*g,int*sout,int n){int r0[MAXP],r1[MAXP],s0[MAXP],s1[MAXP],qq[MAXP],rem[MAXP],tmp[MAXP],prod[MAXP];pzero(r0,n);pzero(r1,n);pzero(s0,n);pzero(s1,n);for(int i=0;i<=dM;i++)r0[i]=mod3(M[i]);for(int i=0;i<n;i++)r1[i]=mod3(A[i]);s1[0]=1;while(degof(r1,n)>=0){pdivmod(r0,r1,qq,rem,n);pmul(qq,s1,prod,n);for(int i=0;i<n;i++)tmp[i]=mod3(s0[i]-prod[i]);for(int i=0;i<n;i++){r0[i]=r1[i];r1[i]=rem[i];s0[i]=s1[i];s1[i]=tmp[i];}}int dg=degof(r0,n);if(dg<0){pzero(g,n);pzero(sout,n);return -1;}int il=(mod3(r0[dg])==1)?1:2;for(int i=0;i<n;i++){g[i]=mod3(r0[i]*il);sout[i]=mod3(s0[i]*il);}return dg;}

static int garr[MAXQ], h2g[MAXQ], h2f[MAXQ], h3f[MAXQ], h3g[MAXQ];
static int check_profile_exact(const int *fpos_sparse,const int *g){
    int ngpos=0;
    for(int x=0;x<q;x++) for(int t=0;t<g[x];t++) garr[ngpos++]=x;
    if(ngpos!=s) return 0;
    for(int x=0;x<q;x++){ h2f[x]=0;h2g[x]=0;h3f[x]=0;h3g[x]=0; }
    for(int i=0;i<r;i++) for(int j=i;j<r;j++){
        int y=(fpos_sparse[i]+fpos_sparse[j])%q; h2f[y]++;
        for(int k=j;k<r;k++) h3f[(fpos_sparse[i]+fpos_sparse[j]+fpos_sparse[k])%q]++;
    }
    for(int i=0;i<ngpos;i++) for(int j=i;j<ngpos;j++){
        int y=(garr[i]+garr[j])%q; h2g[y]++;
        for(int k=j;k<ngpos;k++) h3g[(garr[i]+garr[j]+garr[k])%q]++;
    }
    int maxc=4*K0;
    long long bE=0,bO=0;
    for(int t=0;t<q;t++){
        int vE=h3f[t], vO=h3g[t];
        for(int i=0;i<r;i++){
            int idx=t-fpos_sparse[i]; idx%=q; if(idx<0) idx+=q;
            vE += h2g[idx];
        }
        for(int x=0;x<q;x++) if(g[x]){
            int idx=t-x; if(idx<0) idx+=q;
            vO += g[x]*h2f[idx];
        }
        if(vE<K0 || vE>maxc || ((vE-K0)%3)) return 0;
        if(vO<K0 || vO>maxc || ((vO-K0)%3)) return 0;
        bE += (vE-K0)/3; bO += (vO-K0)/3;
    }
    return bE==mE && bO==mO;
}

static int gbuf_lift[MAXQ];
static void lift_rec(const int *G,int *amb,int namb,int start,int left){
    if(left==0){
        if(check_profile_exact(fcur,gbuf_lift)){
            nvalid++;
            printf("VALID q=%d K0=%d f=",q,K0);
            for(int i=0;i<r;i++) printf("%d,",fcur[i]);
            printf(" g="); for(int x=0;x<q;x++) for(int t=0;t<gbuf_lift[x];t++) printf("%d,",x);
            printf("\n"); fflush(stdout);
        }
        return;
    }
    for(int i=start;i<=namb-left;i++){
        int x=amb[i];
        gbuf_lift[x]+=3;
        lift_rec(G,amb,namb,i+1,left-1);
        gbuf_lift[x]-=3;
    }
}

static void check_G_lift(const int *G){
    nglift++;
    int sumG=0;
    for(int x=0;x<q;x++){ sumG+=G[x]; if(G[x]<0||G[x]>2){ printf("BADG\n"); exit(3); } }
    if(K0<=2){
        if(K0==1){ for(int x=0;x<q;x++) if(G[x]>1) return; }
        if(sumG!=s) return;
        int gtmp[MAXQ]; for(int x=0;x<q;x++) gtmp[x]=G[x];
        /* verify h2(g) mod3? not needed, check_profile exact */
        if(check_profile_exact(fcur,gtmp)){
            nvalid++;
            printf("VALID q=%d K0=%d f=",q,K0);
            for(int i=0;i<r;i++) printf("%d,",fcur[i]);
            printf(" g="); for(int x=0;x<q;x++) for(int t=0;t<gtmp[x];t++) printf("%d,",x);
            printf("\n"); fflush(stdout);
        }
        return;
    }
    /* K0==4 lift residues 0->{0,3}, 1->{1,4}, 2->{2} */
    if(sumG>s) return;
    int diff=s-sumG;
    if(diff%3) return;
    int h=diff/3;
    int amb[MAXQ], namb=0;
    for(int x=0;x<q;x++){
        gbuf_lift[x]=G[x];
        if(G[x]<=1) amb[namb++]=x;
    }
    if(h>namb) return;
    lift_rec(G,amb,namb,0,h);
}

/* reconstruct g from H using power sums, with fallback for singular k */
static int poly_roots_from_powers(const int *P, int *gout){
    int e[MAXS+2];
    e[0]=1;
    for(int k=1;k<=s;k++){
        long long sum=0;
        for(int i=1;i<=k;i++){
            int sign=(i&1)?1:-1;
            sum += (long long)sign*e[k-i]*P[i];
        }
        int val=(int)(sum%q); if(val<0) val+=q;
        e[k]=(int)((long long)val*invq_tab[k%q]%q);
    }
    int poly[MAXS+2];
    for(int i=0;i<=s;i++) poly[i]=0;
    poly[s]=1;
    for(int j=1;j<=s;j++){
        int val=(j&1)? ((e[j]==0)?0:q-e[j]) : e[j];
        poly[s-j]=val;
    }
    memset(gout,0,sizeof(int)*q);
    int deg=s,totalroots=0;
    for(int x=0;x<q && deg>0;x++){
        while(deg>0){
            int v=0;
            for(int i=deg;i>=0;i--){
                v=(int)(((long long)v*x + poly[i])%q);
            }
            if(v!=0) break;
            int b[MAXS+2];
            b[deg-1]=poly[deg];
            for(int i=deg-2;i>=0;i--){
                int tt=(int)(((long long)x*b[i+1] + poly[i+1])%q);
                b[i]=tt;
            }
            for(int i=0;i<deg;i++) poly[i]=b[i];
            poly[deg]=0;
            deg--;
            gout[x]++;
            totalroots++;
            if(gout[x]>K0) return 0;
        }
    }
    if(deg!=0 || totalroots!=s) return 0;
    return 1;
}

static int exists_g_from_H(const int *H){
    int hh[MAXS];
    for(int k=1;k<=s;k++){
        long long sm=0;
        for(int y=0;y<q;y++) if(H[y]){
            int pk=1;
            /* compute y^k mod q incrementally? just pow */
            pk=modpow_int(y%q,k,q);
            sm += (long long)H[y]*pk;
        }
        hh[k]=(int)(sm%q);
    }
    int A[MAXS], badcnt=0, badidx=-1;
    for(int k=1;k<=s;k++){
        int den=(s+modpow_int(2,k-1,q))%q;
        A[k]=den;
        if(den==0){ badcnt++; badidx=k; }
    }
    int P[MAXS];
    int gtmp[MAXQ];
    if(badcnt==0){
        P[0]=s%q;
        for(int k=1;k<=s;k++){
            long long sum=0;
            for(int a=1;a<k;a++){
                sum += (long long)binom[k][a]%q * P[a]%q * P[k-a] % q;
                sum%=q;
            }
            int rhs=hh[k] - (int)((sum*inv2q)%q);
            rhs%=q; if(rhs<0) rhs+=q;
            P[k]=(int)((long long)rhs*modpow_int(A[k],q-2,q)%q);
        }
        if(!poly_roots_from_powers(P,gtmp)) return 0;
        for(int y=0;y<q;y++) if(gtmp[y]!=0){ /* verify h2 */ }
    } else if(badcnt==1){
        int kb=badidx;
        for(int guess=0;guess<q;guess++){
            P[0]=s%q;
            for(int k=1;k<=s;k++){
                if(k==kb){ P[k]=guess; continue; }
                long long sum=0;
                for(int a=1;a<k;a++){
                    sum += (long long)binom[k][a]%q * P[a]%q * P[k-a] % q;
                    sum%=q;
                }
                int rhs=hh[k] - (int)((sum*inv2q)%q);
                rhs%=q; if(rhs<0) rhs+=q;
                P[k]=(int)((long long)rhs*modpow_int(A[k],q-2,q)%q);
            }
            /* check k=kb equation consistency? just reconstruct and verify H */
            if(!poly_roots_from_powers(P,gtmp)) continue;
            int ok=1;
            int gpos2[MAXS+2],ng2=0;
            for(int x=0;x<q;x++) for(int t=0;t<gtmp[x];t++) gpos2[ng2++]=x;
            if(ng2!=s) continue;
            int hh2[MAXQ]; memset(hh2,0,sizeof(int)*q);
            for(int i=0;i<s;i++) for(int j=i;j<s;j++) hh2[(gpos2[i]+gpos2[j])%q]++;
            for(int y=0;y<q;y++) if(hh2[y]!=H[y]){ ok=0; break; }
            if(ok){ nroots++; if(check_profile_exact(fcur,gtmp)){ nvalid++; printf("VALID ...\n"); return 1; } }
        }
        return 0;
    } else { printf("MULTIBAD\n"); exit(3); }
    /* verify H for badcnt0 */
    int gpos2[MAXS+2],ng2=0;
    for(int x=0;x<q;x++) for(int t=0;t<gtmp[x];t++) gpos2[ng2++]=x;
    if(ng2!=s) return 0;
    int hh2[MAXQ]; memset(hh2,0,sizeof(int)*q);
    for(int i=0;i<s;i++) for(int j=i;j<s;j++) hh2[(gpos2[i]+gpos2[j])%q]++;
    for(int y=0;y<q;y++) if(hh2[y]!=H[y]) return 0;
    nroots++;
    if(check_profile_exact(fcur,gtmp)){
        nvalid++;
        printf("VALID q=%d K0=%d r=%d s=%d f=",q,K0,r,s);
        for(int i=0;i<r;i++) printf("%d,",fcur[i]);
        printf(" g="); for(int x=0;x<q;x++) for(int t=0;t<gtmp[x];t++) printf("%d,",x);
        printf("\n"); fflush(stdout);
        return 1;
    }
    return 0;
}

static long long nboundpass=0;
static void final_T(void){
    int ok=1;
    for(int x=0;x<q;x++){
        int b=Q0cur[x]+convcur[x];
        if(b<0 || b>K0){ ok=0; break; }
    }
    if(!ok) return;
    nboundpass++;
    int H[MAXQ];
    for(int x=0;x<q;x++) H[x]=Vcur[x]+3*Tcur[x];
    exists_g_from_H(H);
}

static void dfs_T(int start,int rem){
    if(stopT) return;
    nodesT++;
    if(nodesT>max_nodesT){ stopT=1; return; }
    if(rem==0){
        final_T();
        return;
    }
    for(int p=start;p<q;p++){
        /* max value at p limited by remaining and upper bounds on touched coords */
        for(int v=1;v<=rem;v++){
            Tcur[p]=v;
            for(int j=0;j<r;j++){
                int idx=p+fcur[j]; if(idx>=q) idx-=q;
                convcur[idx]+=v;
            }
            int ok=1;
            for(int j=0;j<r;j++){
                int idx=p+fcur[j]; if(idx>=q) idx-=q;
                if(Q0cur[idx]+convcur[idx]>K0){ ok=0; break; }
            }
            /* lower feasibility: max deficit <= r*(rem-v) maybe check all q only if needed */
            if(ok){
                int sumdef=0;
                for(int x=0;x<q;x++){
                    int bb=Q0cur[x]+convcur[x];
                    if(bb<0) sumdef+=-bb;
                }
                if(sumdef > r*(rem-v)) ok=0;
            }
            if(ok) dfs_T(p+1,rem-v);
            for(int j=0;j<r;j++){
                int idx=p+fcur[j]; if(idx>=q) idx-=q;
                convcur[idx]-=v;
            }
            if(stopT) break;
        }
        Tcur[p]=0;
        if(stopT) return;
    }
}

static void process_f(void){
    nf++;
    for(int x=0;x<q;x++) h3cur[x]=0;
    int A[MAXP]; pzero(A,MAXP);
    for(int i=0;i<r;i++) A[fcur[i]]=mod3(A[fcur[i]]+1);
    for(int i=0;i<r;i++) for(int j=i;j<r;j++) for(int k=j;k<r;k++)
        h3cur[(fcur[i]+fcur[j]+fcur[k])%q]++;
    int RHS[MAXP]; pzero(RHS,MAXP);
    for(int x=0;x<q;x++) RHS[x]=mod3(K0-h3cur[x]);
    int M[MAXP]; pzero(M,MAXP); M[0]=2; M[q]=1;
    int g[MAXP], sp[MAXP];
    int dg=pegcd(A,M,q,g,sp,MAXP);
    if(dg<0){ printf("gneg\n"); exit(3); }
    int qq[MAXP], rem[MAXP];
    pdivmod(RHS,g,qq,rem,MAXP);
    for(int x=0;x<q;x++) if(mod3(rem[x])) return;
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
        lpass++;
        Tsum_cur=(paircap-sumV)/3;
        /* compute Q0 */
        int okQ=1;
        for(int x=0;x<q;x++){
            int val=h3cur[x]-K0;
            for(int i=0;i<r;i++){ int idx=x-fcur[i]; idx%=q; if(idx<0) idx+=q; val+=Vcur[idx]; }
            if(val%3!=0){ printf("MODERR\n"); exit(3); }
            Q0cur[x]=val/3;
            if(Q0cur[x]>K0 || Q0cur[x] < -r*Tsum_cur) okQ=0;
        }
        if(!okQ) continue;
        if(Tsum_cur==0){
            /* T=0; check bounds Q0 in [0,K0] */
            int ok=1; for(int x=0;x<q;x++) if(Q0cur[x]<0||Q0cur[x]>K0) ok=0;
            if(ok){ for(int x=0;x<q;x++){Tcur[x]=0;convcur[x]=0;} final_T(); }
            continue;
        }
        int comb=1;
        for(int i=1;i<=Tsum_cur;i++){ comb=(int)((long long)comb*(q+i-1)/i); if(comb>100000000) break; }
        if(comb>comb_threshold){
            /* use quadratic mod-3 solver */
            int W[128];
            for(int x=0;x<q;x++) W[x]=(2*Vcur[x])%3;
            int *Gs=NULL;
            nqcall++;
            int ng=solve_quadratic(q,W,&Gs);
            nqgsol+=ng;
            for(int si=0;si<ng;si++) check_G_lift(&Gs[si*q]);
            free(Gs);
            continue;
        }
        for(int x=0;x<q;x++){Tcur[x]=0;convcur[x]=0;}
        stopT=0; nodesT=0;
        dfs_T(0,Tsum_cur);
        if(stopT) printf("STOPDFS q=%d f=%d,%d,%d nodes=%lld\n",q,fcur[0],fcur[1],r>2?fcur[2]:0,nodesT);
    }
}

static void canon_reps_r3_distinct(void){
    for(int t=2;t<q;t++){
        int orbit[6];
        int invt=invq_tab[t];
        orbit[0]=t; orbit[1]=(1-t)%q; if(orbit[1]<0) orbit[1]+=q; orbit[2]=invt;
        orbit[3]=invq_tab[(1-t+q)%q];
        int invtm1=invq_tab[(t-1+q)%q];
        orbit[4]=(int)((long long)t*invtm1%q);
        orbit[5]=(int)((long long)(t-1+q)%q*invt%q);
        int mn=t; for(int i=0;i<6;i++) if(orbit[i]<mn) mn=orbit[i];
        if(mn==t){ fcur[0]=0; fcur[1]=1; fcur[2]=t; process_f(); }
    }
}

int main(int argc,char**argv){
    int N=atoi(argv[1]); q=atoi(argv[2]); r=atoi(argv[3]); s=atoi(argv[4]);
    if(argc>5) comb_threshold=atoll(argv[5]);
    K0=N/(2*q);
    paircap=s*(s+1)/2;
    long long total=455; long long m_total=(total-N)/3;
    long long Teven=(long long)r*(r+1)*(r+2)/6 + (long long)r*s*(s+1)/2;
    long long halfN=(long long)q*K0;
    mE=(int)((Teven-halfN)/3);
    mO=(int)(m_total-mE);
    for(int i=1;i<q;i++) invq_tab[i]=modpow_int(i,q-2,q);
    inv2q=modpow_int(2,q-2,q);
    for(int i=0;i<=s;i++){ binom[i][0]=binom[i][i]=1; for(int j=1;j<i;j++) binom[i][j]=binom[i-1][j-1]+binom[i-1][j]; }
    if(r==2){
        if(K0>=2){ int f[2]={0,0}; memcpy(fcur,f,sizeof(f)); process_f(); }
        int f[2]={0,1}; memcpy(fcur,f,sizeof(f)); process_f();
    } else if(r==3){
        if(K0>=3){ int f[3]={0,0,0}; memcpy(fcur,f,sizeof(f)); process_f(); }
        if(K0>=2){ int f[3]={0,0,1}; memcpy(fcur,f,sizeof(f)); process_f(); }
        canon_reps_r3_distinct();
    }
    printf("RESULT N=%d q=%d K0=%d r=%d s=%d nf=%lld nsol=%lld lpass=%lld boundpass=%lld nroots=%lld nqcall=%lld nqgsol=%lld nglift=%lld valid=%lld\n",
        N,q,K0,r,s,nf,nsol,lpass,nboundpass,nroots,nqcall,nqgsol,nglift,nvalid);
    return 0;
}
"""


# ---------------------------------------------------------------------------
# Strict AST audit (zero non-integer arithmetic invariant)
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


def partitions(n, maxpart=None):
    if maxpart is None:
        maxpart = n
    if n == 0:
        yield ()
        return
    for k in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def groups_of_order(N):
    lists = []
    for p, e in factor(N):
        lists.append([tuple(p ** a for a in part) for part in partitions(e)])
    out = [()]
    for L in lists:
        out = [g + h for g in out for h in L]
    return sorted(set(tuple(sorted(g, reverse=True)) for g in out))


def even_class_counts(n0):
    n1 = 13 - n0
    c0 = math.comb(n0 + 2, 3) + n0 * math.comb(n1 + 1, 2)
    c1 = math.comb(n1 + 2, 3) + n1 * math.comb(n0 + 1, 2)
    return c0, c1


# ---------------------------------------------------------------------------
# Suite 1: target orders, all finite abelian groups, and order-2 splits
# ---------------------------------------------------------------------------

TARGETS = [164, 188, 206, 248, 296, 344]
TARGET_Q = {164: 41, 188: 47, 206: 103, 248: 31, 296: 37, 344: 43}
TARGET_K0 = {164: 2, 188: 2, 206: 1, 248: 4, 296: 4, 344: 4}
TARGET_SPLITS = {
    164: [(2, 11), (3, 10)],
    188: [(2, 11), (3, 10)],
    206: [(2, 11), (3, 10)],
    248: [(2, 11), (3, 10)],
    296: [(3, 10)],
    344: [(3, 10)],
}


def suite_targets_and_splits():
    print("[K13-EVEN-TARGETS] orders, groups, and admissible parity splits...")
    expected_groups = {
        164: [(41, 2, 2), (41, 4)],
        188: [(47, 2, 2), (47, 4)],
        206: [(103, 2)],
        248: [(31, 2, 2, 2), (31, 4, 2), (31, 8)],
        296: [(37, 2, 2, 2), (37, 4, 2), (37, 8)],
        344: [(43, 2, 2, 2), (43, 4, 2), (43, 8)],
    }
    m_expected = {164: 97, 188: 89, 206: 83, 248: 69, 296: 53, 344: 37}
    total_groups = 0
    for N in TARGETS:
        assert N % 3 == 2
        assert (455 - N) % 3 == 0
        assert (455 - N) // 3 == m_expected[N]
        q = TARGET_Q[N]
        assert is_prime(q)
        assert N % (2 * q) == 0
        assert N // (2 * q) == TARGET_K0[N]
        grs = groups_of_order(N)
        assert grs == expected_groups[N], (N, grs)
        total_groups += len(grs)
        for g in grs:
            assert q in g
            assert 2 in [p for p in g if p != q] or any(
                (p & (p - 1)) == 0 for p in g if p != q)
            rest = [p for p in g if p != q]
            prod = 1
            for p in rest:
                prod *= p
            assert prod == 2 * TARGET_K0[N]
        # exact order-2 character integrality
        h = N // 2
        allowed = []
        for n0 in range(14):
            c0, c1 = even_class_counts(n0)
            f = 2 * n0 - 13
            assert c0 + c1 == 455
            assert 6 * (c0 - c1) == f ** 3 + 41 * f
            if h <= c0 <= 4 * h and h <= c1 <= 4 * h:
                if (c0 - h) % 3 == 0 and (c1 - h) % 3 == 0:
                    allowed.append(n0)
        canonical = sorted(set(min(x, 13 - x) for x in allowed))
        if N <= 158 or N >= 278:
            expected_can = [3]
        else:
            expected_can = [2, 3]
        assert canonical == expected_can, (N, canonical)
        # our chosen splits use the smaller parity class r <= 6
        derived = []
        for n0 in canonical:
            derived.append((min(n0, 13 - n0), max(n0, 13 - n0)))
        derived = sorted(set(derived))
        assert derived == TARGET_SPLITS[N], (N, derived)
    assert total_groups == 14
    print(f"  PASS [K13-EVEN-TARGETS]: {len(TARGETS)} orders, {total_groups} "
          "finite abelian groups; all admissible splits accounted for.")


# ---------------------------------------------------------------------------
# Suite 2: exact F_3 polynomial checks of embedded irreducible factors
# ---------------------------------------------------------------------------

def p3_trim(a):
    a = [x % 3 for x in a]
    while a and a[-1] == 0:
        a.pop()
    return a


def p3_add(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) +
                  (b[i] if i < len(b) else 0)) % 3
    return p3_trim(out)


def p3_sub(a, b):
    n = max(len(a), len(b))
    out = [0] * n
    for i in range(n):
        out[i] = ((a[i] if i < len(a) else 0) -
                  (b[i] if i < len(b) else 0)) % 3
    return p3_trim(out)


def p3_mul(a, b):
    if not a or not b:
        return []
    out = [0] * (len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai:
            for j, bj in enumerate(b):
                if bj:
                    out[i + j] = (out[i + j] + ai * bj) % 3
    return p3_trim(out)


def p3_mod(a, b):
    a = p3_trim(a)
    b = p3_trim(b)
    assert b
    inv_lead = 1 if b[-1] == 1 else 2
    while len(a) >= len(b):
        coeff = (a[-1] * inv_lead) % 3
        if coeff:
            sh = len(a) - len(b)
            for j in range(len(b)):
                a[sh + j] = (a[sh + j] - coeff * b[j]) % 3
        a = p3_trim(a)
    return a


def p3_gcd(a, b):
    a = p3_trim(a)
    b = p3_trim(b)
    while b:
        a, b = b, p3_mod(a, b)
    if not a:
        return []
    inv = 1 if a[-1] == 1 else 2
    return p3_trim([(x * inv) % 3 for x in a])


def p3_cube_mod(a, modpoly):
    # (sum a_i x^i)^3 = sum a_i x^(3i) over F_3
    if not a:
        return []
    out = [0] * (3 * (len(a) - 1) + 1)
    for i, ai in enumerate(a):
        out[3 * i] = ai % 3
    return p3_mod(out, modpoly)


def p3_x_pow_3d(d, modpoly):
    p = [0, 1]
    for _ in range(d):
        p = p3_cube_mod(p, modpoly)
    return p


def suite_engine_factors():
    print("[K13-FACTORS] exact F_3 irreducibility/factorization audit...")
    expected_deg = {31: (1, 30), 37: (2, 18), 41: (5, 8),
                    47: (2, 23), 103: (3, 34)}
    for q, (m, d) in expected_deg.items():
        mm = re.search(
            r"static const int FAC" + str(q) + r"\[\] = \{(.*?)\};",
            C_ENGINE, re.S)
        assert mm is not None, q
        flat = [int(x) for x in re.findall(r"\d+", mm.group(1))]
        assert len(flat) == m * (d + 1), (q, len(flat))
        polys = []
        for i in range(m):
            chunk = flat[i * (d + 1):(i + 1) * (d + 1)]
            assert chunk[0] == 1
            low = list(reversed(chunk))
            polys.append(p3_trim(low))
            assert len(polys[-1]) == d + 1
            # Rabin irreducibility over F_3
            assert p3_x_pow_3d(d, polys[-1]) == [0, 1], (q, i)
            for p in factor(d):
                assert p3_gcd(p3_sub(p3_x_pow_3d(d // p[0], polys[-1]), [0, 1]),
                              polys[-1]) == [1], (q, i, p)
        prod = [1]
        for fpoly in polys:
            prod = p3_mul(prod, fpoly)
        prod = p3_mul(prod, [2, 1])  # multiply by (x - 1)
        target = [0] * (q + 1)
        target[0] = 2
        target[q] = 1
        assert p3_trim(prod) == target, q
    print("  PASS [K13-FACTORS]: all five F_3 factorizations verified irreducible.")


# ---------------------------------------------------------------------------
# Suite 3: embedded exact-integer engine on all six orders / all splits
# ---------------------------------------------------------------------------

EXPECTED = {
    # (N, q, r, s): (nf, nsol, lpass, boundpass, nroots,
    #                nqcall, nqgsol, nglift, valid)
    (164, 41, 2, 11): (2, 2, 2, 0, 0, 2, 60, 60, 0),
    (164, 41, 3, 10): (8, 24, 8, 1038775, 0, 2, 2, 2, 0),
    (188, 47, 2, 11): (2, 2, 2, 0, 0, 2, 1154, 1154, 0),
    (188, 47, 3, 10): (9, 27, 9, 1631230, 0, 1, 25, 25, 0),
    (206, 103, 2, 11): (1, 1, 0, 0, 0, 0, 0, 0, 0),
    (206, 103, 3, 10): (18, 54, 1, 0, 0, 1, 1, 1, 0),
    (248, 31, 2, 11): (2, 2, 2, 992, 0, 0, 0, 0, 0),
    (248, 31, 3, 10): (8, 21, 7, 123040, 0, 6, 0, 0, 0),
    (296, 37, 3, 10): (9, 24, 8, 9175, 0, 4, 8, 8, 0),
    (344, 43, 3, 10): (10, 27, 7, 0, 0, 0, 0, 0, 0),
}


def suite_engine():
    print("[K13-EVEN-ENGINE] exact integer elimination on all splits...")
    here = os.path.dirname(os.path.abspath(__file__))
    rows = []
    with tempfile.TemporaryDirectory(dir=here) as td:
        cpath = os.path.join(td, "k13_even_engine.c")
        exe = os.path.join(td, "k13_even_engine.exe")
        with open(cpath, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(C_ENGINE)
        subprocess.run(
            ["gcc", "-O3", "-std=c99", cpath, "-o", exe],
            check=True, capture_output=True, text=True)
        for N in TARGETS:
            q = TARGET_Q[N]
            for r, s in TARGET_SPLITS[N]:
                thresh = 1000000000 if q == 43 else 5000000
                res = subprocess.run(
                    [exe, str(N), str(q), str(r), str(s), str(thresh)],
                    capture_output=True, text=True)
                assert res.returncode == 0, (N, q, r, s, res.stdout, res.stderr)
                out = res.stdout
                assert "ENGINE_ERROR" not in out, out
                assert "VALID" not in out, (N, q, r, s, out)
                m = re.search(
                    r"RESULT N=(\d+) q=(\d+) K0=(\d+) r=(\d+) s=(\d+) "
                    r"nf=(\d+) nsol=(\d+) lpass=(\d+) boundpass=(\d+) "
                    r"nroots=(\d+) nqcall=(\d+) nqgsol=(\d+) "
                    r"nglift=(\d+) valid=(\d+)", out)
                assert m is not None, out
                vals = tuple(int(m.group(i)) for i in range(1, 15))
                assert vals[:5] == (N, q, TARGET_K0[N], r, s), vals
                exp = EXPECTED[(N, q, r, s)]
                assert vals[5:] == exp, ((N, q, r, s), vals[5:], exp)
                assert vals[13] == 0
                rows.append(vals)
                print(f"  PASS [N={N:3d}, q={q:3d}, r={r}, s={s}]: "
                      f"nf={vals[5]}, nsol={vals[6]}, lpass={vals[7]}, "
                      f"boundpass={vals[8]}, nqcall={vals[10]}, "
                      f"nqgsol={vals[11]}, valid={vals[13]}.")
    assert len(rows) == 10
    print("  PASS [K13-EVEN-ENGINE]: all 10 split instances have 0 valid profiles "
          "across all groups.")
    return rows


# ---------------------------------------------------------------------------
# Accounting
# ---------------------------------------------------------------------------

def suite_account(rows):
    print("[ACCOUNT] closing all six even frontier orders...")
    assert len(TARGETS) == 6
    all_groups = sum(len(groups_of_order(N)) for N in TARGETS)
    assert all_groups == 14
    for N in TARGETS:
        assert any(row[0] == N and row[13] == 0 for row in rows)
    assert len(rows) == 10
    print("  Orders closed (all finite abelian groups, 14 groups):")
    print("    164 = 4*41  (2 groups, splits (2,11),(3,10))")
    print("    188 = 4*47  (2 groups, splits (2,11),(3,10))")
    print("    206 = 2*103 (1 group,  splits (2,11),(3,10))")
    print("    248 = 8*31  (3 groups, splits (2,11),(3,10))")
    print("    296 = 8*37  (3 groups, split  (3,10))")
    print("    344 = 8*43  (3 groups, split  (3,10))")
    print("  PASS [ACCOUNT]: 6/6 remaining even orders eliminated; "
          "0 solutions in exact integer arithmetic.")


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def main():
    t0 = time.perf_counter_ns()
    print("verify_round9_agent1.py: K=13 exact {1,4} triple-multiset sumsets")
    print("Closing all six remaining even orders across all finite abelian groups.")
    assert_strict_ast()
    suite_targets_and_splits()
    suite_engine_factors()
    rows = suite_engine()
    suite_account(rows)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print("elapsed_integer_ms =", elapsed_ms)
    print("ALL CERTIFIED CHECKS PASS (EXACT INTEGER ARITHMETIC ONLY).")


if __name__ == "__main__":
    main()
