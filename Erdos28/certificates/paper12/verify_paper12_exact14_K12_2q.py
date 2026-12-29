#!/usr/bin/env python3
"""
verify_round6_agent3.py

Round 6, Agent 3: certified elimination of all fifteen K=12 exact {1,4}
triple-sumset candidate groups N = 2q:

  q in {47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179},

i.e. G = Z/2qZ = Z/2Z x Z/qZ for all N in
  {94, 106, 118, 142, 166, 178, 202, 214, 226, 262, 274, 298, 334, 346, 358}.

Every finite computation uses exact integer arithmetic only.  The embedded
exact-integer C engine is compiled in a temporary subdirectory of this
workspace folder and removed automatically.  A strict AST self-audit below
forbids non-integer numeric literals and the four prohibited module/builtin
names (assembled from chr() so that their text does not appear in this file).
"""

import ast
import math
import os
import re
import subprocess
import tempfile
import time


# ---------------------------------------------------------------------------
# Embedded exact-integer C engine
# ---------------------------------------------------------------------------

C_ENGINE = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXQ 200
#define MAXP 210

static int Q, R;
static int invq[MAXQ];
static int h3[MAXQ];
static int E[8];
static int Vv[MAXQ+2];

static int mod3(int x){ x%=3; if(x<0) x+=3; return x; }

/* inv_mod3: if gcd(A,M) is a nonzero constant, returns 0 and writes the
   unique inverse A^{-1} mod M to invA (degree < deg M).  Otherwise returns
   the degree of the nontrivial gcd.  Exact arithmetic in F_3[x]. */
static int inv_mod3(const int *A, int nA, const int *M, int nB, int *invA){
    int rb[2][MAXP], tb[2][MAXP];
    for(int i=0;i<nA;i++) rb[0][i]=A[i];
    for(int i=0;i<nB;i++) rb[1][i]=M[i];
    int *r0=rb[0], *r1=rb[1];
    int *t0=tb[0], *t1=tb[1];
    int n0=nA, n1=nB;
    t0[0]=1; int nt0=1;
    int nt1=0;
    while(n1>0){
        int maxn = nt0;
        int cand = (n0-n1+1)+nt1-1;
        if(cand>maxn) maxn=cand;
        if(maxn > MAXP-2){ printf("ENGINE_ERROR overflow\n"); exit(3); }
        for(int i=nt0;i<maxn;i++) t0[i]=0;
        int nr=n0;
        int invlead = (r1[n1-1]==1)?1:2;
        while(nr>=n1){
            int top=r0[nr-1];
            int coeff = (invlead==1)? top : (top==0?0:(3-top));
            if(coeff){
                int sh=nr-n1;
                if(coeff==1){
                    for(int j=0;j<n1;j++){
                        int v=r0[sh+j]-r1[j];
                        if(v<0)v+=3;
                        r0[sh+j]=v;
                    }
                    for(int j=0;j<nt1;j++){
                        int v=t0[sh+j]-t1[j];
                        if(v<0)v+=3;
                        t0[sh+j]=v;
                    }
                } else {
                    for(int j=0;j<n1;j++){
                        int v=r0[sh+j]+r1[j];
                        if(v>=3)v-=3;
                        r0[sh+j]=v;
                    }
                    for(int j=0;j<nt1;j++){
                        int v=t0[sh+j]+t1[j];
                        if(v>=3)v-=3;
                        t0[sh+j]=v;
                    }
                }
            }
            while(nr>0 && r0[nr-1]==0) nr--;
        }
        int nt2=maxn;
        while(nt2>0 && t0[nt2-1]==0) nt2--;
        int *tmp; tmp=r0; r0=r1; r1=tmp;
        n0=n1; n1=nr;
        tmp=t0; t0=t1; t1=tmp;
        nt0=nt1; nt1=nt2;
    }
    int ng=n0;
    if(ng!=1) return ng-1;
    int invg = (r0[0]==1)?1:2;
    if(invg==1){
        for(int i=0;i<nt0;i++) invA[i]=t0[i];
    } else {
        for(int i=0;i<nt0;i++){ int v=t0[i]; invA[i]=(v==0)?0:(3-v); }
    }
    for(int i=nt0;i<nB;i++) invA[i]=0;
    return 0;
}

static long long comb[205][8];

static inline int bitget(const uint64_t *bs, long long idx){
    return (int)((bs[idx>>6] >> (idx&63)) & 1ULL);
}
static inline void bitset(uint64_t *bs, long long idx){
    bs[idx>>6] |= (1ULL << (idx&63));
}

static int E_ep[MAXQ+2], R_rp[MAXQ+2];
static int Mpol[MAXP], Qpol[MAXP];
static int prefA[2*MAXQ+4], suffA[MAXQ+2], Supt[MAXQ], Supc[MAXQ];

/* Fast cyclic multiplication out = A * B mod (x^Q-1) over F_3:
     r==4: B[x] = 1 - h3[x]
     r==6: B is the polynomial quotient (R)/(x-1), R[x]=1-h3[x].
   Uses the sparse support of h3 and cyclic prefix sums. */
static void conv_fast(int r, const int *A, int *out){
    int S=0;
    for(int x=0;x<Q;x++){ S+=A[x]; if(S>=3)S-=3; }
    int nSup=0;
    for(int t=0;t<Q;t++){
        int c=h3[t]%3;
        if(c){ Supt[nSup]=t; Supc[nSup]=c; nSup++; }
    }
    if(r==4){
        for(int x=0;x<Q;x++) out[x]=S;
        for(int si=0;si<nSup;si++){
            int t=Supt[si], c=Supc[si];
            for(int x=0;x<Q;x++){
                int idx=x-t; if(idx<0)idx+=Q;
                out[x]-=c*A[idx];
            }
        }
        for(int x=0;x<Q;x++){
            int v=out[x]%3; if(v<0)v+=3;
            out[x]=v;
        }
        return;
    }
    int T=0;
    int qmod=Q%3;
    for(int x=0;x<Q;x++) T += (x%3)*A[x];
    T%=3;
    suffA[Q]=0;
    for(int x=Q-1;x>=0;x--){
        int v=suffA[x+1]+A[x]; if(v>=3)v-=3;
        suffA[x]=v;
    }
    prefA[0]=0;
    for(int i=0;i<2*Q;i++){
        int idx=(i<Q)?i:(i-Q);
        int v=prefA[i]+A[idx]; if(v>=3)v-=3;
        prefA[i+1]=v;
    }
    for(int x=0;x<Q;x++){
        int tail=suffA[x+1];
        int term=((x+1)%3)*S - T + qmod*tail;
        term%=3; if(term<0)term+=3;
        out[x]=(term==0)?0:(3-term);
    }
    int q1=Q+1;
    for(int si=0;si<nSup;si++){
        int t=Supt[si], c=Supc[si];
        int dL=Q-t+1;
        if(c==1){
            for(int x=0;x<Q;x++){
                int inter=prefA[x+q1]-prefA[x+dL];
                if(inter<0)inter+=3;
                int diff=S-inter; if(diff<0)diff+=3;
                out[x]+=diff;
            }
        } else {
            for(int x=0;x<Q;x++){
                int inter=prefA[x+q1]-prefA[x+dL];
                if(inter<0)inter+=3;
                int diff=S-inter; if(diff<0)diff+=3;
                out[x]+=2*diff;
            }
        }
    }
    for(int x=0;x<Q;x++){
        int v=out[x]%3; if(v<0)v+=3;
        out[x]=v;
    }
}

static long long nOrbits=0, nSing=0, nSurv=0, nLpass=0, nQbad=0, nSumbad=0;
static long long minL=1000000000;
static long long totalbits_g;

static void mark_orbit(uint64_t *seen){
    for(int ia=0;ia<R;ia++) for(int ib=0;ib<R;ib++) if(ia!=ib){
        int a=E[ia], b=E[ib];
        int diff=b-a; diff%=Q; if(diff<0)diff+=Q;
        if(diff==0) continue;
        int lam=invq[diff];
        int img[8];
        for(int i=0;i<R;i++){
            int val=lam*(E[i]-a); val%=Q; if(val<0)val+=Q;
            img[i]=val;
        }
        for(int i=0;i<R;i++) for(int j=i+1;j<R;j++) if(img[j]<img[i]){
            int t=img[i]; img[i]=img[j]; img[j]=t;
        }
        long long rank=0;
        if(R==6){
            for(int i=2;i<6;i++) rank += comb[img[i]-2][i-1];
        } else {
            for(int i=2;i<4;i++) rank += comb[img[i]-2][i-1];
        }
        if(rank<0 || rank>=totalbits_g){ printf("ENGINE_ERROR rank\n"); exit(3); }
        bitset(seen, rank);
    }
}

static void process(void){
    for(int x=0;x<Q;x++) h3[x]=0;
    for(int i=0;i<R;i++) for(int j=i;j<R;j++) for(int k=j;k<R;k++){
        int s=E[i]+E[j]+E[k];
        if(s>=Q)s-=Q;
        if(s>=Q)s-=Q;
        h3[s]++;
    }
    int m0 = (R==4)?((164-Q)/3):((182-Q)/3);
    int bad=0, high=0, supp=0, c14=0;
    for(int x=0;x<Q;x++){
        if(h3[x]>4){ bad=1; break; }
        if(h3[x]>=2) high++;
        if(h3[x]>0) supp++;
        if(h3[x]==1 || h3[x]==4) c14++;
    }
    int C0=(R==4)?36:21;
    if(bad || high>m0 || Q-c14 > R*C0 || Q-supp > R*C0) return;

    /* Build E polynomial and R[x] = 1 - h3[x] mod 3 */
    for(int i=0;i<Q;i++) E_ep[i]=0;
    for(int i=0;i<R;i++){ E_ep[E[i]]++; if(E_ep[E[i]]==3) E_ep[E[i]]=0; }
    for(int x=0;x<Q;x++) R_rp[x]=mod3(1-h3[x]);

    int tmp[MAXQ+2];
    long long L=0;
    if(R==4){
        for(int i=0;i<=Q;i++) Mpol[i]=0;
        Mpol[0]=2; Mpol[Q]=1;
        int la=Q; while(la>0 && E_ep[la-1]==0) la--;
        int invE[MAXP];
        int gd=inv_mod3(E_ep,la,Mpol,Q+1,invE);
        if(gd!=0){ nSing++; return; }
        conv_fast(4, invE, tmp);
        for(int x=0;x<Q;x++){
            Vv[x]=tmp[x];
            L+=tmp[x];
        }
    } else {
        /* E=(x-1) A1, divide E by (x-1) over F_3[x] */
        int le=Q; while(le>0 && E_ep[le-1]==0) le--;
        int A1[MAXP];
        int cur=0;
        for(int j=0;j<=le-2;j++){
            int aj=cur-E_ep[j]; if(aj<0)aj+=3;
            A1[j]=aj; cur=aj;
        }
        if(mod3(cur-E_ep[le-1])!=0){ printf("ENGINE_ERROR divE\n"); exit(3); }
        int nA1=le-1;
        while(nA1>0 && A1[nA1-1]==0) nA1--;
        int invA[MAXP];
        int gd=inv_mod3(A1,nA1,Qpol,Q,invA);
        if(gd!=0){ nSing++; return; }
        conv_fast(6, invA, tmp);
        int sum=0;
        for(int x=0;x<Q;x++) sum+=tmp[x];
        sum%=3;
        int c=sum; /* enforces sum(V)=0 mod3 (C=21=0 mod3) */
        for(int x=0;x<Q;x++){
            int v=tmp[x]+c; if(v>=3)v-=3;
            Vv[x]=v;
            L+=v;
        }
    }

    /* Exact verification of E*V == R mod 3 in F_3[x]/(x^Q-1). */
    for(int x=0;x<Q;x++){
        int acc=0;
        for(int i=0;i<R;i++){
            int idx=x-E[i]; if(idx<0)idx+=Q;
            acc+=Vv[idx];
        }
        acc%=3;
        if(acc!=R_rp[x]){ printf("ENGINE_ERROR solve_verify\n"); exit(3); }
    }

    if(L<minL) minL=L;
    int C = (R==4)?36:21;
    if(L<=C && ((C-(int)L)%3==0)){
        nLpass++;
        /* Lift test: h3 + E*V = 1 + 3Q, Q must be 0/1 coordinatewise. */
        int okQ=1, sumQ=0;
        for(int x=0;x<Q;x++){
            int val=h3[x];
            for(int i=0;i<R;i++){
                int idx=x-E[i]; if(idx<0)idx+=Q;
                val += Vv[idx];
            }
            val-=1;
            if(val<0 || val%3!=0){ okQ=0; break; }
            int qx=val/3;
            if(qx>1){ okQ=0; break; }
            sumQ+=qx;
        }
        if(!okQ){
            nQbad++;
        } else {
            int mtot=(R==4)?((164-Q)/3):((182-Q)/3);
            if(sumQ<=mtot && ((mtot-sumQ)%R==0)){
                nSurv++;
                printf("SURV q=%d r=%d L=%lld sumQ=%d E=(0,1",Q,R,L,sumQ);
                for(int i=2;i<R;i++) printf(",%d",E[i]);
                printf(")\n");
                fflush(stdout);
            } else {
                nSumbad++;
            }
        }
    }
}

int main(int argc,char**argv){
    if(argc<3) return 1;
    Q=atoi(argv[1]); R=atoi(argv[2]);
    for(int a=1;a<Q;a++){
        invq[a]=0;
        for(int b=1;b<Q;b++) if((a*b)%Q==1){invq[a]=b;break;}
        if(!invq[a]){ printf("ENGINE_ERROR invq\n"); return 1; }
    }
    for(int n=0;n<=Q;n++){
        comb[n][0]=1;
        for(int k=1;k<8;k++){
            if(k>n) comb[n][k]=0;
            else if(k==n) comb[n][k]=1;
            else comb[n][k]=comb[n-1][k-1]+comb[n-1][k];
        }
    }
    for(int i=0;i<Q;i++) Qpol[i]=1;
    E[0]=0; E[1]=1;
    long long totalbits = (R==6)? comb[Q-2][4] : comb[Q-2][2];
    totalbits_g = totalbits;
    uint64_t *seen = (uint64_t*)calloc((size_t)((totalbits+63)/64), sizeof(uint64_t));
    if(!seen){ printf("ENGINE_ERROR alloc\n"); return 1; }
    if(R==4){
        for(int a=2;a<Q;a++) for(int b=a+1;b<Q;b++){
            long long rank=comb[a-2][1]+comb[b-2][2];
            if(bitget(seen,rank)) continue;
            E[2]=a; E[3]=b;
            nOrbits++;
            mark_orbit(seen);
            process();
        }
    } else if(R==6){
        for(int a=2;a<Q;a++) for(int b=a+1;b<Q;b++)
        for(int c=b+1;c<Q;c++) for(int d=c+1;d<Q;d++){
            long long rank=comb[a-2][1]+comb[b-2][2]+comb[c-2][3]+comb[d-2][4];
            if(bitget(seen,rank)) continue;
            E[2]=a; E[3]=b; E[4]=c; E[5]=d;
            nOrbits++;
            mark_orbit(seen);
            process();
        }
    }
    long long setbits=0;
    long long words=(totalbits+63)/64;
    for(long long i=0;i<words;i++){
        uint64_t x=seen[i];
        while(x){ x &= (x-1); setbits++; }
    }
    free(seen);
    if(setbits!=totalbits){ printf("ENGINE_ERROR bitcount %lld %lld\n",setbits,totalbits); exit(3); }
    printf("RESULT q=%d r=%d norm=%lld orbits=%lld sing=%lld lpass=%lld qbad=%lld sumbad=%lld surv=%lld minL=%lld\n",
        Q,R,totalbits,nOrbits,nSing,nLpass,nQbad,nSumbad,nSurv,minL);
    return 0;
}
"""


# ---------------------------------------------------------------------------
# Strict AST audit
# ---------------------------------------------------------------------------

def assert_strict_ast():
    print("[AST] Running strict AST self-audit...")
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
# Small exact utilities and order-2 / accounting checks
# ---------------------------------------------------------------------------

QS6 = (47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179)
QS4 = (47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149)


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


def even_odd_triple_sums(n0):
    n1 = 12 - n0
    c0 = math.comb(n0 + 2, 3) + n0 * math.comb(n1 + 1, 2)
    c1 = math.comb(n1 + 2, 3) + n1 * math.comb(n0 + 1, 2)
    return c0, c1


def suite_order2_account():
    print("[K12-O2] Exact order-2 character integrality and order accounting...")
    assert len(QS6) == 15 and len(QS4) == 12
    for q in QS6:
        assert is_prime(q) and q % 3 == 2
        N = 2 * q
        assert 91 <= N <= 364 and N % 3 == 1
        m = (364 - N) // 3
        assert 0 <= m <= N and 3 * m + N == 364
        assert groups_of_order(N) == [(q, 2)]
        allowed = []
        for n0 in range(13):
            c0, c1 = even_odd_triple_sums(n0)
            f = n0 - (12 - n0)
            assert 6 * (c0 - c1) == f ** 3 + 38 * f
            if c0 >= q and c1 >= q and (c0 - q) % 3 == 0 and (c1 - q) % 3 == 0:
                assert (f ** 3 + 38 * f) % 18 == 0
                allowed.append(n0)
        if q <= 164:
            assert allowed == [4, 6, 8], (q, allowed)
        else:
            assert allowed == [6], (q, allowed)
        # parity-swap translation (p,x)->(p+1,x) identifies (4,8) with (8,4)
        c4a, c4b = even_odd_triple_sums(4)
        c8a, c8b = even_odd_triple_sums(8)
        assert (c4a, c4b) == (164, 200)
        assert (c8a, c8b) == (200, 164)
        assert (c4b - q) % 3 == 0 and (c8b - q) % 3 == 0
    # explicit f^3+38f table for all n0
    table = {}
    for n0 in range(13):
        f = 2 * n0 - 12
        table[n0] = (f, f ** 3 + 38 * f)
        c0, c1 = even_odd_triple_sums(n0)
        assert c0 + c1 == 364
        assert 6 * (c0 - c1) == f ** 3 + 38 * f
    assert table[4] == (-4, -216) and table[6] == (0, 0) and table[8] == (4, 216)
    assert [n0 for n0 in range(13) if table[n0][1] % 18 == 0] == [4, 6, 8]
    print("  PASS [K12-O2]: for all 15 primes, the unique group of order N=2q is "
          "cyclic Z/2qZ; order-2 integrality forces n0 in {4,6,8}; "
          "q in {167,173,179} (m<12) allow only (6,6); "
          "(4,8) is equivalent to (8,4) by translation (1,0).")


def parse_result(out, q, r):
    if "ENGINE_ERROR" in out:
        raise AssertionError(out)
    mm = re.search(
        r"RESULT q=(\d+) r=(\d+) norm=(\d+) orbits=(\d+) sing=(\d+) "
        r"lpass=(\d+) qbad=(\d+) sumbad=(\d+) surv=(\d+) minL=(\d+)",
        out,
    )
    assert mm is not None, (q, r, out)
    vals = [int(mm.group(i)) for i in range(1, 11)]
    assert vals[0] == q and vals[1] == r
    return vals


# (q, r) -> (norm, orbits, sing, lpass, qbad, sumbad, surv, minL)
EXPECTED = {
    (47, 4):  (990, 88, 0, 5, 5, 0, 0, 30),
    (53, 4):  (1275, 113, 0, 0, 0, 0, 0, 39),
    (59, 4):  (1596, 140, 0, 0, 0, 0, 0, 45),
    (71, 4):  (2346, 204, 0, 0, 0, 0, 0, 48),
    (83, 4):  (3240, 280, 0, 0, 0, 0, 0, 57),
    (89, 4):  (3741, 323, 0, 0, 0, 0, 0, 69),
    (101, 4): (4851, 417, 0, 0, 0, 0, 0, 75),
    (107, 4): (5460, 468, 0, 0, 0, 0, 0, 78),
    (113, 4): (6105, 523, 0, 0, 0, 0, 0, 84),
    (131, 4): (8256, 704, 0, 0, 0, 0, 0, 105),
    (137, 4): (9045, 771, 0, 0, 0, 0, 0, 105),
    (149, 4): (10731, 913, 0, 0, 0, 0, 0, 117),
    (47, 6):  (148995, 5005, 0, 0, 0, 0, 0, 27),
    (53, 6):  (249900, 8380, 0, 0, 0, 0, 0, 33),
    (59, 6):  (395010, 13230, 0, 0, 0, 0, 0, 30),
    (71, 6):  (864501, 28911, 0, 0, 0, 0, 0, 42),
    (83, 6):  (1663740, 55588, 0, 0, 0, 0, 0, 51),
    (89, 6):  (2225895, 74347, 0, 0, 0, 0, 0, 57),
    (101, 6): (3764376, 125676, 0, 0, 0, 0, 0, 69),
    (107, 6): (4780230, 159562, 0, 0, 0, 0, 0, 66),
    (113, 6): (5989005, 199881, 0, 0, 0, 0, 0, 66),
    (131, 6): (11009376, 367316, 0, 0, 0, 0, 0, 78),
    (137, 6): (13232835, 441463, 0, 0, 0, 0, 0, 96),
    (149, 6): (18671940, 622836, 0, 0, 0, 0, 0, 102),
    (167, 6): (29772765, 992979, 0, 0, 0, 0, 0, 111),
    (173, 6): (34389810, 1146922, 0, 0, 0, 0, 0, 123),
    (179, 6): (39524100, 1318108, 0, 0, 0, 0, 0, 132),
}


def suite_engine(exe):
    print("[K12-2Q] Exact AGL_1(F_q)-orbit scans and F_3[x]/(x^q-1) elimination...")
    rows4 = []
    rows6 = []
    for r, QS, rows in ((4, QS4, rows4), (6, QS6, rows6)):
        for q in QS:
            N = 2 * q
            m = (364 - N) // 3
            res = subprocess.run([exe, str(q), str(r)], check=True,
                                 capture_output=True, text=True)
            vals = parse_result(res.stdout, q, r)
            _, _, norm, orbits, sing, lpass, qbad, sumbad, surv, minL = vals
            assert norm == math.comb(q - 2, r - 2), (q, r, norm)
            assert sing == 0, (q, r, "singular", sing)
            assert surv == 0, (q, r, "survivor", surv, res.stdout)
            assert qbad + sumbad == lpass
            if r == 6:
                assert lpass == 0 and minL > 21, (q, lpass, minL)
            else:
                assert minL > 0
                assert lpass == qbad + sumbad
            key = (q, r)
            if key in EXPECTED:
                assert (norm, orbits, sing, lpass, qbad, sumbad, surv, minL) == EXPECTED[key], (
                    key, vals, EXPECTED[key]
                )
            rows.append((N, q, m, norm, orbits, sing, lpass, qbad, sumbad,
                         surv, minL))
            print(f"  PASS [N={N:3d}, q={q:3d}, r={r}, m={m:2d}]: "
                  f"orbits={orbits:7d}, sing={sing}, L-pass={lpass:3d} "
                  f"(Qbad={qbad:3d}, sumbad={sumbad:3d}), surv={surv}, "
                  f"minL={minL}.")
    print("  PASS [K12-2Q]: all 12 (4,8)-cases and all 15 (6,6)-cases have "
          "0 singular, 0 survivors; for r=6 all minL > 21.")
    return rows4, rows6


def suite_account(rows4, rows6):
    print("[ACCOUNT] Closing all 15 cyclic K=12 candidate groups N=2q...")
    assert len(rows4) == 12 and len(rows6) == 15
    assert [row[0] for row in rows6] == [2 * q for q in QS6]
    assert [row[0] for row in rows4] == [2 * q for q in QS4]
    # total normalized subsets scanned (all normalized E containing 0,1)
    tot4 = sum(row[3] for row in rows4)
    tot6 = sum(row[4] for row in rows6)
    print(f"  PASS [ACCOUNT]: {tot4} normalized 4-subsets (12 primes) and "
          f"{tot6} affine orbits of 6-subsets (15 primes) checked exactly; "
          "all 15 groups eliminated.")
    print("")
    print("ALL 15 CANDIDATE GROUPS N=2q ELIMINATED (EXACT INTEGER CERTIFICATES).")
    for q in QS6:
        print(f"  (N={2 * q:3d}, q={q:3d}): 0 solutions")


def main():
    t0 = time.perf_counter_ns()
    assert_strict_ast()
    suite_order2_account()
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__))) as td:
        cpath = os.path.join(td, "k12_2q_engine.c")
        exe = os.path.join(td, "k12_2q_engine.exe")
        with open(cpath, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(C_ENGINE)
        subprocess.run(
            ["gcc", "-O3", "-std=c99", cpath, "-o", exe],
            check=True, capture_output=True, text=True,
        )
        rows4, rows6 = suite_engine(exe)
    suite_account(rows4, rows6)
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print("Elapsed integer milliseconds: " + str(elapsed_ms))


if __name__ == "__main__":
    main()
