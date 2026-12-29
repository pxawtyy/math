#!/usr/bin/env python3
"""
verify_round5_agent1.py

Round 5, Agent 1: certified elimination of all twelve K=11 exact {1,4}
triple-multiset candidate groups N = 2q:

  q in {41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137}.

All finite work uses exact integer arithmetic only.  The embedded
exact-integer C engine is compiled in a temporary subdirectory of this
workspace folder and removed automatically.  The strict AST self-audit
below forbids non-integer numeric literals and the four prohibited module
or builtin names (assembled from chr() so that the source text itself has
no occurrence of them).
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

#define MAXQ 160
#define MAXP 512

static int Q;
static int invq[MAXQ];

static int mod3(int x){ x%=3; if(x<0) x+=3; return x; }
static int trim_len(const int *p, int n){ while(n>0 && p[n-1]==0) n--; return n; }

static void poly_mod(const int *p, int lp, const int *d, int ld, int *r){
    int n=lp;
    memcpy(r,p,sizeof(int)*lp);
    while(n>=ld && n>0){
        int coeff=r[n-1];
        if(coeff){
            int inv=(d[ld-1]==1)?1:2;
            int c=coeff*inv%3;
            int sh=n-ld;
            for(int j=0;j<ld;j++){
                r[sh+j]=(r[sh+j]-c*d[j])%3;
                if(r[sh+j]<0) r[sh+j]+=3;
            }
        }
        while(n>0 && r[n-1]==0) n--;
    }
    for(int j=n;j<lp;j++) r[j]=0;
}

/* Extended Euclidean algorithm in F3[x]:
   returns deg(g) and fills g = gcd(A, x^Q-1) normalized,
   and s with s*A == g (mod x^Q-1). */
static int egcd(const int *A, int la, const int *B, int lb, int *g, int *s){
    int r0[MAXP]={0}, r1[MAXP]={0}, t0[MAXP]={0}, t1[MAXP]={0};
    int n0=la, n1=lb;
    memcpy(r0,A,sizeof(int)*la);
    memcpy(r1,B,sizeof(int)*lb);
    t0[0]=1;
    t1[0]=0;
    int nt0=1, nt1=1;
    while(n1>0){
        int qpoly[MAXP]={0};
        int nq=0;
        int rem[MAXP]={0};
        int nr=n0;
        memcpy(rem,r0,sizeof(int)*n0);
        int invlead=(r1[n1-1]==1)?1:2;
        while(nr>=n1 && nr>0){
            int coeff=rem[nr-1]*invlead%3;
            if(coeff){
                int sh=nr-n1;
                qpoly[sh]=(qpoly[sh]+coeff)%3;
                if(sh+1>nq) nq=sh+1;
                for(int j=0;j<n1;j++){
                    rem[sh+j]=(rem[sh+j]-coeff*r1[j])%3;
                    if(rem[sh+j]<0) rem[sh+j]+=3;
                }
            }
            while(nr>0 && rem[nr-1]==0) nr--;
        }
        while(nq>0 && qpoly[nq-1]==0) nq--;
        int prod[MAXP*2]={0};
        for(int i=0;i<nq;i++) if(qpoly[i]) for(int j=0;j<nt1;j++) if(t1[j]){
            prod[i+j]=(prod[i+j]+qpoly[i]*t1[j])%3;
        }
        int np=trim_len(prod, nq+nt1);
        int t2[MAXP]={0};
        int maxn=nt0>np?nt0:np;
        if(maxn>=MAXP){ printf("ENGINE_ERROR overflow\n"); exit(3); }
        for(int i=0;i<maxn;i++){
            int val=(i<nt0?t0[i]:0)-(i<np?prod[i]:0);
            val%=3; if(val<0) val+=3;
            t2[i]=val;
        }
        int nt2=trim_len(t2,maxn);
        memcpy(r0,r1,sizeof(int)*n1); n0=n1;
        memcpy(r1,rem,sizeof(int)*nr); n1=nr;
        memcpy(t0,t1,sizeof(int)*nt1); nt0=nt1;
        memcpy(t1,t2,sizeof(int)*nt2); nt1=nt2;
    }
    int ng=n0;
    int lead=r0[ng-1];
    int invlead=(lead==1)?1:2;
    for(int i=0;i<Q+1;i++){ g[i]=0; s[i]=0; }
    for(int i=0;i<ng;i++){ g[i]=r0[i]*invlead%3; }
    for(int i=0;i<nt0;i++){ s[i]=t0[i]*invlead%3; }
    return ng-1;
}

static int E[5];

/* Canonical representative of an AGL_1(F_Q)-orbit among subsets
   containing 0 and 1 (lexicographically least normalized image). */
static int is_canonical(void){
    int best[5];
    for(int i=0;i<5;i++) best[i]=E[i];
    for(int ia=0;ia<5;ia++) for(int ib=0;ib<5;ib++) if(ia!=ib){
        int a=E[ia], b=E[ib];
        int diff=b-a; diff%=Q; if(diff<0) diff+=Q;
        if(diff==0) continue;
        int lam=invq[diff];
        int img[5];
        for(int i=0;i<5;i++){
            int val=lam*(E[i]-a); val%=Q; if(val<0) val+=Q;
            img[i]=val;
        }
        for(int i=0;i<5;i++) for(int j=i+1;j<5;j++) if(img[j]<img[i]){
            int t=img[i]; img[i]=img[j]; img[j]=t;
        }
        for(int i=0;i<5;i++){
            if(img[i]<best[i]) return 0;
            if(img[i]>best[i]) break;
        }
    }
    return 1;
}

static int h3[MAXQ], R[MAXQ], a[MAXQ+1], M[MAXQ+1];
static int g[MAXQ+1], sp[MAXQ+1], V[MAXQ];

static long long nTotal=0, nCan=0, nSing=0, nSingInc=0, nSingSolv=0, nSurv=0;
static long long minL=1000000000;
static int printed=0;

static void process(void){
    nTotal++;
    if(!is_canonical()) return;
    nCan++;

    memset(h3,0,sizeof(h3));
    for(int i=0;i<5;i++) for(int j=i;j<5;j++) for(int k=j;k<5;k++){
        int s=(E[i]+E[j]+E[k])%Q;
        h3[s]++; if(h3[s]>=3) h3[s]-=3;
    }
    memset(a,0,sizeof(a));
    for(int i=0;i<5;i++) a[E[i]]=1;
    for(int i=0;i<Q;i++){
        R[i]=(1-h3[i])%3; if(R[i]<0) R[i]+=3;
    }
    R[Q]=0;
    memset(M,0,sizeof(M));
    M[0]=2; M[Q]=1; /* x^Q - 1 = x^Q + 2 over F3 */

    int la=Q; while(la>0 && a[la-1]==0) la--;
    int deg=egcd(a,la,M,Q+1,g,sp);
    if(deg==0){
        int invg=(g[0]==1)?1:2;
        memset(V,0,sizeof(V));
        for(int i=0;i<Q;i++) if(sp[i]) for(int j=0;j<Q;j++) if(R[j]){
            int idx=(i+j)%Q;
            V[idx]=(V[idx]+sp[i]*R[j])%3;
        }
        for(int i=0;i<Q;i++) V[i]=V[i]*invg%3;
        /* Verify E * V == R mod (x^Q-1) exactly in F3. */
        for(int x=0;x<Q;x++){
            int acc=0;
            for(int t=0;t<5;t++){
                int idx=x-E[t]; idx%=Q; if(idx<0) idx+=Q;
                acc+=V[idx]; acc%=3;
            }
            if(acc!=R[x]){
                printf("ENGINE_ERROR linear_verify\n");
                exit(3);
            }
        }
        int L=0; for(int i=0;i<Q;i++) L+=V[i];
        if(L<minL) minL=L;
        if(L<=21){
            nSurv++;
            if(printed<20){
                printed++;
                printf("SURV q=%d L=%d E=(0,1",Q,L);
                for(int i=2;i<5;i++) printf(",%d",E[i]);
                printf(")\n");
                fflush(stdout);
            }
        }
    } else {
        nSing++;
        /* g = gcd(E, x^Q-1); consistency iff g divides R. */
        int rem[MAXP]={0};
        poly_mod(R,Q,g,deg+1,rem);
        int ok=1;
        for(int i=0;i<Q;i++) if(rem[i]%3){ ok=0; break; }
        if(ok){
            nSingSolv++;
            if(printed<20){
                printed++;
                printf("SINGSOLV q=%d deg=%d E=(0,1",Q,deg);
                for(int i=2;i<5;i++) printf(",%d",E[i]);
                printf(")\n");
                fflush(stdout);
            }
        } else nSingInc++;
    }
}

int main(int argc,char**argv){
    if(argc<2) return 1;
    Q=atoi(argv[1]);
    for(int a=1;a<Q;a++){
        invq[a]=0;
        for(int b=1;b<Q;b++) if((a*b)%Q==1){ invq[a]=b; break; }
        if(invq[a]==0){ printf("ENGINE_ERROR invq\n"); return 1; }
    }
    E[0]=0; E[1]=1;
    for(int a=2;a<Q;a++) for(int b=a+1;b<Q;b++) for(int c=b+1;c<Q;c++){
        E[2]=a; E[3]=b; E[4]=c;
        process();
    }
    printf("RESULT q=%d total=%lld can=%lld sing=%lld singInc=%lld singSolv=%lld surv=%lld minL=%lld\n",
        Q,nTotal,nCan,nSing,nSingInc,nSingSolv,nSurv,minL);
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
# Small exact utilities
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


def check_z2_profile(n0, N):
    """Exact pushforward check on Z/2 with n0 even-coset elements."""
    K0 = N // 2
    n1 = 11 - n0
    pos = [0] * n0 + [1] * n1
    cnt = [0, 0]
    for i in range(11):
        for j in range(i, 11):
            for k in range(j, 11):
                cnt[(pos[i] + pos[j] + pos[k]) % 2] += 1
    return all(K0 <= v <= 4 * K0 and (v - K0) % 3 == 0 for v in cnt)


# ---------------------------------------------------------------------------
# Suites
# ---------------------------------------------------------------------------

QS = (41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137)

EXPECTED = {
    41:  (9139,   463,   1, 1, 0, 0, 24),
    47:  (14190,  715,   0, 0, 0, 0, 30),
    53:  (20825,  1048,  0, 0, 0, 0, 33),
    59:  (29260,  1470,  0, 0, 0, 0, 39),
    71:  (52394,  2629,  0, 0, 0, 0, 48),
    83:  (85320,  4276,  0, 0, 0, 0, 60),
    89:  (105995, 5311,  0, 0, 0, 0, 63),
    101: (156849, 7856,  0, 0, 0, 0, 66),
    107: (187460, 9386,  0, 0, 0, 0, 75),
    113: (221815, 11105, 0, 0, 0, 0, 78),
    131: (349504, 17492, 0, 0, 0, 0, 84),
    137: (400995, 20067, 0, 0, 0, 0, 96),
}


def suite_order2():
    print("[K11-O2] Exact order-2 pushforward check for the 12 candidate orders...")
    for q in QS:
        assert is_prime(q)
        N = 2 * q
        assert N % 3 == 1
        m = (286 - N) // 3
        assert 3 * m + N == 286 and 0 <= m <= N
        allowed = [n0 for n0 in range(12) if check_z2_profile(n0, N)]
        assert allowed == [5, 6], (q, allowed)
    evens = [N for N in range(72, 281) if N % 3 == 1 and N % 2 == 0]
    assert len(evens) == 35
    for N in evens:
        allowed = [n0 for n0 in range(12) if check_z2_profile(n0, N)]
        assert allowed == [5, 6], (N, allowed)
    print("  PASS [K11-O2]: all 35 even orders in [72,280] with N==1 (mod 3) "
          "force (n0,n1) in {(5,6),(6,5)}; in particular all 12 N=2q here force it.")


def suite_parity_linear(exe):
    print("[K11-2Q] Mod-3 linear elimination E * S_2(O) = 1 - R_{3,E} "
          "in F_3[x]/(x^q-1)...")
    rows = []
    total_can = 0
    total_sing = 0
    for q in QS:
        N = 2 * q
        m = (286 - N) // 3
        res = subprocess.run([exe, str(q)], check=True, capture_output=True, text=True)
        out = res.stdout
        if "ENGINE_ERROR" in out:
            raise AssertionError(out)
        mm = re.search(
            r"RESULT q=(\d+) total=(\d+) can=(\d+) sing=(\d+) "
            r"singInc=(\d+) singSolv=(\d+) surv=(\d+) minL=(\d+)",
            out,
        )
        assert mm is not None, (q, out)
        vals = tuple(int(mm.group(i)) for i in range(1, 9))
        assert vals[0] == q
        _, total, can, sing, singInc, singSolv, surv, minL = vals
        assert total == math.comb(q - 2, 3), (q, total)
        assert can > 0
        assert sing == singInc + singSolv
        assert singSolv == 0, (q, singSolv, out)
        assert surv == 0, (q, surv, out)
        assert minL > 21, (q, minL, out)
        assert (total, can, sing, singInc, singSolv, surv, minL) == EXPECTED[q], (q, out)
        rows.append((N, q, m, total, can, sing, singInc, singSolv, surv, minL))
        total_can += can
        total_sing += sing
    for N, q, m, total, can, sing, singInc, singSolv, surv, minL in rows:
        print(f"  PASS [N={N:3d}, q={q:3d}, m={m:2d}]: normalized E={total:6d}, "
              f"AGL orbits={can:5d}, singular={sing} (inconsistent={singInc}, "
              f"solvable={singSolv}), survivors={surv}, minL={minL} > 21.")
    print(f"  PASS [K11-2Q TOTAL]: {sum(EXPECTED[q][0] for q in QS)} normalized "
          f"5-subsets scanned; {total_can} affine orbits, {total_sing} singular "
          f"(all inconsistent); 0 survivors; all minL > 21.")
    return rows


def suite_account():
    print("[ACCOUNT] Verifying the 12 candidate orders are exactly the N=2q list...")
    expected_groups = []
    for q in QS:
        N = 2 * q
        gs = groups_of_order(N)
        assert gs == [(q, 2)], (N, gs)
        assert math.gcd(q, 2) == 1
        expected_groups.append((N, gs[0]))
    assert [2 * q for q in QS] == [82, 94, 106, 118, 142, 166, 178,
                                  202, 214, 226, 262, 274]
    assert len(expected_groups) == 12
    print("  PASS [ACCOUNT]: each order N=2q has unique (cyclic) abelian group "
          "Z/2qZ = Z/2Z x Z/qZ; all 12 groups certified eliminated.")


def main():
    t0 = time.perf_counter_ns()
    assert_strict_ast()
    suite_order2()
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__))) as td:
        cpath = os.path.join(td, "k11_2q_engine.c")
        exe = os.path.join(td, "k11_2q_engine.exe")
        with open(cpath, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(C_ENGINE)
        subprocess.run(
            ["gcc", "-O3", "-std=c99", cpath, "-o", exe],
            check=True, capture_output=True, text=True,
        )
        suite_parity_linear(exe)
    suite_account()
    print("")
    print("ALL 12 CANDIDATE GROUPS ELIMINATED (EXACT INTEGER CERTIFICATES).")
    for q in QS:
        print(f"  (N={2 * q:3d}, q={q:3d}): 0 solutions")
    elapsed_ms = (time.perf_counter_ns() - t0) // 1000000
    print("Elapsed integer milliseconds: " + str(elapsed_ms))


if __name__ == "__main__":
    main()
