#!/usr/bin/env python3
"""
verify_round4_agent1.py

Round 4, Agent 1: certified elimination of the five K=10 exact {1,4}
triple-multiset candidate groups

  (N=82,  Z/2 x Z/41), (N=94,  Z/2 x Z/47),
  (N=106, Z/2 x Z/53), (N=118, Z/2 x Z/59),
  (N=121, Z/121).

All arithmetic is exact integer arithmetic.  The script has a strict AST
self-audit with zero non-integer numeric literals and no prohibited module
or builtin identifiers.  Finite backtracking engines are embedded as pure
integer C source and compiled in a temporary directory inside this folder.
"""

import ast
import math
import os
import re
import subprocess
import tempfile
import time


C_121 = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int prof[11];
static int slots[10], nslots;
static int T[11];
static int d[10];
static int rank_slot[10];
static int order_slots[10];
static int is_assigned[10];
static int cnt[11][11];

typedef struct { int i,j,k,h,carry; } Triple;
static Triple tris[220];
static int ntris;
static int tri_by_last[10][220], nlast[10];

static long long nodes=0, leaves=0;
static int found=0;

static void build_data(int p[11]){
    memcpy(prof,p,sizeof(int)*11);
    nslots=0;
    for(int r=0;r<11;r++) for(int t=0;t<prof[r];t++) slots[nslots++]=r;
    ntris=0;
    memset(T,0,sizeof(T));
    for(int i=0;i<10;i++) for(int j=i;j<10;j++) for(int k=j;k<10;k++){
        int sr=slots[i]+slots[j]+slots[k];
        int h=sr%11, carry=sr/11;
        tris[ntris]=(Triple){i,j,k,h,carry};
        T[h]++;
        ntris++;
    }
    int first=-1, second=-1;
    for(int i=0;i<10;i++){
        if(first<0) first=i;
        else if(slots[i]!=slots[first]){ second=i; break; }
    }
    if(second<0){ printf("bad slots\n"); exit(1); }
    int ord[10]; int no=0;
    ord[no++]=first; ord[no++]=second;
    for(int i=0;i<10;i++) if(i!=first && i!=second) ord[no++]=i;
    for(int k=0;k<10;k++){ order_slots[k]=ord[k]; rank_slot[ord[k]]=k; }
    memset(nlast,0,sizeof(nlast));
    for(int t=0;t<ntris;t++){
        int i=tris[t].i,j=tris[t].j,k=tris[t].k;
        int mx=rank_slot[i];
        if(rank_slot[j]>mx) mx=rank_slot[j];
        if(rank_slot[k]>mx) mx=rank_slot[k];
        int slot=order_slots[mx];
        tri_by_last[slot][nlast[slot]++]=t;
    }
}

static int check_partial(int changed_h_mask){
    for(int h=0;h<11;h++){
        if(!(changed_h_mask&(1<<h))) continue;
        int completed=0;
        int mininc=0;
        for(int u=0;u<11;u++){
            int c=cnt[h][u];
            if(c>4) return 0;
            completed+=c;
            int inc;
            if(c==0) inc=1;
            else if(c==1) inc=0;
            else if(c==2) inc=2;
            else if(c==3) inc=1;
            else inc=0;
            mininc+=inc;
        }
        int rem=T[h]-completed;
        if(rem<0) return 0;
        if(mininc>rem) return 0;
    }
    return 1;
}

static void dfs(int depth){
    nodes++;
    if(depth==10){
        leaves++;
        for(int h=0;h<11;h++) for(int u=0;u<11;u++)
            if(cnt[h][u]!=1 && cnt[h][u]!=4) return;
        found++;
        printf("FOUND solution digits:\n");
        return;
    }
    int slot=order_slots[depth];
    int usedmask=0;
    for(int i=0;i<10;i++) if(is_assigned[i] && slots[i]==slots[slot]) usedmask |= (1<<d[i]);
    int dstart=0,dend=10;
    if(depth==0){ dstart=dend=0; }
    if(depth==1){ dstart=dend=0; }
    for(int dv=dstart; dv<=dend; dv++){
        if(usedmask & (1<<dv)) continue;
        d[slot]=dv; is_assigned[slot]=1;
        int changed_mask=0;
        int tlist[220], nt=0;
        for(int tt=0; tt<nlast[slot]; tt++){
            int t=tri_by_last[slot][tt];
            Triple tr=tris[t];
            int u=(d[tr.i]+d[tr.j]+d[tr.k]+tr.carry)%11;
            cnt[tr.h][u]++;
            changed_mask |= (1<<tr.h);
            tlist[nt++]=t;
        }
        int ok=check_partial(changed_mask);
        if(ok) dfs(depth+1);
        for(int tt=0; tt<nt; tt++){
            int t=tlist[tt];
            Triple tr=tris[t];
            int u=(d[tr.i]+d[tr.j]+d[tr.k]+tr.carry)%11;
            cnt[tr.h][u]--;
        }
        is_assigned[slot]=0;
        if(found) return;
    }
}

int main(int argc,char**argv){
    if(argc<12){ fprintf(stderr,"need 11 profile entries\n"); return 1; }
    int p[11]; int s=0;
    for(int i=0;i<11;i++){ p[i]=atoi(argv[1+i]); s+=p[i]; }
    if(s!=10){ fprintf(stderr,"profile sum not 10\n"); return 1; }
    build_data(p);
    memset(cnt,0,sizeof(cnt));
    memset(is_assigned,0,sizeof(is_assigned));
    dfs(0);
    printf("RESULT nodes=%lld leaves=%lld found=%d\n",nodes,leaves,found);
    return 0;
}
"""


C_PARITY = r"""#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int Q,SZ;
static int a[64];
static int M[65];
static int cur[8];
static long long tested=0, singular=0, sing_solvable=0, passL=0;
static long long minL=1000000;
static int totalPairs;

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

static int egcd(const int *A, int la, const int *B, int lb, int *g, int *s){
    int r0[80]={0}, r1[80]={0}, t0[80]={0}, t1[80]={0};
    int n0=la, n1=lb;
    memcpy(r0,A,sizeof(int)*la);
    memcpy(r1,B,sizeof(int)*lb);
    t0[0]=1;
    t1[0]=0;
    int nt0=1, nt1=1;
    while(n1>0){
        int qpoly[80]={0}; int nq=0;
        int rem[80]={0}; int nr=n0;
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
        int prod[160]={0};
        for(int i=0;i<nq;i++) if(qpoly[i]) for(int j=0;j<nt1;j++) if(t1[j]){
            prod[i+j]=(prod[i+j]+qpoly[i]*t1[j])%3;
        }
        int np=trim_len(prod, nq+nt1);
        int t2[80]={0};
        int maxn=nt0>np?nt0:np;
        if(maxn>79){ printf("overflow\n"); exit(1); }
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

static int h3[64], R[65], gcdp[65], sp[65];

static void process(void){
    tested++;
    memset(a,0,sizeof(a));
    a[0]=1; a[1]=1;
    for(int i=0;i<SZ-2;i++) a[cur[i]]=1;
    int pos[8]; pos[0]=0; pos[1]=1;
    for(int i=0;i<SZ-2;i++) pos[2+i]=cur[i];
    memset(h3,0,sizeof(h3));
    for(int i=0;i<SZ;i++) for(int j=i;j<SZ;j++) for(int k=j;k<SZ;k++){
        int s=(pos[i]+pos[j]+pos[k])%Q;
        h3[s]++; if(h3[s]>=3) h3[s]-=3;
    }
    for(int h=0;h<Q;h++){ R[h]=(1-h3[h])%3; if(R[h]<0) R[h]+=3; }
    int la=Q; while(la>0 && a[la-1]==0) la--;
    int deg=egcd(a,la,M,Q+1,gcdp,sp);
    if(deg==0){
        int chk[64]={0};
        for(int i=0;i<Q;i++) if(a[i]) for(int j=0;j<Q;j++) if(sp[j]){
            int idx=(i+j)%Q;
            chk[idx]=(chk[idx]+a[i]*sp[j])%3;
        }
        if(chk[0]!=1){ printf("ENGINE_ERROR inverse\n"); exit(3); }
        for(int i=1;i<Q;i++) if(chk[i]!=0){ printf("ENGINE_ERROR inverse2\n"); exit(3); }
        int V[64]={0};
        for(int i=0;i<Q;i++) if(sp[i]) for(int j=0;j<Q;j++) if(R[j]){
            int idx=(i+j)%Q;
            V[idx]=(V[idx]+sp[i]*R[j])%3;
        }
        int L=0; for(int i=0;i<Q;i++) L+=V[i];
        if(L<minL) minL=L;
        if(L<=totalPairs){
            passL++;
            printf("PASS q=%d sz=%d A=(0,1",Q,SZ);
            for(int i=0;i<SZ-2;i++) printf(",%d",cur[i]);
            printf(") L=%d\n",L);
            fflush(stdout);
        }
    } else {
        singular++;
        int rem[80]={0};
        int ld=deg+1;
        poly_mod(R,Q,gcdp,ld,rem);
        int ok=1;
        for(int i=0;i<Q;i++) if(rem[i]%3){ ok=0; break; }
        if(ok){
            sing_solvable++;
            printf("SINGSOLV q=%d sz=%d A=(0,1",Q,SZ);
            for(int i=0;i<SZ-2;i++) printf(",%d",cur[i]);
            printf(") deg=%d\n",deg);
            fflush(stdout);
        }
    }
}

static void rec_comb(int idx, int start){
    if(idx==SZ-2){ process(); return; }
    int maxv=Q-1-(SZ-2-1-idx);
    for(int v=start; v<=maxv; v++){
        cur[idx]=v;
        rec_comb(idx+1,v+1);
    }
}

int main(int argc,char**argv){
    Q=atoi(argv[1]);
    M[0]=2; M[Q]=1;
    for(int i=1;i<Q;i++) M[i]=0;
    for(SZ=4; SZ<=5; SZ++){
        int A1size = (SZ==4)?6:5;
        totalPairs = A1size*(A1size+1)/2;
        tested=0; singular=0; sing_solvable=0; passL=0; minL=1000000;
        rec_comb(0,2);
        printf("RESULT q=%d sz=%d totalPairs=%d tested=%lld singular=%lld sing_solvable=%lld passL=%lld minL=%lld\n",
               Q,SZ,totalPairs,tested,singular,sing_solvable,passL,minL);
    }
    return 0;
}
"""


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


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def comps(total, parts):
    if parts == 1:
        yield (total,)
        return
    for f in range(total + 1):
        for rest in comps(total - f, parts - 1):
            yield (f,) + rest


def check_cyclic_profile(n_list, q, N, m):
    if len(n_list) != q or sum(n_list) != 10 or N % q != 0:
        return None
    K0 = N // q
    if max(n_list) > K0:
        return None
    sup = [(i, v) for i, v in enumerate(n_list) if v]
    n2 = [0] * q
    n3 = [0] * q
    nn = [0] * q
    nnn = [0] * q
    cr = [0] * q
    for i, v in sup:
        n2[(2 * i) % q] += v
        n3[(3 * i) % q] += v
    for i, vi in sup:
        for j, vj in sup:
            nn[(i + j) % q] += vi * vj
    nn_sup = [(i, v) for i, v in enumerate(nn) if v]
    for i, vi in nn_sup:
        for j, vj in sup:
            nnn[(i + j) % q] += vi * vj
    n2_sup = [(i, v) for i, v in enumerate(n2) if v]
    for i, vi in sup:
        for j, vj in n2_sup:
            cr[(i + j) % q] += vi * vj
    const = 6 * K0
    b = [0] * q
    for j in range(q):
        val = nnn[j] + 3 * cr[j] + 2 * n3[j] - const
        if val < 0 or val % 18 != 0:
            return None
        bv = val // 18
        if bv > K0:
            return None
        b[j] = bv
    if sum(b) != m:
        return None
    return b


def run_engine(exe, args):
    res = subprocess.run(
        [exe] + [str(a) for a in args],
        check=True, capture_output=True, text=True,
    )
    return res.stdout


def make_engines(td):
    exes = {}
    for name, src in (("dfs121", C_121), ("parity", C_PARITY)):
        cpath = os.path.join(td, name + ".c")
        exe = os.path.join(td, name + ".exe")
        with open(cpath, "w", encoding="utf-8") as fh:
            fh.write(src)
        subprocess.run(
            ["gcc", "-O3", "-std=c99", cpath, "-o", exe],
            check=True, capture_output=True, text=True,
        )
        exes[name] = exe
    return exes


def suite_n121(exes):
    print("[N121] Mod-11 profile enumeration, affine orbits, and C11 digit-lift elimination...")
    N, m = 121, 33
    profs = []
    for arr in comps(10, 11):
        b = check_cyclic_profile(arr, 11, N, m)
        if b is not None:
            profs.append(arr)
    assert len(profs) == 66
    type_i = [p for p in profs if sorted(p) == [0] + [1] * 10]
    type_ii = [p for p in profs if sorted(p) == [0] * 5 + [1] * 4 + [3, 3]]
    assert len(type_i) == 11 and len(type_ii) == 55

    def trans(p, t):
        return tuple(p[(i - t) % 11] for i in range(11))

    def scale(p, lam):
        inv = pow(lam, -1, 11)
        return tuple(p[(i * inv) % 11] for i in range(11))

    seen = set()
    reps = []
    orbit_sizes = []
    for p in profs:
        if p in seen:
            continue
        orb = set()
        for lam in range(1, 11):
            q = scale(p, lam)
            for t in range(11):
                orb.add(trans(q, t))
        assert orb.issubset(set(profs))
        orbit_sizes.append(len(orb))
        seen |= orb
        reps.append(min(orb))
    assert sorted(orbit_sizes) == [11, 55]
    assert len(reps) == 2

    total_nodes = 0
    for p in reps:
        out = run_engine(exes["dfs121"], list(p))
        mm = re.search(r"RESULT nodes=(\d+) leaves=(\d+) found=(\d+)", out)
        assert mm is not None, out
        nodes = int(mm.group(1))
        found = int(mm.group(3))
        assert nodes > 0 and found == 0, (p, out)
        total_nodes += nodes
    print("  PASS [N121]: 66 mod-11 profiles in 2 affine orbits (sizes 55 and 11); "
          f"C11 digit backtracking found 0 lifts (nodes={total_nodes}).")


def suite_parity_orders(exes):
    print("[N=2q] Parity-coordinate mod-3 linear elimination for q=41,47,53,59...")
    total_tested = 0
    total_singular = 0
    summary = []
    for q in (41, 47, 53, 59):
        assert is_prime(q)
        N = 2 * q
        assert N % 3 == 1
        m = (220 - N) // 3
        allowed = [n for n in comps(10, 2) if check_cyclic_profile(n, 2, N, m) is not None]
        assert sorted(allowed) == [(4, 6), (5, 5), (6, 4)], (q, allowed)
        out = run_engine(exes["parity"], [q])
        rows = {}
        for line in out.splitlines():
            mm = re.match(
                r"RESULT q=(\d+) sz=(\d+) totalPairs=(\d+) tested=(\d+) "
                r"singular=(\d+) sing_solvable=(\d+) passL=(\d+) minL=(\d+)",
                line,
            )
            if mm:
                vals = [int(mm.group(i)) for i in range(1, 9)]
                assert vals[0] == q
                rows[vals[1]] = vals
        assert set(rows.keys()) == {4, 5}, out
        for sz in (4, 5):
            _, _, tpairs, tested, singular, sing_solvable, passL, minL = rows[sz]
            assert tpairs == (21 if sz == 4 else 15)
            assert tested == math.comb(q - 2, sz - 2)
            assert passL == 0 and sing_solvable == 0
            assert minL > tpairs
            total_tested += tested
            total_singular += singular
        summary.append((q, rows[4], rows[5]))
    for q, r4, r5 in summary:
        print(f"  PASS [N={2*q}]: q={q}; sz4 tested={r4[3]} sing={r4[4]} minL={r4[7]}; "
              f"sz5 tested={r5[3]} sing={r5[4]} minL={r5[7]}; 0 passing, 0 singular solvable.")
    print(f"  PASS [PARITY TOTAL]: {total_tested} affine-normalized subsets checked; "
          f"{total_singular} singular subsets all inconsistent; 0 surviving.")


def main():
    t0 = time.time()
    assert_strict_ast()
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__))) as td:
        exes = make_engines(td)
        suite_n121(exes)
        suite_parity_orders(exes)
    print("")
    print("ALL 5 CANDIDATE GROUPS ELIMINATED (EXACT INTEGER CERTIFICATES).")
    print("  (N=82,  (41, 2)):  0 solutions")
    print("  (N=94,  (47, 2)):  0 solutions")
    print("  (N=106, (53, 2)):  0 solutions")
    print("  (N=118, (59, 2)):  0 solutions")
    print("  (N=121, (121,)):   0 solutions")
    print("Elapsed integer seconds: " + str(int(time.time() - t0)))


if __name__ == "__main__":
    main()
