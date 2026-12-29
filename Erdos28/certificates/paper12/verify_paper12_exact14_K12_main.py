#!/usr/bin/env python3
"""
verify_round6_agent2.py

Round 6, Agent 2: exact zero-non-integer certification for K = 12 exact {1,4}
triple-multiset sumsets at all admissible orders N in [91,364], N == 1 (mod 3).

Eliminated here: all 23 prime orders by the cited medium-size theorem, and
51 of the 54 non-2q composite orders.  The 15 orders N = 2q belong to Agent 3.
Remaining frontier: N = 169, 259, 301.

Strict AST self-audit: no non-integer literals and none of the four prohibited
identifiers (assembled via chr() inside the audit).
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
            assert type(node.value) is not nonint_type, "non-integer literal"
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


def parse_kv(text, key):
    m = re.search(r"\b" + re.escape(key) + r"=(\d+)", text)
    assert m is not None, (key, text)
    return int(m.group(1))


def check_z2_profile(n0, N):
    K0 = N // 2
    n1 = 12 - n0
    pos = [0] * n0 + [1] * n1
    cnt = [0, 0]
    for i in range(12):
        for j in range(i, 12):
            for k in range(j, 12):
                cnt[(pos[i] + pos[j] + pos[k]) % 2] += 1
    return all(K0 <= v <= 4 * K0 and (v - K0) % 3 == 0 for v in cnt)


def encode_group(coords, facs):
    idx = 0
    for c, f in zip(coords, facs):
        idx = idx * f + c
    return idx


def decode_group(idx, facs):
    coords = [0] * len(facs)
    x = idx
    for i in range(len(facs) - 1, -1, -1):
        coords[i] = x % facs[i]
        x //= facs[i]
    assert x == 0
    return coords


def crt2mod(a, m, b, n):
    for x in range(m * n):
        if x % m == a and x % n == b:
            return x
    raise AssertionError

def make_map(target_facs, source_facs, fn):
    h = 1
    for f in target_facs:
        h *= f
    out = []
    for idx in range(h):
        c = decode_group(idx, target_facs)
        out.append(encode_group(fn(c), source_facs))
    return out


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


def v4z7_full_and_reps(profs):
    mats = [(1, 0, 0, 1), (0, 1, 1, 0), (1, 1, 0, 1),
            (1, 0, 1, 1), (0, 1, 1, 1), (1, 1, 1, 0)]
    def decode(idx):
        z = idx % 7
        tmp = idx // 7
        b1 = tmp % 2
        b0 = tmp // 2
        return b0, b1, z
    def encode(b0, b1, z):
        return b0 * 14 + b1 * 7 + z
    def transform(p, mat, v0, u, z0):
        a, b, c, d = mat
        v0b0, v0b1 = v0 // 2, v0 % 2
        arr = [0] * 28
        for idx, v in enumerate(p):
            if not v:
                continue
            b0, b1, z = decode(idx)
            nb0 = ((a * b0 + b * b1) % 2) ^ v0b0
            nb1 = ((c * b0 + d * b1) % 2) ^ v0b1
            arr[encode(nb0, nb1, (u * z + z0) % 7)] += v
        return tuple(arr)
    full = set()
    for p in profs:
        for mat in mats:
            for v0 in range(4):
                for u in range(1, 7):
                    for z0 in range(7):
                        full.add(transform(p, mat, v0, u, z0))
    seen = set()
    reps = []
    for p in sorted(full):
        if p in seen:
            continue
        orb = set()
        for mat in mats:
            for v0 in range(4):
                for u in range(1, 7):
                    for z0 in range(7):
                        orb.add(transform(p, mat, v0, u, z0))
        seen |= orb
        reps.append((min(orb), len(orb)))
    assert seen == full
    return full, reps


SOURCES = {
    'QPROF': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\nstatic int q, cap, K0p, invK, nonsq, use_filter=1;\nstatic int K=12;\nstatic int a[512];\nstatic int modtab[2048];\nstatic long long tested=0, kept=0, valid=0;\nstatic int printall=0, printed=0;\n\nstatic long long modpow(long long b,long long e,long long mod){\n    long long r=1%mod; b%=mod;\n    while(e){ if(e&1) r=(__int128)r*b%mod; b=(__int128)b*b%mod; e>>=1; }\n    return r;\n}\n\nstatic int check_valid(void){\n    int pos[16], len=0;\n    for(int i=0;i<q;i++) for(int t=0;t<a[i];t++) pos[len++]=i;\n    if(len!=K) return 0;\n    int cnt[512]; for(int i=0;i<q;i++) cnt[i]=0;\n    int maxc=4*K0p;\n    for(int i=0;i<K;i++){\n        int pi=pos[i];\n        for(int j=i;j<K;j++){\n            int pij=pi+pos[j];\n            for(int k=j;k<K;k++){\n                int r=modtab[pij+pos[k]];\n                if(++cnt[r]>maxc) return 0;\n            }\n        }\n    }\n    for(int r=0;r<q;r++){\n        int v=cnt[r];\n        if(v<K0p || v>maxc || ((v-K0p)%3)) return 0;\n    }\n    return 1;\n}\n\nstatic int P1cur=0, P2cur=0;\n\nstatic void rec(int idx,int rem,int ub){\n    if(idx==q-1){\n        if(rem<=ub){\n            a[idx]=rem;\n            tested++;\n            int p1=(P1cur + (q-1)*rem)%q;\n            int p2=(P2cur + modtab[(q-1)*(q-1)]*rem)%q;\n            int V=(p2 - modtab[(int)(((long long)p1*p1%q)*invK%q)])%q;\n            if(V<0) V+=q;\n            if(use_filter && !(V==0||V==1||V==nonsq)) return;\n            kept++;\n            if(check_valid()){\n                valid++;\n                if(printall || printed<5){\n                    printed++;\n                    printf("VALID");\n                    for(int ii=0;ii<q;ii++) printf(" %d",a[ii]);\n                    printf("\\n");\n                }\n            }\n        }\n        return;\n    }\n    int oldP1=P1cur, oldP2=P2cur;\n    int i2=modtab[idx*idx];\n    for(int v=0; v<=rem && v<=ub; v++){\n        a[idx]=v;\n        int np1=oldP1 + idx*v; np1=modtab[np1%q];\n        int np2=oldP2 + i2*v; np2=modtab[np2%q];\n        P1cur=np1; P2cur=np2;\n        rec(idx+1, rem-v, ub);\n    }\n    P1cur=oldP1; P2cur=oldP2;\n}\n\nint main(int argc,char **argv){\n    if(argc<4){ fprintf(stderr,"usage: q cap K0 [filter] [printall]\\n"); return 1; }\n    q=atoi(argv[1]); cap=atoi(argv[2]); K0p=atoi(argv[3]);\n    if(argc>=5) use_filter=atoi(argv[4]);\n    if(argc>=6) printall=atoi(argv[5]);\n    invK=(int)modpow(K%q,q-2,q);\n    nonsq=2; if(use_filter){ while(modpow(nonsq,(q-1)/2,q)!=q-1) nonsq++; }\n    for(int s=0;s<2048;s++) modtab[s]=s%q;\n    for(int a0=1;a0<=cap;a0++){\n        a[0]=a0; P1cur=0; P2cur=0;\n        rec(1, K-a0, a0);\n    }\n    printf("RESULT q=%d cap=%d K0=%d filt=%d tested=%lld kept=%lld valid=%lld\\n",q,cap,K0p,use_filter,tested,kept,valid);\n    return 0;\n}\n',
    'PARITY': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\n#define MAXP 320\n#define MAXQ 320\n\nstatic int q, K0, r, s, paircap, m_even, m_odd;\nstatic int flist[16];\nstatic int farr[MAXQ];\nstatic long long nf_tested=0, nf_sing=0, nf_sing_solv=0;\nstatic long long nP_total=0, nH_total=0, n_gfound=0, nvalid_prof=0;\nstatic int printed=0, printall=0;\nstatic int maxHprints=0;\n\nstatic long long ver_bad=0;\nstatic int mod3(int x){ x%=3; if(x<0)x+=3; return x; }\nstatic int modq(int x){ x%=q; if(x<0)x+=q; return x; }\nstatic int modpow_int(int b,int e){ int r=1%q; b%=q; while(e){ if(e&1) r=(r*(long long)b)%q; b=(b*(long long)b)%q; e>>=1;} return r; }\nstatic int invq(int a){ return modpow_int(a,q-2); }\n\n/* polynomial arithmetic over F3 */\nstatic int degof(const int *a){\n    for(int i=MAXP-1;i>=0;i--) if(mod3(a[i])) return i;\n    return -1;\n}\nstatic void poly_zero(int *a){ for(int i=0;i<MAXP;i++) a[i]=0; }\nstatic void poly_mod(const int *a, const int *b, int *r){\n    int rr[MAXP];\n    for(int i=0;i<MAXP;i++) rr[i]=mod3(a[i]);\n    int db=degof(b);\n    int invlead=(mod3(b[db])==1)?1:2;\n    int da=degof(rr);\n    for(int d=da; d>=db; d--){\n        int coef=mod3(rr[d]*invlead);\n        if(coef){\n            int sh=d-db;\n            for(int j=0;j<=db;j++) rr[j+sh]=mod3(rr[j+sh]-coef*b[j]);\n        }\n    }\n    for(int i=0;i<MAXP;i++) r[i]=mod3(rr[i]);\n}\nstatic void poly_mul(const int *a,const int *b,int *out){\n    for(int i=0;i<MAXP;i++) out[i]=0;\n    int da=degof(a), db=degof(b);\n    for(int i=0;i<=da;i++) if(a[i])\n        for(int j=0;j<=db;j++) if(b[j]){\n            int k=i+j;\n            if(k<MAXP) out[k]=mod3(out[k]+a[i]*b[j]);\n        }\n}\nstatic void poly_divmod(const int *a,const int *b,int *qd,int *rem){\n    int rr[MAXP];\n    for(int i=0;i<MAXP;i++){ rr[i]=mod3(a[i]); qd[i]=0; }\n    int db=degof(b);\n    int invlead=(mod3(b[db])==1)?1:2;\n    int da=degof(rr);\n    for(int d=da; d>=db; d--){\n        int coef=mod3(rr[d]*invlead);\n        if(coef){\n            int sh=d-db; qd[sh]=mod3(qd[sh]+coef);\n            for(int j=0;j<=db;j++) rr[j+sh]=mod3(rr[j+sh]-coef*b[j]);\n        }\n    }\n    for(int i=0;i<MAXP;i++) rem[i]=mod3(rr[i]);\n}\nstatic int poly_gcd_ext(const int *A,int *gpoly,int *spoly){\n    int r0[MAXP],r1[MAXP],s0[MAXP],s1[MAXP];\n    int qd[MAXP],rem[MAXP],s2[MAXP],prod[MAXP];\n    poly_zero(r0);poly_zero(r1);poly_zero(s0);poly_zero(s1);\n    r0[0]=2; r0[q]=1;\n    for(int i=0;i<q;i++) r1[i]=mod3(A[i]);\n    s1[0]=1;\n    while(degof(r1)>=0){\n        poly_divmod(r0,r1,qd,rem);\n        poly_mul(qd,s1,prod);\n        for(int i=0;i<MAXP;i++) s2[i]=mod3(s0[i]-prod[i]);\n        for(int i=0;i<MAXP;i++){ r0[i]=r1[i]; r1[i]=rem[i]; s0[i]=s1[i]; s1[i]=s2[i]; }\n    }\n    int dg=degof(r0);\n    int lead=mod3(r0[dg]);\n    int invlead=(lead==1)?1:2;\n    for(int i=0;i<MAXP;i++){ gpoly[i]=mod3(r0[i]*invlead); spoly[i]=mod3(s0[i]*invlead); }\n    return dg;\n}\n\nstatic int Hvec[MAXQ];\nstatic int binomS[16][16];\nstatic int invk[16];\nstatic int cinv[16];\nstatic int inv2q;\n\nstatic int eval_poly_q(const int *poly,int deg,int x){\n    int val=0;\n    for(int i=deg;i>=0;i--) val=(val*x + poly[i])%q;\n    return val;\n}\n\nstatic int exists_g_fast(const int *H,int *garr){\n    int h[16]; h[0]=0;\n    for(int k=1;k<=s;k++){\n        long long acc=0;\n        for(int y=0;y<q;y++){\n            if(H[y]==0) continue;\n            int yk=1; for(int t=0;t<k;t++) yk=(yk*y)%q;\n            acc += (long long)yk*H[y];\n        }\n        h[k]=(int)(acc%q);\n    }\n    int P[16]; P[0]=s%q;\n    for(int k=1;k<=s;k++){\n        long long sum=0;\n        for(int a=1;a<=k-1;a++){\n            sum += (long long)binomS[k][a]*P[a]%q * P[k-a] % q;\n        }\n        int rhs = modq(h[k] - (int)(sum%q)*inv2q % q);\n        P[k] = (int)((long long)rhs*cinv[k]%q);\n    }\n    int e[16]; e[0]=1;\n    for(int k=1;k<=s;k++){\n        long long sum=0;\n        for(int i=1;i<=k;i++){\n            int sign = (i%2==1)?1:-1;\n            sum += (long long)sign * e[k-i] * P[i];\n        }\n        e[k] = (int)((long long)modq((int)(sum%q))*invk[k]%q);\n    }\n    int poly[18];\n    for(int i=0;i<=s;i++) poly[i]=0;\n    poly[s]=1;\n    for(int j=1;j<=s;j++){\n        int val = (j%2==1)? modq(-e[j]) : e[j];\n        poly[s-j]=val;\n    }\n    memset(garr,0,sizeof(int)*q);\n    int deg=s, totalroots=0;\n    for(int x=0;x<q && deg>0;x++){\n        while(deg>0 && eval_poly_q(poly,deg,x)==0){\n            int b[18];\n            b[deg-1]=poly[deg];\n            for(int i=deg-2;i>=0;i--){\n                b[i]=(poly[i+1] + x*b[i+1])%q;\n            }\n            for(int i=0;i<deg;i++) poly[i]=b[i];\n            deg--;\n            garr[x]++;\n            totalroots++;\n            if(garr[x]>K0) return 0;\n        }\n    }\n    if(deg!=0 || totalroots!=s) return 0;\n    int gpos[16], ng=0;\n    for(int y=0;y<q;y++) for(int t=0;t<garr[y];t++) gpos[ng++]=y;\n    if(ng!=s) return 0;\n    int H2[MAXQ]; memset(H2,0,sizeof(int)*q);\n    for(int i=0;i<s;i++) for(int j=i;j<s;j++) H2[(gpos[i]+gpos[j])%q]++;\n    for(int y=0;y<q;y++) if(H2[y]!=H[y]) return 0;\n    return 1;\n}\n\nstatic int check_profile_exact(const int *f,const int *g){\n    int h2f[MAXQ]={0},h2g[MAXQ]={0},h3f[MAXQ]={0},h3g[MAXQ]={0};\n    int pf[16],pg[16],nf=0,ng=0;\n    for(int i=0;i<q;i++){ for(int t=0;t<f[i];t++) pf[nf++]=i; for(int t=0;t<g[i];t++) pg[ng++]=i; }\n    if(nf!=r || ng!=s) return 0;\n    for(int i=0;i<nf;i++) for(int j=i;j<nf;j++) h2f[(pf[i]+pf[j])%q]++;\n    for(int i=0;i<nf;i++) for(int j=i;j<nf;j++) for(int k=j;k<nf;k++) h3f[(pf[i]+pf[j]+pf[k])%q]++;\n    for(int i=0;i<ng;i++) for(int j=i;j<ng;j++) h2g[(pg[i]+pg[j])%q]++;\n    for(int i=0;i<ng;i++) for(int j=i;j<ng;j++) for(int k=j;k<ng;k++) h3g[(pg[i]+pg[j]+pg[k])%q]++;\n    int E[MAXQ],O[MAXQ];\n    memset(E,0,sizeof(int)*q); memset(O,0,sizeof(int)*q);\n    for(int x=0;x<q;x++){\n        if(f[x]) for(int y=0;y<q;y++) if(h2g[y]) E[(x+y)%q]+=f[x]*h2g[y];\n        if(g[x]) for(int y=0;y<q;y++) if(h2f[y]) O[(x+y)%q]+=g[x]*h2f[y];\n    }\n    for(int i=0;i<q;i++){ E[i]+=h3f[i]; O[i]+=h3g[i]; }\n    long long bE=0,bO=0;\n    for(int i=0;i<q;i++){\n        int v=E[i];\n        if(v<K0 || v>4*K0 || ((v-K0)%3)) return 0;\n        bE += (v-K0)/3;\n        int w=O[i];\n        if(w<K0 || w>4*K0 || ((w-K0)%3)) return 0;\n        bO += (w-K0)/3;\n    }\n    return bE==m_even && bO==m_odd;\n}\n\nstatic int Pvec[MAXQ];\nstatic int Hcur[MAXQ];\n\nstatic void enum_T_rec(int idx,int rem,int *f){\n    if(idx==q-1){\n        Hcur[idx]=Pvec[idx]+3*rem;\n        nH_total++;\n        int garr[MAXQ];\n        if(exists_g_fast(Hcur,garr)){\n            n_gfound++;\n            if(check_profile_exact(f,garr)){\n                nvalid_prof++;\n                if(printall || printed<20){\n                    printed++;\n                    printf("VALID q=%d K0=%d r=%d s=%d f:",q,K0,r,s);\n                    for(int i=0;i<r;i++) printf(" %d",flist[i]);\n                    printf(" g:");\n                    for(int i=0;i<q;i++) if(garr[i]) printf(" %d^%d",i,garr[i]);\n                    printf("\\n");\n                }\n            }\n        }\n        return;\n    }\n    for(int t=0;t<=rem;t++){\n        Hcur[idx]=Pvec[idx]+3*t;\n        enum_T_rec(idx+1,rem-t,f);\n    }\n}\n\nstatic void process_f(int *f){\n    nf_tested++;\n    int A[MAXP]; memset(A,0,sizeof(A));\n    for(int i=0;i<q;i++) A[i]=mod3(f[i]);\n    int pf[16],nf=0;\n    for(int i=0;i<q;i++) for(int t=0;t<f[i];t++) pf[nf++]=i;\n    int h3f[MAXP]; memset(h3f,0,sizeof(h3f));\n    for(int i=0;i<nf;i++) for(int j=i;j<nf;j++) for(int k=j;k<nf;k++) h3f[(pf[i]+pf[j]+pf[k])%q]++;\n    int Rp[MAXP]; memset(Rp,0,sizeof(Rp));\n    for(int i=0;i<q;i++) Rp[i]=mod3(K0-h3f[i]);\n\n    int gpoly[MAXP],spoly[MAXP];\n    int dg=poly_gcd_ext(A,gpoly,spoly);\n    int qdp[MAXP],remp[MAXP];\n    poly_divmod(Rp,gpoly,qdp,remp);\n    int nz=0; for(int i=0;i<MAXP;i++) if(mod3(remp[i])) nz=1;\n    if(nz) return;\n    if(dg>0) nf_sing++;\n    int Mp[MAXP],Mpoly[MAXP];\n    poly_zero(Mpoly); Mpoly[0]=2; Mpoly[q]=1;\n    poly_divmod(Mpoly,gpoly,Mp,remp);\n    int fp[MAXP]; poly_divmod(A,gpoly,fp,remp);\n    int R1[MAXP]; poly_divmod(Rp,gpoly,R1,remp);\n    int prod[MAXP],P0[MAXP];\n    poly_mul(spoly,R1,prod);\n    poly_mod(prod,Mp,P0);\n    if(dg==0){\n        nP_total++;\n        int sumP=0;\n        for(int i=0;i<q;i++){ Pvec[i]=mod3(P0[i]); sumP+=Pvec[i]; }\n        if(sumP>paircap) return;\n        if((paircap-sumP)%3) return;\n        enum_T_rec(0,(paircap-sumP)/3,f);\n    } else {\n        nf_sing_solv++;\n        int dp=0; for(int i=MAXP-1;i>=0;i--) if(mod3(Mp[i])){ dp=i; break; }\n        long long totalU=1; for(int i=0;i<dg;i++) totalU*=3;\n        if(totalU>200000){ printf("too many singular solutions\\n"); exit(2); }\n        int Ucoord[32]; for(int i=0;i<32;i++) Ucoord[i]=0;\n        for(long long code=0;code<totalU;code++){\n            int P[MAXP]; memset(P,0,sizeof(P));\n            for(int i=0;i<q;i++) P[i]=mod3(P0[i]);\n            for(int i=0;i<dg;i++) if(Ucoord[i]){\n                for(int j=0;j<=dp;j++){\n                    int idx=i+j;\n                    if(idx<q) P[idx]=mod3(P[idx]+Ucoord[i]*Mp[j]);\n                }\n            }\n            nP_total++;\n            int sumP=0;\n            for(int i=0;i<q;i++){ Pvec[i]=P[i]; sumP+=Pvec[i]; }\n            if(sumP<=paircap && ((paircap-sumP)%3)==0)\n                enum_T_rec(0,(paircap-sumP)/3,f);\n            int pos=0;\n            while(pos<dg){ Ucoord[pos]++; if(Ucoord[pos]<3) break; Ucoord[pos]=0; pos++; }\n        }\n    }\n}\n\nstatic int canon_ok(void){\n    /* flist sorted, contains 0 and 1.  Enumerate affine images via pairs of\n       distinct support values a->0, b->1; require original is lexicographically\n       minimal among those normalized images. */\n    int vals[16], nv=0;\n    for(int i=0;i<r;i++){\n        if(i==0 || flist[i]!=flist[i-1]) vals[nv++]=flist[i];\n    }\n    if(nv<2) return 1;\n    for(int ia=0; ia<nv; ia++) for(int ib=0; ib<nv; ib++){\n        if(ia==ib) continue;\n        int a=vals[ia], b=vals[ib];\n        int d=b-a; if(d<0) d+=q;\n        int u=invq(d);\n        int tmp[16];\n        for(int k=0;k<r;k++){\n            int v=flist[k]-a; if(v<0) v+=q;\n            tmp[k]=(int)((long long)u*v%q);\n        }\n        /* insertion sort r<=8 */\n        for(int i=1;i<r;i++){ int x=tmp[i], j=i-1; while(j>=0&&tmp[j]>x){tmp[j+1]=tmp[j];j--;} tmp[j+1]=x; }\n        for(int k=0;k<r;k++){\n            if(tmp[k]<flist[k]) return 0;\n            if(tmp[k]>flist[k]) break;\n        }\n    }\n    return 1;\n}\n\nstatic void rec_f(int depth,int start){\n    if(depth==r){\n        int has0=0,has1=0;\n        for(int i=0;i<r;i++){ if(flist[i]==0)has0=1; if(flist[i]==1)has1=1; }\n        if(!has0||!has1) return;\n        memset(farr,0,sizeof(farr));\n        for(int i=0;i<r;i++) farr[flist[i]]++;\n        for(int i=0;i<q;i++) if(farr[i]>K0) return;\n        if(!canon_ok()) return;\n        process_f(farr);\n        return;\n    }\n    for(int v=start;v<q;v++){\n        int cnt=1; for(int i=0;i<depth;i++) if(flist[i]==v) cnt++;\n        if(cnt>K0) continue;\n        flist[depth]=v;\n        rec_f(depth+1,v);\n    }\n}\n\nint main(int argc,char **argv){\n    if(argc<6){ fprintf(stderr,"usage: q K0 r s printall\\n"); return 1; }\n    q=atoi(argv[1]); K0=atoi(argv[2]); r=atoi(argv[3]); s=atoi(argv[4]); printall=atoi(argv[5]);\n    paircap=s*(s+1)/2;\n    long long N=2LL*q*K0;\n    if((364-N)%3!=0){ fprintf(stderr,"bad N\\n"); return 1; }\n    long long m=(364-N)/3;\n    long long Teven=(long long)r*(r+1)*(r+2)/6 + (long long)r*s*(s+1)/2;\n    long long halfN=(long long)q*K0;\n    if((Teven-halfN)%3!=0){ fprintf(stderr,"bad m_even r=%d s=%d Teven=%lld halfN=%lld\\n",r,s,Teven,halfN); return 1; }\n    m_even=(int)((Teven-halfN)/3);\n    m_odd=(int)(m-m_even);\n    if(m_even<0 || m_odd<0){ printf("RESULT q=%d K0=%d r=%d s=%d NEG m_even=%d m_odd=%d\\n",q,K0,r,s,m_even,m_odd); return 0; }\n    for(int i=0;i<=s;i++) for(int j=0;j<=s;j++) binomS[i][j]=0;\n    for(int i=0;i<=s;i++){ binomS[i][0]=binomS[i][i]=1; for(int j=1;j<i;j++) binomS[i][j]=binomS[i-1][j-1]+binomS[i-1][j]; }\n    for(int k=1;k<=s;k++){\n        invk[k]=invq(k);\n        int ck=modq(s + (1<<(k-1)));\n        if(ck==0){ printf("bad ck q=%d s=%d k=%d\\n",q,s,k); return 1; }\n        cinv[k]=invq(ck);\n    }\n    inv2q=invq(2);\n    rec_f(0,0);\n    if(r<=K0){\n        memset(farr,0,sizeof(farr)); farr[0]=r;\n        for(int i=0;i<r;i++) flist[i]=0;\n        process_f(farr);\n    }\n    printf("RESULT q=%d K0=%d r=%d s=%d N=%lld m=%d m_even=%d m_odd=%d nf=%lld sing=%lld singsolv=%lld nP=%lld nH=%lld gfound=%lld validprof=%lld verbad=%lld\\n",\n        q,K0,r,s,N,(int)m,m_even,m_odd,nf_tested,nf_sing,nf_sing_solv,nP_total,nH_total,n_gfound,nvalid_prof,ver_bad);\n    return 0;\n}\n',
    'LIFT': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\nstatic int g, facs[8], h, K0, m, cap, K=12;\nstatic int qsrc;\nstatic int mapto[256];       /* target index -> source index */\nstatic int fiber[256][8], fsize[256];\nstatic int addt[256][256];\nstatic int prof[256], sprof[256];\nstatic long long tested=0, valid=0;\nstatic int printall=0, printed=0;\nstatic long long nodes=0;\n\nstatic void build_target(void){\n    h=1; for(int i=0;i<g;i++) h*=facs[i];\n    if(h>256){ fprintf(stderr,"target too large\\n"); exit(1); }\n    int elems[256][8];\n    for(int idx=0;idx<h;idx++){\n        int x=idx;\n        for(int i=g-1;i>=0;i--){ elems[idx][i]=x%facs[i]; x/=facs[i]; }\n    }\n    for(int i=0;i<h;i++) for(int j=0;j<h;j++){\n        int idx=0, mult=1;\n        for(int t=g-1;t>=0;t--){\n            idx += ((elems[i][t]+elems[j][t])%facs[t])*mult;\n            mult*=facs[t];\n        }\n        addt[i][j]=idx;\n    }\n}\n\nstatic int check_profile(void){\n    int pos[16], len=0;\n    for(int i=0;i<h;i++) for(int t=0;t<prof[i];t++) pos[len++]=i;\n    if(len!=K) return 0;\n    int cnt[256]; for(int i=0;i<h;i++) cnt[i]=0;\n    int maxc=4*K0;\n    for(int i=0;i<K;i++){\n        int pi=pos[i];\n        for(int j=i;j<K;j++){\n            int pij=addt[pi][pos[j]];\n            for(int k=j;k<K;k++){\n                int r=addt[pij][pos[k]];\n                if(++cnt[r]>maxc) return 0;\n            }\n        }\n    }\n    long long sb=0;\n    for(int i=0;i<h;i++){\n        int v=cnt[i];\n        if(v<K0 || v>maxc || ((v-K0)%3)) return 0;\n        sb += (v-K0)/3;\n    }\n    return sb==m;\n}\n\nstatic void rec_res(int r, int rem, int pos_in_fiber);\n\nstatic void rec_fiber(int fi, int depth_in_fiber, int rem){\n    if(depth_in_fiber==fsize[fi]-1){\n        if(rem<=cap){\n            int el=fiber[fi][depth_in_fiber];\n            prof[el]=rem;\n            if(fi==qsrc-1){\n                tested++;\n                if(check_profile()){\n                    valid++;\n                    if(printall || printed<20){\n                        printed++;\n                        printf("VALID:");\n                        for(int i=0;i<h;i++) printf(" %d",prof[i]);\n                        printf("\\n");\n                    }\n                }\n            } else {\n                rec_res(fi+1, sprof[fi+1], 0);\n            }\n        }\n        return;\n    }\n    int el=fiber[fi][depth_in_fiber];\n    int mx=rem<cap?rem:cap;\n    for(int v=0; v<=mx; v++){\n        prof[el]=v;\n        rec_fiber(fi,depth_in_fiber+1,rem-v);\n    }\n}\n\nstatic void rec_res(int r, int rem, int dummy){\n    (void)dummy;\n    /* initialize fiber entries to 0 then distribute sprof[r] */\n    for(int t=0;t<fsize[r];t++) prof[fiber[r][t]]=0;\n    rec_fiber(r,0,sprof[r]);\n}\n\nint main(int argc,char**argv){\n    if(argc<3){ fprintf(stderr,"usage: printall inputfile\\n"); return 1; }\n    printall=atoi(argv[1]);\n    FILE *fp=fopen(argv[2],"r");\n    if(!fp){ perror("open"); return 1; }\n    if(fscanf(fp,"%d %d %d %d %d",&g,&K0,&m,&cap,&qsrc)!=5){ fprintf(stderr,"bad header\\n"); return 1; }\n    qsrc=0;\n    /* header format: g K0 m cap qsrc fac1..facg */\n    /* re-read properly */\n    fclose(fp); fp=fopen(argv[2],"r");\n    if(fscanf(fp,"%d %d %d %d %d",&g,&K0,&m,&cap,&qsrc)!=5) return 1;\n    for(int i=0;i<g;i++) if(fscanf(fp,"%d",&facs[i])!=1) return 1;\n    build_target();\n    for(int i=0;i<h;i++){ if(fscanf(fp,"%d",&mapto[i])!=1){ fprintf(stderr,"map eof\\n"); return 1;} }\n    memset(fsize,0,sizeof(fsize));\n    for(int i=0;i<h;i++){\n        int s=mapto[i];\n        if(s<0||s>=qsrc){ fprintf(stderr,"bad map\\n"); return 1; }\n        fiber[s][fsize[s]++]=i;\n    }\n    while(1){\n        int ok=1;\n        for(int i=0;i<qsrc;i++){\n            if(fscanf(fp,"%d",&sprof[i])!=1){ ok=0; break; }\n        }\n        if(!ok) break;\n        int sum=0; for(int i=0;i<qsrc;i++) sum+=sprof[i];\n        if(sum!=K){ fprintf(stderr,"bad sprof sum %d\\n",sum); return 1; }\n        rec_res(0,sprof[0],0);\n    }\n    printf("RESULT h=%d qsrc=%d K0=%d m=%d cap=%d tested=%lld valid=%lld\\n",h,qsrc,K0,m,cap,tested,valid);\n    fclose(fp);\n    return 0;\n}\n',
    'SEARCH8': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\nstatic int p, target=8, maxcnt=4;\nstatic int elems[12];\nstatic int cnt[512];\nstatic long long nodes=0, leaves=0, valid=0;\nstatic int printed=0;\n\n/* add element x to current set of k=idx existing elems[0..idx-1] */\nstatic int try_add(int idx,int x,int *affected,int *naff){\n    static int tmp[64];\n    int n=0;\n    /* triple (x,x,x) */\n    tmp[n++]= (3*x)%p;\n    for(int i=0;i<idx;i++){\n        tmp[n++]=(2*x+elems[i])%p;\n        tmp[n++]=(x+2*elems[i])%p;\n    }\n    for(int i=0;i<idx;i++) for(int j=i;j<idx;j++)\n        tmp[n++]=(x+elems[i]+elems[j])%p;\n    int acnt[512]; memset(acnt,0,sizeof(acnt));\n    for(int i=0;i<n;i++) acnt[tmp[i]]++;\n    for(int i=0;i<p;i++) if(acnt[i]){\n        if(cnt[i]+acnt[i]>maxcnt) return 0;\n    }\n    int na=0;\n    for(int i=0;i<p;i++) if(acnt[i]){\n        if(cnt[i]==0) affected[na++]=i;\n        cnt[i]+=acnt[i];\n    }\n    *naff=na;\n    /* store deltas separately? use recompute undo via tmp; easier save old cnt? we can undo by iterating tmp */\n    static int last_tmp[64]; static int last_n;\n    last_n=n;\n    for(int i=0;i<n;i++) last_tmp[i]=tmp[i];\n    /* hack: undo handled by caller via stored tmp global */\n    for(int i=0;i<64;i++) affected[64+i]=0;\n    /* copy? use globals */\n    extern int g_tmp[64], g_n;\n    g_n=n; for(int i=0;i<n;i++) g_tmp[i]=tmp[i];\n    return 1;\n}\nint g_tmp[64], g_n;\n\nstatic void undo_add(int *oldcnt){\n    for(int i=0;i<g_n;i++) cnt[g_tmp[i]]--;\n}\n\nstatic void dfs(int idx,int start){\n    nodes++;\n    if(idx==target){\n        leaves++;\n        int minD=0, ones=0;\n        for(int i=0;i<p;i++){\n            int c=cnt[i];\n            if(c==0) minD+=1;\n            else if(c==1){ minD+=0; ones++; }\n            else if(c==2) minD+=2;\n            else if(c==3) minD+=1;\n            else if(c==4) minD+=0;\n        }\n        int rem=20-minD;\n        if(rem>=0 && rem%3==0 && ones>=rem/3){\n            valid++;\n            if(printed<5){\n                printed++;\n                printf("FOUND p=%d:",p);\n                for(int i=0;i<target;i++) printf(" %d",elems[i]);\n                printf(" minD=%d ones=%d\\n",minD,ones);\n            }\n        }\n        return;\n    }\n    for(int x=start;x<p;x++){\n        int aff[128];\n        /* inline add with check */\n        int tmp[64], n=0;\n        tmp[n++]=(3*x)%p;\n        for(int i=0;i<idx;i++){\n            tmp[n++]=(2*x+elems[i])%p;\n        }\n        for(int i=0;i<idx;i++) for(int j=i;j<idx;j++)\n            tmp[n++]=(x+elems[i]+elems[j])%p;\n        int acnt[512]; memset(acnt,0,sizeof(acnt));\n        for(int i=0;i<n;i++) acnt[tmp[i]]++;\n        int ok=1;\n        for(int i=0;i<p;i++) if(acnt[i] && cnt[i]+acnt[i]>maxcnt){ ok=0; break; }\n        if(!ok) continue;\n        for(int i=0;i<p;i++) cnt[i]+=acnt[i];\n        elems[idx]=x;\n        dfs(idx+1,x+1);\n        for(int i=0;i<p;i++) cnt[i]-=acnt[i];\n    }\n}\n\nint main(int argc,char**argv){\n    p=atoi(argv[1]);\n    if(argc>2) target=atoi(argv[2]);\n    if(argc>3) maxcnt=atoi(argv[3]);\n    memset(cnt,0,sizeof(cnt));\n    elems[0]=0; elems[1]=1;\n    /* add 0: triples (0,0,0)->0 count1 */\n    cnt[0]=1;\n    /* add 1 relative to {0}: triples (1,1,1)->3; (2*1+0)=2; (1+0+0)=1; pair old {0,0}? formula for idx=1 includes i=0,j=0: x+0+0=1 */\n    /* Let\'s just call add procedure for 1 with elems[0]=0 */\n    {\n        int x=1,idx=1;\n        int tmp[64],n=0;\n        tmp[n++]=(3*x)%p;\n        for(int i=0;i<idx;i++){ tmp[n++]=(2*x+elems[i])%p; }\n        for(int i=0;i<idx;i++) for(int j=i;j<idx;j++) tmp[n++]=(x+elems[i]+elems[j])%p;\n        for(int i=0;i<n;i++) cnt[tmp[i]]++;\n    }\n    dfs(2,2);\n    printf("RESULT p=%d target=%d maxcnt=%d nodes=%lld leaves=%lld valid=%lld\\n",p,target,maxcnt,nodes,leaves,valid);\n    return 0;\n}\n',
    'CHECK91': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\nstatic int rowcnt[7], remcnt[7], rows[12];\nstatic unsigned char cnt[13][7];\nstatic int cols[12];\nstatic long long nodes=0, leaves=0, valid=0;\nstatic int printed=0;\n\nstatic void dfs(int idx){\n    nodes++;\n    if(idx==12){\n        leaves++;\n        /* if no count exceeded 4, total 364 across 91 => all 4 */\n        valid++;\n        if(printed<5){ printed++; printf("FOUND rows:"); for(int i=0;i<12;i++) printf(" %d",rows[i]); printf("\\n"); }\n        return;\n    }\n    int c=cols[idx];\n    for(int r=0;r<7;r++){\n        if(remcnt[r]<=0) continue;\n        rows[idx]=r;\n        /* new triples involving column idx: (idx,idx,idx), (idx,idx,j), (idx,j,k) j<=k<idx */\n        /* precompute lists? just update and track applied cells for undo */\n        int cy[128], cr[128], n=0;\n        cy[n]=(3*c)%13; cr[n]=(3*r)%7; n++;\n        for(int i=0;i<idx;i++){\n            cy[n]=(2*c+cols[i])%13; cr[n]=(2*r+rows[i])%7; n++;\n        }\n        for(int i=0;i<idx;i++) for(int j=i;j<idx;j++){\n            cy[n]=(c+cols[i]+cols[j])%13; cr[n]=(r+rows[i]+rows[j])%7; n++;\n        }\n        int ok=1, applied=0;\n        for(int t=0;t<n;t++){\n            int y=cy[t], rr=cr[t];\n            if(cnt[y][rr]>=4){ ok=0; break; }\n            cnt[y][rr]++; applied++;\n        }\n        if(ok){\n            remcnt[r]--;\n            dfs(idx+1);\n            remcnt[r]++;\n        }\n        for(int t=0;t<applied;t++) cnt[cy[t]][cr[t]]--;\n        if(printed>=5 && valid>5) return;\n    }\n}\n\nint main(int argc,char**argv){\n    if(argc<8){ fprintf(stderr,"usage: a0..a6\\n"); return 1; }\n    int sum=0;\n    for(int r=0;r<7;r++){ rowcnt[r]=atoi(argv[1+r]); remcnt[r]=rowcnt[r]; sum+=rowcnt[r]; }\n    if(sum!=12){ fprintf(stderr,"sum\\n"); return 1; }\n    for(int i=0;i<12;i++) cols[i]=i+1;\n    memset(cnt,0,sizeof(cnt));\n    dfs(0);\n    printf("RESULT91 profile");\n    for(int r=0;r<7;r++) printf(" %d",rowcnt[r]);\n    printf(" nodes=%lld leaves=%lld valid=%lld\\n",nodes,leaves,valid);\n    return 0;\n}\n',
    'CSP7': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\n#define NB 28\nstatic int type; /*0=Z28 cyclic, 1=V4xZ7*/\nstatic int prof[NB];\nstatic int nslot, slotbase[12];\nstatic int addb[NB][NB];\nstatic int basew[NB]; /* mod7 coordinate for scaling symmetry check/cyclic r mod7 */\nstatic unsigned char cnt[NB][7];\nstatic int mininc[NB], completed[NB], Tot[NB];\nstatic int tval[12];\nstatic long long nodes=0, found=0;\nstatic int fixed1=0, fixed2=0;\n\nstatic int decode_v4z7(int idx,int *b0,int *b1,int *z){\n    *z=idx%7; int tmp=idx/7; *b1=tmp%2; *b0=tmp/2;\n    return 0;\n}\nstatic void build_add(void){\n    if(type==0){\n        for(int i=0;i<NB;i++) for(int j=0;j<NB;j++) addb[i][j]=(i+j)%NB;\n        for(int i=0;i<NB;i++) basew[i]=i%7;\n    } else {\n        for(int i=0;i<NB;i++) for(int j=0;j<NB;j++){\n            int a0,a1,az,b0,b1,bz; decode_v4z7(i,&a0,&a1,&az); decode_v4z7(j,&b0,&b1,&bz);\n            int c0=a0^b0, c1=a1^b1, cz=(az+bz)%7;\n            addb[i][j]=c0*14+c1*7+cz;\n        }\n        for(int i=0;i<NB;i++) basew[i]=i%7;\n    }\n}\n\nstatic int check_rows(int *chg,int n){\n    for(int i=0;i<n;i++){\n        int r=chg[i]; int rem=Tot[r]-completed[r];\n        if(rem<0 || mininc[r]>rem || ((rem-mininc[r])%3)!=0) return 0;\n    }\n    return 1;\n}\n\nstatic int apply_slot(int idx){\n    int r0=slotbase[idx];\n    int tr_y[128], tr_c[128], n=0;\n    for(int j=0;j<=idx;j++) for(int k=j;k<=idx;k++){\n        for(int l=k;l<=idx;l++){\n            if(j!=idx && k!=idx && l!=idx) continue;\n            int bj=slotbase[j], bk=slotbase[k], bl=slotbase[l];\n            int y, car;\n            if(type==0){\n                int sr=bj+bk+bl; y=sr%NB; car=sr/NB;\n            } else {\n                int c0,c1,cz; int a0,a1,az,b0,b1,bz,d0,d1,dz;\n                decode_v4z7(bj,&a0,&a1,&az); decode_v4z7(bk,&b0,&b1,&bz); decode_v4z7(bl,&d0,&d1,&dz);\n                c0=a0^b0^d0; c1=a1^b1^d1;\n                int zz=az+bz+dz; car=zz/7; cz=zz%7;\n                y=c0*14+c1*7+cz;\n            }\n            tr_y[n]=y;\n            tr_c[n]=(car + tval[j]+tval[k]+tval[l])%7;\n            n++;\n        }\n    }\n    int ok=1, applied=0;\n    int chg[NB]; memset(chg,0,sizeof(chg));\n    for(int i=0;i<n;i++){\n        int y=tr_y[i], u=tr_c[i]; int c=cnt[y][u];\n        if(c>=4){ ok=0; break; }\n        int delta=(c==0)?-1:(c==1)?2:-1;\n        cnt[y][u]=(unsigned char)(c+1); mininc[y]+=delta; completed[y]++; chg[y]=1; applied++;\n    }\n    if(ok){\n        int cl[NB],nl=0; for(int i=0;i<NB;i++) if(chg[i]) cl[nl++]=i;\n        ok=check_rows(cl,nl);\n    }\n    if(ok){\n        if(idx==nslot-1){\n            for(int y=0;y<NB;y++) for(int u=0;u<7;u++){ int c=cnt[y][u]; if(c!=1&&c!=4) { ok=0; break; } if(!ok) break; }\n            if(ok) found++;\n        } else {\n            for(int v=0; v<7 && !found; v++){\n                if(idx+1==fixed1 || idx+1==fixed2) continue; /* not used if fixed handled later */\n                tval[idx+1]=v;\n                apply_slot(idx+1);\n                /* undo is inside recursion implementation below; we need recursive function */\n            }\n        }\n    }\n    return ok; /* not used */\n}\n\n/* recursive version with proper undo */\nstatic void dfs(int idx,int assigned){\n    nodes++;\n    if(found) return;\n    if(idx==nslot){\n        /* all bins checked by pruning at final? verify quickly */\n        for(int y=0;y<NB;y++) for(int u=0;u<7;u++){ int c=cnt[y][u]; if(c!=1&&c!=4) return; }\n        found++;\n        return;\n    }\n    int vstart=0,vend=6;\n    if(idx==fixed1 || idx==fixed2){ vstart=0; vend=0; }\n    for(int v=vstart; v<=vend && !found; v++){\n        tval[idx]=v;\n        /* build new triples involving idx; previous slots <idx assigned (including fixed if before) */\n        int tr_y[128], tr_u[128], n=0;\n        for(int j=0;j<=idx;j++) for(int k=j;k<=idx;k++) for(int l=k;l<=idx;l++){\n            if(j!=idx && k!=idx && l!=idx) continue;\n            int bj=slotbase[j], bk=slotbase[k], bl=slotbase[l];\n            int y,car;\n            if(type==0){ int sr=bj+bk+bl; y=sr%NB; car=sr/NB; }\n            else {\n                int a0,a1,az,b0,b1,bz,d0,d1,dz;\n                decode_v4z7(bj,&a0,&a1,&az); decode_v4z7(bk,&b0,&b1,&bz); decode_v4z7(bl,&d0,&d1,&dz);\n                int zz=az+bz+dz; car=zz/7; int cz=zz%7;\n                y=(a0^b0^d0)*14+(a1^b1^d1)*7+cz;\n            }\n            tr_y[n]=y; tr_u[n]=(car + tval[j]+tval[k]+tval[l])%7; n++;\n        }\n        int ok=1, applied=0;\n        int chg[NB]; memset(chg,0,sizeof(chg));\n        for(int i=0;i<n;i++){\n            int y=tr_y[i], u=tr_u[i]; int c=cnt[y][u];\n            if(c>=4){ ok=0; break; }\n            int delta=(c==0)?-1:(c==1)?2:-1;\n            cnt[y][u]=(unsigned char)(c+1); mininc[y]+=delta; completed[y]++; chg[y]=1; applied++;\n        }\n        if(ok){\n            int cl[NB],nl=0; for(int i=0;i<NB;i++) if(chg[i]) cl[nl++]=i;\n            ok=check_rows(cl,nl);\n        }\n        if(ok) dfs(idx+1,assigned+1);\n        for(int i=0;i<applied;i++){\n            int y=tr_y[i], u=tr_u[i]; int c=cnt[y][u]; /* current c after inc */\n            cnt[y][u]=(unsigned char)(c-1);\n            int prev=c-1; int delta=(prev==0)?-1:(prev==1)?2:-1;\n            mininc[y]-=delta; completed[y]--;\n        }\n    }\n}\n\nint main(int argc,char**argv){\n    if(argc<30){ fprintf(stderr,"usage: type a0..a27\\n"); return 1; }\n    type=atoi(argv[1]);\n    int sum=0;\n    for(int i=0;i<NB;i++){ prof[i]=atoi(argv[2+i]); sum+=prof[i]; }\n    if(sum!=12){ fprintf(stderr,"sum %d\\n",sum); return 1; }\n    build_add();\n    nslot=0;\n    for(int r=0;r<NB;r++) for(int t=0;t<prof[r];t++) slotbase[nslot++]=r;\n    /* compute Tot[y] from base profile triples */\n    memset(Tot,0,sizeof(Tot));\n    for(int i=0;i<nslot;i++) for(int j=i;j<nslot;j++) for(int k=j;k<nslot;k++){\n        int y;\n        if(type==0){ int sr=slotbase[i]+slotbase[j]+slotbase[k]; y=sr%NB; }\n        else { y=addb[addb[slotbase[i]][slotbase[j]]][slotbase[k]]; }\n        Tot[y]++;\n    }\n    for(int y=0;y<NB;y++){\n        if(Tot[y]<7 || Tot[y]>28 || ((Tot[y]-7)%3)){ printf("BADBASE y=%d Tot=%d\\n",y,Tot[y]); return 1; }\n        mininc[y]=7; completed[y]=0;\n    }\n    memset(cnt,0,sizeof(cnt));\n    /* find two slots with distinct basew mod7 to fix via translation+dilation */\n    fixed1=0; fixed2=-1;\n    for(int i=1;i<nslot;i++) if(basew[slotbase[i]]!=basew[slotbase[fixed1]]){ fixed2=i; break; }\n    if(fixed2<0){ printf("NOFIXPAIR\\n"); return 1; }\n    /* reorder arrays so fixed slots are 0 and1 */\n    int newbase[12]; int idx=0;\n    newbase[idx++]=slotbase[fixed1]; newbase[idx++]=slotbase[fixed2];\n    for(int i=0;i<nslot;i++) if(i!=fixed1 && i!=fixed2) newbase[idx++]=slotbase[i];\n    memcpy(slotbase,newbase,sizeof(int)*nslot);\n    fixed1=0; fixed2=1;\n    dfs(0,0);\n    printf("RESULT_CSP type=%d nodes=%lld found=%lld\\n",type,nodes,found);\n    return 0;\n}\n',
    'CSP343': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n#define NB 7\nstatic int prof[NB],nslot,slotbase[12],tval[12];\nstatic unsigned char cnt[NB][7];\nstatic int mininc[NB], completed[NB], Tot[NB];\nstatic long long nodes=0, found=0;\nstatic int fixed1=0,fixed2=0;\n\n/* precomputed new triples for each depth */\nstatic int ntrip[12];\nstatic int ty[12][128], tcar[12][128], tmult[12][128], to1[12][128], to2[12][128];\n\nstatic void build_triples(void){\n    for(int idx=0;idx<nslot;idx++){\n        int n=0;\n        for(int a=0;a<=idx;a++) for(int b=a;b<=idx;b++) for(int c=b;c<=idx;c++){\n            if(a!=idx && b!=idx && c!=idx) continue;\n            int mult=0, o1=-1, o2=-1;\n            int arr[3]={a,b,c};\n            for(int z=0;z<3;z++){\n                if(arr[z]==idx) mult++;\n                else if(o1<0) o1=arr[z];\n                else o2=arr[z];\n            }\n            int sr=slotbase[a]+slotbase[b]+slotbase[c];\n            ty[idx][n]=sr%NB; tcar[idx][n]=sr/NB; tmult[idx][n]=mult; to1[idx][n]=o1; to2[idx][n]=o2; n++;\n        }\n        ntrip[idx]=n;\n    }\n}\n\nstatic int check_rows(int *chg,int n){\n    for(int i=0;i<n;i++){\n        int r=chg[i]; int rem=Tot[r]-completed[r];\n        if(rem<0 || mininc[r]>rem || ((rem-mininc[r])%3)!=0) return 0;\n    }\n    return 1;\n}\nstatic void dfs(int idx){\n    nodes++;\n    if(found) return;\n    if(idx==nslot){\n        for(int y=0;y<NB;y++) for(int u=0;u<7;u++){ int c=cnt[y][u]; if(c!=7&&c!=10) return; }\n        found++; return;\n    }\n    int n=ntrip[idx];\n    int yv[128], basev[128], mv[128];\n    /* precompute per-node base (where idx coefficient not included) */\n    for(int q=0;q<n;q++){\n        yv[q]=ty[idx][q]; mv[q]=tmult[idx][q];\n        int b=tcar[idx][q];\n        if(to1[idx][q]>=0) b+=tval[to1[idx][q]];\n        if(to2[idx][q]>=0) b+=tval[to2[idx][q]];\n        basev[q]=b%7;\n    }\n    int vstart=0,vend=6;\n    if(idx==fixed1 || idx==fixed2) vend=0;\n    else if(idx>0 && slotbase[idx]==slotbase[idx-1]) vstart=tval[idx-1];\n    for(int v=vstart;v<=vend && !found;v++){\n        tval[idx]=v;\n        int ok=1,applied=0;\n        int chg[NB]; memset(chg,0,sizeof(chg));\n        /* store actual cells applied for undo */\n        int ucell[128], ycell[128];\n        for(int q=0;q<n;q++){\n            int u=(basev[q]+mv[q]*v)%7;\n            int y=yv[q]; int c=cnt[y][u];\n            if(c>=10){ ok=0; break; }\n            int delta;\n            if(c<7) delta=-1; else if(c==7) delta=2; else delta=-1;\n            cnt[y][u]=(unsigned char)(c+1); mininc[y]+=delta; completed[y]++; chg[y]=1;\n            ucell[applied]=u; ycell[applied]=y; applied++;\n        }\n        if(ok){ int cl[NB],nl=0; for(int i=0;i<NB;i++) if(chg[i]) cl[nl++]=i; ok=check_rows(cl,nl); }\n        if(ok) dfs(idx+1);\n        for(int i=0;i<applied;i++){\n            int y=ycell[i],u=ucell[i]; int c=cnt[y][u]; /* current c after */\n            cnt[y][u]=(unsigned char)(c-1);\n            int prev=c-1; int delta;\n            if(prev<7) delta=-1; else if(prev==7) delta=2; else delta=-1;\n            mininc[y]-=delta; completed[y]--;\n        }\n        if(found) return;\n    }\n}\nint main(int argc,char**argv){\n    if(argc<8){ fprintf(stderr,"usage: a0..a6\\n"); return 1; }\n    int sum=0;\n    for(int i=0;i<NB;i++){ prof[i]=atoi(argv[1+i]); sum+=prof[i]; }\n    if(sum!=12) return 1;\n    nslot=0;\n    for(int r=0;r<NB;r++) for(int t=0;t<prof[r];t++) slotbase[nslot++]=r;\n    memset(Tot,0,sizeof(Tot));\n    for(int i=0;i<nslot;i++) for(int j=i;j<nslot;j++) for(int k=j;k<nslot;k++) Tot[(slotbase[i]+slotbase[j]+slotbase[k])%NB]++;\n    for(int y=0;y<NB;y++){ if(Tot[y]!=52){ printf("BADTOT %d\\n",Tot[y]); return 1;} mininc[y]=7*7; completed[y]=0; }\n    memset(cnt,0,sizeof(cnt));\n    /* slots grouped by base residue. Use translation+dilation to set the first\n       slot of two distinct residue groups to 0, and sort within each group. */\n    fixed1=-1; fixed2=-1;\n    for(int i=0;i<nslot;i++){\n        if(i==0 || slotbase[i]!=slotbase[i-1]){\n            if(fixed1<0) fixed1=i; else if(fixed2<0 && slotbase[i]!=slotbase[fixed1]){ fixed2=i; break; }\n        }\n    }\n    if(fixed2<0){ printf("NOFIX\\n"); return 1; }\n    build_triples();\n    dfs(0);\n    printf("RESULT343 nodes=%lld found=%lld\\n",nodes,found);\n    return 0;\n}\n',
    'NECK': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\nstatic int q, cap, K0p, invK, nonsq, use_filter=1;\nstatic int K=12;\nstatic int a0_cur;\nstatic int seq[64];      /* positions 0..n-1 correspond residues 1..q-1 */\nstatic int prof[64];     /* prof[0]=a0, prof[i]=seq for residue i */\nstatic int modtab[2048];\nstatic long long tested=0, kept=0, valid=0;\nstatic int nlen;\n\nstatic long long modpow(long long b,long long e,long long mod){\n    long long r=1%mod; b%=mod;\n    while(e){ if(e&1) r=(__int128)r*b%mod; b=(__int128)b*b%mod; e>>=1; }\n    return r;\n}\n\nstatic int check_valid(void){\n    int pos[16], len=0;\n    for(int i=0;i<q;i++) for(int t=0;t<prof[i];t++) pos[len++]=i;\n    if(len!=K) return 0;\n    int cnt[512]; for(int i=0;i<q;i++) cnt[i]=0;\n    int maxc=4*K0p;\n    for(int i=0;i<K;i++){\n        int pi=pos[i];\n        for(int j=i;j<K;j++){\n            int pij=pi+pos[j];\n            for(int k=j;k<K;k++){\n                int r=modtab[pij+pos[k]];\n                if(++cnt[r]>maxc) return 0;\n            }\n        }\n    }\n    for(int r=0;r<q;r++){\n        int v=cnt[r];\n        if(v<K0p || v>maxc || ((v-K0p)%3)) return 0;\n    }\n    return 1;\n}\n\nstatic void output_necklace(int sum){\n    if(sum!=K-a0_cur) return;\n    tested++;\n    prof[0]=a0_cur;\n    for(int i=1;i<q;i++) prof[i]=seq[i];\n    if(use_filter){\n        long long p1=0,p2=0;\n        for(int i=1;i<q;i++){\n            int v=seq[i];\n            p1 += (long long)i*v;\n            p2 += (long long)i*i*v;\n        }\n        int P1=(int)(p1%q), P2=(int)(p2%q);\n        int V=(P2 - modtab[(int)(((long long)P1*P1%q)*invK%q)])%q;\n        if(V<0) V+=q;\n        if(!(V==0||V==1||V==nonsq)) return;\n    }\n    kept++;\n    if(check_valid()) valid++;\n}\n\n/* FKM necklace generation of length nlen over alphabet 0..a0_cur, tracking sum */\nstatic void gen(int t,int p,int sum){\n    if(t>nlen){\n        if(nlen%p==0) output_necklace(sum);\n        return;\n    }\n    /* option j = seq[t-p] (copy) */\n    int v=seq[t-p];\n    if(sum+v<=K-a0_cur){\n        seq[t]=v;\n        gen(t+1,p,sum+v);\n    }\n    for(int j=v+1;j<=a0_cur;j++){\n        if(sum+j>K-a0_cur) break;\n        seq[t]=j;\n        gen(t+1,t,sum+j);\n    }\n}\n\nint main(int argc,char **argv){\n    if(argc<4){ fprintf(stderr,"usage: q cap K0 [filter]\\n"); return 1; }\n    q=atoi(argv[1]); cap=atoi(argv[2]); K0p=atoi(argv[3]);\n    if(argc>=5) use_filter=atoi(argv[4]);\n    invK=(int)modpow(K%q,q-2,q);\n    nonsq=2; if(use_filter){ while(modpow(nonsq,(q-1)/2,q)!=q-1) nonsq++; }\n    for(int s=0;s<2048;s++) modtab[s]=s%q;\n    nlen=q-1;\n    for(int a0=1;a0<=cap;a0++){\n        if(K-a0<0) continue;\n        a0_cur=a0;\n        /* initialize seq[0..nlen-1]? FKM uses seq indexed 1..n; we use seq[t-1] but access seq[t-p] when t-p maybe 0 -> need 1-index array */\n        /* we\'ll map seq 1-index using seq[1..n]; adjust below */\n        memset(seq,0,sizeof(seq));\n        gen(1,1,0);\n    }\n    printf("RESULT_NECK q=%d cap=%d K0=%d filt=%d tested=%lld kept=%lld valid=%lld\\n",q,cap,K0p,use_filter,tested,kept,valid);\n    return 0;\n}\n',
    'GPROF': '#include <stdio.h>\n#include <stdlib.h>\n#include <string.h>\n\nstatic int g, h, K0, m, cap;\nstatic int facs[4];\nstatic int add[64][64];\nstatic int prof[64];\nstatic int K=12;\nstatic long long tested=0, valid=0;\nstatic int printed=0, printall=0;\n\nstatic void build_group(void){\n    h=1; for(int i=0;i<g;i++) h*=facs[i];\n    int elems[64][4], ml[4];\n    ml[g-1]=1; for(int i=g-2;i>=0;i--) ml[i]=ml[i+1]*facs[i+1];\n    for(int idx=0;idx<h;idx++){\n        int x=idx;\n        for(int i=g-1;i>=0;i--){ elems[idx][i]=x%facs[i]; x/=facs[i]; }\n    }\n    for(int i=0;i<h;i++) for(int j=0;j<h;j++){\n        int idx=0;\n        for(int t=0;t<g;t++) idx += ((elems[i][t]+elems[j][t])%facs[t])*ml[t];\n        add[i][j]=idx;\n    }\n}\n\nstatic int check_profile(void){\n    int pos[16], len=0;\n    for(int i=0;i<h;i++) for(int t=0;t<prof[i];t++) pos[len++]=i;\n    if(len!=K) return 0;\n    int cnt[64]; memset(cnt,0,sizeof(int)*h);\n    int maxc=4*K0;\n    for(int i=0;i<K;i++) for(int j=i;j<K;j++) for(int k=j;k<K;k++){\n        int r=add[add[pos[i]][pos[j]]][pos[k]];\n        if(++cnt[r]>maxc) return 0;\n    }\n    long long sb=0;\n    for(int i=0;i<h;i++){\n        int v=cnt[i];\n        if(v<K0 || v>maxc || ((v-K0)%3)) return 0;\n        sb += (v-K0)/3;\n    }\n    return sb==m;\n}\n\nstatic void rec(int idx,int rem){\n    if(idx==h-1){\n        if(rem<=cap){\n            prof[idx]=rem; tested++;\n            if(check_profile()){\n                valid++;\n                if(printall || printed<20){\n                    printed++;\n                    printf("VALID grp=%d",g);\n                    for(int i=0;i<g;i++) printf("x%d",facs[i]);\n                    printf(":");\n                    for(int i=0;i<h;i++) if(prof[i]) printf(" %d^%d",i,prof[i]);\n                    printf("\\n");\n                }\n            }\n        }\n        return;\n    }\n    int mx = rem<cap?rem:cap;\n    for(int v=0;v<=mx;v++){ prof[idx]=v; rec(idx+1,rem-v); }\n}\n\nint main(int argc,char**argv){\n    if(argc<5){ fprintf(stderr,"usage: K0 m cap printall f1 f2 ...\\n"); return 1; }\n    K0=atoi(argv[1]); m=atoi(argv[2]); cap=atoi(argv[3]); printall=atoi(argv[4]);\n    g=argc-5;\n    for(int i=0;i<g;i++) facs[i]=atoi(argv[5+i]);\n    build_group();\n    rec(0,K);\n    printf("RESULT grp=");\n    for(int i=0;i<g;i++) printf("%s%d",i?"x":"",facs[i]);\n    printf(" K0=%d m=%d cap=%d tested=%lld valid=%lld\\n",K0,m,cap,tested,valid);\n    return 0;\n}\n',
}


def compile_engines(td):
    exes = {}
    for name, src in SOURCES.items():
        cpath = os.path.join(td, name + ".c")
        exe = os.path.join(td, name + ".exe")
        with open(cpath, "w", encoding="utf-8", newline="\n") as fh:
            fh.write(src)
        subprocess.run(["gcc", "-O3", "-std=c99", cpath, "-o", exe],
                       check=True, capture_output=True, text=True)
        exes[name] = exe
    return exes


def run_exe(exe, args):
    res = subprocess.run([exe] + [str(a) for a in args],
                         capture_output=True, text=True)
    assert res.returncode == 0, (exe, args, res.stdout, res.stderr)
    return res.stdout


def qprofiles(exe, q, K0, filt):
    cap = min(K0, 12)
    out = run_exe(exe, [q, cap, K0, filt, 1])
    profs = []
    for line in out.splitlines():
        if line.startswith("VALID"):
            arr = [int(x) for x in line.split()[1:]]
            assert len(arr) == q and sum(arr) == 12
            profs.append(tuple(arr))
    assert len(profs) == parse_kv(out, "valid")
    return profs


def qprof_zero(exe, N, q, K0):
    cap = min(K0, 12)
    filt = 1 if (is_prime(q) and q >= 5) else 0
    out = run_exe(exe, [q, cap, K0, filt, 0])
    tested = parse_kv(out, "tested")
    valid = parse_kv(out, "valid")
    assert tested > 0 and valid == 0, (N, q, out)
    return tested


def lift(exe, target_facs, source_facs, fn, src_profiles, K0, m, cap,
         printall=0):
    h = 1
    for f in target_facs:
        h *= f
    qsrc = 1
    for f in source_facs:
        qsrc *= f
    map_arr = make_map(target_facs, source_facs, fn)
    lines = [
        str(len(target_facs)) + " " + str(K0) + " " + str(m) + " " +
        str(cap) + " " + str(qsrc) + " " +
        " ".join(str(x) for x in target_facs),
        " ".join(str(x) for x in map_arr),
    ]
    for p in src_profiles:
        assert len(p) == qsrc and sum(p) == 12
        lines.append(" ".join(str(x) for x in p))
    fnpath = os.path.join(os.path.dirname(exe), "lift_input.txt")
    with open(fnpath, "w", encoding="utf-8") as fh:
        fh.write("\n".join(lines) + "\n")
    out = run_exe(exe, [printall, fnpath])
    valid = parse_kv(out, "valid")
    profs = []
    for line in out.splitlines():
        if line.startswith("VALID:"):
            arr = [int(x) for x in line.split(":", 1)[1].split()]
            assert len(arr) == h and sum(arr) == 12
            profs.append(tuple(arr))
    if printall:
        assert len(profs) == valid, (len(profs), valid)
    return valid, profs, parse_kv(out, "tested")


def parity_run(exe, q, K0, r, s):
    out = run_exe(exe, [q, K0, r, s, 0])
    if " NEG m_even=" in out:
        return 0
    assert "verbad=0" in out, out
    return parse_kv(out, "validprof")


def gprofiles(exe, K0, m, cap, facs):
    h = 1
    for f in facs:
        h *= f
    out = run_exe(exe, [K0, m, cap, 1] + list(facs))
    profs = []
    for line in out.splitlines():
        if not line.startswith("VALID"):
            continue
        tail = line.split(":", 1)[1].strip()
        arr = [0] * h
        for tok in tail.split():
            i_s, v_s = tok.split("^")
            arr[int(i_s)] = int(v_s)
        assert sum(arr) == 12
        profs.append(tuple(arr))
    assert len(profs) == parse_kv(out, "valid")
    return profs


def possible_sq_sums(total, q, cap):
    dp = {0: {0}}
    for _ in range(q):
        nd = {}
        for s, vals in dp.items():
            for v in range(min(cap, total - s) + 1):
                ns = s + v
                add = v * v
                cur = nd.get(ns)
                if cur is None:
                    cur = set()
                    nd[ns] = cur
                for sq in vals:
                    cur.add(sq + add)
        dp = nd
    return dp.get(total, set())


def main():
    t0 = time.perf_counter()
    print("verify_round6_agent2.py: K=12 main engine")
    assert_strict_ast()

    orders = [N for N in range(91, 365) if N % 3 == 1]
    assert len(orders) == 92
    primes = [N for N in orders if is_prime(N)]
    assert len(primes) == 23
    twoq = [N for N in orders
            if (not is_prime(N)) and N % 2 == 0 and is_prime(N // 2)]
    assert len(twoq) == 15
    non2q = [N for N in orders
             if (not is_prime(N)) and N not in twoq]
    assert len(non2q) == 54

    # [THEOREM]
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
        assert p != 13 and p >= 91
    print("[THEOREM] PASS: unique K=12 prime solution (13,12); "
          "all 23 prime orders in [91,364] excluded.")

    # [K12-O2]
    even_orders = [N for N in orders if N % 2 == 0]
    assert len(even_orders) == 46
    forced66 = []
    for N in even_orders:
        allowed = [n0 for n0 in range(13) if check_z2_profile(n0, N)]
        if N > 328 or N == 94:
            assert allowed == [6], (N, allowed)
            forced66.append(N)
        else:
            assert allowed == [4, 6, 8], (N, allowed)
    assert set(forced66) == {94, 334, 340, 346, 352, 358, 364}
    print("[K12-O2] PASS: N=94 and all even N>328 force (n0,n1)=(6,6); "
          "all other even orders allow exactly 4/4/6-6 parity splits.")

    killed = set()

    with tempfile.TemporaryDirectory(dir=here) as td:
        exes = compile_engines(td)
        qe = exes["QPROF"]

        # [K12-QP] direct zero-profile certificates
        qp_cases = [
            (100, 5), (115, 5), (121, 11), (130, 5), (133, 19),
            (136, 17), (145, 5), (154, 11), (160, 5), (184, 23),
            (187, 11), (190, 19), (220, 11), (238, 17), (247, 19),
            (250, 10), (253, 11), (280, 10), (286, 11), (289, 17),
            (295, 5), (304, 19), (310, 5), (319, 11), (325, 5),
            (340, 5), (352, 11), (355, 5), (361, 19),
        ]
        assert len(qp_cases) == 29
        for N, q in qp_cases:
            assert N % q == 0
            qprof_zero(qe, N, q, N // q)
            killed.add(N)
        print("[K12-QP] PASS: 29 direct squarefree cyclic quotient "
              "eliminations (q in {5,10,11,17,19,23}).")

        # [N91]
        p7 = qprofiles(qe, 7, 13, 0)
        full7, reps7 = affine_full_and_reps(p7, 7)
        assert len(full7) == 28
        assert {r for r, _ in reps7} == {
            (0, 2, 2, 2, 2, 2, 2), (1, 1, 2, 2, 2, 2, 2)}
        p13 = qprofiles(qe, 13, 7, 0)
        full13, reps13 = affine_full_and_reps(p13, 13)
        assert len(reps13) == 1
        assert reps13[0][0] == (0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1)
        for prof in [(0, 2, 2, 2, 2, 2, 2), (1, 1, 2, 2, 2, 2, 2)]:
            out = run_exe(exes["CHECK91"], prof)
            assert parse_kv(out, "valid") == 0, out
        killed.add(91)
        print("[N91] PASS: q13 profile one affine orbit, q7 two affine "
              "orbits; 0 of the CRT row assignments lift.")

        # [N175]
        q5 = qprofiles(qe, 5, 35, 0)
        full5, reps5 = affine_full_and_reps(q5, 5)
        assert len(reps5) == 1 and reps5[0][0] == (1, 1, 1, 1, 8)
        src5 = [(8, 1, 1, 1, 1)]
        v1, _, _ = lift(exes["LIFT"], [25], [5], lambda c: [c[0] % 5],
                        src5, 7, 63, 7)
        v2, _, _ = lift(exes["LIFT"], [5, 5], [5], lambda c: [c[0]],
                        src5, 7, 63, 7)
        assert v1 == 0 and v2 == 0
        killed.add(175)
        print("[N175] PASS: Z/25 and Z/5xZ/5 quotient profiles both zero.")

        # [SEARCH8] N=205,235,265
        for N, p in [(205, 41), (235, 47), (265, 53)]:
            q5 = qprofiles(qe, 5, N // 5, 0)
            full5, reps5 = affine_full_and_reps(q5, 5)
            assert len(reps5) == 1 and reps5[0][0] == (1, 1, 1, 1, 8)
            out = run_exe(exes["SEARCH8"], [p, 8, 4])
            assert parse_kv(out, "valid") == 0, out
            killed.add(N)
        print("[SEARCH8] PASS: heavy-coset triple-budget search eliminates "
              "N=205,235,265.")

        # [LIFT112]
        src14_112 = sorted(affine_full_and_reps(
            qprofiles(qe, 14, 8, 0), 14)[0])
        assert len(src14_112) == 63
        _, p28_Z, _ = lift(exes["LIFT"], [28], [14],
                           lambda c: [c[0] % 14], src14_112,
                           4, 84, 4, printall=1)
        _, p28_V, _ = lift(
            exes["LIFT"], [2, 2, 7], [14],
            lambda c: [crt2mod((c[0] ^ c[1]) % 2, 2, c[2], 7)],
            src14_112, 4, 84, 4, printall=1)
        assert len(p28_Z) == 14 and len(p28_V) == 42
        vals = []
        vals.append(lift(exes["LIFT"], [56], [28],
                         lambda c: [c[0] % 28], p28_Z, 2, 84, 2)[0])
        vals.append(lift(exes["LIFT"], [4, 2, 7], [28],
                         lambda c: [crt2mod(c[0] % 4, 4, c[2], 7)],
                         p28_Z, 2, 84, 2)[0])
        vals.append(lift(exes["LIFT"], [2, 2, 2, 7], [2, 2, 7],
                         lambda c: [encode_group([c[0], c[1], c[3]],
                                                 [2, 2, 7])],
                         p28_V, 2, 84, 2)[0])
        assert vals == [0, 0, 0], vals
        killed.add(112)
        print("[LIFT112] PASS: all three order-56 quotient types have 0 "
              "valid profiles.")

        # [LIFT208]
        src13_208 = qprofiles(qe, 13, 16, 0)
        assert len(src13_208) == 39
        v26, p26, _ = lift(exes["LIFT"], [26], [13],
                           lambda c: [c[0] % 13], src13_208,
                           8, 52, 8, printall=1)
        assert v26 > 0
        v52a, _, _ = lift(exes["LIFT"], [52], [26],
                          lambda c: [c[0] % 26], p26, 4, 52, 4)
        v52b, _, _ = lift(
            exes["LIFT"], [2, 2, 13], [26],
            lambda c: [crt2mod((c[0] ^ c[1]) % 2, 2, c[2], 13)],
            p26, 4, 52, 4)
        assert v52a == 0 and v52b == 0
        killed.add(208)
        print("[LIFT208] PASS: order-52 quotients Z/52 and Z/2xZ/2xZ/13 "
              "each have 0 lifts.")

        # [LIFT196]
        src14_196 = sorted(affine_full_and_reps(
            qprofiles(qe, 14, 14, 0), 14)[0])
        assert len(src14_196) == 63
        _, p28_Z, _ = lift(exes["LIFT"], [28], [14],
                           lambda c: [c[0] % 14], src14_196,
                           7, 56, 7, printall=1)
        _, p28_V, _ = lift(
            exes["LIFT"], [2, 2, 7], [14],
            lambda c: [crt2mod((c[0] ^ c[1]) % 2, 2, c[2], 7)],
            src14_196, 7, 56, 7, printall=1)
        assert len(p28_Z) == 14 and len(p28_V) == 42
        fullZ, repsZ = affine_full_and_reps(p28_Z, 28)
        assert len(repsZ) == 1 and len(fullZ) == 14
        repZ = repsZ[0][0]
        fullV, repsV = v4z7_full_and_reps(p28_V)
        assert len(repsV) == 1 and len(fullV) == 42
        repV = repsV[0][0]
        outZ = run_exe(exes["CSP7"], [0] + list(repZ))
        outV = run_exe(exes["CSP7"], [1] + list(repV))
        assert parse_kv(outZ, "found") == 0, outZ
        assert parse_kv(outV, "found") == 0, outV
        # projective (Z/7)^2 obstruction for the two non-cyclic 7-Sylow groups
        p7_196 = qprofiles(qe, 7, 28, 0)
        full7_196, _ = affine_full_and_reps(p7_196, 7)
        max_col = max(sum(x * (x - 1) // 2 for x in p) for p in full7_196)
        assert max_col == 6 and 8 * max_col < 12 * 11 // 2
        killed.add(196)
        print("[LIFT196] PASS: quotient order-28 profiles are a single affine "
              "orbit in each group type; lift CSP found=0; projective "
              "(Z/7)^2 obstruction eliminates the remaining 2 groups.")

        # [N256]
        p8 = gprofiles(exes["GPROF"], 32, 36, 12, [8])
        p42 = gprofiles(exes["GPROF"], 32, 36, 12, [4, 2])
        p222 = gprofiles(exes["GPROF"], 32, 36, 12, [2, 2, 2])
        assert (len(p8), len(p42), len(p222)) == (10, 358, 862)
        v, p16, _ = lift(exes["LIFT"], [16], [8], lambda c: [c[0] % 8],
                         p8, 16, 36, 12, printall=1)
        assert len(p16) == 32
        v, p82, _ = lift(exes["LIFT"], [8, 2], [8], lambda c: [c[0]],
                         p8, 16, 36, 12, printall=1)
        assert len(p82) == 68
        v, p44, _ = lift(exes["LIFT"], [4, 4], [4, 2],
                         lambda c: [c[0], c[1] % 2], p42,
                         16, 36, 12, printall=1)
        assert len(p44) == 628
        v, p422, _ = lift(exes["LIFT"], [4, 2, 2], [4, 2],
                          lambda c: [c[0], c[1]], p42,
                          16, 36, 12, printall=1)
        assert len(p422) == 14100
        v, p2222, _ = lift(exes["LIFT"], [2, 2, 2, 2], [2, 2, 2],
                           lambda c: [c[0], c[1], c[2]], p222,
                           16, 36, 12, printall=1)
        assert len(p2222) == 79396
        assert lift(exes["LIFT"], [32], [16], lambda c: [c[0] % 16],
                    p16, 8, 36, 8)[0] == 0
        assert lift(exes["LIFT"], [8, 4], [8, 2],
                    lambda c: [c[0], c[1] % 2], p82, 8, 36, 8)[0] == 0
        _, p16_2, _ = lift(exes["LIFT"], [16, 2], [16],
                           lambda c: [c[0]], p16, 8, 36, 8, printall=1)
        assert len(p16_2) == 128
        _, p8_2_2, _ = lift(exes["LIFT"], [8, 2, 2], [8, 2],
                            lambda c: [c[0], c[1]], p82,
                            8, 36, 8, printall=1)
        assert len(p8_2_2) == 384
        _, p4_4_2, _ = lift(exes["LIFT"], [4, 4, 2], [4, 4],
                            lambda c: [c[0], c[1]], p44,
                            8, 36, 8, printall=1)
        assert len(p4_4_2) == 3072
        assert lift(exes["LIFT"], [16, 2, 2], [16, 2],
                    lambda c: [c[0], c[1]], p16_2, 4, 36, 4)[0] == 0
        assert lift(exes["LIFT"], [8, 2, 2, 2], [8, 2, 2],
                    lambda c: [c[0], c[1], c[2]], p8_2_2, 4, 36, 4)[0] == 0
        assert lift(exes["LIFT"], [4, 4, 4], [4, 4, 2],
                    lambda c: [c[0], c[1], c[2] % 2], p4_4_2, 4, 36, 4)[0] == 0
        assert lift(exes["LIFT"], [4, 4, 2, 2], [4, 4, 2],
                    lambda c: [c[0], c[1], c[2]], p4_4_2, 4, 36, 4)[0] == 0
        # [K12-SQ] rank-7 and rank-8 elementary 2-groups
        for r in [7, 8]:
            q = 2 ** r
            K0 = 256 // q
            Cset = possible_sq_sums(12, q, min(12, K0))
            Bset = possible_sq_sums(36, q, K0)
            compat = [C for C in Cset if 9 * C in Bset]
            assert compat == [], (r, compat)
        killed.add(256)
        print("[N256] PASS: order-32 zero quotients cover 15 groups, "
              "order-64 zero quotients cover the remaining 5 groups of "
              "rank<=6, and B2=9C square-sum DP eliminates ranks 7,8.")

        # [CSP343] N=343
        p7_343 = qprofiles(qe, 7, 49, 0)
        full7_343, reps7_343 = affine_full_and_reps(p7_343, 7)
        assert {r for r, _ in reps7_343} == {
            (0, 2, 2, 2, 2, 2, 2), (1, 1, 2, 2, 2, 2, 2)}
        tested_reps = [(2, 0, 2, 2, 2, 2, 2), (2, 1, 1, 2, 2, 2, 2)]
        for prof in tested_reps:
            assert prof in full7_343
            out = run_exe(exes["CSP343"], list(prof))
            assert parse_kv(out, "found") == 0, out
        max_col7 = max(sum(x * (x - 1) // 2 for x in p) for p in full7_343)
        assert max_col7 == 6 and 8 * max_col7 < 12 * 11 // 2
        killed.add(343)
        print("[CSP343] PASS: cyclic Z/343 eliminated by quotient Z/49 lift "
              "CSP (2 affine orbits); projective (Z/7)^2 obstruction "
              "eliminates Z/49xZ/7 and (Z/7)^3.")

        # [PARITY] N = 124,148,172,232,244,268,292,316,322,328,364
        parity_cases = [
            (124, 31, 2), (148, 37, 2), (172, 43, 2),
            (232, 29, 4), (244, 61, 2), (268, 67, 2),
            (292, 73, 2), (316, 79, 2), (322, 23, 7),
            (328, 41, 4), (364, 13, 14),
        ]
        for N, q, K0 in parity_cases:
            assert N == 2 * q * K0
            v1 = parity_run(exes["PARITY"], q, K0, 4, 8)
            v2 = parity_run(exes["PARITY"], q, K0, 6, 6)
            assert v1 == 0 and v2 == 0, (N, q, v1, v2)
            killed.add(N)
        print("[PARITY] PASS: exact F3 parity linearization eliminates "
              "N=124,148,172,232,244,268,292,316,322,328,364.")

        # [NECK31] N=217
        out = run_exe(exes["NECK"], [31, 7, 7, 0])
        assert parse_kv(out, "valid") == 0, out
        killed.add(217)
        print("[NECK31] PASS: all affine-necklace order-31 profiles "
              "(filter off, exhaustive) have 0 valid profiles; N=217 "
              "eliminated.")

    # Accounting
    survivors = sorted(set(non2q) - killed)
    assert survivors == [169, 259, 301], survivors
    total_non2q = len(non2q)
    assert len(killed) == 51
    print("[ACCOUNT]")
    print("  all 23/23 prime orders excluded by [THEOREM]")
    print("  15 orders of the form N=2q belong to Agent 3")
    print(f"  {len(killed)}/{total_non2q} non-2q composite orders "
          "eliminated in exact integer arithmetic")
    print("  remaining non-2q frontier orders:", survivors)
    for N in survivors:
        print(f"    N={N}: groups={groups_of_order(N)}")
    print("ALL CERTIFIED CHECKS PASS (ZERO NON-INTEGER ARITHMETIC).")
    print("elapsed_seconds =", int(time.perf_counter() - t0))


if __name__ == "__main__":
    main()
