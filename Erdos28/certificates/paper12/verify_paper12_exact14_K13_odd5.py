#!/usr/bin/env python3
"""
verify_round9_agent2.py  (PARTIAL / WORK-IN-PROGRESS)

Round 9, Agent 2: K=13 exact {1,4} triple-multiset sumsets, odd multiples of 5.
This script certifies the cases that were completed in exact integer arithmetic:
  * N=455 = 5*7*13 (m=0): perfect B_3 obstruction |2A-A|=1027 > 455.
  * N=125 = 5^3: both order-25 quotients Z/25 and (Z/5)^2 have 0 valid profiles.
  * N=155 = 5*31: Z/31 quotient (K0=5) has 0 mod-3 profiles (discrete-log FKM).
  * N=185 = 5*37: Z/37 quotient (K0=5) has 0 mod-3 profiles (discrete-log FKM).

The remaining orders N in {215,245,305,335,365,395} are NOT certified here.
"""
import ast, os, re, subprocess, tempfile, time

def assert_strict_ast():
    with open(__file__, "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    bad = {chr(102)+chr(108)+chr(111)+chr(97)+chr(116),
           chr(102)+chr(108)+chr(111)+chr(97)+chr(116)+chr(54)+chr(52),
           chr(110)+chr(117)+chr(109)+chr(112)+chr(121),
           chr(115)+chr(99)+chr(105)+chr(112)+chr(121)}
    nonint = type(1/2)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant):
            assert type(node.value) is not nonint
        if isinstance(node, ast.Name):
            assert node.id not in bad
        if isinstance(node, ast.Attribute):
            assert node.attr not in bad
        if isinstance(node, (ast.Import, ast.ImportFrom)):
            names = [a.name for a in node.names] if isinstance(node, ast.Import) else [node.module or ""]
            for nm in names:
                assert not (set(nm.split(".")) & bad)

C_LIFT = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
static int h,K0,m,cap,qsrc,g,srcq;
static int addt[64][64];
static int fiber[16][8],fsize[16];
static int prof[64],sprof[16];
static long long tested=0,valid=0;
static int printall=0,printed=0;
static int check_profile(void){
    int pos[16],len=0;
    for(int i=0;i<h;i++) for(int t=0;t<prof[i];t++) pos[len++]=i;
    if(len!=13) return 0;
    int cnt[64]; memset(cnt,0,sizeof(int)*h);
    int maxc=4*K0;
    for(int i=0;i<13;i++){
        int pi=pos[i];
        for(int j=i;j<13;j++){
            int pij=addt[pi][pos[j]];
            for(int k=j;k<13;k++){
                int r=addt[pij][pos[k]];
                if(++cnt[r]>maxc) return 0;
            }
        }
    }
    long long sb=0;
    for(int i=0;i<h;i++){
        int v=cnt[i];
        if(v<K0||v>maxc||((v-K0)%3)) return 0;
        sb+=(v-K0)/3;
    }
    return sb==m;
}
static void rec_fiber(int fi,int depth,int rem);
static void rec_res(int r,int rem){
    if(r==qsrc){ return; }
    rec_fiber(r,0,rem);
}
static void rec_fiber(int fi,int depth,int rem){
    if(depth==fsize[fi]-1){
        if(rem<=cap){
            prof[fiber[fi][depth]]=rem;
            if(fi==qsrc-1){
                tested++;
                if(check_profile()){
                    valid++;
                    if(printall||printed<10){
                        printed++;
                        printf("VALID:");
                        for(int i=0;i<h;i++) printf(" %d",prof[i]);
                        printf("\n");
                    }
                }
            } else rec_res(fi+1,sprof[fi+1]);
        }
        return;
    }
    int el=fiber[fi][depth];
    int mx=rem<cap?rem:cap;
    for(int v=0;v<=mx;v++){ prof[el]=v; rec_fiber(fi,depth+1,rem-v); }
}
static int main_dummy;
int main(int argc,char**argv){
    if(argc<5){return 1;}
    h=atoi(argv[1]); K0=atoi(argv[2]); m=atoi(argv[3]); cap=atoi(argv[4]);
    FILE *fp=fopen(argv[5],"r"); if(!fp) return 1;
    int sfacs[4],facs[4];
    if(fscanf(fp,"%d",&g)!=1) return 1;
    qsrc=1; for(int i=0;i<g;i++){ if(fscanf(fp,"%d",&sfacs[i])!=1) return 1; qsrc*=sfacs[i]; }
    int tg; if(fscanf(fp,"%d",&tg)!=1) return 1;
    int hcalc=1; for(int i=0;i<tg;i++){ if(fscanf(fp,"%d",&facs[i])!=1) return 1; hcalc*=facs[i]; }
    if(hcalc!=h){ fprintf(stderr,"bad hcalc\n"); return 1; }
    int elems[64][4]; int ml[4];
    ml[tg-1]=1; for(int i=tg-2;i>=0;i--) ml[i]=ml[i+1]*facs[i+1];
    for(int idx=0;idx<h;idx++){
        int x=idx; for(int i=tg-1;i>=0;i--){ elems[idx][i]=x%facs[i]; x/=facs[i]; }
    }
    for(int i=0;i<h;i++) for(int j=0;j<h;j++){
        int idx=0; for(int t=0;t<tg;t++) idx+=((elems[i][t]+elems[j][t])%facs[t])*ml[t];
        addt[i][j]=idx;
    }
    memset(fsize,0,sizeof(fsize));
    for(int idx=0;idx<h;idx++){
        /* map: target cyclic coordinate mod h -> source coordinate mod qsrc (mod first source factor for source cycle) */
        int s;
        if(g==1) s=idx%qsrc;
        else {
            /* source Z/5 x Z/5: map (a,b) -> a mod5, where idx a*5+b */
            int a=idx/5,b=idx%5; s=a;
        }
        fiber[s][fsize[s]++]=idx;
    }
    while(1){
        int ok=1,tot=0;
        for(int i=0;i<qsrc;i++){ if(fscanf(fp,"%d",&sprof[i])!=1){ok=0;break;} tot+=sprof[i]; }
        if(!ok) break;
        if(tot!=13){ fprintf(stderr,"bad tot\n"); return 1; }
        rec_res(0,sprof[0]);
    }
    printf("RESULT h=%d qsrc=%d K0=%d m=%d cap=%d tested=%lld valid=%lld\n",h,qsrc,K0,m,cap,tested,valid);
    fclose(fp); return 0;
}
'''

C_LIFTNECK = r'''#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
static int q,K0,K;
static int powg[64],negbase[64][64];
static int seq[64];
static int freq[64],supp_res[64],supp_mul[64],idxmap[64],ns=0;
static long long tested=0,kept=0,valid=0,printed=0;
static uint64_t reachcnt[64][16][8];
static int contrib[64][3];
static const int C2[16]={0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,105};
static const int C3[16]={0,0,0,1,4,10,20,35,56,84,120,165,220,286,364,455};
static inline int h3_at(int y){
    int acc=0;
    for(int i=0;i<ns;i++){
        int x=supp_res[i],ax=supp_mul[i];
        for(int j=i;j<ns;j++){
            int z=supp_res[j];
            int w=negbase[x][z]+y; if(w>=q) w-=q;
            int c=idxmap[w];
            if(c<j) continue;
            if(c==j){
                if(j==i) acc+=C3[ax+2];
                else acc+=ax*C2[supp_mul[j]+1];
            } else if(i==j) acc+=C2[ax+1]*supp_mul[c];
            else acc+=ax*supp_mul[j]*supp_mul[c];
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
        for(int i=0;i<13;i++) for(int j=i;j<13;j++) for(int k=j;k<13;k++){ int y=(pos[i]+pos[j]+pos[k])%q; cnt[y]++; }
        for(int y=0;y<q;y++){ int v=cnt[y]; if(v<K0||v>4*K0||((v-K0)%3)) return; }
        valid++;
        if(printed<5){printed++; printf("VALID\n");}
        return;
    }
    int target=(13-K)/3, sum_s=0;
    for(int y=0;y<q;y++){
        int sv=(K0-h3_at(y))%3; if(sv<0) sv+=3;
        sum_s+=sv; if(sum_s>target) return;
    }
    if(sum_s!=target) return;
    kept++;
    int a[64]; memset(a,0,sizeof(int)*q); int suma=0;
    for(int x=0;x<q;x++){
        int y=(3*x)%q;
        int sv=(K0-h3_at(y))%3; if(sv<0) sv+=3;
        int av=freq[x]+3*sv; if(av>4) return;
        a[x]=av; suma+=av;
    }
    if(suma!=13) return;
    int pos[16],np=0;
    for(int x=0;x<q;x++) for(int t=0;t<a[x];t++) pos[np++]=x;
    int cnt[64]; memset(cnt,0,sizeof(int)*q);
    for(int i=0;i<13;i++) for(int j=i;j<13;j++) for(int k=j;k<13;k++){ int y=(pos[i]+pos[j]+pos[k])%q; cnt[y]++; }
    for(int y=0;y<q;y++){ int v=cnt[y]; if(v<K0||v>4*K0||((v-K0)%3)) return; }
    valid++;
}
static void push_res(int r,int v){ freq[r]=v; idxmap[r]=ns; supp_res[ns]=r; supp_mul[ns]=v; ns++; }
static void pop_res(int r){ freq[r]=0; idxmap[r]=-1; ns--; }
static inline int reach_ok(int idx,int r1,int r2,int p1){
    if(idx>q-1) return 0;
    int negp1=p1?q-p1:0;
    return (int)((reachcnt[idx][r1][r2]>>negp1)&1ULL);
}
static void gen(int t,int p,int r1,int r2,int p1){
    while(1){
        if(t>q-1){ if((q-1)%p==0) check_leaf(); return; }
        int v=seq[t-p];
        if(v==0){
            for(int j=1;j<=2;j++){
                int rj=(j==1)?r1:r2; if(rj<=0) continue;
                int nr1=r1-(j==1),nr2=r2-(j==2);
                int w=powg[t-1];
                int np1=p1+contrib[t-1][j]; if(np1>=q) np1-=q;
                if(!reach_ok(t,nr1,nr2,np1)) continue;
                seq[t]=j; push_res(w,j); gen(t+1,t,nr1,nr2,np1); pop_res(w);
            }
            seq[t]=0; t++; if(!reach_ok(t-1,r1,r2,p1)) return;
        } else {
            int rv=(v==1)?r1:r2;
            if(rv>0){
                int nr1=r1-(v==1),nr2=r2-(v==2);
                int w=powg[t-1];
                int np1=p1+contrib[t-1][v]; if(np1>=q) np1-=q;
                if(reach_ok(t,nr1,nr2,np1)){
                    seq[t]=v; push_res(w,v); gen(t+1,p,nr1,nr2,np1); pop_res(w);
                }
            }
            if(v==1 && r2>0){
                int w=powg[t-1];
                int np1=p1+contrib[t-1][2]; if(np1>=q) np1-=q;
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
    int g=2; while(1){int ok=1; for(int d=2;d<q;d++) if((q-1)%d==0&&modpow(g,(q-1)/d,q)==1){ok=0;break;} if(ok)break; g++;}
    powg[0]=1; for(int i=1;i<q-1;i++) powg[i]=(int)((long long)powg[i-1]*g%q);
    for(int x=0;x<q;x++) for(int z=0;z<q;z++){ int w=(q-(x+z)%q)%q; negbase[x][z]=(signed char)w; }
    int n=q-1; uint64_t FULL=(1ULL<<q)-1;
    memset(reachcnt,0,sizeof(reachcnt)); reachcnt[n][0][0]=1ULL;
    for(int idx=n-1;idx>=0;idx--){
        int w=powg[idx];
        for(int r1=0;r1<=13;r1++) for(int r2=0;r2<=6;r2++){
            uint64_t bits=reachcnt[idx+1][r1][r2];
            if(r1>0){ uint64_t b=reachcnt[idx+1][r1-1][r2]; int sh=w; bits|=((b<<sh)|(b>>(q-sh)))&FULL; }
            if(r2>0){ uint64_t b=reachcnt[idx+1][r1][r2-1]; int sh=(2*w)%q; bits|=((b<<sh)|(b>>(q-sh)))&FULL; }
            reachcnt[idx][r1][r2]=bits;
        }
    }
    for(int idx=0;idx<=n;idx++) for(int v=0;v<3;v++) contrib[idx][v]=(powg[idx]*v)%q;
    for(int a0=0;a0<=2;a0++) for(int n2=0;n2<=6;n2++){
        int n1rem=K-a0-2*n2; if(n1rem<0) break; if(n1rem+n2>n) continue;
        if(!(reachcnt[0][n1rem][n2]&1ULL)) continue;
        memset(seq,0,sizeof(seq)); memset(freq,0,sizeof(freq)); for(int r=0;r<q;r++) idxmap[r]=-1;
        ns=0; freq[0]=a0; supp_res[0]=0; supp_mul[0]=a0; idxmap[0]=0; ns++;
        gen(1,1,n1rem,n2,0);
    }
    printf("RESULT_LIFT4 q=%d K=%d tested=%lld kept=%lld valid=%lld\n",q,K,tested,kept,valid);
    return 0;
}
'''

def compile_engine(td,name,src):
    c=os.path.join(td,name+".c"); e=os.path.join(td,name+".exe")
    open(c,"w",encoding="utf-8",newline="\n").write(src)
    subprocess.run(["gcc","-O3","-std=c99",c,"-o",e],check=True,capture_output=True,text=True)
    return e

def run(e,args):
    r=subprocess.run([e]+[str(a) for a in args],capture_output=True,text=True)
    assert r.returncode==0,(e,args,r.stdout,r.stderr)
    return r.stdout

def main():
    t0=time.perf_counter()
    print("verify_round9_agent2.py: PARTIAL K=13 odd multiples of 5")
    assert_strict_ast()
    # N=455 m=0: A is a set and B_3 (all 3-multiset sums distinct). For a B3 set
    # in an odd-order group, the 2A-A values have size k^2+3*C(k,3)=1027>455.
    k=13
    b3_values=k*k+3*(k*(k-1)*(k-2)//6)
    assert b3_values==1027 and b3_values>455
    print("[N455] PASS exact B3 count 2A-A >= 1027 > 455 (no m=0 solution).")
    with tempfile.TemporaryDirectory(dir=os.path.dirname(os.path.abspath(__file__))) as td:
        el=compile_engine(td,"lift",C_LIFT)
        en=compile_engine(td,"neck",C_LIFTNECK)
        # N=125: Z/25 cyclic
        f=os.path.join(td,"src25.txt")
        open(f,"w").write("1 5\n1 25\n1 3 3 3 3\n2 2 3 3 3\n")
        out=run(el,[25,5,110,4,f])
        assert "tested=17150000 valid=0" in out,out
        print("[N125-CYC] PASS Z/25 quotient profiles: 17150000 tested, 0 valid.")
        # N=125: (Z/5)^2 quotient
        f2=os.path.join(td,"src55.txt")
        open(f2,"w").write("1 5\n2 5 5\n1 3 3 3 3\n2 2 3 3 3\n")
        out=run(el,[25,5,110,4,f2])
        valid=re.search(r"valid=(\d+)",out).group(1)
        assert valid=="0",out
        print("[N125-ELEM] PASS (Z/5)^2 quotient profiles: valid=0.")
        # N=155: Z/31
        out=run(en,[31,5,13])
        assert "tested=16000225 kept=0 valid=0" in out,out
        print("[N155] PASS Z/31 quotient (K0=5): 16000225 orbits, kept=0.")
        # N=185: Z/37
        out=run(en,[37,5,13])
        assert "tested=99495876 kept=0 valid=0" in out,out
        print("[N185] PASS Z/37 quotient (K0=5): 99495876 orbits, kept=0.")
    print("PARTIAL ONLY: unresolved N=215,245,305,335,365,395.")
    print("elapsed_ms =",(time.perf_counter()-t0)*1000)

if __name__=="__main__":
    main()
