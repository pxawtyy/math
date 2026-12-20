/*
 * subM_dense.c -- Erdős #159, Algorithm C (hydrogen pt3 turn 16, sec.3.2):
 *   start from a maximal Uniform Bohman-Keevash C4-free graph (subK dumps),
 *   then Weighted 1-Drop Edge-Packing to raise |E| / average degree toward
 *   sqrt(N), keeping the graph strictly C4-free throughout.
 *
 * One 1-drop iteration (exact spec, with interpretation choices noted):
 *  1. Pick u with probability proportional to 1/d_u (exact Fenwick-tree
 *     sampler over current degrees; d_u=0 vertices get weight 1, i.e. 1/max(d,1)),
 *     then v uniformly in N(u).  Edge e=(u,v).
 *  2. N2(s) = {z : exists x in N(s) with z in N(x)} (subK/subL convention;
 *     includes N(s) members sharing a neighbour, and s itself always when
 *     deg(s)>0, since s in N(x) for x in N(s)).
 *     CANDIDATE MODE (argv, default 1 = primary):
 *       mode 1 (POST-REMOVAL TEXTUAL, primary): remove (u,v) first (A2
 *         decremented), THEN snapshot N(.), N2(.) in G-e and collect from
 *         (N(u)xN(v)) u ({u}xN2(v)) u ({v}xN2(u)), with the removed edge
 *         (u,v) itself EXPLICITLY EXCLUDED from candidacy.  Only in this
 *         mode can Delta|E|=-1 occur (insert 0), so the exp(-1/T) annealing
 *         acceptance actually operates, as the spec's acceptance rule implies.
 *       mode 0 (PRE-REMOVAL SUPERSET, variant): snapshot BEFORE removal
 *         (subL-style complete superset of every pair unblocked by deleting
 *         e), removed edge included as a candidate.  Maximality invariant is
 *         preserved, but Delta=-1 is then impossible (the removed edge is
 *         always open post-removal and the greedy scan inserts >=1 edge), so
 *         acceptance is pure hill-climbing/plateau -- verified empirically
 *         (acc_downhill=0 in the mode-0 smoke test).  Mode 0 is run as an
 *         interpretation-control; headline dumps use mode 1 unless stated.
 *  3. Collect distinct candidates as above, filtered by the EXACT open
 *     test in the post-removal graph:
 *       is_open(a,b): a!=b, nonedge, and for all w in N(b): A2[a][w]==0,
 *                     and for all z in N(a): A2[b][z]==0
 *     (equivalently: no length-3 a..b path; the subK creates_c4/A2 test).
 *  4. Score each open candidate ONCE (post-removal degrees, dbar = 2m/N then):
 *       score(a,b) = d_a d_b + sum_{w in N(b)} d_w + sum_{z in N(a)} d_z
 *                    - 4 * A2[a][b] * dbar
 *     multiply by independent uniform noise in [0.85,1.15], sort ASCENDING,
 *     then insert greedily in that order each pair still open in the current
 *     graph (exact re-test per insertion).
 *  5. Acceptance by Delta|E| = (#inserted - 1):
 *       Delta >= 0 : accept always
 *       Delta = -1 : accept with probability exp(-1/T),
 *                    T(i) = 0.35 * (0.02/0.35)^(i / max_iters),
 *                    i = iterations already performed, max_iters = 200*N
 *     otherwise roll back exactly (remove inserted edges, restore (u,v)).
 *     (Delta < -1 is impossible.)  Best-|E| snapshot is kept throughout.
 *  6. Stop at the first of: max_iters = 200*N iterations, 5000 consecutive
 *     iterations without improving max|E|, or the wall/CPU timebox argument
 *     (packing_sec; the task's ~6 min/graph cap).  Temperature schedule is
 *     tied to max_iters per spec, so if the timebox binds first the run ends
 *     before T reaches 0.02 (reported).
 *
 * After packing the BEST snapshot is restored, C4-freeness re-verified
 * exactly (max codegree <= 1 by neighbour-pair counting), lambda_min
 * estimated by Lanczos (subK code, if steps>0), and the independence
 * number lower-bounded by the ARW-style (1,2)-swap LS copied from
 * subL_2for1.c, run with identical code/budget before and after.
 *
 * Graph state: adjacency lists + adjacency matrix + A2 codegree matrix
 * (uint16) + dynamic edge list with position map (for O(1) best snapshots).
 * A2 is maintained on every add/remove exactly as in subK_bk.c:
 *   add xy:    for w in N_old(y): A2[x][w]++, A2[w][x]++
 *              for z in N_old(x): A2[y][z]++, A2[z][y]++
 *   remove xy: the same loops over current neighbourhoods (skipping the
 *              other endpoint) with --.
 *
 * Build: gcc -O3 -std=c11 -Wall -Wextra -o subM_dense subM_dense.c -lm
 * Usage: subM_dense <input_edges> <output_edges> <packing_sec> <seed>
 *                   <ls_before_sec> <ls_after_sec> [max_iters]
 *                   [patience_since_best] [lanczos_steps] [cand_mode]
 *   max_iters default 200*N; patience default 5000; lanczos_steps default 80
 *   (0 skips lambda_min).  Input/output format: "N m" then "u v" 0-based.
 *   Timing: clock() CPU seconds.  RNG: xoshiro256** / splitmix64 (subL).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <limits.h>

static double now_sec(void){ return (double)clock()/(double)CLOCKS_PER_SEC; }

/* ---------------- RNG (xoshiro256** seeded by splitmix64) ---------------- */
static uint64_t rngs[4];
static uint64_t splitmix64(uint64_t *x){
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static uint64_t rotl64(uint64_t x,int k){ return (x<<k)|(x>>(64-k)); }
static uint64_t rng_next(void){
    uint64_t r = rotl64(rngs[1]*5,7)*9;
    uint64_t t = rngs[1]<<17;
    rngs[2]^=rngs[0]; rngs[3]^=rngs[1]; rngs[1]^=rngs[2]; rngs[0]^=rngs[3];
    rngs[2]^=t; rngs[3]=rotl64(rngs[3],45);
    return r;
}
static void rng_seed(uint64_t s){
    uint64_t x=s;
    for(int i=0;i<4;i++) rngs[i]=splitmix64(&x);
}
static int rng_int(int n){ return (int)(rng_next() % (uint64_t)n); } /* n>=1 */
static double rng_double(void){ /* uniform in [0,1) */
    return (double)(rng_next() >> 11) * (1.0/9007199254740992.0);
}

/* ---------------- graph ---------------- */
typedef struct { int u,v; } Edge;
static int N=0;
static unsigned char *adjmat=NULL;       /* N x N */
static uint16_t *A2=NULL;                /* N x N codegree (diag 0) */
static int **adj=NULL; static int *degv=NULL; static int *capv=NULL;
static long long m_edges=0;
static int *eu=NULL,*ev=NULL;            /* dynamic edge list */
static int *epos=NULL;                   /* N x N: index in eu/ev or -1 */
static long long edges_n=0, edges_cap=0;

static void die(const char *msg){ fprintf(stderr,"FATAL: %s\n",msg); exit(1); }
static void *xmalloc(size_t n){ void*p=malloc(n?n:1); if(!p) die("malloc"); return p; }
static void *xrealloc(void*p,size_t n){ p=realloc(p,n?n:1); if(!p) die("realloc"); return p; }
static void *xcalloc(size_t n,size_t sz){ void*p=calloc(n?n:1,sz); if(!p) die("calloc"); return p; }

static int has_edge(int u,int v){ return adjmat[(size_t)u*N+v]; }
static double deg_weight(int d){ return 1.0/(double)(d>0?d:1); }

/* Fenwick tree over weights 1/max(d,1), for sampling u with prob ~ 1/d_u */
static double *bit=NULL; static int bit_pow2=1;
static double bit_total_sum=0.0; /* maintained incrementally on every add/remove */
static void bit_add(int idx,double delta){
    bit_total_sum+=delta;
    for(int i=idx+1;i<=N;i+=i&-i) bit[i]+=delta;
}
static int bit_sample(double target){ /* target in [0,total): vertex index */
    int idx=0;
    for(int step=bit_pow2; step>0; step>>=1){
        int nxt=idx+step;
        if(nxt<=N && bit[nxt]<=target){ target-=bit[nxt]; idx=nxt; }
    }
    if(idx>=N) idx=N-1;
    return idx; /* 0-based vertex: internal prefix index idx -> vertex idx */
}
static void bit_init(void){
    bit=xmalloc((size_t)(N+2)*sizeof(double)); memset(bit,0,(size_t)(N+2)*sizeof(double));
    bit_total_sum=0.0;
    for(int i=0;i<N;i++) bit_add(i,1.0); /* all degrees 0: weight 1 */
    bit_pow2=1; while(bit_pow2<=N) bit_pow2<<=1;
}

static void adj_push(int u,int v){
    if(degv[u]>=capv[u]){ capv[u]=capv[u]?capv[u]*2:64; adj[u]=xrealloc(adj[u],(size_t)capv[u]*sizeof(int)); }
    adj[u][degv[u]++]=v;
}
static void adj_remove_val(int u,int v){
    for(int i=0;i<degv[u];i++) if(adj[u][i]==v){
        adj[u][i]=adj[u][degv[u]-1]; degv[u]--; return;
    }
    die("adj_remove_val: neighbour not found");
}
static void edges_ensure(void){
    if(edges_n>=edges_cap){
        edges_cap=edges_cap?edges_cap*2:8192;
        eu=xrealloc(eu,(size_t)edges_cap*sizeof(int));
        ev=xrealloc(ev,(size_t)edges_cap*sizeof(int));
    }
}
static void add_edge_raw(int u,int v){
    /* A2 updates from OLD neighbourhoods (subK convention) */
    for(int i=0;i<degv[v];i++){ int w=adj[v][i]; A2[(size_t)u*N+w]++; A2[(size_t)w*N+u]++; }
    for(int i=0;i<degv[u];i++){ int z=adj[u][i]; A2[(size_t)v*N+z]++; A2[(size_t)z*N+v]++; }
    adjmat[(size_t)u*N+v]=1; adjmat[(size_t)v*N+u]=1;
    int ou=degv[u], ov=degv[v];
    adj_push(u,v); adj_push(v,u);
    bit_add(u,deg_weight(degv[u])-deg_weight(ou));
    bit_add(v,deg_weight(degv[v])-deg_weight(ov));
    edges_ensure();
    eu[edges_n]=u; ev[edges_n]=v;
    int a=u<v?u:v, b=u<v?v:u;
    epos[(size_t)a*N+b]=(int)edges_n;
    edges_n++; m_edges++;
}
static void remove_edge_raw(int u,int v){
    for(int i=0;i<degv[v];i++){ int w=adj[v][i]; if(w!=u){ A2[(size_t)u*N+w]--; A2[(size_t)w*N+u]--; } }
    for(int i=0;i<degv[u];i++){ int z=adj[u][i]; if(z!=v){ A2[(size_t)v*N+z]--; A2[(size_t)z*N+v]--; } }
    adjmat[(size_t)u*N+v]=0; adjmat[(size_t)v*N+u]=0;
    int ou=degv[u], ov=degv[v];
    adj_remove_val(u,v); adj_remove_val(v,u);
    bit_add(u,deg_weight(degv[u])-deg_weight(ou));
    bit_add(v,deg_weight(degv[v])-deg_weight(ov));
    int a=u<v?u:v, b=u<v?v:u;
    long long idx=epos[(size_t)a*N+b];
    if(idx<0) die("remove_edge_raw: edge not in list");
    long long last=edges_n-1;
    if(idx!=last){
        eu[idx]=eu[last]; ev[idx]=ev[last];
        int x=eu[idx], y=ev[idx]; int aa=x<y?x:y, bb=x<y?y:x;
        epos[(size_t)aa*N+bb]=(int)idx;
    }
    epos[(size_t)a*N+b]=-1;
    edges_n--; m_edges--;
}
static void graph_alloc(int n){
    N=n;
    adjmat=xcalloc((size_t)N*N,1);
    A2=xcalloc((size_t)N*N,sizeof(uint16_t));
    epos=xmalloc((size_t)N*N*sizeof(int)); memset(epos,0xFF,(size_t)N*N*sizeof(int));
    adj=xmalloc((size_t)N*sizeof(int*)); degv=xcalloc((size_t)N,sizeof(int)); capv=xcalloc((size_t)N,sizeof(int));
    for(int i=0;i<N;i++) adj[i]=NULL;
    m_edges=0; edges_n=0;
    bit_init();
}

/* exact open test (subK is_open / spec): nonedge + no length-3 path, via A2 */
static int is_open_now(int a,int b){
    if(a==b) return 0;
    if(adjmat[(size_t)a*N+b]) return 0;
    const uint16_t *row_a=A2+(size_t)a*N, *row_b=A2+(size_t)b*N;
    for(int i=0;i<degv[b];i++) if(row_a[adj[b][i]]>=1) return 0;
    for(int i=0;i<degv[a];i++) if(row_b[adj[a][i]]>=1) return 0;
    return 1;
}

/* ---------------- load ---------------- */
static int load_graph(const char *path){
    FILE *f=fopen(path,"r");
    if(!f) return 0;
    int n; long long mm;
    if(fscanf(f,"%d %lld",&n,&mm)!=2){ fclose(f); return -1; }
    if(n<=0) die("bad N in input");
    graph_alloc(n);
    for(long long i=0;i<mm;i++){
        int u,v;
        if(fscanf(f,"%d %d",&u,&v)!=2) die("short edge list in input");
        if(u<0||u>=n||v<0||v>=n||u==v) die("bad edge in input");
        if(has_edge(u,v)) die("duplicate edge in input");
        add_edge_raw(u,v);
    }
    fclose(f);
    if(edges_n!=m_edges) die("load: edge count mismatch");
    printf("LOADED input=%s N=%d m_header=%lld m_read=%lld\n",path,n,mm,m_edges);
    fflush(stdout);
    return 1;
}

/* ---------------- verification + degree stats ---------------- */
static int g_dmin=0,g_dmax=0; static double g_dmean=0,g_dsd=0;
static int cmp_int32(const void *pa,const void *pb){
    int32_t a=*(const int32_t*)pa, b=*(const int32_t*)pb;
    return (a<b)?-1:(a>b)?1:0;
}
static long long verify_c4(const char *tag){
    long long sum=0; int dmin=INT32_MAX,dmax=0; double ss=0;
    for(int u=0;u<N;u++){ sum+=degv[u]; if(degv[u]<dmin)dmin=degv[u]; if(degv[u]>dmax)dmax=degv[u]; ss+=(double)degv[u]*(double)degv[u]; }
    if(sum!=2*m_edges) die("verify: degree sum != 2m");
    if(edges_n!=m_edges) die("verify: edge list count != m");
    size_t cap=1024,cnt=0; int32_t *codes=xmalloc(cap*sizeof(int32_t));
    for(int u=0;u<N;u++){
        for(int i=0;i<degv[u];i++) for(int j=i+1;j<degv[u];j++){
            int a=adj[u][i], b=adj[u][j]; if(a>b){int t=a;a=b;b=t;}
            if(cnt>=cap){ cap*=2; codes=xrealloc(codes,cap*sizeof(int32_t)); }
            codes[cnt++]=(int32_t)((int64_t)a*N+b);
        }
    }
    qsort(codes,cnt,sizeof(int32_t),cmp_int32);
    long long maxcodeg=0, badpairs=0; size_t i=0;
    while(i<cnt){ size_t j=i+1; while(j<cnt&&codes[j]==codes[i]) j++; long long r=(long long)(j-i); if(r>maxcodeg)maxcodeg=r; if(r>=2)badpairs++; i=j; }
    free(codes);
    /* cross-check A2 matrix against the fresh count */
    long long maxA2=0;
    for(size_t k=0;k<(size_t)N*N;k++) if(A2[k]>maxA2) maxA2=A2[k];
    double mean=(double)sum/(double)N;
    double var=ss/(double)N-mean*mean;
    g_dmin=dmin; g_dmax=dmax; g_dmean=mean; g_dsd=sqrt(var>0?var:0);
    printf("VERIFY[%s] m=%lld deg_min=%d deg_max=%d deg_mean=%.4f deg_sd=%.4f max_codegree=%lld maxA2=%lld pairs_codegree_ge2=%lld C4_free=%s\n",
           tag,m_edges,dmin,dmax,mean,g_dsd,maxcodeg,maxA2,badpairs,(badpairs==0&&maxA2<=1)?"YES":"NO");
    fflush(stdout);
    if(badpairs!=0 || maxA2!=maxcodeg){
        printf("VERIFY[%s] WARNING A2/count inconsistency (badpairs=%lld maxA2=%lld)\n",tag,badpairs,maxA2);
    }
    return badpairs;
}

/* ---------------- Lanczos lambda_min (subK code, adapted) ---------------- */
static void matvec(const double *x,double *y){
    for(int u=0;u<N;u++){ double s=0.0; for(int i=0;i<degv[u];i++) s+=x[adj[u][i]]; y[u]=s; }
}
static double dotv(const double *a,const double *b,int n){
    double s=0.0; for(int i=0;i<n;i++) s+=a[i]*b[i]; return s;
}
static void jacobi_eig(double *T,int k,double *eval,double *evec){
    for(int i=0;i<k;i++) for(int j=0;j<k;j++) evec[(size_t)i*k+j]=(i==j)?1.0:0.0;
    for(int sweep=0;sweep<100;sweep++){
        double off=0.0;
        for(int p=0;p<k;p++) for(int q=p+1;q<k;q++){
            double apq=T[(size_t)p*k+q]; off+=apq*apq;
            if(fabs(apq)<1e-300) continue;
            double app=T[(size_t)p*k+p], aqq=T[(size_t)q*k+q];
            double phi=0.5*atan2(2.0*apq,aqq-app);
            double c=cos(phi), s=sin(phi);
            for(int r=0;r<k;r++){ double trp=T[(size_t)r*k+p], trq=T[(size_t)r*k+q];
                T[(size_t)r*k+p]=c*trp-s*trq; T[(size_t)r*k+q]=s*trp+c*trq; }
            for(int r=0;r<k;r++){ double tpr=T[(size_t)p*k+r], tqr=T[(size_t)q*k+r];
                T[(size_t)p*k+r]=c*tpr-s*tqr; T[(size_t)q*k+r]=s*tpr+c*tqr; }
            for(int r=0;r<k;r++){ double vrp=evec[(size_t)r*k+p], vrq=evec[(size_t)r*k+q];
                evec[(size_t)r*k+p]=c*vrp-s*vrq; evec[(size_t)r*k+q]=s*vrp+c*vrq; }
        }
        if(off<1e-24) break;
    }
    for(int i=0;i<k;i++) eval[i]=T[(size_t)i*k+i];
}
static double lanczos_lambda_min(int steps,double *resid_out){
    int K=steps<N?steps:N;
    double *Q=xcalloc((size_t)K*N,sizeof(double));
    double *w=xmalloc((size_t)N*sizeof(double)), *tmp=xmalloc((size_t)N*sizeof(double));
    double *ritz=xmalloc((size_t)N*sizeof(double)), *Ay=xmalloc((size_t)N*sizeof(double));
    double nrm=0.0;
    for(int i=0;i<N;i++){ Q[i]=rng_double()-0.5; nrm+=Q[i]*Q[i]; }
    nrm=sqrt(nrm); for(int i=0;i<N;i++) Q[i]/=nrm;
    int eff=0; double beta_prev=0.0;
    for(int j=0;j<K;j++){
        double *qj=Q+(size_t)j*N;
        matvec(qj,w);
        if(j>0){ double *qm=Q+(size_t)(j-1)*N; for(int i=0;i<N;i++) w[i]-=beta_prev*qm[i]; }
        for(int rep=0;rep<2;rep++)
            for(int i=0;i<=j;i++){ double *qi=Q+(size_t)i*N; double h=dotv(qi,w,N);
                if(h!=0.0) for(int t=0;t<N;t++) w[t]-=h*qi[t]; }
        double beta=sqrt(dotv(w,w,N));
        eff=j+1;
        if(beta<1e-13 || j+1>=K){ beta_prev=beta; break; }
        double *qn=Q+(size_t)(j+1)*N;
        for(int i=0;i<N;i++) qn[i]=w[i]/beta;
        beta_prev=beta;
    }
    int k=eff;
    double *T=xcalloc((size_t)k*k,sizeof(double));
    double *eval=xmalloc((size_t)k*sizeof(double));
    double *evec=xmalloc((size_t)k*k*sizeof(double));
    for(int j=0;j<k;j++){
        matvec(Q+(size_t)j*N,tmp);
        for(int i=0;i<k;i++) T[(size_t)i*k+j]=dotv(Q+(size_t)i*N,tmp,N);
    }
    for(int i=0;i<k;i++) for(int j=i+1;j<k;j++){
        double s=0.5*(T[(size_t)i*k+j]+T[(size_t)j*k+i]);
        T[(size_t)i*k+j]=T[(size_t)j*k+i]=s;
    }
    jacobi_eig(T,k,eval,evec);
    int imin=0; for(int i=1;i<k;i++) if(eval[i]<eval[imin]) imin=i;
    double lam=eval[imin];
    for(int i=0;i<N;i++) ritz[i]=0.0;
    for(int j=0;j<k;j++){ double c=evec[(size_t)j*k+imin]; double *qj=Q+(size_t)j*N;
        for(int i=0;i<N;i++) ritz[i]+=c*qj[i]; }
    matvec(ritz,Ay);
    double ray=dotv(ritz,Ay,N), rr=0.0;
    for(int i=0;i<N;i++){ double d=Ay[i]-ray*ritz[i]; rr+=d*d; }
    *resid_out=sqrt(rr);
    free(Q); free(w); free(tmp); free(ritz); free(Ay); free(T); free(eval); free(evec);
    return lam;
}

/* ---------------- (1,2)-swap LS for alpha (subL ARW code, adapted) ---------------- */
static char *inS=NULL; static int *cntLS=NULL,*soleLS=NULL,*count1=NULL,*tabuUntil=NULL;
static int *zeroSet=NULL,*zeroPos=NULL,zeroSize=0;
static int *oneSet=NULL,*onePos=NULL,oneSize=0;
static int *twoSet=NULL,*twoPos=NULL,twoSize=0;
static int Ssize=0; static long long lsIter=0;
static char *bestS=NULL; static int bestSizeLS=0;
static int *sortKey=NULL;

static void set_add(int *set,int *pos,int *sz,int v){ pos[v]=(*sz)++; set[*sz-1]=v; }
static void set_remove(int *set,int *pos,int *sz,int v){
    int p=pos[v]; if(p<0) return;
    int last=set[--(*sz)]; set[p]=last; pos[last]=p; pos[v]=-1;
}
static void detach_outside(int v){
    if(cntLS[v]==0) set_remove(zeroSet,zeroPos,&zeroSize,v);
    else if(cntLS[v]==1){
        set_remove(oneSet,onePos,&oneSize,v);
        int s=soleLS[v];
        if(s>=0){ count1[s]--; if(count1[s]==1) set_remove(twoSet,twoPos,&twoSize,s); }
    }
}
static void attach_outside(int v){
    if(cntLS[v]==0) set_add(zeroSet,zeroPos,&zeroSize,v);
    else if(cntLS[v]==1){
        set_add(oneSet,onePos,&oneSize,v);
        int s=soleLS[v];
        if(s>=0){ count1[s]++; if(count1[s]==2) set_add(twoSet,twoPos,&twoSize,s); }
    }
}
static int find_sole(int w){
    for(int i=0;i<degv[w];i++) if(inS[adj[w][i]]) return adj[w][i];
    return -1;
}
static void ls_add(int v){
    detach_outside(v);
    inS[v]=1; Ssize++;
    cntLS[v]=0; soleLS[v]=-1;
    for(int i=0;i<degv[v];i++){
        int w=adj[v][i];
        detach_outside(w);
        cntLS[w]++;
        if(cntLS[w]==1) soleLS[w]=v;
        attach_outside(w);
    }
}
static void ls_remove(int v){
    inS[v]=0; Ssize--;
    set_remove(twoSet,twoPos,&twoSize,v);
    for(int i=0;i<degv[v];i++){
        int w=adj[v][i];
        detach_outside(w);
        cntLS[w]--;
        if(cntLS[w]==1) soleLS[w]=find_sole(w);
        attach_outside(w);
    }
    cntLS[v]=0; soleLS[v]=-1;
    attach_outside(v);
}
static int cmp_idx_key(const void *pa,const void *pb){
    int a=*(const int*)pa,b=*(const int*)pb;
    if(sortKey[a]!=sortKey[b]) return sortKey[a]<sortKey[b]?-1:1;
    return a<b?-1:(a>b)?1:0;
}
static void ls_init_alloc(void){
    if(inS) return;
    inS=xmalloc(N); cntLS=xmalloc((size_t)N*sizeof(int)); soleLS=xmalloc((size_t)N*sizeof(int));
    count1=xmalloc((size_t)N*sizeof(int)); tabuUntil=xmalloc((size_t)N*sizeof(int));
    zeroSet=xmalloc((size_t)N*sizeof(int)); zeroPos=xmalloc((size_t)N*sizeof(int));
    oneSet=xmalloc((size_t)N*sizeof(int)); onePos=xmalloc((size_t)N*sizeof(int));
    twoSet=xmalloc((size_t)N*sizeof(int)); twoPos=xmalloc((size_t)N*sizeof(int));
    bestS=xmalloc(N); sortKey=xmalloc((size_t)N*sizeof(int));
}
static void ls_reset(void){
    memset(inS,0,N); memset(cntLS,0,(size_t)N*sizeof(int)); memset(count1,0,(size_t)N*sizeof(int));
    for(int i=0;i<N;i++){ soleLS[i]=-1; tabuUntil[i]=-1; zeroPos[i]=onePos[i]=twoPos[i]=-1; }
    zeroSize=oneSize=twoSize=0; Ssize=0; lsIter=0;
    for(int v=0;v<N;v++) attach_outside(v);
}
static void ls_record_best(void){
    if(Ssize>bestSizeLS){ bestSizeLS=Ssize; memcpy(bestS,inS,N); }
}
static int ls_run(double budget_sec){
    ls_init_alloc();
    ls_reset();
    bestSizeLS=0; memset(bestS,0,N);
    double t0=now_sec();
    int *order=xmalloc((size_t)N*sizeof(int));
    int *Slist=xmalloc((size_t)N*sizeof(int));
    int *tights=xmalloc((size_t)N*sizeof(int));
    for(int i=0;i<N;i++){ order[i]=i; sortKey[i]=degv[i]*1024+(int)(rng_next()&1023); }
    qsort(order,N,sizeof(int),cmp_idx_key);
    for(int i=0;i<N;i++){ int v=order[i]; if(cntLS[v]==0) ls_add(v); }
    ls_record_best();
    long long plateau_since=0, since_best_perturb=0;
    while(now_sec()-t0 < budget_sec){
        while(zeroSize>0){
            int v=zeroSet[rng_int(zeroSize)];
            for(int t=0;t<8 && tabuUntil[v]>(int)lsIter;t++) v=zeroSet[rng_int(zeroSize)];
            ls_add(v);
        }
        ls_record_best();
        int improved=0;
        if(twoSize>0){
            int tries = twoSize<60?twoSize:60;
            for(int t=0;t<tries && !improved;t++){
                int s=twoSet[rng_int(twoSize)];
                int tc=0;
                for(int i=0;i<degv[s];i++){ int w=adj[s][i]; if(!inS[w]&&cntLS[w]==1&&soleLS[w]==s) tights[tc++]=w; }
                for(int i=0;i<tc && !improved;i++) for(int j=i+1;j<tc;j++){
                    if(!has_edge(tights[i],tights[j])){
                        ls_remove(s); tabuUntil[s]=(int)lsIter+20;
                        ls_add(tights[i]); ls_add(tights[j]);
                        improved=1; break;
                    }
                }
            }
        }
        if(improved){ plateau_since=0; lsIter++; if(Ssize>bestSizeLS){ ls_record_best(); since_best_perturb=0; } continue; }
        if(oneSize==0) break;
        int v=oneSet[rng_int(oneSize)];
        for(int t=0;t<10 && tabuUntil[v]>(int)lsIter;t++) v=oneSet[rng_int(oneSize)];
        int s=soleLS[v];
        if(s<0){ soleLS[v]=find_sole(v); s=soleLS[v]; if(s<0){ ls_remove(v); continue; } }
        ls_remove(s); tabuUntil[s]=(int)lsIter+20;
        ls_add(v);
        lsIter++; plateau_since++;
        if(Ssize>bestSizeLS){ ls_record_best(); plateau_since=0; since_best_perturb=0; }
        if(plateau_since>3000){
            plateau_since=0; since_best_perturb++;
            if(since_best_perturb>40){
                ls_reset();
                for(int i=0;i<N;i++){ order[i]=i; sortKey[i]=degv[i]*1024+(int)(rng_next()&1023); }
                qsort(order,N,sizeof(int),cmp_idx_key);
                for(int i=0;i<N;i++){ int vv=order[i]; if(cntLS[vv]==0) ls_add(vv); }
                since_best_perturb=0;
            }else{
                int sc=0; for(int i=0;i<N;i++) if(inS[i]) Slist[sc++]=i;
                int k=sc/50; if(k<5)k=5; if(k>sc)k=sc;
                for(int i=0;i<k;i++){
                    int j=i+rng_int(sc-i); int tmp=Slist[i];Slist[i]=Slist[j];Slist[j]=tmp;
                    if(inS[Slist[i]]) ls_remove(Slist[i]);
                }
            }
            ls_record_best();
        }
    }
    free(order); free(Slist); free(tights);
    return bestSizeLS;
}
static void verify_independent(const char *tag,int expect){
    long long cnt=0; for(int i=0;i<N;i++) if(bestS[i]) cnt++;
    long long bad=0;
    for(long long i=0;i<edges_n;i++) if(bestS[eu[i]]&&bestS[ev[i]]) bad++;
    printf("VERIFY_IS[%s] claimed=%d counted=%lld internal_edges=%lld %s\n",
           tag,expect,cnt,bad,(bad==0&&cnt==expect)?"OK":"FAIL");
    fflush(stdout);
}

/* ---------------- Algorithm C: weighted 1-drop packing ---------------- */
typedef struct { int a,b; double score; } Cand;
static int cmp_cand(const void *pa,const void *pb){
    const Cand *x=pa,*y=pb;
    if(x->score<y->score) return -1;
    if(x->score>y->score) return 1;
    if(x->a!=y->a) return x->a<y->a?-1:1;
    return x->b<y->b?-1:(x->b>y->b)?1:0;
}

static int *best_eu=NULL,*best_ev=NULL; static long long best_m=0,best_cap=0;
static void snapshot_best(void){
    best_m=m_edges;
    if(m_edges>best_cap){ best_cap=m_edges; best_eu=xrealloc(best_eu,(size_t)best_cap*sizeof(int));
                         best_ev=xrealloc(best_ev,(size_t)best_cap*sizeof(int)); }
    if(m_edges>0){ memcpy(best_eu,eu,(size_t)m_edges*sizeof(int)); memcpy(best_ev,ev,(size_t)m_edges*sizeof(int)); }
}

static void restore_best(void){
    /* remove all current edges (copy list first: removal mutates it) */
    long long ncur=edges_n;
    int *cu=xmalloc((size_t)(ncur?ncur:1)*sizeof(int)), *cv=xmalloc((size_t)(ncur?ncur:1)*sizeof(int));
    if(ncur>0){ memcpy(cu,eu,(size_t)ncur*sizeof(int)); memcpy(cv,ev,(size_t)ncur*sizeof(int)); }
    for(long long i=0;i<ncur;i++) remove_edge_raw(cu[i],cv[i]);
    free(cu); free(cv);
    for(long long i=0;i<best_m;i++) add_edge_raw(best_eu[i],best_ev[i]);
    if(m_edges!=best_m) die("restore_best: m mismatch");
}

typedef struct {
    long long attempts, acc_gain, acc_equal, acc_equal_ident, acc_down, rejected;
    long long hist[16]; /* by #inserted, capped at 15 */
    long long cand_total, open_total;
    long long best_m; double best_T_end; double elapsed; const char *stop_reason;
} PackStats;

static PackStats run_packing(double timebox_sec,long long max_iters,long long patience,int mode){
    PackStats st; memset(&st,0,sizeof(st));
    double t0=now_sec();
    /* workspaces */
    int *Nu=NULL,*Nv=NULL; long long nu_cap=0,nv_cap=0;
    int *N2u=NULL,*N2v=NULL; long long n2u_cap=0,n2v_cap=0;
    int *vseen=xcalloc((size_t)N,sizeof(int)); int vtok=0;
    int32_t *pairSeen=xcalloc((size_t)N*(size_t)N,sizeof(int32_t)); int ptok=0;
    int *cand_a=NULL,*cand_b=NULL; long long cand_cap=0;
    Cand *open=NULL; long long open_cap=0;
    int *ins_a=NULL,*ins_b=NULL; long long ins_cap=0;
    long long since_best=0;
    const char *reason="MAX_ITERS";
    long long attempts=0;
    while(1){
        if(attempts>=max_iters){ reason="MAX_ITERS(200N)"; break; }
        if(since_best>=patience){ reason="PATIENCE_5000_NO_BEST_IMPROVEMENT"; break; }
        if((attempts&127)==0 && now_sec()-t0>=timebox_sec){ reason="TIMEBOX"; break; }
        /* ---- pick u ~ 1/d_u, v uniform in N(u) ---- */
        int u=-1,v=-1;
        for(int tries=0;tries<1000;tries++){
            double tgt=rng_double()*bit_total_sum;
            int cand_u=bit_sample(tgt);
            if(degv[cand_u]==0) continue; /* isolated: resample */
            u=cand_u; v=adj[u][rng_int(degv[u])]; break;
        }
        if(u<0){ /* should not happen unless all isolated */ die("packing: no pickable edge"); }
        int ru=u<v?u:v, rv=u<v?v:u;
        long long nu_len=0,nv_len=0,n2u_len=0,n2v_len=0;
        if(mode==0){
          /* ---- snapshots BEFORE removal (complete superset, subL-style) ---- */
          if(degv[u]>nu_cap){ nu_cap=degv[u]; Nu=xrealloc(Nu,(size_t)nu_cap*sizeof(int)); }
          if(degv[v]>nv_cap){ nv_cap=degv[v]; Nv=xrealloc(Nv,(size_t)nv_cap*sizeof(int)); }
          nu_len=degv[u]; nv_len=degv[v];
          if(nu_len>0) memcpy(Nu,adj[u],(size_t)nu_len*sizeof(int));
          if(nv_len>0) memcpy(Nv,adj[v],(size_t)nv_len*sizeof(int));
          vtok++; if(vtok==INT32_MAX){ memset(vseen,0,(size_t)N*sizeof(int)); vtok=1; }
          for(long long i=0;i<nu_len;i++){ int x=Nu[i];
            for(int j=0;j<degv[x];j++){ int z=adj[x][j];
                if(vseen[z]!=vtok){ vseen[z]=vtok;
                    if(n2u_len>=n2u_cap){ n2u_cap=n2u_cap?n2u_cap*2:512; N2u=xrealloc(N2u,(size_t)n2u_cap*sizeof(int)); }
                    N2u[n2u_len++]=z; } } }
          vtok++; if(vtok==INT32_MAX){ memset(vseen,0,(size_t)N*sizeof(int)); vtok=1; }
          for(long long i=0;i<nv_len;i++){ int x=Nv[i];
            for(int j=0;j<degv[x];j++){ int z=adj[x][j];
                if(vseen[z]!=vtok){ vseen[z]=vtok;
                    if(n2v_len>=n2v_cap){ n2v_cap=n2v_cap?n2v_cap*2:512; N2v=xrealloc(N2v,(size_t)n2v_cap*sizeof(int)); }
                    N2v[n2v_len++]=z; } } }
        }
        /* ---- remove (u,v) ---- */
        remove_edge_raw(u,v);
        if(mode==1){
          /* ---- snapshots AFTER removal (textual spec sets, in G-e) ---- */
          if(degv[u]>nu_cap){ nu_cap=degv[u]; Nu=xrealloc(Nu,(size_t)nu_cap*sizeof(int)); }
          if(degv[v]>nv_cap){ nv_cap=degv[v]; Nv=xrealloc(Nv,(size_t)nv_cap*sizeof(int)); }
          nu_len=degv[u]; nv_len=degv[v];
          if(nu_len>0) memcpy(Nu,adj[u],(size_t)nu_len*sizeof(int));
          if(nv_len>0) memcpy(Nv,adj[v],(size_t)nv_len*sizeof(int));
          vtok++; if(vtok==INT32_MAX){ memset(vseen,0,(size_t)N*sizeof(int)); vtok=1; }
          for(long long i=0;i<nu_len;i++){ int x=Nu[i];
            for(int j=0;j<degv[x];j++){ int z=adj[x][j];
                if(vseen[z]!=vtok){ vseen[z]=vtok;
                    if(n2u_len>=n2u_cap){ n2u_cap=n2u_cap?n2u_cap*2:512; N2u=xrealloc(N2u,(size_t)n2u_cap*sizeof(int)); }
                    N2u[n2u_len++]=z; } } }
          vtok++; if(vtok==INT32_MAX){ memset(vseen,0,(size_t)N*sizeof(int)); vtok=1; }
          for(long long i=0;i<nv_len;i++){ int x=Nv[i];
            for(int j=0;j<degv[x];j++){ int z=adj[x][j];
                if(vseen[z]!=vtok){ vseen[z]=vtok;
                    if(n2v_len>=n2v_cap){ n2v_cap=n2v_cap?n2v_cap*2:512; N2v=xrealloc(N2v,(size_t)n2v_cap*sizeof(int)); }
                    N2v[n2v_len++]=z; } } }
        }
        /* ---- collect distinct candidates ---- */
        ptok++; if(ptok==INT32_MAX){ memset(pairSeen,0,(size_t)N*(size_t)N*sizeof(int32_t)); ptok=1; }
        long long cand_n=0;
        #define PUSH_PAIR(x,y) do{ int _x=(x),_y=(y); if(_x!=_y){ \
            if(_x>_y){int _t=_x;_x=_y;_y=_t;} \
            int32_t _code=(int32_t)((int64_t)_x*N+_y); \
            if(pairSeen[_code]!=ptok){ pairSeen[_code]=ptok; \
                if(cand_n>=cand_cap){ cand_cap=cand_cap?cand_cap*2:4096; \
                    cand_a=xrealloc(cand_a,(size_t)cand_cap*sizeof(int)); \
                    cand_b=xrealloc(cand_b,(size_t)cand_cap*sizeof(int)); } \
                cand_a[cand_n]=_x; cand_b[cand_n]=_y; cand_n++; } } }while(0)
        for(long long i=0;i<nu_len;i++) for(long long j=0;j<nv_len;j++) PUSH_PAIR(Nu[i],Nv[j]);
        for(long long i=0;i<n2v_len;i++) PUSH_PAIR(u,N2v[i]);
        for(long long i=0;i<n2u_len;i++) PUSH_PAIR(v,N2u[i]);
        if(mode==0) PUSH_PAIR(u,v); /* mode 1: removed edge excluded (see filter) */
        #undef PUSH_PAIR
        /* ---- filter exact-open and score (post-removal state) ---- */
        double dbar=2.0*(double)m_edges/(double)N;
        long long open_n=0;
        for(long long c=0;c<cand_n;c++){
            int a=cand_a[c], b=cand_b[c];
            if(mode==1 && a==ru && b==rv) continue; /* removed edge not a candidate in mode 1 */
            if(!is_open_now(a,b)) continue;
            double sa=0.0,sb=0.0;
            for(int i=0;i<degv[a];i++) sa+=(double)degv[adj[a][i]];
            for(int i=0;i<degv[b];i++) sb+=(double)degv[adj[b][i]];
            double score=(double)degv[a]*(double)degv[b] + sb + sa
                         - 4.0*(double)A2[(size_t)a*N+b]*dbar;
            score *= 0.85 + 0.30*rng_double(); /* uniform [0.85,1.15] */
            if(open_n>=open_cap){ open_cap=open_cap?open_cap*2:1024; open=xrealloc(open,(size_t)open_cap*sizeof(Cand)); }
            open[open_n].a=a; open[open_n].b=b; open[open_n].score=score; open_n++;
        }
        if(open_n>1) qsort(open,open_n,sizeof(Cand),cmp_cand);
        /* ---- greedy insertion in increasing noisy score ---- */
        long long ins_n=0;
        for(long long c=0;c<open_n;c++){
            int a=open[c].a, b=open[c].b;
            if(is_open_now(a,b)){
                add_edge_raw(a,b);
                if(ins_n>=ins_cap){ ins_cap=ins_cap?ins_cap*2:64;
                    ins_a=xrealloc(ins_a,(size_t)ins_cap*sizeof(int));
                    ins_b=xrealloc(ins_b,(size_t)ins_cap*sizeof(int)); }
                ins_a[ins_n]=a; ins_b[ins_n]=b; ins_n++;
            }
        }
        /* ---- acceptance ---- */
        long long delta=ins_n-1;
        int accept=0; int is_down=0;
        if(delta>=0) accept=1;
        else { /* delta == -1 */
            double frac=max_iters>0?(double)attempts/(double)max_iters:1.0;
            double T=0.35*pow(0.02/0.35,frac);
            is_down=1;
            if(rng_double() < exp(-1.0/T)) accept=1;
        }
        attempts++;
        st.cand_total+=cand_n; st.open_total+=open_n;
        { int h=ins_n>15?15:(int)ins_n; st.hist[h]++; }
        if(accept){
            if(delta>0) st.acc_gain++;
            else if(delta==0){
                int ident=(ins_n==1 && ((ins_a[0]==u&&ins_b[0]==v)||(ins_a[0]==v&&ins_b[0]==u)));
                if(ident) st.acc_equal_ident++; else st.acc_equal++;
            }
            else st.acc_down++;
            if(m_edges>best_m){ snapshot_best(); since_best=0; }
            else since_best++;
        }else{
            st.rejected++;
            for(long long c=0;c<ins_n;c++) remove_edge_raw(ins_a[c],ins_b[c]);
            add_edge_raw(u,v);
            since_best++;
        }
        (void)is_down;
        if(attempts%5000==0){
            double frac=max_iters>0?(double)attempts/(double)max_iters:1.0;
            double T=0.35*pow(0.02/0.35,frac);
            printf("PACKPROGRESS elapsed=%.1f attempts=%lld m=%lld best=%lld T=%.4f acc_gain=%lld acc_eq=%lld acc_eq_ident=%lld acc_down=%lld rej=%lld since_best=%lld mean_cand=%.1f mean_open=%.2f\n",
                   now_sec()-t0,attempts,m_edges,best_m,T,st.acc_gain,st.acc_equal,st.acc_equal_ident,st.acc_down,st.rejected,since_best,
                   attempts?(double)st.cand_total/(double)attempts:0.0,
                   attempts?(double)st.open_total/(double)attempts:0.0);
            fflush(stdout);
        }
    }
    double frac=max_iters>0?(double)attempts/(double)max_iters:1.0;
    st.best_T_end=0.35*pow(0.02/0.35,frac);
    st.attempts=attempts; st.best_m=best_m; st.elapsed=now_sec()-t0; st.stop_reason=reason;
    printf("PACKDONE attempts=%lld acc_gain=%lld acc_equal=%lld acc_equal_ident=%lld acc_downhill=%lld rejected=%lld m_current=%lld best_m=%lld hist_inserted[0..5]=%lld %lld %lld %lld %lld %lld (6plus=%lld) mean_candidates=%.1f mean_open=%.3f stop=%s T_end=%.5f elapsed=%.2f\n",
           attempts,st.acc_gain,st.acc_equal,st.acc_equal_ident,st.acc_down,st.rejected,m_edges,best_m,
           st.hist[0],st.hist[1],st.hist[2],st.hist[3],st.hist[4],st.hist[5],
           st.hist[6]+st.hist[7]+st.hist[8]+st.hist[9]+st.hist[10]+st.hist[11]+st.hist[12]+st.hist[13]+st.hist[14]+st.hist[15],
           attempts?(double)st.cand_total/(double)attempts:0.0,
           attempts?(double)st.open_total/(double)attempts:0.0,
           reason,st.best_T_end,st.elapsed);
    fflush(stdout);
    free(Nu); free(Nv); free(N2u); free(N2v); free(vseen); free(pairSeen);
    free(cand_a); free(cand_b); free(open); free(ins_a); free(ins_b);
    return st;
}

/* ---------------- output ---------------- */
static int cmp_edge(const void *pa,const void *pb){
    const Edge *a=pa,*b=pb;
    if(a->u!=b->u) return a->u<b->u?-1:1;
    return a->v<b->v?-1:(a->v>b->v)?1:0;
}
static int write_edges(const char *path){
    Edge *sorted=xmalloc((size_t)(edges_n?edges_n:1)*sizeof(Edge));
    for(long long i=0;i<edges_n;i++){
        int a=eu[i],b=ev[i]; if(a>b){int t=a;a=b;b=t;}
        sorted[i].u=a; sorted[i].v=b;
    }
    qsort(sorted,edges_n,sizeof(Edge),cmp_edge);
    FILE *f=fopen(path,"w"); if(!f){ free(sorted); return 0; }
    fprintf(f,"%d %lld\n",N,m_edges);
    for(long long i=0;i<edges_n;i++) fprintf(f,"%d %d\n",sorted[i].u,sorted[i].v);
    fclose(f); free(sorted);
    printf("WROTE %s N=%d m=%lld\n",path,N,m_edges);
    fflush(stdout);
    return 1;
}

/* ---------------- main ---------------- */
int main(int argc,char **argv){
    if(argc<7){
        fprintf(stderr,"usage: %s <input> <output> <packing_sec> <seed> <ls_before_sec> <ls_after_sec> [max_iters] [patience] [lanczos_steps]\n",argv[0]);
        return 2;
    }
    const char *inpath=argv[1], *outpath=argv[2];
    double packing_sec=atof(argv[3]);
    uint64_t seed=strtoull(argv[4],NULL,10);
    double ls_before=atof(argv[5]), ls_after=atof(argv[6]);
    long long max_iters_arg = argc>7?atoll(argv[7]):-1;
    long long patience = argc>8?atoll(argv[8]):5000;
    int lanczos_steps = argc>9?atoi(argv[9]):80;
    int cand_mode = argc>10?atoi(argv[10]):1; /* 1=post-removal textual (primary), 0=pre-removal superset */
    double wall0=now_sec();
    rng_seed(seed);
    printf("START subM_dense input=%s output=%s packing_sec=%.1f seed=%llu ls_before=%.1f ls_after=%.1f max_iters_arg=%lld patience=%lld lanczos_steps=%d cand_mode=%d (%s)\n",
           inpath,outpath,packing_sec,(unsigned long long)seed,ls_before,ls_after,max_iters_arg,patience,lanczos_steps,cand_mode,
           cand_mode==1?"POST_REMOVAL_TEXTUAL_excl_removed_edge":"PRE_REMOVAL_SUPERSET_incl_removed_edge");
    fflush(stdout);
    int loaded=load_graph(inpath);
    if(loaded==0) die("input file not found");
    if(loaded<0) die("input parse error");
    long long max_iters = max_iters_arg>0?max_iters_arg:200LL*(long long)N;
    double n34=pow((double)N,0.75), n23=pow((double)N,2.0/3.0), n32=pow((double)N,1.5), n12=pow((double)N,0.5);
    printf("N=%d N^(3/4)=%.4f N^(2/3)=%.4f N^(3/2)=%.2f sqrt(N)=%.4f max_iters=%lld (200*N=%lld)\n",
           N,n34,n23,n32,n12,max_iters,200LL*(long long)N);
    long long bad0=verify_c4("initial");
    long long m0=m_edges;
    int dmin0=g_dmin,dmax0=g_dmax; double dmean0=g_dmean,dsd0=g_dsd;
    printf("RESULT initial_m=%lld initial_dbar=%.4f initial_m_over_N32=%.6f\n",m0,dmean0,(double)m0/n32);
    fflush(stdout);
    double lam_before=0.0,lam_resid_before=0.0; int lam_before_ok=0;
    if(lanczos_steps>0){
        double t=now_sec();
        lam_before=lanczos_lambda_min(lanczos_steps,&lam_resid_before); lam_before_ok=1;
        printf("RESULT lambda_min_before_est=%.6f resid=%.3e steps=%d seconds=%.2f\n",lam_before,lam_resid_before,lanczos_steps,now_sec()-t);
        fflush(stdout);
    }
    int alpha_before=-1;
    if(ls_before>0){
        double t=now_sec();
        alpha_before=ls_run(ls_before);
        verify_independent("before",alpha_before);
        printf("RESULT alpha_before_LS=%d alpha_before_over_N34=%.4f alpha_before_over_N23=%.4f ls_before_seconds=%.2f\n",
               alpha_before,(double)alpha_before/n34,(double)alpha_before/n23,now_sec()-t);
        fflush(stdout);
    }
    snapshot_best(); /* best = initial graph */
    PackStats st=run_packing(packing_sec,max_iters,patience,cand_mode);
    restore_best();
    long long bad1=verify_c4("best_restored");
    long long m1=m_edges;
    int dmin1=g_dmin,dmax1=g_dmax; double dmean1=g_dmean,dsd1=g_dsd;
    printf("RESULT best_m=%lld delta_m=%lld best_dbar=%.4f best_m_over_N32=%.6f best_dbar_over_sqrtN=%.4f\n",
           m1,m1-m0,dmean1,(double)m1/n32,dmean1/n12);
    double lam_after=0.0,lam_resid_after=0.0; int lam_after_ok=0;
    if(lanczos_steps>0){
        double t=now_sec();
        lam_after=lanczos_lambda_min(lanczos_steps,&lam_resid_after); lam_after_ok=1;
        printf("RESULT lambda_min_after_est=%.6f resid=%.3e steps=%d seconds=%.2f\n",lam_after,lam_resid_after,lanczos_steps,now_sec()-t);
        fflush(stdout);
    }
    int alpha_after=-1;
    if(ls_after>0){
        double t=now_sec();
        alpha_after=ls_run(ls_after);
        verify_independent("after",alpha_after);
        printf("RESULT alpha_after_LS=%d alpha_after_over_N34=%.4f alpha_after_over_N23=%.4f ls_after_seconds=%.2f\n",
               alpha_after,(double)alpha_after/n34,(double)alpha_after/n23,now_sec()-t);
        fflush(stdout);
    }
    int wrote=0;
    if(bad1==0) wrote=write_edges(outpath);
    else printf("WARNING C4 verification failed on best graph; dump REFUSED\n");
    printf("RESULT summary initial_m=%lld final_best_m=%lld delta=%lld dbar_before=%.4f dbar_after=%.4f deg_before=[%d,%d] sd=%.4f deg_after=[%d,%d] sd=%.4f alpha_before=%d alpha_after=%d alpha_before_over_N34=%.4f alpha_after_over_N34=%.4f alpha_before_over_N23=%.4f alpha_after_over_N23=%.4f lambda_before=%.6f lambda_after=%.6f lambda_ok=%d/%d attempts=%lld acc_gain=%lld acc_equal=%lld acc_equal_ident=%lld acc_down=%lld rejected=%lld stop=%s T_end=%.5f packing_seconds=%.2f C4_bad_before=%lld C4_bad_after=%lld wrote=%d total_program_seconds=%.2f\n",
           m0,m1,m1-m0,dmean0,dmean1,dmin0,dmax0,dsd0,dmin1,dmax1,dsd1,
           alpha_before,alpha_after,
           alpha_before>=0?(double)alpha_before/n34:0.0,alpha_after>=0?(double)alpha_after/n34:0.0,
           alpha_before>=0?(double)alpha_before/n23:0.0,alpha_after>=0?(double)alpha_after/n23:0.0,
           lam_before,lam_after,lam_before_ok,lam_after_ok,
           st.attempts,st.acc_gain,st.acc_equal,st.acc_equal_ident,st.acc_down,st.rejected,
           st.stop_reason,st.best_T_end,st.elapsed,bad0,bad1,wrote,now_sec()-wall0);
    fflush(stdout);
    return (bad0==0&&bad1==0)?0:1;
}
