/*
 * subL_2for1.c -- Bohman-Keevash C4-free graph + pure 2-for-1 edge swaps
 *                 (maximise |E|, no anti-LS bias), then (1,2)-swap LS
 *                 for the independence number alpha, before and after.
 *
 * Intended input : Erdos159/experiments/subL/data/subK_edges_N8000.txt  ("N m" then m lines "u v", 0-based)
 * Fallback       : if that file is absent, a Bohman-Keevash graph at N=8000 is
 *                  generated here (random-permutation greedy = BK process in
 *                  distribution), so the experiment is still runnable and the
 *                  substitution is printed loudly.
 *
 * 2-for-1 rule (exact):
 *   - Pick two distinct edges e1,e2.  With prob. 1/2 uniform from the edge list;
 *     with prob. 1/2 the second edge is "near" the first (random endpoint ->
 *     neighbour -> random incident edge there).
 *   - Snapshot N(.), N2(.) of the four endpoints BEFORE removal.
 *   - Candidate superset = all pairs that had a length-3 path using e1 or e2:
 *       N(a)xN(b),  (a, N(b) u N2(b) u {b}),  (b, N(a) u N2(a) u {a})  for e=(a,b).
 *     Every pair open after removing e1,e2 lies in this set (graph is saturated
 *     beforehand: every non-edge is blocked, and pairs outside the set keep a
 *     blocking path that uses neither removed edge).
 *   - Remove e1,e2.  Greedy repair (default REPAIR_TRIES=1; each try shuffles
 *     candidates, scans and adds any pair (u,v) with no length-3 u..v path in
 *     the current graph -- creates_c4 test, early exit).  Maximal w.r.t. the
 *     candidate set.  Default DEPRIORITIZE_REMOVED=1: the two removed edges
 *     themselves are scanned only after all other candidates (still maximal;
 *     A/B-tested: most |E| gained per second together with tries=1).
 *   - Accept iff the repair adds >2 edges (strict |E| gain).  Equal moves
 *     (adds exactly 2 edges, a different set from the removed pair) are
 *     accepted with probability EQUAL_PCT/100 (default 5%) to traverse
 *     plateaus; they never decrease |E|.  Otherwise roll back exactly.
 *
 * Independence number: ARW-style (1,2)-swap local search with (1,1) plateau
 * walks, tabu tenure 20, random perturbations, best set kept, for a fixed
 * wall-clock budget.  Used identically before and after the swaps.
 *
 * Build: gcc -O3 -std=c11 -Wall -Wextra -o subL_2for1 subL_2for1.c -lm
 * Usage: subL_2for1 [input] [output] [swap_seconds] [seed]
 *                    [ls_before_seconds] [ls_after_seconds] [equal_pct]
 *                    [repair_tries] [deprioritize_removed(0/1)] [near_pct]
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
    z = (z ^ (z>>30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z>>27)) * 0x94d049bb133111ebULL;
    return z ^ (z>>31);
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
static int rng_pct(void){ return (int)(rng_next()%100ULL); }

/* ---------------- graph ---------------- */
typedef struct { int u,v; } Edge;
static int N=0;
static int W;                          /* words per adj bitset row */
static uint64_t *adjBits;              /* N x W */
static int **adj; static int *degv; static int *capv;
static long long m_edges=0;
static Edge *edges=NULL; static long long edges_cap=0, edges_n=0;

static void die(const char *msg){ fprintf(stderr,"FATAL: %s\n",msg); exit(1); }
static void *xmalloc(size_t n){ void*p=malloc(n?n:1); if(!p) die("malloc"); return p; }
static void *xrealloc(void*p,size_t n){ p=realloc(p,n?n:1); if(!p) die("realloc"); return p; }

static int has_edge(int u,int v){
    return (int)((adjBits[(size_t)u*W+(v>>6)] >> (v&63)) & 1ULL);
}
static void adj_ensure(int u){
    if(degv[u]>=capv[u]){
        capv[u]=capv[u]?capv[u]*2:64;
        adj[u]=xrealloc(adj[u],(size_t)capv[u]*sizeof(int));
    }
}
static void adj_push(int u,int v){
    adj_ensure(u); adj[u][degv[u]++]=v;
}
static void adj_remove_val(int u,int v){
    for(int i=0;i<degv[u];i++) if(adj[u][i]==v){
        adj[u][i]=adj[u][degv[u]-1]; degv[u]--; return;
    }
    die("adj_remove_val: neighbour not found");
}
static void add_edge_raw(int u,int v){
    adjBits[(size_t)u*W+(v>>6)] |= (1ULL<<(v&63));
    adjBits[(size_t)v*W+(u>>6)] |= (1ULL<<(u&63));
    adj_push(u,v); adj_push(v,u);
    m_edges++;
}
static void remove_edge_raw(int u,int v){
    adjBits[(size_t)u*W+(v>>6)] &= ~(1ULL<<(v&63));
    adjBits[(size_t)v*W+(u>>6)] &= ~(1ULL<<(u&63));
    adj_remove_val(u,v); adj_remove_val(v,u);
    m_edges--;
}
static void graph_alloc(int n){
    N=n; W=(n+63)/64;
    adjBits=xmalloc((size_t)N*W*sizeof(uint64_t)); memset(adjBits,0,(size_t)N*W*sizeof(uint64_t));
    adj=xmalloc((size_t)N*sizeof(int*)); degv=xmalloc((size_t)N*sizeof(int)); capv=xmalloc((size_t)N*sizeof(int));
    for(int i=0;i<N;i++){ adj[i]=NULL; degv[i]=0; capv[i]=0; }
    m_edges=0; edges_n=0;
    if(!edges_cap){ edges_cap=1<<18; edges=xmalloc((size_t)edges_cap*sizeof(Edge)); }
}
static void rebuild_edges(void){
    edges_n=0;
    for(int u=0;u<N;u++) for(int i=0;i<degv[u];i++){
        int v=adj[u][i];
        if(v>u){
            if(edges_n>=edges_cap){ edges_cap*=2; edges=xrealloc(edges,(size_t)edges_cap*sizeof(Edge)); }
            edges[edges_n].u=u; edges[edges_n].v=v; edges_n++;
        }
    }
    if(edges_n!=m_edges) die("rebuild_edges: count mismatch");
}

/* Adding (u,v) creates a C4 iff u-v edge exists, u==v, or there is a
 * length-3 path u-x-y-v.  Early-exit scan over N(u) x N(x). */
static int creates_c4(int u,int v){
    if(u==v) return 1;
    if(has_edge(u,v)) return 1;
    for(int i=0;i<degv[u];i++){
        int x=adj[u][i];
        for(int j=0;j<degv[x];j++){
            int y=adj[x][j];
            if(y!=v && has_edge(y,v)) return 1;
        }
    }
    return 0;
}

/* ---------------- load / BK-generate ---------------- */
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
    rebuild_edges();
    printf("LOADED input=%s N=%d m_header=%lld m_read=%lld\n",path,n,mm,m_edges);
    return 1;
}

static uint64_t pair_index(int a,int b){ /* a<b */
    return (uint64_t)a*(uint64_t)N - (uint64_t)a*(uint64_t)(a+1)/2ULL + (uint64_t)(b-a-1);
}

static void bk_generate(uint64_t bk_seed){
    int n=8000;
    graph_alloc(n);
    uint64_t total=(uint64_t)n*(uint64_t)(n-1)/2ULL;
    uint64_t words=(total+63)/64;
    uint64_t *open=xmalloc((size_t)words*sizeof(uint64_t));
    memset(open,0xFF,(size_t)words*sizeof(uint64_t));
    if(total%64) open[words-1]=((total%64)==64)?~0ULL:((1ULL<<(total%64))-1ULL);
    uint32_t *perm=xmalloc((size_t)total*sizeof(uint32_t));
    uint64_t idx=0;
    for(int a=0;a<n;a++) for(int b=a+1;b<n;b++) perm[idx++]=(uint32_t)(a*n+b);
    /* Fisher-Yates with a dedicated stream (restore main stream after) */
    uint64_t save[4]; memcpy(save,rngs,sizeof(rngs)); rng_seed(bk_seed^0xB04D5EEDULL);
    for(uint64_t i=total-1;i>0;i--){
        uint64_t j=rng_next()%(i+1);
        uint32_t t=perm[i]; perm[i]=perm[j]; perm[j]=t;
    }
    memcpy(rngs,save,sizeof(rngs));
    int *seen=xmalloc((size_t)N*sizeof(int)); memset(seen,0,(size_t)N*sizeof(int));
    int tok=0;
    int *Na=NULL,*Nb=NULL,*N2a=NULL,*N2b=NULL; long long ca=0,cb=0,c2a=0,c2b=0;
    for(uint64_t pi=0;pi<total;pi++){
        int code=(int)perm[pi]; int a=code/N, b=code%N;
        uint64_t id=pair_index(a,b);
        if(!((open[id>>6]>>(id&63))&1ULL)) continue;
        /* snapshots of old neighbourhoods */
        ca=degv[a]; cb=degv[b];
        if(ca>0){ Na=xrealloc(Na,(size_t)ca*sizeof(int)); memcpy(Na,adj[a],(size_t)ca*sizeof(int)); }
        if(cb>0){ Nb=xrealloc(Nb,(size_t)cb*sizeof(int)); memcpy(Nb,adj[b],(size_t)cb*sizeof(int)); }
        tok++; if(tok==INT32_MAX){ memset(seen,0,(size_t)N*sizeof(int)); tok=1; }
        c2a=0;
        for(int i=0;i<ca;i++){ int x=Na[i]; for(int j=0;j<degv[x];j++){ int z=adj[x][j]; if(seen[z]!=tok){seen[z]=tok; N2a=xrealloc(N2a,(size_t)(c2a+1)*sizeof(int)); N2a[c2a++]=z;} } }
        tok++; if(tok==INT32_MAX){ memset(seen,0,(size_t)N*sizeof(int)); tok=1; }
        c2b=0;
        for(int i=0;i<cb;i++){ int x=Nb[i]; for(int j=0;j<degv[x];j++){ int z=adj[x][j]; if(seen[z]!=tok){seen[z]=tok; N2b=xrealloc(N2b,(size_t)(c2b+1)*sizeof(int)); N2b[c2b++]=z;} } }
        add_edge_raw(a,b);
        #define CLOSEPAIR(x,y) do{ int _x=(x),_y=(y); if(_x!=_y){ if(_x>_y){int _t=_x;_x=_y;_y=_t;} uint64_t _id=pair_index(_x,_y); open[_id>>6] &= ~(1ULL<<(_id&63)); } }while(0)
        CLOSEPAIR(a,b);
        for(long long i=0;i<ca;i++) for(long long j=0;j<cb;j++) CLOSEPAIR(Na[i],Nb[j]);
        for(long long i=0;i<c2b;i++) CLOSEPAIR(a,N2b[i]);
        for(long long i=0;i<c2a;i++) CLOSEPAIR(b,N2a[i]);
        #undef CLOSEPAIR
    }
    free(perm); free(open); free(seen); free(Na); free(Nb); free(N2a); free(N2b);
    rebuild_edges();
    printf("BK_GENERATED (fallback; input file absent) N=%d m=%lld bk_seed=%llu\n",
           N,m_edges,(unsigned long long)bk_seed);
}

/* ---------------- verification + degree stats ---------------- */
static int cmp_int32(const void *pa,const void *pb){
    int32_t a=*(const int32_t*)pa, b=*(const int32_t*)pb;
    return (a<b)?-1:(a>b)?1:0;
}
static long long verify_c4(const char *tag){
    long long sum=0; int dmin=INT32_MAX,dmax=0;
    double ss=0;
    for(int u=0;u<N;u++){ sum+=degv[u]; if(degv[u]<dmin)dmin=degv[u]; if(degv[u]>dmax)dmax=degv[u]; ss+=(double)degv[u]*(double)degv[u]; }
    if(sum!=2*m_edges) die("verify: degree sum != 2m");
    /* all neighbour-pair codes; a repeated code = a pair with codegree>=2 = C4 */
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
    double mean=(double)sum/(double)N;
    double var=ss/(double)N-mean*mean;
    printf("VERIFY[%s] m=%lld deg_min=%d deg_max=%d deg_mean=%.4f deg_sd=%.4f max_codegree=%lld pairs_codegree_ge2=%lld C4_free=%s\n",
           tag,m_edges,dmin,dmax,mean,sqrt(var>0?var:0),maxcodeg,badpairs,(badpairs==0)?"YES":"NO");
    fflush(stdout);
    return badpairs;
}

/* ---------------- 2-for-1 swaps ---------------- */
static int64_t *ctab=NULL; static size_t ctab_size=1<<16;
static int **snapN=NULL; static int *snapNlen=NULL; static int **snapN2=NULL; static int *snapN2len=NULL;
static int *snapSeen=NULL;
static Edge *cand=NULL; static long long cand_n=0,cand_cap=0;
static Edge *trial=NULL; static long long trial_cap=0;
static Edge *bestset=NULL; static long long best_cap=0;

static void cand_push(int x,int y){
    if(x==y) return;
    if(x>y){int t=x;x=y;y=t;}
    int64_t code=(int64_t)x*N+y;
    size_t h=((uint64_t)code*0x9e3779b97f4a7c15ULL)>>(64-16);
    /* ctab_size must stay 2^16 in this build */
    while(1){
        if(ctab[h]==-1){ ctab[h]=code; break; }
        if(ctab[h]==code) return;
        h=(h+1)&(ctab_size-1);
    }
    if(cand_n>=cand_cap){ cand_cap=cand_cap?cand_cap*2:8192; cand=xrealloc(cand,(size_t)cand_cap*sizeof(Edge)); }
    cand[cand_n].u=x; cand[cand_n].v=y; cand_n++;
}
static void shuffle_edges(Edge *e,long long n){
    for(long long i=n-1;i>0;i--){ long long j=rng_int((int)(i+1)); Edge t=e[i];e[i]=e[j];e[j]=t; }
}
/* snapshot N(s), N2(s) into slot k (grown buffers, reused) */
static int snap_tok=0;
static void snapshot_vertex(int slot,int s){
    if(snapNlen[slot]>0){ /* freeing not needed; we overwrite */ }
    snapN[slot]=xrealloc(snapN[slot],(size_t)(degv[s]>0?degv[s]:1)*sizeof(int));
    snapNlen[slot]=degv[s];
    if(degv[s]>0) memcpy(snapN[slot],adj[s],(size_t)degv[s]*sizeof(int));
    snap_tok++; if(snap_tok==INT32_MAX){ memset(snapSeen,0,(size_t)N*sizeof(int)); snap_tok=1; }
    long long c=0,cap=0;
    for(int i=0;i<degv[s];i++){
        int x=adj[s][i];
        for(int j=0;j<degv[x];j++){
            int z=adj[x][j];
            if(snapSeen[z]!=snap_tok){
                snapSeen[z]=snap_tok;
                if(c>=cap){ cap=cap?cap*2:256; snapN2[slot]=xrealloc(snapN2[slot],(size_t)cap*sizeof(int)); }
                snapN2[slot][c++]=z;
            }
        }
    }
    snapN2len[slot]=(int)c;
}

static long long run_swaps(double budget_sec,int equal_pct,int repair_tries,int deprioritize,int near_pct,
                           long long *out_attempts,long long *out_strict,long long *out_equal){
    double t0=now_sec();
    long long attempts=0, strict=0, equalacc=0;
    long long hist[16]; memset(hist,0,sizeof(hist));
    long long added_hist_sum=0;
    long long cand_total=0;
    /* allocate per-attempt workspaces */
    snapN=xmalloc(4*sizeof(int*)); snapN2=xmalloc(4*sizeof(int*));
    snapNlen=xmalloc(4*sizeof(int)); snapN2len=xmalloc(4*sizeof(int));
    for(int i=0;i<4;i++){ snapN[i]=NULL; snapN2[i]=NULL; snapNlen[i]=0; snapN2len[i]=0; }
    snapSeen=xmalloc((size_t)N*sizeof(int)); memset(snapSeen,0,(size_t)N*sizeof(int));
    ctab=xmalloc(ctab_size*sizeof(int64_t));
    while(now_sec()-t0 < budget_sec){
        attempts++;
        /* ---- pick e1 ---- */
        long long i1=rng_int((int)edges_n);
        int a1=edges[i1].u, b1=edges[i1].v;
        /* ---- pick e2 ---- */
        int a2=-1,b2=-1;
        if(rng_pct()>=near_pct){
            long long i2; int tries=0;
            do{ i2=rng_int((int)edges_n); tries++; }while(i2==i1 && tries<20);
            a2=edges[i2].u; b2=edges[i2].v;
        }else{
            for(int tries=0;tries<20;tries++){
                int s = rng_pct()<50 ? a1 : b1;
                if(degv[s]==0) continue;
                int x = adj[s][rng_int(degv[s])];
                int t = x;
                if(rng_pct()<50 && degv[x]>0) t = adj[x][rng_int(degv[x])];
                if(degv[t]==0) continue;
                int z = adj[t][rng_int(degv[t])];
                if((t==a1&&z==b1)||(t==b1&&z==a1)) continue;
                a2=t; b2=z; break;
            }
            if(a2<0){ long long i2=rng_int((int)edges_n); a2=edges[i2].u; b2=edges[i2].v; }
        }
        if(a2<0) continue;
        if((a1==a2&&b1==b2)||(a1==b2&&b1==a2)) continue; /* same edge */
        /* ---- snapshots BEFORE removal (slots: 0=a1 1=b1 2=a2 3=b2) ---- */
        snapshot_vertex(0,a1); snapshot_vertex(1,b1);
        snapshot_vertex(2,a2); snapshot_vertex(3,b2);
        /* ---- candidate superset ---- */
        memset(ctab,0xFF,ctab_size*sizeof(int64_t));
        cand_n=0;
        const int ends[2][2]={{0,1},{2,3}};
        const int ev[2][2]={{a1,b1},{a2,b2}};
        for(int e=0;e<2;e++){
            int ia=ends[e][0], ib=ends[e][1], a=ev[e][0], b=ev[e][1];
            for(int i=0;i<snapNlen[ia];i++) for(int j=0;j<snapNlen[ib];j++) cand_push(snapN[ia][i],snapN[ib][j]);
            for(int i=0;i<snapNlen[ib];i++) cand_push(a,snapN[ib][i]);
            for(int i=0;i<snapN2len[ib];i++) cand_push(a,snapN2[ib][i]);
            cand_push(a,b);
            for(int i=0;i<snapNlen[ia];i++) cand_push(b,snapN[ia][i]);
            for(int i=0;i<snapN2len[ia];i++) cand_push(b,snapN2[ia][i]);
        }
        cand_total+=cand_n;
        /* ---- remove e1,e2 ---- */
        remove_edge_raw(a1,b1); remove_edge_raw(a2,b2);
        if(cand_n>best_cap){ best_cap=cand_n; bestset=xrealloc(bestset,(size_t)best_cap*sizeof(Edge)); }
        if(cand_n>trial_cap){ trial_cap=cand_n; trial=xrealloc(trial,(size_t)trial_cap*sizeof(Edge)); }
        long long bestcount=-1;
        int r1u=a1<b1?a1:b1, r1v=a1<b1?b1:a1;
        int r2u=a2<b2?a2:b2, r2v=a2<b2?b2:a2;
        for(int tr=0;tr<repair_tries;tr++){
            shuffle_edges(cand,cand_n);
            long long tc=0;
            int passes = deprioritize?2:1;
            for(int pass=0;pass<passes;pass++){
              for(long long c=0;c<cand_n;c++){
                int u=cand[c].u, v=cand[c].v;
                int is_removed = (u==r1u&&v==r1v)||(u==r2u&&v==r2v);
                if(deprioritize && pass==0 && is_removed) continue;
                if(deprioritize && pass==1 && !is_removed) continue;
                if(!creates_c4(u,v)){
                    add_edge_raw(u,v);
                    trial[tc].u=u; trial[tc].v=v; tc++;
                }
              }
            }
            if(tc>bestcount){ bestcount=tc; if(tc>0) memcpy(bestset,trial,(size_t)tc*sizeof(Edge)); }
            if(tc>=3) break; /* strict gain already; (trial edges still in graph) */
            for(long long c=0;c<tc;c++) remove_edge_raw(trial[c].u,trial[c].v);
        }
        /* graph is currently G-e1-e2 unless we broke with >=3 in graph (handled below) */
        int in_graph_trial_inplace = (bestcount>=3);
        int h = bestcount<0?0:(bestcount>15?15:(int)bestcount);
        hist[h]++; added_hist_sum+=bestcount;
        int accept=0, is_equal=0;
        if(bestcount>2) accept=1;
        else if(bestcount==2){
            int same = ((bestset[0].u==a1&&bestset[0].v==b1)||(bestset[0].u==b1&&bestset[0].v==a1)) &&
                       ((bestset[1].u==a2&&bestset[1].v==b2)||(bestset[1].u==b2&&bestset[1].v==a2));
            int same2 = ((bestset[0].u==a2&&bestset[0].v==b2)||(bestset[0].u==b2&&bestset[0].v==a2)) &&
                        ((bestset[1].u==a1&&bestset[1].v==b1)||(bestset[1].u==b1&&bestset[1].v==a1));
            if(!same && !same2 && rng_pct()<equal_pct){ accept=1; is_equal=1; }
        }
        if(accept){
            if(!in_graph_trial_inplace){
                for(long long c=0;c<bestcount;c++) add_edge_raw(bestset[c].u,bestset[c].v);
            }
            /* if in_graph_trial_inplace, bestset == trial edges currently present */
            if(is_equal) equalacc++; else strict++;
            rebuild_edges();
        }else{
            if(in_graph_trial_inplace){
                for(long long c=0;c<bestcount;c++) remove_edge_raw(bestset[c].u,bestset[c].v);
            }
            add_edge_raw(a1,b1); add_edge_raw(a2,b2);
        }
        if(attempts%500==0){
            printf("SWAPPROGRESS elapsed=%.1f attempts=%lld strict=%lld equal=%lld m=%lld\n",
                   now_sec()-t0,attempts,strict,equalacc,m_edges);
            fflush(stdout);
        }
    }
    printf("SWAPDONE attempts=%lld accepted_strict=%lld accepted_equal=%lld m_final=%lld best_hist[0..8]=%lld %lld %lld %lld %lld %lld %lld %lld %lld (9plus=%lld) mean_best_added=%.4f mean_candidates=%.1f\n",
           attempts,strict,equalacc,m_edges,
           hist[0],hist[1],hist[2],hist[3],hist[4],hist[5],hist[6],hist[7],hist[8],
           hist[9]+hist[10]+hist[11]+hist[12]+hist[13]+hist[14]+hist[15],
           attempts?(double)added_hist_sum/(double)attempts:0.0,
           attempts?(double)cand_total/(double)attempts:0.0);
    fflush(stdout);
    *out_attempts=attempts; *out_strict=strict; *out_equal=equalacc;
    return m_edges;
}

/* ---------------- (1,2)-swap LS for alpha (ARW-style) ---------------- */
static char *inS=NULL; static int *cntLS=NULL,*soleLS=NULL,*count1=NULL,*tabuUntil=NULL;
static int *zeroSet=NULL,*zeroPos=NULL,zeroSize=0;
static int *oneSet=NULL,*onePos=NULL,oneSize=0;
static int *twoSet=NULL,*twoPos=NULL,twoSize=0;
static int Ssize=0; static long long lsIter=0;
static char *bestS=NULL; static int bestSizeLS=0;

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
static int *sortKey=NULL;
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
    /* greedy: smallest degree first (random tie-break) */
    for(int i=0;i<N;i++){ order[i]=i; sortKey[i]=degv[i]*1024+(rng_next()&1023); }
    qsort(order,N,sizeof(int),cmp_idx_key);
    for(int i=0;i<N;i++){ int v=order[i]; if(cntLS[v]==0) ls_add(v); }
    ls_record_best();
    long long plateau_since=0;
    long long since_best_perturb=0;
    while(now_sec()-t0 < budget_sec){
        while(zeroSize>0){
            int v;
            /* prefer non-tabu zero vertex */
            v=zeroSet[rng_int(zeroSize)];
            for(int t=0;t<8 && tabuUntil[v]>(int)lsIter;t++) v=zeroSet[rng_int(zeroSize)];
            ls_add(v);
        }
        ls_record_best();
        /* ---- try a (1,2) swap ---- */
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
        /* ---- (1,1) plateau swap ---- */
        if(oneSize==0) break;
        int v=oneSet[rng_int(oneSize)];
        for(int t=0;t<10 && tabuUntil[v]>(int)lsIter;t++) v=oneSet[rng_int(oneSize)];
        int s=soleLS[v];
        if(s<0){ /* stale sole guard */ soleLS[v]=find_sole(v); s=soleLS[v]; if(s<0){ ls_remove(v); continue; } }
        ls_remove(s); tabuUntil[s]=(int)lsIter+20;
        ls_add(v);
        lsIter++; plateau_since++;
        if(Ssize>bestSizeLS){ ls_record_best(); plateau_since=0; since_best_perturb=0; }
        /* ---- perturbation / restart ---- */
        if(plateau_since>3000){
            plateau_since=0; since_best_perturb++;
            if(since_best_perturb>40){
                /* fresh greedy restart */
                ls_reset();
                for(int i=0;i<N;i++){ order[i]=i; sortKey[i]=degv[i]*1024+(rng_next()&1023); }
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
    rebuild_edges();
    for(long long i=0;i<edges_n;i++) if(bestS[edges[i].u]&&bestS[edges[i].v]) bad++;
    printf("VERIFY_IS[%s] claimed=%d counted=%lld internal_edges=%lld %s\n",
           tag,expect,cnt,bad,(bad==0&&cnt==expect)?"OK":"FAIL");
    fflush(stdout);
}

/* ---------------- output ---------------- */
static int cmp_edge(const void *pa,const void *pb){
    const Edge *a=pa,*b=pb;
    if(a->u!=b->u) return a->u<b->u?-1:1;
    return a->v<b->v?-1:(a->v>b->v)?1:0;
}
static int write_edges(const char *path){
    rebuild_edges();
    Edge *sorted=xmalloc((size_t)(edges_n?edges_n:1)*sizeof(Edge));
    memcpy(sorted,edges,(size_t)edges_n*sizeof(Edge));
    qsort(sorted,edges_n,sizeof(Edge),cmp_edge);
    FILE *f=fopen(path,"w"); if(!f){ free(sorted); return 0; }
    fprintf(f,"%d %lld\n",N,m_edges);
    for(long long i=0;i<edges_n;i++) fprintf(f,"%d %d\n",sorted[i].u,sorted[i].v);
    fclose(f); free(sorted);
    printf("WROTE %s N=%d m=%lld\n",path,N,m_edges);
    return 1;
}

int main(int argc,char **argv){
    const char *inpath  = argc>1?argv[1]:"Erdos159/experiments/subL/data/subK_edges_N8000.txt";
    const char *outpath = argc>2?argv[2]:"Erdos159/experiments/subL/data/subL_edges_N8000.txt";
    double swap_sec     = argc>3?atof(argv[3]):300.0;
    uint64_t seed       = argc>4?strtoull(argv[4],NULL,10):20261210ULL;
    double ls_before    = argc>5?atof(argv[5]):20.0;
    double ls_after     = argc>6?atof(argv[6]):45.0;
    int equal_pct       = argc>7?atoi(argv[7]):5;
    int repair_tries    = argc>8?atoi(argv[8]):1;
    int deprioritize    = argc>9?atoi(argv[9]):1;
    int near_pct        = argc>10?atoi(argv[10]):50;
    double wall0=now_sec();
    rng_seed(seed);
    printf("START subL_2for1 input=%s output=%s swap_seconds=%.1f seed=%llu ls_before=%.1f ls_after=%.1f equal_pct=%d repair_tries=%d deprioritize_removed=%d near_pct=%d\n",
           inpath,outpath,swap_sec,(unsigned long long)seed,ls_before,ls_after,equal_pct,repair_tries,deprioritize,near_pct);
    fflush(stdout);
    int loaded=load_graph(inpath);
    if(loaded==0){
        printf("WARNING input file not found; generating Bohman-Keevash fallback graph\n");
        bk_generate(seed);
    }else if(loaded<0) die("input parse error");
    printf("NOTE expected_subK_m=156977 (from task statement)\n");
    double n34=pow((double)N,0.75), n32=pow((double)N,1.5);
    printf("N=%d N^(3/4)=%.4f N^(3/2)=%.2f\n",N,n34,n32);
    long long bad0=verify_c4("initial");
    long long m0=m_edges;
    printf("RESULT initial_m=%lld initial_m_over_N32=%.6f\n",m0,(double)m0/n32);
    int alpha_before=-1;
    if(ls_before>0){
        double t=now_sec();
        alpha_before=ls_run(ls_before);
        verify_independent("before",alpha_before);
        printf("RESULT alpha_before_LS=%d alpha_before_over_N34=%.4f ls_before_seconds=%.2f\n",
               alpha_before,(double)alpha_before/n34,now_sec()-t);
        fflush(stdout);
    }
    long long attempts=0,strict=0,equalacc=0;
    double tsw=now_sec();
    if(swap_sec>0) run_swaps(swap_sec,equal_pct,repair_tries,deprioritize,near_pct,&attempts,&strict,&equalacc);
    double swap_elapsed=now_sec()-tsw;
    long long bad1=verify_c4("after_swaps");
    long long m1=m_edges;
    printf("RESULT final_m=%lld delta_m=%lld final_m_over_N32=%.6f swap_seconds=%.2f attempts=%lld accepted_strict=%lld accepted_equal=%lld\n",
           m1,m1-m0,(double)m1/n32,swap_elapsed,attempts,strict,equalacc);
    int alpha_after=-1;
    if(ls_after>0){
        double t=now_sec();
        alpha_after=ls_run(ls_after);
        verify_independent("after",alpha_after);
        printf("RESULT alpha_after_LS=%d alpha_after_over_N34=%.4f ls_after_seconds=%.2f\n",
               alpha_after,(double)alpha_after/n34,now_sec()-t);
        fflush(stdout);
    }
    int wrote=0;
    if(m1>m0) wrote=write_edges(outpath);
    printf("RESULT summary input_found=%d initial_m=%lld final_m=%lld delta=%lld alpha_before=%d alpha_after=%d alpha_before_over_N34=%.4f alpha_after_over_N34=%.4f C4_bad_before=%lld C4_bad_after=%lld wrote_improved_dump=%d total_program_seconds=%.2f\n",
           loaded==1,m0,m1,m1-m0,alpha_before,alpha_after,
           alpha_before>=0?(double)alpha_before/n34:0.0,
           alpha_after>=0?(double)alpha_after/n34:0.0,
           bad0,bad1,wrote,now_sec()-wall0);
    return 0;
}
