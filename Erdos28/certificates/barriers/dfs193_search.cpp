#include <bits/stdc++.h>
using namespace std;
static const int P=193;
static const int H[3]={1,84,108};
int orb_id[P];
vector<vector<int>> orbs;
int L=65, sz[65];
vector<pair<int,int>> pair_sum_sp[65][65];
vector<pair<int,int>> cover_pairs[65];
int orbit_pos[65];
bool inS[65];
unsigned long long pairMask0[65][65], pairMask1[65][65];
unsigned long long selfMask0[65], selfMask1[65];
unsigned long long unc0=0, unc1=0;
unsigned long long curcov0[65], curcov1[65];
unsigned long long covbak0[13][65], covbak1[13][65];
int sel[20], ssel=0;
int rsum[65];
int uncovered=0;
long long nodes=0, pruned=0, leaves=0, valid=0, node_limit=0, cand_tries=0;
int target_a, eps0, targetK, min_a, max_a;
int cand_order[65], ncand;

inline bool add_orbit(int j, int sign){
    bool ok=true;
    for(auto &pr: pair_sum_sp[j][j]){
        int c=pr.first, v=pr.second*sign;
        int old=rsum[c]; int nw=old+v; rsum[c]=nw;
        if(old==0 && nw>0){ uncovered--; if(c<64) unc0 &= ~(1ULL<<c); else unc1 &= ~1ULL; }
        if(old>0 && nw==0){ uncovered++; if(c<64) unc0 |= (1ULL<<c); else unc1 |= 1ULL; }
        if(nw>7) ok=false;
    }
    for(int k=0;k<ssel;k++){
        int i=sel[k]; int x=min(i,j), y=max(i,j);
        for(auto &pr: pair_sum_sp[x][y]){
            int c=pr.first, v=pr.second*sign;
            int old=rsum[c]; int nw=old+v; rsum[c]=nw;
            if(old==0 && nw>0){ uncovered--; if(c<64) unc0 &= ~(1ULL<<c); else unc1 &= ~1ULL; }
            if(old>0 && nw==0){ uncovered++; if(c<64) unc0 |= (1ULL<<c); else unc1 |= 1ULL; }
            if(nw>7) ok=false;
        }
    }
    return ok;
}

inline bool dead_target(int next_idx){
    for(int c=0;c<65;c++) if(rsum[c]==0){
        bool ok=false;
        for(auto &pr: cover_pairs[c]){
            int u=pr.first,v=pr.second;
            bool au=inS[u] || (orbit_pos[u]>=next_idx);
            bool av=inS[v] || (orbit_pos[v]>=next_idx);
            if(au && av){ ok=true; break; }
        }
        if(!ok) return true;
    }
    return false;
}
inline bool check_after_add(int new_chosen, int new_ssel){
    int rem=target_a-new_chosen;
    if(rem<0) return false;
    if(rem==0) return uncovered==0;
    long long maxnew=3LL*(rem*new_ssel + rem*(rem+1)/2);
    if(uncovered>maxnew) return false;
    return true;
}

inline bool cov_possible_after(int j, int next_idx, int rem){
    unsigned long long u0 = unc0 & ~curcov0[j];
    unsigned long long u1 = unc1 & ~curcov1[j];
    int uncnt = __builtin_popcountll(u0)+__builtin_popcountll(u1);
    if(rem==0) return uncnt==0;
    int top[12]; for(int q=0;q<12;q++) top[q]=-1;
    for(int ii=next_idx; ii<ncand; ii++){
        int u=cand_order[ii];
        unsigned long long m0=curcov0[u]|pairMask0[j][u];
        unsigned long long m1=curcov1[u]|pairMask1[j][u];
        int gain=__builtin_popcountll(m0 & u0)+__builtin_popcountll(m1 & u1);
        if(gain>top[rem-1]){
            int q=rem-1; while(q>0 && top[q-1]<gain){ top[q]=top[q-1]; q--; }
            top[q]=gain;
        }
    }
    int sum=0; for(int q=0;q<rem;q++) sum+=max(0,top[q]);
    long long maxnew=sum + 3LL*rem*(rem-1)/2;
    return uncnt <= maxnew;
}

void dfs(int start_idx, int chosen){
    nodes++;
    if(node_limit && nodes>node_limit) return;
    int need_min = (chosen < min_a) ? (min_a - chosen) : 0;
    int last_excl = ncand - (need_min>1 ? (need_min-1) : 0);
    for(int idx=start_idx; idx<last_excl; idx++){
        cand_tries++;
        int j=cand_order[idx];
        int new_chosen = chosen+1;
        int rem_left = max_a - new_chosen;
        // coverage feasibility with at most rem_left further orbits
        int rem_for_cov = rem_left;
        if(rem_for_cov < 0) continue;
        if(!cov_possible_after(j, idx+1, rem_for_cov)){ pruned++; continue; }
        bool ok=add_orbit(j,+1);
        int lev=ssel;
        sel[ssel++]=j; inS[j]=true;
        if(ok && check_after_add(new_chosen, ssel)){
            if(!dead_target(idx+1)){
                bool done=false;
                if(new_chosen>=min_a && uncovered==0){
                    // valid solution at K = 3*new_chosen + eps0
                    valid++;
                    printf("VALID K=%d a=%d eps=%d:", 3*new_chosen+eps0, new_chosen, eps0);
                    for(int i=0;i<ssel;i++) printf(" %d",sel[i]);
                    printf("\n");
                    done=true;
                }
                if(!done && new_chosen < max_a){
                    memcpy(covbak0[lev], curcov0, sizeof(curcov0));
                    memcpy(covbak1[lev], curcov1, sizeof(curcov1));
                    for(int u=0;u<L;u++){ curcov0[u]|=pairMask0[j][u]; curcov1[u]|=pairMask1[j][u]; }
                    dfs(idx+1, new_chosen);
                    memcpy(curcov0,covbak0[lev],sizeof(curcov0));
                    memcpy(curcov1,covbak1[lev],sizeof(curcov1));
                    if(node_limit && nodes>node_limit){ inS[j]=false; ssel--; add_orbit(j,-1); return; }
                }
            } else pruned++;
        } else pruned++;
        inS[j]=false; ssel--; add_orbit(j,-1);
    }
}

int main(int argc,char**argv){
    int epsarg=argc>1?atoi(argv[1]):0;
    node_limit=argc>2?atoll(argv[2]):0;
    eps0=epsarg;
    min_a = eps0?7:8;
    max_a = 10;
    target_a = max_a;
    targetK = 3*max_a + eps0;
    memset(orb_id,-1,sizeof(orb_id));
    orbs.push_back({0});
    int vis[P]={0}; vis[0]=1;
    for(int a=1;a<P;a++){
        if(vis[a]) continue;
        vector<int> o={a,(a*84)%P,(a*108)%P}; sort(o.begin(),o.end());
        for(int y:o) vis[y]=1;
        orbs.push_back(o);
    }
    L=orbs.size();
    for(int i=0;i<L;i++){ sz[i]=orbs[i].size(); for(int y:orbs[i]) orb_id[y]=i; }
    static int ps[65][65][65];
    for(int i=0;i<L;i++)for(int j=i;j<L;j++){
        for(int a:orbs[i])for(int b:orbs[j]){ int s=(a+b)%P; ps[i][j][orb_id[s]]++; }
        if(i<j) for(int c=0;c<65;c++) ps[i][j][c]*=2;
        for(int c=0;c<65;c++){ if(ps[i][j][c]){ int v=ps[i][j][c]/sz[c]; if(v) pair_sum_sp[i][j].push_back({c,v}); } }
    }
    memset(orbit_pos,-1,sizeof(orbit_pos));
    for(int i=0;i<L;i++)for(int j=i;j<L;j++)for(auto &pr: pair_sum_sp[i][j]) cover_pairs[pr.first].push_back({i,j});
    memset(pairMask0,0,sizeof(pairMask0)); memset(pairMask1,0,sizeof(pairMask1));
    for(int i=0;i<L;i++)for(int j=i;j<L;j++)for(auto &pr: pair_sum_sp[i][j]){
        int c=pr.first; if(c<64){ pairMask0[i][j]|=(1ULL<<c); } else { pairMask1[i][j]|=1ULL; }
    }
    for(int i=0;i<L;i++)for(int j=i+1;j<L;j++){
        pairMask0[j][i]=pairMask0[i][j]; pairMask1[j][i]=pairMask1[i][j];
    }
    for(int i=0;i<L;i++){ selfMask0[i]=pairMask0[i][i]; selfMask1[i]=pairMask1[i][i]; }
    int o1=orb_id[1];
    ncand=0;
    for(int i=1;i<L;i++) if(i!=o1) cand_order[ncand++]=i;
    for(int q=0;q<ncand;q++) orbit_pos[cand_order[q]]=q;
    memset(inS,0,sizeof(inS));
    memset(rsum,0,sizeof(rsum));
    uncovered=65; unc0=~0ULL; unc1=1ULL; ssel=0;
    sel[ssel++]=o1; add_orbit(o1,+1); inS[o1]=true;
    if(eps0){ sel[ssel++]=0; add_orbit(0,+1); inS[0]=true; }
    for(int u=0;u<L;u++){
        unsigned long long m0=selfMask0[u], m1=selfMask1[u];
        m0|=pairMask0[o1][u]; m1|=pairMask1[o1][u];
        if(eps0){ m0|=pairMask0[0][u]; m1|=pairMask1[0][u]; }
        curcov0[u]=m0; curcov1[u]=m1;
    }
    int chosen_init=(eps0? ssel-1 : ssel);
    clock_t t0=clock();
    if(check_after_add(chosen_init, ssel)) dfs(0, chosen_init);
    long long ticks=(long long)(clock()-t0);
    printf("DFS eps=%d min_a=%d max_a=%d nodes=%lld tries=%lld leaves=%lld pruned=%lld valid=%lld ticks=%lld limit=%lld\n",eps0,min_a,max_a,nodes,cand_tries,leaves,pruned,valid,ticks,node_limit);
    return 0;
}
