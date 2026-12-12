/* Paper 5, M11: exact binary recurrence check at (223,7).
   Compile with gcc -std=c11 -O3 verify_paper5_m11_223.c -o check223.
   All coefficients are in F_7. No libraries beyond C11. */
#include <stdio.h>
#include <stdint.h>
#include <inttypes.h>
#include <stdlib.h>
enum { M=223, D=38, HALF=19, N=1<<HALF, R=7, SIZE=823543 };
static const int g[] = {1,0,0,2,0,2,3,-1,-3,-3,1,-2,3,-2,-1,-3,0,-3,3,
                         1,1,2,0,2,-3,0,-3,-1,3,-2,3,-1,-2,-2,1,-1,2,-1};
static int q[D+1], head[SIZE], link[N];
static unsigned char row[D][M], left[N][M-D], right[N][M-D];
static uint64_t matches, binary;
static void check(int ok) { if (!ok) {puts("FAIL"); exit(1);} }

static void prepare(void) {
    /* q = (X-1)g, descending coefficients. Verify X^223 = 1 mod q. */
    for (int i=0;i<D;i++) {q[i]+=g[i]; q[i+1]-=g[i];}
    check(q[0]==1);
    int rem[M+1]={0}; rem[M]=1;
    for (int i=M;i>=D;i--)
        for (int j=D;j>=0;j--)
            rem[i-j]=(rem[i-j]-rem[i]*q[j]+70)%7;
    for (int i=0;i<D;i++) check(rem[i]==(i==0));
    int x=1;
    for (int i=1;i<=37;i++) {x=x*7%M; check((x==1)==(i==37));}
    for (int i=0;i<D;i++) {
        row[i][i]=1;
        for (int k=D;k<M;k++) {
            int v=0;
            for (int j=1;j<=D;j++) v-=q[j]*row[i][k-j];
            row[i][k]=(v%7+7)%7;
        }
    }
    for (int b=1;b<N;b++) {
        int a=b&(b-1), j=0;
        for (int t=b^a;t>1;t>>=1) j++;
        for (int k=0;k<M-D;k++) {
            left[b][k]=(left[a][k]+row[j][D+k])%7;
            right[b][k]=(right[a][k]+row[j+HALF][D+k])%7;
        }
    }
}

int main(void) {
    prepare();
    for (int a=0;a<N;a++) {
        int key=0;
        for (int k=0;k<R;k++) key=7*key+left[a][k];
        link[a]=head[key]; head[key]=a+1;
    }
    for (int b=0;b<N;b++) {
        int keys[1<<R]={0};
        for (int k=0;k<R;k++) {
            int v=right[b][k];
            for (int t=0;t<(1<<k);t++) {
                int base=7*keys[t];
                keys[t+(1<<k)]=base+(8-v)%7;
                keys[t]=base+(7-v)%7;
            }
        }
        for (int t=0;t<(1<<R);t++)
            for (int ptr=head[keys[t]];ptr;ptr=link[ptr-1]) {
                int a=ptr-1, k=R;
                matches++;
                while (k<M-D && (left[a][k]+right[b][k])%7<2) k++;
                if (k==M-D) {
                    binary++;
                    check((a==0 && b==0) || (a==N-1 && b==N-1));
                }
            }
    }
    check(binary==2);
    printf("PASS: matches=%" PRIu64 ", binary=%" PRIu64 "\n", matches,binary);
    return 0;
}
