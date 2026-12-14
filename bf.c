#include <stdio.h>
#include <stdlib.h>
// independent implementation: direct 4-index definition, pi_i<pi_j<pi_{i+1}<pi_{j+1} (13-24), pi_j<pi_i<pi_{j+1}<pi_{i+1} (24-13), i+1<j
int n; int p[16]; long long cA,cB;
static void check(){
  int a=0,b=0;
  for(int i=0;i+3<n && !(a&&b);i++) for(int j=i+2;j+1<n;j++){
    if(p[i]<p[j]&&p[j]<p[i+1]&&p[i+1]<p[j+1]) a=1;
    if(p[j]<p[i]&&p[i]<p[j+1]&&p[j+1]<p[i+1]) b=1;
  }
  if(!a)cA++; if(!b)cB++;
}
static void rec(int k,int used){ if(k==n){check();return;} for(int v=0;v<n;v++) if(!(used>>v&1)){p[k]=v;rec(k+1,used|1<<v);} }
int main(int c,char**v){ int N=atoi(v[1]); for(n=1;n<=N;n++){cA=cB=0;rec(0,0);printf("%d %lld %lld\n",n,cA,cB);fflush(stdout);} }
