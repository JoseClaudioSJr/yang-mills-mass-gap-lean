#include <array>
#include <vector>
#include <cstdint>
#include <iostream>
#include <algorithm>
#include <cassert>
#include <limits>
#include <string>
using namespace std;
using U=uint64_t; using W=__uint128_t;
string dec(W x){if(!x)return "0";string s;while(x){s+=char('0'+x%10);x/=10;}reverse(s.begin(),s.end());return s;}
constexpr int K=22,L=16,V=L*L*L*L, NV=2*V, NE=6*NV;
using X=array<int,4>;
int dir[16]={0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0};
int sh[4]={0,3,5,6};
int parity(X x){int p=0; for(int i=0;i<4;i++)p|=(x[i]&1)<<i;return p;}
int col(X x,int d){for(int j=0;j<4;j++)if(dir[parity(x)^sh[j]]==d)return j;abort();}
X shift(X x,int d,int s=1){x[d]=(x[d]+s+L)%L;return x;}
int idx(X x){return x[0]+L*(x[1]+L*(x[2]+L*x[3]));}
X coord(int n){X x;for(auto &v:x){v=n%L;n/=L;}return x;}
int id(X x,int d){int c=col(x,d);assert(c==1||c==2);return 2*idx(x)+c-1;}
vector<array<int,6>> adj(NV), lab(NV);vector<int> rev(NE);
struct Row{vector<U>a,b;vector<int> active,next;Row(int n):a(n),b(n){};void reset(int e){for(int i:active)a[i]=0;active.clear();active.push_back(e);a[e]=1;}template<class F>void step(F f){next.clear();for(int i:active){U n=a[i];f(i,[&](int j){if(!b[j])next.push_back(j);b[j]+=n;});a[i]=0;}a.swap(b);active.swap(next);}W norm(){W out=0;for(int i:active)out+=(__uint128_t)a[i]*a[i];return out;}};
int main(){
 W maxrow=1; for(int k=0;k<K;k++) maxrow*=6; assert(maxrow<=numeric_limits<U>::max()); assert(maxrow*maxrow < (W(1)<<120));
 for(int i=0;i<V;i++){X x=coord(i);for(int c=1;c<=2;c++){int d=dir[parity(x)^sh[c]], k=0;
 for(int j=0;j<4;j++)if(j!=d)for(int s=0;s<2;s++){
 X y=s?shift(x,j,-1):x;array<X,4> xx={y,y,shift(y,d),shift(y,j)};array<int,4> dd={d,j,j,d};int n=0,lb=-1;
 for(int a=0;a<4;a++)if(col(xx[a],dd[a])==3){lb=parity(xx[a])*4+dd[a];}assert(lb>=0);
 for(int a=0;a<4;a++)if(col(xx[a],dd[a])==3-c){adj[2*i+c-1][k]=id(xx[a],dd[a]);lab[2*i+c-1][k++]=lb;n++;}assert(n==1);
 }assert(k==6);auto z=adj[2*i+c-1];sort(z.begin(),z.end());assert(unique(z.begin(),z.end())==z.end());}}
 for(int i=0;i<NV;i++)for(int k=0;k<6;k++){int j=adj[i][k];auto it=find(adj[j].begin(),adj[j].end(),i);assert(it!=adj[j].end());rev[6*i+k]=6*j+(it-adj[j].begin());}
 for(int e=0;e<NE;e++)assert(rev[rev[e]]==e);
 array<W,K+1>A{},P{};array<array<W,K+1>,64>N{};array<int,64> labelcount{};
 Row a(NV),b(NE),c(NE);
 auto va=[](int i,auto emit){for(int j:adj[i])emit(j);};
 auto vb=[](int e,auto emit){int v=rev[e]/6;for(int j=0;j<6;j++)if(6*v+j!=rev[e])emit(6*v+j);};
 for(int p=0;p<16;p++){X x;for(int i=0;i<4;i++)x[i]=(p>>i)&1;for(int cl=1;cl<=2;cl++){
 int u=2*idx(x)+cl-1;a.reset(u);cerr<<p<<" "<<cl;for(int k=1;k<=K;k++){a.step(va);W val=a.norm();A[k]=max(A[k],val);cerr<<" "<<dec(val);}cerr<<"\n";
 if(cl!=1)continue;
 for(int i=0;i<6;i++){int e=6*u+i,lb=lab[u][i];labelcount[lb]+=2;b.reset(e);c.reset(rev[e]);for(int k=1;k<=K;k++){b.step(vb);c.step(vb);P[k]=max({P[k],b.norm(),c.norm()});__uint128_t ret=0;for(int f:b.active)ret+=(__uint128_t)b.a[f]*c.a[rev[f]];N[lb][k]+=2*ret;}}
 }}
 int nl=0;for(int i=0;i<64;i++)if(labelcount[i]){assert(labelcount[i]==12);nl++;}assert(nl==16);
 // Torus counts dominate infinite lattice counts by lifting; equality only for lengths <L.
 // Every column norm of B^k is a row norm via reversal. Cauchy-Schwarz gives max entry of B^(2k) <= P[k].
 // The periodic quotient can only increase row norms relative to the infinite graph.
 cout<<"m A N P_upper\n"; for(int k=1;k<=K;k++){W n=0;for(auto &r:N)n=max(n,r[k]);cout<<2*k<<" "<<dec(A[k])<<" "<<dec(n)<<" "<<dec(P[k])<<"\n";}
}
