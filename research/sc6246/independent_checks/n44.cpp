// Contagem independente: N_m = sum_{arestas orientadas e com etiqueta D = u} (B^m)_{ee}, m <= 20,
// no toro de lado 22 (sem enrolamento para m <= 20), grafo B-C com coloracao periodo 2.
#include <vector>
#include <string>
static std::string u128(__uint128_t x){if(!x)return "0";std::string s;while(x){s.insert(s.begin(),char('0'+int(x%10)));x/=10;}return s;}
#include <array>
#include <cstdio>
#include <cassert>
#include <cstdlib>
#include <algorithm>
using namespace std;
constexpr int L=16, V=L*L*L*L;
int dirs[16]={0,0,2,3,3,1,2,1,1,2,1,3,3,2,0,0}, sh[4]={0,3,5,6};
typedef array<int,4> X;
int par(const X&x){int p=0;for(int i=0;i<4;i++)p|=(x[i]&1)<<i;return p;}
int fam(const X&x,int d){for(int k=0;k<4;k++)if(dirs[par(x)^sh[k]]==d)return k;abort();}
X sft(X x,int d,int s=1){x[d]=((x[d]+s)%L+L)%L;return x;}
int idx(const X&x){return x[0]+L*(x[1]+L*(x[2]+L*x[3]));}
X crd(int n){X x;for(int i=0;i<4;i++){x[i]=n%L;n/=L;}return x;}
long lid(const X&x,int d){return 4L*idx(x)+d;}
int main(){
  // vertices = links of family 1 or 2; edges = plaquettes (one B, one C, one D)
  vector<long> vid(4L*V,-1); vector<long> links;
  for(int n=0;n<V;n++){X x=crd(n);for(int d=0;d<4;d++){int f=fam(x,d);if(f==1||f==2){vid[lid(x,d)]=links.size();links.push_back(lid(x,d));}}}
  long NVt=links.size();
  vector<array<long,6>> nb(NVt), dl(NVt);
  for(long v=0;v<NVt;v++){long l=links[v];X x=crd(l/4);int mu=l%4;int k=0;int fv=fam(x,mu);
    for(int nu=0;nu<4;nu++){if(nu==mu)continue;int a=min(mu,nu),b=max(mu,nu);
      for(int s=0;s<2;s++){X base=s?sft(x,nu,-1):x;
        X p0=base,p1=sft(base,a),p2=sft(base,b);
        array<pair<X,int>,4> ls={make_pair(p0,a),make_pair(p1,b),make_pair(p2,a),make_pair(p0,b)};
        long other=-1,dlab=-1;
        for(auto&q:ls){int f=fam(q.first,q.second);if(f==3-fv&&(f==1||f==2))other=vid[lid(q.first,q.second)];if(f==3)dlab=lid(q.first,q.second);}
        assert(other>=0&&dlab>=0);nb[v][k]=other;dl[v][k]=dlab;k++;}}
    assert(k==6);}
  // oriented edge (v,k): v -> nb[v][k]; reverse index
  auto eid=[&](long v,int k){return 6*v+k;};
  vector<int> revk(6*NVt);
  for(long v=0;v<NVt;v++)for(int k=0;k<6;k++){long w=nb[v][k];int kk=-1;for(int j=0;j<6;j++)if(nb[w][j]==v&&dl[w][j]==dl[v][k])kk=j;assert(kk>=0);revk[eid(v,k)]=kk;}
  long u=dl[0][0]; vector<long> starts;
  for(long v=0;v<NVt;v++)for(int k=0;k<6;k++)if(dl[v][k]==u)starts.push_back(eid(v,k));
  printf("arestas orientadas com etiqueta u: %zu\n",starts.size());
  const int M=44; vector<__uint128_t> N(M+1,0);
  vector<__uint128_t> a(6*NVt),b(6*NVt);
  for(long e0:starts){fill(a.begin(),a.end(),0);a[e0]=1;
    for(int m=1;m<=M;m++){fill(b.begin(),b.end(),0);
      for(long e=0;e<6*NVt;e++){__uint128_t c=a[e];if(!c)continue;long v=e/6;int k=e%6;long w=nb[v][k];int back=revk[e];
        for(int j=0;j<6;j++)if(j!=back)b[6*w+j]+=c;}
      swap(a,b);N[m]+=a[e0];}
  }
  for(int m=2;m<=M;m+=2)printf("N %d %s\n",m,u128(N[m]).c_str());
}
