#include <thread>
#include <cstdint>
// Contagem independente: N_m = sum_{arestas orientadas e com etiqueta D = u} (B^m)_{ee}, m <= 20,
// no toro de lado 22 (sem enrolamento para m <= 20), grafo B-C com coloracao periodo 2.
#include <vector>
#include <string>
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

  const int M=60; const uint64_t PR[3]={2305843009213693951ULL,2305843009213693921ULL,2305843009213693907ULL};
  auto addm=[&](uint64_t a,uint64_t b,int q){uint64_t s=a+b;return s>=PR[q]?s-PR[q]:s;};
  // ---- A: diagonais (A^m)_vv mod 3 primos, 32 vertices da celula unitaria ----
  vector<long> cellv; for(long v=0;v<NVt;v++){X x=crd(links[v]/4);bool c=true;for(int i=0;i<4;i++)if(x[i]>1)c=false;if(c)cellv.push_back(v);}
  printf("cellv %zu\n",cellv.size());
  {vector<std::string> out(cellv.size()); vector<thread> th;
   for(size_t t=0;t<cellv.size();t++) th.emplace_back([&,t]{long v0=cellv[t]; std::string s="Adiag "+to_string(t)+" "+to_string(links[v0]%4);
     for(int q=0;q<3;q++){vector<uint64_t> a(NVt,0),b(NVt);a[v0]=1;
       for(int m=1;m<=M;m++){fill(b.begin(),b.end(),0);for(long v=0;v<NVt;v++){uint64_t c=a[v];if(!c)continue;for(int k=0;k<6;k++){long w=nb[v][k];b[w]=addm(b[w],c,q);}}swap(a,b);s+=" "+to_string(a[v0]);}}
     out[t]=s;});
   for(auto&x:th)x.join(); for(auto&s:out)puts(s.c_str());}
  // ---- N: (B^m)_ee direto mod 3 primos, arestas com etiqueta u ----
  long u=dl[0][0]; vector<long> starts;
  for(long v=0;v<NVt;v++)for(int k=0;k<6;k++)if(dl[v][k]==u)starts.push_back(eid(v,k));
  printf("starts u %zu\n",starts.size());
  {vector<vector<uint64_t>> part(starts.size()*3,vector<uint64_t>(M+1,0)); vector<thread> th;
   for(size_t t=0;t<starts.size();t++) th.emplace_back([&,t]{long e0=starts[t];
     for(int q=0;q<3;q++){vector<uint64_t> a(6*NVt,0),b(6*NVt);a[e0]=1;
       for(int m=1;m<=M;m++){fill(b.begin(),b.end(),0);for(long e=0;e<6*NVt;e++){uint64_t c=a[e];if(!c)continue;long w=nb[e/6][e%6];int back=revk[e];for(int j=0;j<6;j++)if(j!=back)b[6*w+j]=addm(b[6*w+j],c,q);}swap(a,b);part[3*t+q][m]=a[e0];}}});
   for(auto&x:th)x.join();
   for(int q=0;q<3;q++){printf("Nmod %d",q);for(int m=1;m<=M;m++){uint64_t s=0;for(size_t t=0;t<starts.size();t++)s=addm(s,part[3*t+q][m],q);printf(" %llu",(unsigned long long)s);}puts("");}}
  // ---- P: ||B^k e||^2, k<=30, entradas exatas u128, norma mod 3 primos; todas as arestas saindo da celula e reversas ----
  vector<long> pst; for(long v:cellv)for(int k=0;k<6;k++){long e=eid(v,k);pst.push_back(e);pst.push_back(6*nb[v][k]+revk[e]);}
  printf("pstarts %zu\n",pst.size());
  {vector<std::string> out(pst.size()); unsigned NT=8; vector<thread> th;
   for(unsigned w=0;w<NT;w++) th.emplace_back([&,w]{vector<__uint128_t> a(6*NVt),b(6*NVt);
     for(size_t t=w;t<pst.size();t+=NT){fill(a.begin(),a.end(),0);a[pst[t]]=1;std::string s="P "+to_string(t);
       for(int k=1;k<=30;k++){fill(b.begin(),b.end(),0);for(long e=0;e<6*NVt;e++){__uint128_t c=a[e];if(!c)continue;long w2=nb[e/6][e%6];int back=revk[e];for(int j=0;j<6;j++)if(j!=back)b[6*w2+j]+=c;}swap(a,b);
         for(int q=0;q<3;q++){unsigned __int128 acc=0;for(long e=0;e<6*NVt;e++){if(!a[e])continue;uint64_t r=(uint64_t)(a[e]%PR[q]);acc=(acc+(unsigned __int128)r*r)%PR[q];}s+=" "+to_string((uint64_t)acc);}}
       out[t]=s;}});
   for(auto&x:th)x.join(); for(auto&s:out)puts(s.c_str());}
}
