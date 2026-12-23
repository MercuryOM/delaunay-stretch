#include <algorithm>
#include <cstdio>
#include <cmath>
#include <cassert>
#include <cstdint>
#include <vector>
using namespace std;
#ifdef NDEBUG
#error assertions required
#endif
using Z=int64_t;
int n[3],N,depth;
long long nodes;
void rec(const vector<Z>&a,int d,double x,double y,double z,double h){
 ++nodes;depth=max(d,depth);
 auto m=*min_element(a.begin(),a.end());
 if(m>=0)return;
 if(d>=60){
  printf("unresolved at %.12g %.12g %.12g %lld\n",x,y,z,(long long)m);fflush(stdout);exit(2);
 }
 int k=d%3,w=n[k],s=k==0?n[1]*n[2]:k==1?n[2]:1;
 vector<Z> l(N),r(N);
 for(int j=0;j<N;j+=s*w)for(int b=j;b<j+s;b++){
    Z c[96];
    for(int i=0;i<w;i++)c[i]=a[b+i*s];
    for(int i=0;i<w;i++){
      l[b+i*s]=c[0];r[b+(w-1-i)*s]=c[w-1-i];
      for(int t=0;t<w-1-i;t++)c[t]=(c[t]+c[t+1])>>1;
    }
 }
 rec(l,d+1,x,y,z,k==2?.5*h:h);
 rec(r,d+1,x+(k==0?.5*h:0),y+(k==1?.5*h:0),z+(k==2?.5*h:0),k==2?.5*h:h);
}
int main(int argc,char **argv){
 assert(argc==2 && (-1>>1)==-1);
 FILE*f=fopen(argv[1],"rb");assert(f);
 for(int i=0;i<6;i++){
    assert(fread(n,sizeof(int),3,f)==3);
    for(int k:n)assert(k>0&&k<=96);
    N=n[0]*n[1]*n[2];nodes=depth=0;
    vector<Z>a(N);assert(fread(a.data(),8,N,f)==(size_t)N);
    for(Z v:a)assert(v>-(1LL<<60)&&v<(1LL<<60));
    rec(a,0,0.,0.,0.,1.);
    printf("sheet %d: %lld boxes, depth %d\n",i,nodes,depth);fflush(stdout);
 }
 assert(fgetc(f)==EOF);fclose(f);
}
