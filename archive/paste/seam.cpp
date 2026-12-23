// Interval certificate for opposite signs in one disk. Windows x86-64, GCC.
// All interval arithmetic is binary64 round toward +infinity.
// Run with assertions enabled, never use fast math.
#include <immintrin.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <array>
#include <cstdint>
#include <cassert>
#include <cfenv>
#include <omp.h>
using std::max;using std::min;
#ifdef NDEBUG
#error Assertions required
#endif
#ifdef __FAST_MATH__
#error Fast math is not valid
#endif
inline void setup(){
  assert(fesetround(FE_UPWARD)==0);
  _mm_setcsr((_mm_getcsr() & ~(0x6000u|0x8040u)) | 0x4000u);
  assert((_mm_getcsr()&0xe040u)==0x4000u);
}
// z=(-lower,upper), in increasing lane number.
struct I {
  __m128d z;
  I()=default;
  I(__m128d v):z(v){}
  I(double x):z(_mm_set_pd(x,-x)){}
  I(double l,double h):z(_mm_set_pd(h,-l)){}
  double lo() const{return -_mm_cvtsd_f64(z);}
  double hi() const{return _mm_cvtsd_f64(_mm_unpackhi_pd(z,z));}
  double mag() const{return max(-lo(),hi());}
  I operator-()const{return _mm_shuffle_pd(z,z,1);}
  I operator+(I b)const{return _mm_add_pd(z,b.z);}
  I operator-(I b)const{return *this+(-b);}
  I sc(double p)const{assert(p>=0);return _mm_mul_pd(z,_mm_set1_pd(p));}
  I operator*(I b)const{
    auto a=_mm_xor_pd(z,_mm_set_pd(0.,-0.));
    auto t=_mm_mul_pd(_mm_unpacklo_pd(a,a),b.z);
    auto v=_mm_mul_pd(_mm_unpackhi_pd(a,a),b.z);
    auto f=_mm_shuffle_pd(b.z,b.z,1);
    a=_mm_xor_pd(a,_mm_set1_pd(-0.));
    auto u=_mm_mul_pd(_mm_unpacklo_pd(a,a),f);
    auto w=_mm_mul_pd(_mm_unpackhi_pd(a,a),f);
    // For negative multipliers use -b, for positive ones b.
    t=_mm_blendv_pd(u,t,_mm_unpacklo_pd(z,z));
    return _mm_max_pd(t,_mm_blendv_pd(v,w,_mm_unpackhi_pd(z,z)));
  }
  I inv()const{
    assert(lo()>0);
    return _mm_div_pd(_mm_set_pd(1.,-1.),_mm_set_pd(lo(),hi()));
  }
};
inline I operator*(double v,I a){return v>=0?a.sc(v):(-a).sc(-v);}
inline I sym(double x){return _mm_set1_pd(x);}
inline I near(double x){return I(std::nextafter(x,-INFINITY),std::nextafter(x,INFINITY));}
inline void ck(I x){assert(x.lo()<=x.hi()&&std::isfinite(x.lo())&&std::isfinite(x.hi()));}

constexpr int M=12;
I L,X,U,fact[44];
int na,ng,ny; double co[M][M][M];
inline I hull(I a,I b){return _mm_max_pd(a.z,b.z);}
inline I cut(I a,I b){
 I v=_mm_min_pd(a.z,b.z);ck(v);return v;
}
inline I operator/(I a,I b){return a*b.inv();}
inline double mid(I a){return .5*(a.lo()+a.hi());}
inline I pow2(I a){return a*a;}
inline I si(I v){
  assert(v.mag()<=4);
  double m=mid(v);I x=m,r=0,z=x*x;
  for(int i=19;i>=0;i--)r=fact[2*i+1]-z*r;
  return cut(x*r+sym((v-x).mag()+1e-19),I(-1,1));
}
inline I cs(I v){return si(L-v);}
inline I sinR(I v){
 I r=hull(si(v.lo()),si(v.hi()));
 if(v.lo()<=L.hi()&&v.hi()>=L.lo())r=hull(r,I(1));
 if(v.lo()<=-L.lo()&&v.hi()>=-L.hi())r=hull(r,I(-1));
 return r;
}
inline I cosR(I v){return sinR(L-v);}
struct A{
 I m,b,d[4];
 A()=default;
 A(I v):m(v),b(v),d{0,0,0,0}{}
 A(double v):A(I(v)){}
 void limit(){
    double r=d[0].mag()+d[1].mag()+d[2].mag()+d[3].mag();
    b=cut(b,m+sym(r));
 }
 A operator-()const{A z;z.m=-m;z.b=-b;for(int i=0;i<4;i++)z.d[i]=-d[i];return z;}
 A operator+(const A& y)const{
   A z;z.m=m+y.m;z.b=b+y.b;
   for(int i=0;i<4;i++)z.d[i]=d[i]+y.d[i];
   z.limit();return z;
 }
 A operator-(const A&y)const{return *this+(-y);}
 A operator*(const A&y)const{
   A z;z.m=m*y.m;z.b=b*y.b;
   for(int i=0;i<4;i++)z.d[i]=d[i]*y.b+b*y.d[i];
   z.limit();return z;
 }
 A inv()const{
   A z;z.m=m.inv();z.b=b.inv();
   for(int i=0;i<4;i++)z.d[i]=-d[i]*z.b*z.b;
   z.limit();return z;
 }
 A operator/(const A& y)const{return *this*y.inv();}
};
A sine(const A& v){
 A x;x.m=si(v.m);x.b=sinR(v.b);
 I q=cosR(v.b);
 for(int i=0;i<4;i++)x.d[i]=q*v.d[i];
 x.limit();return x;
}
A sinc(const A& v){
 auto eval=[](I x,bool deriv){
   double m=mid(x);I r(0),z=I(m)*I(m);
   for(int i=19;i>=int(deriv);i--)r=(deriv?2.*i:1.)*fact[2*i+1]-r*z;
   if(deriv)r=-(r*m); // derivative begins with -m/3
   return r+sym((x-m).mag()*.5+1.e-17);
 };
 assert(v.b.mag()<2.5);
 A x;x.m=eval(v.m,false);x.b=cut(eval(v.b,false),I(.25,1));
 I q=eval(v.b,true);
 for(int i=0;i<4;i++)x.d[i]=q*v.d[i];
 x.limit();return x;
}
I root(I v){
 I y=v-si(v);double t=mid(y)*.5;
 for(int i=0;i<7;i++)t-=(t+sin(t)-mid(y))/(1+cos(t));
 assert(0<=t&&t<=1);
 I err=I(t)+si(I(t))-y;
 return cut(I(t)+sym(err.mag()),I(0,1));
}
A contact(A b){
 A a;a.m=root(b.m);a.b=hull(root(max(0.,b.b.lo())),root(b.b.hi()));
 I q=(I(1)-cosR(b.b))/(I(1)+cosR(a.b));
 for(int i=0;i<4;i++)a.d[i]=b.d[i]*q;
 a.limit();return a;
}
A cap(A x,A y){
 if(x.b.lo()>=y.b.hi())return A(1);
 if(x.b.hi()<y.b.lo())return x/y;
 A w;
 I den=cut(y.b,I(x.b.lo(),4.));
 I r=x.b/den;w.b=I(max(0.,r.lo()),1.);
 if(x.m.lo()>=y.m.hi())w.m=I(1);
 else if(y.m.lo()>0){
    I q=x.m/y.m;w.m=I(min(q.lo(),1.),min(q.hi(),1.));
 }else w.m=I(0,1);
 for(int i=0;i<4;i++)w.d[i]=hull((x.d[i]-w.b*y.d[i])/den,0);
 w.limit();return w;
}
struct Basis{
 I md[M],v[M],d[M];
 void calc(A t,int n){
   I a=t.m;double r=(t.b-a).mag();
   I u[M][M]={}; // coefficients of Chebyshev at a+rz
   for(int i=0;i<n;i++)for(int j=0;j<n;j++)u[i][j]=I(0);
   u[0][0]=1;u[1][0]=a;u[1][1]=1;
   for(int k=2;k<n;k++)for(int j=0;j<=k;j++)
     u[k][j]=2.*(a*u[k-1][j]+(j?u[k-1][j-1]:I(0)))-u[k-2][j];
   for(int k=0;k<n;k++){
      md[k]=u[k][0];double f=0,g=0;
      for(int j=k;j>0;j--){f=(f+u[k][j].mag())*r;if(j>1)g=(g+j*u[k][j].mag())*r;}
      v[k]=md[k]+sym(f);
      d[k]=u[k][1]+sym(g);
   }
 }
};
A value(A a,A g,A y){
 Basis B,C,D;B.calc(a,na);C.calc(g,ng);D.calc(y,ny);
 I v=0,t=0,u=0,r=0;
 for(int i=0;i<na;i++){
   I f=0,h=0,k=0,l=0;
   for(int j=0;j<ng;j++){
      I m=0,x=0,z=0;
      for(int s=1-i%2;s<ny;s+=2){
         double w=co[i][j][s];
         m=m+w*D.md[s];x=x+w*D.v[s];z=z+w*D.d[s];
      }
      f=f+C.md[j]*m;h=h+C.v[j]*x;k=k+C.d[j]*x;l=l+C.v[j]*z;
   }
   v=v+B.md[i]*f;t=t+B.d[i]*h;u=u+B.v[i]*k;r=r+B.v[i]*l;
 }
 A out(v);double err=0;
 for(int i=0;i<4;i++){out.d[i]=a.d[i]*t+g.d[i]*u+y.d[i]*r;err+=out.d[i].mag();}
 out.b=v+sym(err);return out;
}
struct Box{
 double x[4],r[4];
 A var(int i)const{
   A v(x[i]);v.b=v.m+sym(r[i]);v.d[i]=r[i];return v;
 }
 Box split(int k,int q)const{Box a=*this;a.r[k]*=.5;assert(a.r[k]>=0x1p-110 && a.x[k]<0x1p52*a.r[k]);a.x[k]+=a.r[k]*q;return a;}
};
// Four-variable interface checks for the sharp cap. Common code with switch.cpp.
struct Entry{I k,d;};
constexpr int R0=-1802,R1=1220;
Entry rows[R1-R0+1];
int job;
I upper=I(1.59349860184617,1.59349860184619);
A positive(A a){
 A y;
 y.m=I(max(0.,a.m.lo()),max(0.,a.m.hi()));
 y.b=I(max(0.,a.b.lo()),max(0.,a.b.hi()));
 for(int j=0;j<4;j++)y.d[j]=a.b.lo()>=0?a.d[j]:(a.b.hi()<=0?I(0):hull(0,a.d[j]));
 y.limit();return y;
}
A capbase(A a){
 int ix=int(2048*mid(a.m)+2048.5)-2048;
 assert(ix>=R0&&ix<=R1);
 Entry e=rows[ix-R0];
 I h=a.m-I(ix/2048.),t=a.b-I(ix/2048.);
 assert(a.b.lo()>-.885 && a.b.hi()<.60);
 double r=a.b.lo()>-.739?8.:40.;
 A z;
 z.m=e.k+e.d*h+sym(.5*r*h.mag()*h.mag());
 I D=cut(e.d+sym(r*t.mag()),I(0,2));
 z.b=z.m+sym(D.mag()*(a.b-a.m).mag());
 for(int j=0;j<4;j++)z.d[j]=D*a.d[j];
 z.limit();
 return z+A(near(3.8))*positive(A(near(-.763))-a);
}
A cosine(A a){return sine(A(L)-a);}
A scale(A a,double l,double r){return A(near(l))+a*A(near(r)-near(l));}
int check(Box box){
 assert((_mm_getcsr()&0xe040u)==0x4000u);
 A g=scale(box.var(0),-.837,.55),q=scale(box.var(1),-.042,.042),v=A(2)*box.var(2)-A(1);
 A V(upper);
 A X1;
 if(job<4){
    A y=scale(box.var(2),.24,1),a=0;
    if(job==0)a=A(L);
    if(job==1)g=A(near(-.837));
    if(job==2)g=A(near(.55));
    if(job==3){y=A(near(.24));a=positive(A(near(-.46))-g);}
    y.b=cut(y.b,I(.23999,1));
    A P=value(A(1)-a/A(L),g/A(L),y);
    X1=capbase(g-q)+V*cosine(g)*y*sine(q)+A(1)-cosine(q)-y*(A(1)+V*sine(g))-(A(1)-y*y)*P;
 }else{
    A b=A(L)*box.var(3);
    A w=sine(b),theta=g+w;
    if(theta.b.hi()<-.4600000001)return -1;
    A a=contact(b);
    A h=-g-b+a;
    if(h.b.hi()<(-L).lo())return -1;
    if(theta.b.hi()<.4599999999 && h.b.lo()>-.7199999999 && v.b.lo()>.2400000001)return -1;
    A f=sinc(a),u=sinc(b);
    A r=(A(1)-u)*f/((A(1)+f)*u);
    r.b=cut(r.b,I(0,1));
    A C=cosine(g),H=cosine(h);
    if((A(1)+v).b.lo()>=0 && ((A(1)+v)*r*H-A(near(.76))*C).b.lo()>0)return -1;
    A W=value(A(1)-a/A(L),h/A(L),v);
    A t=sine(q);
    X1=capbase(g-q)-cosine(q)+V*(C*t-sine(g))
          -r*(A(1)+v)*(A(1)+V*(sine(h)+H*t)+(A(1)-v)*W);
 }
 if(X1.b.lo()>0)return -1;
 int k=0;for(int j=1;j<4;j++)if(X1.d[j].mag()>X1.d[k].mag())k=j;
 if(X1.m.hi()<0 || box.r[k]<0x1p-37){
     // Decide tests only after subdividing boxes straddling excluded regions.
     for(int j=0;j<4;j++)if(box.r[j]>box.r[k])k=j;
     if(box.r[k]<0x1p-17){printf("issue %d %.13g %.13g %.13g %.13g value %.13g %.13g\n",job,box.x[0],box.x[1],box.x[2],box.x[3],X1.m.lo(),X1.m.hi());fflush(stdout);exit(2);}
 }
 return k;
}
long long rec(Box a,int n){
 assert(n<150);int k=check(a);
 if(k<0)return 1;
 return 1+rec(a.split(k,-1),n+1)+rec(a.split(k,1),n+1);
}
int main(int argc,char**argv){
 assert(argc==3);
 setup();fact[0]=1;for(int i=1;i<44;i++)fact[i]=fact[i-1]*I(i).inv();
 { A unit(1.0); unit.d[0]=I(1.0); I slope=sinc(unit).d[0];
   assert(slope.lo()>-0.3011686790 && slope.hi()<-0.3011686788);
   printf("sinc'(1) interval [%.17g, %.17g]\n",slope.lo(),slope.hi()); }
 L=I(0x1.921fb54442d18p+0,0x1.921fb54442d19p+0);
 FILE*f=fopen(argv[1],"rb");assert(f);
 assert(fread(&na,4,1,f)==1&&fread(&ng,4,1,f)==1&&fread(&ny,4,1,f)==1);
 for(int k:{na,ng,ny})assert(2<=k&&k<=M);
 for(int i=0;i<na;i++)for(int j=0;j<ng;j++)for(int k=0;k<ny;k++){
    double &v=co[i][j][k];assert(fread(&v,8,1,f)==1);assert(std::isfinite(v));assert((i+k)%2||v==0);
 }
 fclose(f);
 f=fopen(argv[2],"rb");assert(f);
 for(int i=R0;i<=R1;i++){
   double a[4];assert(fread(a,8,4,f)==4);
   rows[i-R0]={I(a[0],a[1]),I(a[2],a[3])};
 }
 fclose(f);
 for(job=0;job<=4;job++){
   long long cnt=0;
   #pragma omp parallel num_threads(8) reduction(+:cnt)
   {
    setup();
    #pragma omp for schedule(dynamic,1)
    for(int i=0;i<4096;i++){
     Box a{{(i%16+.5)/16,((i/16)%4+.5)/4,((i/64)%8+.5)/8,(i/512+.5)/8},{1./32,1./8,1./16,1./16}};
     if(job<4){if(i>=512)continue;a.x[3]=.5;a.r[3]=0;}
     cnt+=rec(a,0);
    }
   }
   printf("interface %d boxes %lld\n",job,cnt);fflush(stdout);
 }
}

