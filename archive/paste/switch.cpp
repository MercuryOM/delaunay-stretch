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
 I m,b,d[3];
 A()=default;
 A(I v):m(v),b(v),d{0,0,0}{}
 A(double v):A(I(v)){}
 void limit(){
    double r=d[0].mag()+d[1].mag()+d[2].mag();
    b=cut(b,m+sym(r));
 }
 A operator-()const{A z;z.m=-m;z.b=-b;for(int i=0;i<3;i++)z.d[i]=-d[i];return z;}
 A operator+(const A& y)const{
   A z;z.m=m+y.m;z.b=b+y.b;
   for(int i=0;i<3;i++)z.d[i]=d[i]+y.d[i];
   z.limit();return z;
 }
 A operator-(const A&y)const{return *this+(-y);}
 A operator*(const A&y)const{
   A z;z.m=m*y.m;z.b=b*y.b;
   for(int i=0;i<3;i++)z.d[i]=d[i]*y.b+b*y.d[i];
   z.limit();return z;
 }
 A inv()const{
   A z;z.m=m.inv();z.b=b.inv();
   for(int i=0;i<3;i++)z.d[i]=-d[i]*z.b*z.b;
   z.limit();return z;
 }
 A operator/(const A& y)const{return *this*y.inv();}
};
A sine(const A& v){
 A x;x.m=si(v.m);x.b=sinR(v.b);
 I q=cosR(v.b);
 for(int i=0;i<3;i++)x.d[i]=q*v.d[i];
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
 for(int i=0;i<3;i++)x.d[i]=q*v.d[i];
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
 for(int i=0;i<3;i++)a.d[i]=b.d[i]*q;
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
 for(int i=0;i<3;i++)w.d[i]=hull((x.d[i]-w.b*y.d[i])/den,0);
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
      v[k]=cut(md[k]+sym(f),I(-1,1));
      d[k]=cut(u[k][1]+sym(g),I(-k*k,k*k));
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
 for(int i=0;i<3;i++){out.d[i]=a.d[i]*t+g.d[i]*u+y.d[i]*r;err+=out.d[i].mag();}
 out.b=v+sym(err);return out;
}
struct Box{
 double x[3],r[3];
 A var(int i)const{
   A v(x[i]);v.b=v.m+sym(r[i]);v.d[i]=r[i];return v;
 }
 Box split(int k,int q)const{Box a=*this;a.r[k]*=.5;assert(a.r[k]>=0x1p-110 && a.x[k]<0x1p52*a.r[k]);a.x[k]+=a.r[k]*q;return a;}
};
constexpr double tiny=0x1p-19;
void ends(){
 // b/(L+X), and q or 1-q at most tiny. Both Chebyshev angles
 // 1-b/L,1-a/L are in [1-2*tiny,1]. g/L,h/L are within
 // 4*tiny of opposite endpoints of [-1,1].
 assert(U.lo()>1.59 && 16.*(2.32*tiny)*(2.32*tiny)<1.e-7);
 for(double s:{-1.,1.}){
   A F(I(1-2*tiny,1)),G(s*I(1-4*tiny,1));
   A Y(I(1-1.e-7,1));
   double b1=((A(1)+Y)*value(F,G,Y)).b.lo();
   double mn=1.e5,mx=-mn;
   for(int i=0;i<32768;i++){
      A t(I(i/16384.-1,(i+1)/16384.-1));
      mn=min(mn,((A(1)+t)*value(F,G,t)).b.lo());
      mx=max(mx,((A(1)-t)*value(F,-G,t)).b.hi());
   }
   printf("end %.0f: lower for y close to 1 %.9f, global lower %.9f, opposite upper %.9f\n",s,b1,mn,mx);fflush(stdout);
   assert(mn>-.05 && mx<.25 && b1-mx>2.000001);
 }
}
int check(Box box){
 assert((_mm_getcsr()&0xe040u)==0x4000u);
 if(box.x[0]+box.r[0]<=tiny && (box.x[1]+box.r[1]<=tiny || box.x[1]-box.r[1]>=1.-tiny))return -2;
 A b=box.var(0)*A(L+X),u=box.var(1),p=box.var(2);
 // The small central region is checked analytically.
 if(((A(L+X)-b).b.hi()<.0369999999) && u.b.lo()>.4875000001 && u.b.hi()<.5124999999 && p.b.lo()>.7450000001)return -3;
 A a=contact(b),del=b-a;
 del.b=cut(del.b,I(0,1.48));
 A z=(A(2.*L)-del)*u;
 A g=z-A(L),h=-g-del;
 h.b=cut(h.b,hull(-L,L));g.b=cut(g.b,hull(-L,L));
 A C=sine(z),H=sine((A(2.*L)-del)*(A(1)-u));
 C.b=cut(C.b,I(0,1));H.b=cut(H.b,I(0,1));
 A r=sinc(a),w=sinc(b);
 A ratio=(A(1)-w)*r/((A(1)+r)*w);
 ratio.b=cut(ratio.b,I(0,1));
 A Q=ratio*H;
 if(C.b.lo()<=0&&Q.b.lo()<=0){
    return box.r[0]>box.r[1]?0:1;
 }
 A y=A(1)-A(2)*p*cap(Q,C),v=A(2)*p*cap(C,Q)-A(1);
 y.b=cut(y.b,I(-1,1));v.b=cut(v.b,I(-1,1));
 A h1=value(A(1)-b/A(L),g/A(L),y);
 A h2=value(A(1)-a/A(L),h/A(L),v);
 A M=H*(A(1)+y)*h1-C*(A(1)-v)*h2-C-H+A(U)*sine(del);
 if(M.b.lo()>0)return -1;
 if(M.m.hi()<0 && b.b.hi()<2.26){printf("counter %.12g %.12g %.12g   %.14g\n",box.x[0],box.x[1],box.x[2],M.m.hi());fflush(stdout);exit(2);}
 int k=0;
 for(int i=1;i<3;i++)if(M.d[i].mag()>M.d[k].mag())k=i;
 if((box.r[k]<0x1p-49 && box.x[k] > 0x1p-20) || box.r[k]<0x1p-88){printf("stuck %.12g %.12g %.12g\n",box.x[0],box.x[1],box.x[2]);exit(3);}
 return k;
}
thread_local long long count=0,extra=0;thread_local int depth=0;
void rec(Box b,int d){
 ++count;depth=max(depth,d);

 int k=check(b);
 if(k<0){extra+=(k==-2);return;}
 if(d==8||d==16||d==24||d==32||d==40||d==48||d==56||d==64){
  #pragma omp task default(none) firstprivate(b,k,d)
  rec(b.split(k,-1),d+1);
 }else rec(b.split(k,-1),d+1);
 rec(b.split(k,1),d+1);
}
int main(int argc,char**argv){
 assert(argc==2);
 setup();fact[0]=1;for(int i=1;i<44;i++)fact[i]=fact[i-1]*I(i).inv();
 { A unit(1.0); unit.d[0]=I(1.0); I slope=sinc(unit).d[0];
   assert(slope.lo()>-0.3011686790 && slope.hi()<-0.3011686788);
   printf("sinc'(1) interval [%.17g, %.17g]\n",slope.lo(),slope.hi()); }
 L=I(0x1.921fb54442d18p+0,0x1.921fb54442d19p+0);
 X=I(.73908513321515,.73908513321517);
 FILE*f=fopen(argv[1],"rb");assert(f);
 assert(fread(&na,4,1,f)==1&&fread(&ng,4,1,f)==1&&fread(&ny,4,1,f)==1);
 for(int k:{na,ng,ny})assert(2<=k&&k<=M);
 for(int i=0;i<na;i++)for(int j=0;j<ng;j++)for(int k=0;k<ny;k++){
    double &v=co[i][j][k];assert(fread(&v,8,1,f)==1);assert(std::isfinite(v));assert((i+k)%2||v==0);
 }
 double z;assert(fread(&z,8,1,f)==1);U=I(z);fclose(f);
 assert((cosR(I(X.lo()))-I(X.lo())).lo()>0 && (cosR(I(X.hi()))-I(X.hi())).hi()<0);
 assert(L.hi()+X.hi()<2.32 && 2*X.hi()<1.48);
 assert(si(I(2.32)).lo()>.25*2.32);
 assert(2*L.hi()<4.);
 
 ends();
 long long total=0,edges=0;int deepest=0;
 #pragma omp parallel num_threads(7) reduction(+:total,edges) reduction(max:deepest)
 {
  setup();count=extra=0;depth=0;
  #pragma omp barrier
  #pragma omp for schedule(dynamic,1)
  for(int ix=0;ix<4096;ix++){
    Box b{{(ix%32+.5)/32,((ix/32)%32+.5)/32,(ix/1024+.5)/4},{1./64,1./64,1./8}};
    rec(b,0);
  }
  #pragma omp barrier
  total+=count;edges+=extra;deepest=max(deepest,depth);
 }
 printf("switch boxes %lld depth %d corner boxes %lld\n",total,deepest,edges);
}
